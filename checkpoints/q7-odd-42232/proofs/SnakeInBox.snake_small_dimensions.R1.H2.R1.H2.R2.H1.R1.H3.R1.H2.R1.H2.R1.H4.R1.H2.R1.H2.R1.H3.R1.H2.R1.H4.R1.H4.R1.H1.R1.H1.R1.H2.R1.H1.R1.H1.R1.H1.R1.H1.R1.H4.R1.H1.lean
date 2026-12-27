import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2451806 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3342673) (lf 286739) (lf 286739)) (lf 8560118009301034123428) (lf 40136939708425) (lf 811043)) (node (node (lf 954862087250813074) (lf 3539321) (lf 954862087250813074) (lf 954862087250813074)) (lf 3288719401) (lf 7449747535) (lf 8389501005)) (node (node (lf 2214830107) (lf 126456051843126) (lf 2214830107) (lf 2214830107)) (lf 101717107974297) (lf 14967038151) (lf 16980353213)) (node (node (lf 29139809902627) (lf 136355146301546) (lf 29139809902627) (lf 29139809902627)) (lf 105015911309471) (lf 139103053766861) (lf 3178785))) (node (node (node (lf 13423149193) (lf 3490139) (lf 13423149193) (lf 13423149193)) (lf 129204361715875) (lf 128107132035209) (lf 1612345298024710182)) (node (node (lf 118209782161559) (lf 3539327) (lf 118209782161559) (lf 118209782161559)) (lf 31339638579237) (lf 16040845519) (lf 7449927759)) (node (node (lf 14832345237) (lf 1638472) (lf 14832345237) (lf 14832345237)) (lf 34638576115755) (lf 119311307448473) (lf 16980582625)) (node (lf 98967590600869) (lf 6644359235) (lf 69825498701915) (lf 3244331))) (node (node (node (lf 1812111379) (lf 3457381) (lf 1812111379) (lf 1812111379)) (lf 11611234469) (lf 120410282221763) (lf 136355080093864)) (node (node (lf 119307280507017) (lf 100066832859176) (lf 119307280507017) (lf 119307280507017)) (lf 101167217803412) (lf 123159329751240) (lf 1144045712696983758)) (node (node (lf 12819112095) (lf 136352864600136) (lf 12819112095) (lf 12819112095)) (lf 104466155389082) (lf 1558296054712582170) (lf 3514795)) (node (lf 100617059377319) (lf 5704851525) (lf 140202833862875) (lf 3506487))) (node (node (node (lf 46731190509587) (lf 3441009) (lf 46731190509587) (lf 46731190509587)) (lf 7449468971) (lf 7315497029) (lf 130857723322570)) (node (node (lf 10404224882845128286226) (lf 116560312827956) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 104465954168982) (lf 186922681532436) (lf 25233924152)) (node (node (lf 88521290514584) (lf 138552827412566) (lf 88521290514584) (lf 88521290514584)) (lf 139100905971885) (lf 51133398294557) (lf 3293455)) (node (lf 31339370061861) (lf 12027736546106405347394) (lf 9371954918371161129118) (lf 3342661)))) (node (node (node (node (lf 1335443) (lf 3473749) (lf 1335443) (lf 1335443)) (lf 8560118009301034107016) (lf 1477224663142137864) (lf 7315677253)) (node (node (lf 30238650343447) (lf 3391869) (lf 30238650343447) (lf 30238650343447)) (lf 11879678120) (lf 6375989319) (lf 139104127639757)) (node (node (lf 4093911069) (lf 139650191573046) (lf 4093911069) (lf 4093911069)) (lf 136901614297241) (lf 999917878962077846) (lf 210015244632158)) (node (node (lf 3557072931) (lf 139654620758136) (lf 3557072931) (lf 3557072931)) (lf 140200551833775) (lf 123709890928797) (lf 3178789))) (node (node (node (lf 147339658756124) (lf 3277151) (lf 147339658756124) (lf 147339658756124)) (lf 1053937981860438178) (lf 8560262138234951729288) (lf 128108608413863)) (node (node (lf 819742003801809042) (lf 102264782405656) (lf 819742003801809042) (lf 819742003801809042)) (lf 29140480991253) (lf 6510223439) (lf 69826438324327)) (node (node (lf 2214846491) (lf 1835104) (lf 2214846491) (lf 2214846491)) (lf 11584834534455804051498) (lf 136904298930329) (lf 16913465568)) (node (lf 30239724216359) (lf 13624713411) (lf 53332690001951) (lf 3309873))) (node (node (node (lf 3422773267) (lf 3408231) (lf 3422773267) (lf 3422773267)) (lf 12685025453) (lf 129206509461699) (lf 59930565173291)) (node (node (lf 6789122479188201341064) (lf 116559507521576) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 34638307680279) (lf 1745091) (lf 1144045712428351662)) (node (node (lf 14966579355) (lf 119860995244116) (lf 14966579355) (lf 14966579355)) (lf 68723570860085) (lf 121510733373595) (lf 3211529)) (node (lf 127005338427555) (lf 112163609419970) (lf 123710025162911) (lf 3178813))) (node (node (node (lf 46732801155093) (lf 3391859) (lf 46732801155093) (lf 46732801155093)) (lf 11879702699) (lf 14832738507) (lf 130857655943338)) (node (node (lf 120407194837147) (lf 126455917625396) (lf 120407194837147) (lf 120407194837147)) (lf 1515577) (lf 14832803989) (lf 16711884985)) (node (node (lf 1335331) (lf 136354072559706) (lf 1335331) (lf 1335331)) (lf 1135011022027194524) (lf 68725987057749) (lf 3195157)) (node (lf 10920724715757726105608) (lf 127007083520195) (lf 53332555735073) (lf 3342663)))) (node (node (node (node (lf 1122313) (lf 3408215) (lf 1122313) (lf 1122313)) (lf 58827831894059) (lf 128107668906183) (lf 195719646969892)) (node (node (lf 47832446984211) (lf 3506557) (lf 47832446984211) (lf 47832446984211)) (lf 3557187603) (lf 14027448519) (lf 130307833036972)) (node (node (lf 6241624093) (lf 117660227125306) (lf 6241624093) (lf 6241624093)) (lf 136901614182553) (lf 123709622509721) (lf 1720444884026638398)) (node (lf 3557138469) (lf 1144019321196298398) (lf 139103053717661) (lf 3227943))) (node (node (node (lf 13691617436) (lf 3408225) (lf 13691617436) (lf 13691617436)) (lf 3020251173) (lf 58829979623499) (lf 127558852591782)) (node (node (lf 1253401) (lf 117657945423896) (lf 1253401) (lf 1253401)) (lf 11363446580124630417428) (lf 6510223433) (lf 110621361574202983892762670)) (node (node (lf 2080595991) (lf 2064508) (lf 2080595991) (lf 2080595991)) (lf 105016045559979) (lf 9150593986187843141784) (lf 3219847)) (node (lf 56628540137507) (lf 1663171) (lf 69825364451415) (lf 3391797))) (node (node (node (lf 1220755) (lf 3391851) (lf 1220755) (lf 1220755)) (lf 15906349229) (lf 1053955576194228418) (lf 13355938164705535475754)) (node (node (lf 7969822190145161576584) (lf 128654135607336) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11437233557518980268054) (lf 1761427) (lf 202317522141232)) (node (node (lf 8191210140627843104918) (lf 136353669906516) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570810909) (lf 999920078253801626) (lf 3244301)) (node (lf 1035923583082487970) (lf 1630279) (lf 140202699612375) (lf 3309887))) (node (node (node (lf 99516339626131) (lf 3539315) (lf 99516339626131) (lf 99516339626131)) (lf 11745452199) (lf 15906513101) (lf 8389501035)) (node (node (lf 120407194820755) (lf 139650057355316) (lf 120407194820755) (lf 120407194820755)) (lf 31339772715033) (lf 188022797295686) (lf 208915598770268)) (node (node (lf 3422871587) (lf 128657893703776) (lf 3422871587) (lf 3422871587)) (lf 69823216705591) (lf 68725718556749) (lf 3277079)) (node (lf 128104447402149) (lf 127007486173379) (lf 1585320401457250336) (lf 3457353)))) (node (node (node (node (lf 145140367032329) (lf 3539287) (lf 145140367032329) (lf 145140367032329)) (lf 102815948431523) (lf 128107668906181) (lf 56631493189671)) (node (node (lf 10256777044239291965458) (lf 3408255) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 3959840803) (lf 14966972619) (lf 8523735147)) (node (node (lf 14832345243) (lf 128655343566906) (lf 14832345243) (lf 14832345243)) (lf 1116994424494424216) (lf 123709622493385) (lf 140203706269886)) (node (lf 99517413499043) (lf 4765294659) (lf 9298167940976408625308) (lf 3457321))) (node (node (node (lf 1695919) (lf 3514795) (lf 1695919) (lf 1695919)) (lf 7315267629) (lf 12175328513094859710530) (lf 136904835915945)) (node (node (lf 10330428900450345582600) (lf 128653061865496) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 101716973625493) (lf 123709085573321) (lf 140203773485263)) (node (node (lf 6375596055) (lf 119860189937736) (lf 6375596055) (lf 6375596055)) (lf 104466222637226) (lf 1558297154291458122) (lf 3350935)) (node (lf 10847144912193109418018) (lf 46734412128323) (lf 69825364418639) (lf 3522869))) (node (node (node (lf 1220629) (lf 3285391) (lf 1220629) (lf 1220629)) (lf 4228259887) (lf 7315497035) (lf 131407546245323)) (node (node (lf 32437539397651) (lf 100067638165556) (lf 32437539397651) (lf 32437539397651)) (lf 105015777091735) (lf 1744981) (lf 2039929)) (node (node (lf 1297054836638056472) (lf 123159664394326) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 103916399665309) (lf 68725987057755) (lf 3162383)) (node (lf 1384489) (lf 56630687899719) (lf 140202699579551) (lf 3490115))) (node (node (node (lf 117110136316053) (lf 3424633) (lf 117110136316053) (lf 117110136316053)) (lf 16040452263) (lf 8707854109071898132676) (lf 68726792478765)) (node (node (lf 981871590655615122) (lf 116560447045686) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279119913) (lf 1540282755446259734) (lf 1711436585126035516)) (node (node (lf 11476967587) (lf 128658296356966) (lf 11476967587) (lf 11476967587)) (lf 69823216672799) (lf 123709890977997) (lf 3162395)) (node (lf 101716168319113) (lf 1035941177416278210) (lf 8302034753247350751392) (lf 3244363))))) (node (node (node (node (node (lf 548883) (lf 3375445) (lf 548883) (lf 548883)) (lf 8560081976655523119240) (lf 44535120437257) (lf 7181492323)) (node (node (lf 954862087519248530) (lf 3187075) (lf 954862087519248530) (lf 954862087519248530)) (lf 3288703017) (lf 5302214727) (lf 8389500973)) (node (node (lf 1946378261) (lf 128655075131446) (lf 1946378261) (lf 1946378261)) (lf 136901614297269) (lf 14967038103) (lf 139104060407996)) (node (node (lf 2751766563) (lf 138554169589866) (lf 2751766563) (lf 2751766563)) (lf 140200551866551) (lf 139103053766813) (lf 3211553))) (node (node (node (lf 368669) (lf 3539291) (lf 368669) (lf 368669)) (lf 129205167055019) (lf 8560262142083443769540) (lf 1612349146650951718)) (node (node (lf 100615985488019) (lf 92369177608216) (lf 100615985488019) (lf 100615985488019)) (lf 31339638579221) (lf 8781650092566125297862) (lf 7449927727)) (node (node (lf 14832607389) (lf 1736788) (lf 14832607389) (lf 14832607389)) (lf 34638576115739) (lf 136903762026649) (lf 17047716088)) (node (lf 1368103) (lf 6644392003) (lf 53332690034719) (lf 3309867))) (node (node (node (lf 3422724115) (lf 3506533) (lf 3422724115) (lf 3422724115)) (lf 12684992683) (lf 129206375243971) (lf 128108541313192)) (node (node (lf 101715094446217) (lf 102265856147496) (lf 101715094446217) (lf 101715094446217)) (lf 103366241058964) (lf 123159329734856) (lf 1144045712696983726)) (node (node (lf 14966595743) (lf 138551887888456) (lf 14966595743) (lf 14966595743)) (lf 1548349) (lf 1558297154224209946) (lf 3547567)) (node (lf 127005338443943) (lf 5704884293) (lf 123710025195679) (lf 3359035))) (node (node (node (lf 46732801122323) (lf 3457393) (lf 46732801122323) (lf 46732801122323)) (lf 4228243495) (lf 7315628109) (lf 130857723322538)) (node (node (lf 10404368998033204142098) (lf 117659824472116) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101167352037526) (lf 1531274456545656852) (lf 25233924152)) (node (node (lf 123156108132508) (lf 139652339056726) (lf 123156108132508) (lf 123156108132508)) (lf 139100905971869) (lf 68725718605901) (lf 3326223)) (node (lf 31339370061833) (lf 12027736550504854519879) (lf 9371954918370892693662) (lf 3162439)))) (node (node (node (node (lf 1597587) (lf 3490133) (lf 1597587) (lf 1597587)) (lf 1400875) (lf 119310502125765) (lf 6644342821)) (node (node (lf 47830836387863) (lf 3416479) (lf 47830836387863) (lf 47830836387863)) (lf 3691421747) (lf 7449731143) (lf 139104127639725)) (node (node (lf 6241394717) (lf 1523770) (lf 6241394717) (lf 6241394717)) (lf 101716973658265) (lf 136903762043093) (lf 210015244632126)) (node (node (lf 29140078370853) (lf 139654889193596) (lf 29140078370853) (lf 29140078370853)) (lf 140200551833759) (lf 139103322218701) (lf 3195173))) (node (node (node (lf 1417373) (lf 3318163) (lf 1417373) (lf 1417373)) (lf 1053944579064430763) (lf 8560262142083443769480) (lf 131407143297191)) (node (node (lf 963857191877664914) (lf 1245208) (lf 963857191877664914) (lf 963857191877664914)) (lf 33538661720085) (lf 53331750395977) (lf 61030076833871)) (node (node (lf 2214846487) (lf 1884262) (lf 2214846487) (lf 2214846487)) (lf 11584834534455804051482) (lf 136903761928345) (lf 3162371)) (node (lf 56628003282983) (lf 1614019) (lf 69825498701903) (lf 3326257))) (node (node (node (lf 10109040946669330530323) (lf 3424615) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 15906250925) (lf 129207314800843) (lf 61030076801099)) (node (node (lf 7969714099905612644488) (lf 117659019165736) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 30239992635415) (lf 1745043) (lf 7449976913)) (node (node (lf 12819095703) (lf 123159530176596) (lf 12819095703) (lf 12819095703)) (lf 68723570860077) (lf 14967070923) (lf 3227913)) (node (lf 127005875298467) (lf 116561655931074) (lf 140202833862863) (lf 3277117))) (node (node (node (lf 46732801187861) (lf 3424627) (lf 46732801187861) (lf 46732801187861)) (lf 11879702695) (lf 15906480331) (lf 1941613)) (node (node (lf 102814874558611) (lf 128654940913716) (lf 102814874558611) (lf 102814874558611)) (lf 31339772813353) (lf 990910679573102740) (lf 136904835801273)) (node (node (lf 2617548835) (lf 138553095848026) (lf 2617548835) (lf 2617548835)) (lf 1564735) (lf 53332555767837) (lf 3277077)) (node (lf 10920724719606218145800) (lf 118211393167559) (lf 1585320401457348688) (lf 3375433)))) (node (node (node (node (lf 40134926082057) (lf 3424599) (lf 40134926082057) (lf 40134926082057)) (lf 58827831861283) (lf 119310502125705) (lf 195720318058532)) (node (node (lf 47832447049751) (lf 3539325) (lf 47832447049751) (lf 47832447049751)) (lf 3959873587) (lf 14966989007) (lf 138554371571884)) (node (node (lf 10805813403) (lf 119859250413626) (lf 10805813403) (lf 10805813403)) (lf 833265998702641304) (lf 136903762043081) (lf 17114718431)) (node (lf 10773132750418941878306) (lf 1144019321196232862) (lf 9298167940976811344076) (lf 3309863))) (node (node (node (lf 148439304618014) (lf 3440993) (lf 148439304618014) (lf 148439304618014)) (lf 4094009387) (lf 58829979639883) (lf 1071984270166769830)) (node (node (lf 18143619768341) (lf 119856968712216) (lf 18143619768341) (lf 18143619768341)) (lf 11363464594523139899412) (lf 12396644407632502292552) (lf 140203773485287)) (node (node (lf 4228112411) (lf 2080894) (lf 4228112411) (lf 4228112411)) (lf 105016045559963) (lf 1794139) (lf 3227907)) (node (lf 56628540203047) (lf 1613893) (lf 52232909938719) (lf 3424565))) (node (node (node (lf 10403111059) (lf 3441003) (lf 10403111059) (lf 10403111059)) (lf 1433647) (lf 1053962173398212802) (lf 109411845445267746617638954)) (node (node (lf 7969822190145161560200) (lf 136350717116456) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11437260579666835849238) (lf 1794243) (lf 202317387923504)) (node (node (lf 1318945) (lf 138552693194836) (lf 1318945) (lf 1318945)) (lf 11658617006051033448476) (lf 1810525) (lf 3260685)) (node (lf 1035927981128999074) (lf 47833655337027) (lf 140202699612367) (lf 3350935))) (node (node (node (lf 117110136283283) (lf 3252619) (lf 117110136283283) (lf 117110136283283)) (lf 12819226795) (lf 14832738501) (lf 7315742797)) (node (node (lf 120409073901723) (lf 102266795671606) (lf 120409073901723) (lf 120409073901723)) (lf 66524279136297) (lf 188022797295638) (lf 208915598770236)) (node (node (lf 6644097059) (lf 136354475212896) (lf 6644097059) (lf 6644097059)) (lf 69823216705583) (lf 68725718556701) (lf 3326231)) (node (lf 128105521160359) (lf 127008023044291) (lf 1585320401323032608) (lf 3490121)))) (node (node (node (node (lf 110512261243017) (lf 3359067) (lf 110512261243017) (lf 110512261243017)) (lf 129204227498147) (lf 119310502109321) (lf 1612349146651181126)) (node (node (lf 100615582834835) (lf 3441023) (lf 100615582834835) (lf 100615582834835)) (lf 3959840787) (lf 16040714443) (lf 7449960527)) (node (node (lf 10805813397) (lf 136351925076026) (lf 10805813397) (lf 10805813397)) (lf 1531963) (lf 136904298930389) (lf 17114833145)) (node (lf 99517413531813) (lf 5033730115) (lf 1826911) (lf 3522857))) (node (node (node (lf 13825851550) (lf 3375461) (lf 13825851550) (lf 13825851550)) (lf 4094009381) (lf 12175328519692063703115) (lf 128108608430249)) (node (node (lf 84122774184073) (lf 136349643374616) (lf 84122774184073) (lf 84122774184073)) (lf 103915996881045) (lf 123709085556937) (lf 140203773485231)) (node (node (lf 6375858207) (lf 123158724870216) (lf 6375858207) (lf 6375858207)) (lf 104466222637210) (lf 12765570287955624935450) (lf 3416479)) (node (lf 96218610196643) (lf 5704818755) (lf 69825364418591) (lf 3359031))) (node (node (node (lf 29138736029715) (lf 3309935) (lf 29138736029715) (lf 29138736029715)) (lf 7449485359) (lf 5436448837) (lf 131407546245291)) (node (node (lf 50031738724379) (lf 102266661453876) (lf 50031738724379) (lf 50031738724379)) (lf 101717107859607) (lf 51132995510293) (lf 3080313)) (node (node (lf 1297089471455674396) (lf 126458199326806) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 139100906021045) (lf 53332555816989) (lf 3211535)) (node (lf 26940786663461) (lf 56630687883331) (lf 9371954918371161194702) (lf 3178821))) (node (node (node (lf 117110136348821) (lf 3449251) (lf 117110136348821) (lf 117110136348821)) (lf 16040583343) (lf 1695823) (lf 1024109)) (node (node (lf 981886983818403986) (lf 117659958689846) (lf 981886983818403986) (lf 981886983818403986)) (lf 66524279119897) (lf 14564384967) (lf 1711436585126035516)) (node (node (lf 11476983971) (lf 136354877866086) (lf 11476983971) (lf 11476983971)) (lf 11732412989545260630046) (lf 139103322218715) (lf 3195163)) (node (lf 128105521160357) (lf 1035945575865442498) (lf 843875) (lf 3342667))))) (node (node (node (node (node (lf 548899) (lf 3391829) (lf 548899) (lf 548899)) (lf 8560118005452542083208) (lf 1477224663142154308) (lf 6913024067)) (node (node (lf 1237015) (lf 3219847) (lf 1237015) (lf 1237015)) (lf 1369121227842879528) (lf 6375989323) (lf 8389501005)) (node (node (lf 6241361947) (lf 136351656640566) (lf 6241361947) (lf 6241361947)) (lf 101717107875993) (lf 14430036119) (lf 2089087)) (node (node (lf 29140078338083) (lf 139653681234026) (lf 29140078338083) (lf 29140078338083)) (lf 140200551866543) (lf 123709890928845) (lf 3244321))) (node (node (node (lf 630813) (lf 3195229) (lf 630813) (lf 630813)) (lf 129205167022243) (lf 7969930299079227113608) (lf 131407277777095)) (node (node (lf 118209782145171) (lf 98966247473176) (lf 118209782145171) (lf 118209782145171)) (lf 33538661834789) (lf 1712209) (lf 8523735119)) (node (node (lf 8117414157133615939732) (lf 1753174) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 32439015923739) (lf 136904298930377) (lf 17047716064)) (node (lf 30239321546787) (lf 11880144576919061954627) (lf 53332690001999) (lf 3178801))) (node (node (node (lf 1812127763) (lf 3539301) (lf 1812127763) (lf 1812127763)) (lf 15906218155) (lf 129207314784459) (lf 136355079848104)) (node (node (lf 119309428007061) (lf 1376296) (lf 119309428007061) (lf 119309428007061)) (lf 1499191) (lf 1761493) (lf 1076488969238724782)) (node (node (lf 10671579287) (lf 139651399532616) (lf 10671579287) (lf 10671579287)) (lf 33539064504365) (lf 14832853195) (lf 3383707)) (node (lf 127005875314855) (lf 11953868503918762827842) (lf 123710025162959) (lf 3391803))) (node (node (node (lf 29139004497941) (lf 3482023) (lf 29139004497941) (lf 29139004497941)) (lf 7449468967) (lf 14027432139) (lf 1071986469458493610)) (node (node (lf 10404369013426501156891) (lf 119858847760436) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 855785096552431766) (lf 1531274456545656852) (lf 16712016089)) (node (node (lf 123156108132504) (lf 123159932829786) (lf 123156108132504) (lf 123156108132504)) (lf 851282596235411612) (lf 68725718605853) (lf 3391763)) (node (lf 10920724719606218145828) (lf 12027736550504854511682) (lf 1843297) (lf 3211591)))) (node (node (node (node (lf 1597603) (lf 3539285) (lf 1597603) (lf 1597603)) (lf 32438747504683) (lf 128106595147973) (lf 195720318304324)) (node (node (lf 47832447000599) (lf 3441021) (lf 47832447000599) (lf 47832447000599)) (lf 3959857203) (lf 7449862223) (lf 138554371817676)) (node (node (lf 4093878293) (lf 109963645616186) (lf 4093878293) (lf 4093878293)) (lf 136901614280873) (lf 123709622509769) (lf 210015244501054)) (node (lf 3020234789) (lf 860289795624386718) (lf 139103322218653) (lf 3227941))) (node (node (node (lf 1679517) (lf 3342687) (lf 1679517) (lf 1679517)) (lf 1417261) (lf 8560262142083443753096) (lf 130857454854342)) (node (node (lf 963870386017198226) (lf 109961363914776) (lf 963870386017198226) (lf 963870386017198226)) (lf 11363464596172608782372) (lf 5436448841) (lf 69826438291535)) (node (node (lf 4228128799) (lf 1917034) (lf 4228128799) (lf 4228128799)) (lf 11584825526706189451290) (lf 8265118743802991411352) (lf 3187075)) (node (lf 56628540153895) (lf 13624729795) (lf 69825498701855) (lf 3277107))) (node (node (node (lf 10134659219) (lf 3457383) (lf 10134659219) (lf 10134659219)) (lf 12684992677) (lf 129207314768067) (lf 61030076801067)) (node (node (lf 7969822190145161576596) (lf 119858042454056) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11437260579666835947558) (lf 1794263) (lf 202317522370640)) (node (node (lf 14966579351) (lf 126458065109076) (lf 14966579351) (lf 14966579351)) (lf 68723570860061) (lf 14967070875) (lf 3178765)) (node (lf 127005875364007) (lf 116561924366530) (lf 140202833862815) (lf 3162431))) (node (node (node (lf 10182836931263069331474) (lf 3473779) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 12819243183) (lf 14027432133) (lf 893035)) (node (node (lf 120409073885339) (lf 136351522422836) (lf 120409073885339) (lf 120409073885339)) (lf 31339772813337) (lf 1761367) (lf 136904768684216)) (node (node (lf 2885984291) (lf 139652607492186) (lf 2885984291) (lf 2885984291)) (lf 34638576148527) (lf 68725987057741) (lf 3162391)) (node (lf 10920724719606218129416) (lf 127007486189767) (lf 1585320401457348640) (lf 3408201)))) (node (node (node (node (lf 145138219417609) (lf 3473751) (lf 145138219417609) (lf 145138219417609)) (lf 10994520702001000833058) (lf 128106595147913) (lf 1892455)) (node (node (lf 10256632915856673923090) (lf 3359103) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 3691405347) (lf 16040730831) (lf 1957999)) (node (node (lf 10537361557) (lf 123157785346106) (lf 10537361557) (lf 10537361557)) (lf 1116994424628740264) (lf 119311441666201) (lf 17114718399)) (node (lf 95119098552483) (lf 1144019320927797406) (lf 8265136760400524181660) (lf 3408169))) (node (node (node (lf 1433759) (lf 3473761) (lf 1433759) (lf 1433759)) (lf 3288703013) (lf 58829979607107) (lf 130857387475110)) (node (node (lf 10330428896601853558792) (lf 123155503644696) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 103916265447589) (lf 114912858317001) (lf 131407411994831)) (node (node (lf 6375596059) (lf 116561655005256) (lf 6375596059) (lf 6375596059)) (lf 103916399583387) (lf 52233044189259) (lf 3260675)) (node (lf 10846928735012546469922) (lf 46734143692867) (lf 69825364451407) (lf 3473717))) (node (node (node (lf 1237139) (lf 3457387) (lf 1237139) (lf 1237139)) (lf 3288719403) (lf 1679437) (lf 13355938164705535279146)) (node (node (lf 1269787) (lf 138549740404776) (lf 1269787) (lf 1269787)) (lf 11437260579116744491030) (lf 1794195) (lf 811059)) (node (node (lf 53328528793625) (lf 139652204838996) (lf 53328528793625) (lf 53328528793625)) (lf 11658900734477227884572) (lf 53332555817045) (lf 3293453)) (node (lf 1035927981531660455) (lf 47834058006599) (lf 140202699612319) (lf 3547567))) (node (node (node (lf 99516339658901) (lf 3375481) (lf 99516339658901) (lf 99516339658901)) (lf 16040452267) (lf 15906480325) (lf 7315742765)) (node (node (lf 120409073868947) (lf 1490998) (lf 120409073868947) (lf 120409073868947)) (lf 66524279136281) (lf 188022327394326) (lf 208915598639164)) (node (node (lf 6644129827) (lf 138553498501216) (lf 6644129827) (lf 6644129827)) (lf 69823216705567) (lf 105180088500219139439820828) (lf 3490073)) (node (lf 128104447402121) (lf 127008023109831) (lf 15101321377) (lf 3162443)))) (node (node (node (node (lf 11275534473) (lf 3391835) (lf 11275534473) (lf 11275534473)) (lf 129205167038635) (lf 128106595131529) (lf 1612349146651181094)) (node (node (lf 100615985504407) (lf 3473791) (lf 100615985504407) (lf 100615985504407)) (lf 92484965266054652776169490) (lf 14966972615) (lf 7449960495)) (node (node (lf 12684894365) (lf 138550948364346) (lf 12684894365) (lf 12684894365)) (lf 34638710399003) (lf 123709622493337) (lf 17114833121)) (node (lf 94569275629730) (lf 6644342851) (lf 53332690034775) (lf 3162411))) (node (node (node (lf 1204243) (lf 3391845) (lf 1204243) (lf 1204243)) (lf 7315365933) (lf 120410416455883) (lf 136904835670185)) (node (node (lf 119307280507029) (lf 138548666662936) (lf 119307280507029) (lf 119307280507029)) (lf 103366442524836) (lf 114912791199944) (lf 140203773452495)) (node (node (lf 10805829787) (lf 126457259802696) (lf 10805829787) (lf 10805829787)) (lf 855787295844155546) (lf 1558297154291458074) (lf 3449251)) (node (lf 100616656707747) (lf 46734412161093) (lf 105784551419033653416149022) (lf 3408183))) (node (node (node (lf 46730922074131) (lf 3375473) (lf 46730922074131) (lf 46730922074131)) (lf 3154468903) (lf 6241787981) (lf 130307900137643)) (node (node (lf 50031738740763) (lf 1474612) (lf 50031738740763) (lf 50031738740763)) (lf 105015642742935) (lf 186923151433796) (lf 25233924152)) (node (node (lf 123705863954585) (lf 128657222615126) (lf 123705863954585) (lf 123705863954585)) (lf 139100906021037) (lf 51133398294605) (lf 3244303)) (node (lf 31338833174565) (lf 56630687948871) (lf 8265145767599913156766) (lf 3195205))) (node (node (node (lf 810733705035423890) (lf 3473785) (lf 810733705035423890) (lf 810733705035423890)) (lf 8781505959783715651750) (lf 5436465223) (lf 893005)) (node (node (lf 981886983952621714) (lf 119858981978166) (lf 981886983952621714) (lf 981886983952621714)) (lf 66524279021593) (lf 14564384919) (lf 16980484317)) (node (node (lf 93469629776035) (lf 138553901154406) (lf 93469629776035) (lf 93469629776035)) (lf 11732696719070564040734) (lf 123709890977949) (lf 3244315)) (node (lf 128104447385737) (lf 1646665) (lf 876643) (lf 3178833))))) (node (node (node (node (node (lf 141841429446674) (lf 3424597) (lf 141841429446674) (lf 141841429446674)) (lf 8560118009301034123400) (lf 1477224663142154248) (lf 6913024035)) (node (node (lf 47830433718291) (lf 3375485) (lf 47830433718291) (lf 47830433718291)) (lf 11879694508) (lf 7449731147) (lf 8389500973)) (node (node (lf 2214830101) (lf 138550679928886) (lf 2214830101) (lf 2214830101)) (lf 136901614297257) (lf 122609976533143) (lf 69826438225983)) (node (node (lf 3020202019) (lf 138555109113976) (lf 3020202019) (lf 3020202019)) (lf 140200551866527) (lf 139103322218709) (lf 3277089))) (node (node (node (lf 630829) (lf 3277149) (lf 630829) (lf 630829)) (lf 837765199746654370) (lf 8560226109437932765320) (lf 131407277777063)) (node (node (lf 118209782210711) (lf 100065759117336) (lf 118209782210711) (lf 118209782210711)) (lf 33538661834773) (lf 53331750412361) (lf 8523735087)) (node (node (lf 1302559) (lf 1785946) (lf 1302559) (lf 1302559)) (lf 94902964506261946789871642) (lf 123709622395033) (lf 17047683296)) (node (lf 56627600613411) (lf 13356277955) (lf 69825498701911) (lf 3211569))) (node (node (node (lf 3422740499) (lf 3359079) (lf 3422740499) (lf 3422740499)) (lf 11879686309) (lf 120410416439491) (lf 1925227)) (node (node (lf 101715631349897) (lf 109962437656616) (lf 101715631349897) (lf 101715631349897)) (lf 34638307680295) (lf 1794261) (lf 1144045712696787118)) (node (node (lf 12819095707) (lf 117661971955796) (lf 12819095707) (lf 12819095707)) (lf 33539064504349) (lf 14832853147) (lf 3178761)) (node (lf 100617059360931) (lf 117111747322053) (lf 140202833862871) (lf 3522875))) (node (node (node (lf 46731190542357) (lf 3359091) (lf 46731190542357) (lf 46731190542357)) (lf 7449600047) (lf 13758980293) (lf 129758144315562)) (node (node (lf 102815008792731) (lf 123157382692916) (lf 102815008792731) (lf 102815008792731)) (lf 104465886920854) (lf 14564368533) (lf 16712016057)) (node (node (lf 123156108116120) (lf 126458467762266) (lf 123156108116120) (lf 123156108116120)) (lf 1135011022429847708) (lf 53332555767885) (lf 3522835)) (node (lf 10920688686960707141640) (lf 113812943986883) (lf 53332690051153) (lf 3227975)))) (node (node (node (node (lf 13020446866) (lf 3359063) (lf 13020446866) (lf 13020446866)) (lf 58827831877675) (lf 119311039013063) (lf 195720318304292)) (node (node (lf 47830836371475) (lf 3473789) (lf 47830836371475) (lf 47830836371475)) (lf 3557187619) (lf 14027448523) (lf 138554371817644)) (node (node (lf 6241361941) (lf 116560715481146) (lf 6241361941) (lf 6241361941)) (lf 136901614280857) (lf 136904298930391) (lf 1720444884026638398)) (node (lf 3557105701) (lf 1144019321196298414) (lf 139103053717709) (lf 3211559))) (node (node (node (lf 1679533) (lf 3375457) (lf 1679533) (lf 1679533)) (lf 3288703019) (lf 1663051) (lf 130857454854310)) (node (node (lf 963870386419851410) (lf 116558433779736) (lf 963870386419851410) (lf 963870386419851410)) (lf 11363464596172608782356) (lf 6510223437) (lf 69826438291503)) (node (node (lf 6375612447) (lf 2031736) (lf 6375612447) (lf 6375612447)) (lf 11584834533905444192282) (lf 9150593986187843240088) (lf 3195139)) (node (lf 56628003266595) (lf 1630403) (lf 52232909938767) (lf 3375413))) (node (node (node (lf 10403094675) (lf 3359083) (lf 10403094675) (lf 10403094675)) (lf 15906218149) (lf 981897982156300482) (lf 13355938164705535475786)) (node (node (lf 7969822186296669536392) (lf 123156577386536) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11437260579666835947542) (lf 1761475) (lf 202317522370608)) (node (node (lf 14966841503) (lf 128657088397396) (lf 14966841503) (lf 14966841503)) (lf 68723570810925) (lf 14698504347) (lf 3195149)) (node (lf 819750800968704162) (lf 116561924391109) (lf 122610245099727) (lf 3277119))) (node (node (node (lf 10182981046451145187346) (lf 3506547) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 16040468655) (lf 14832771277) (lf 8389501035)) (node (node (lf 102815008776339) (lf 138550545711156) (lf 102815008776339) (lf 102815008776339)) (lf 66524279136309) (lf 52232641372183) (lf 2072701)) (node (node (lf 3422855203) (lf 126458870415456) (lf 3422855203) (lf 3422855203)) (lf 34638576148511) (lf 68725987057693) (lf 3227927)) (node (lf 92919941079177) (lf 127008023060679) (lf 12986944728738600452128) (lf 3424585)))) (node (node (node (node (lf 145140366901257) (lf 3490135) (lf 145140366901257) (lf 145140366901257)) (lf 10994736874783114616866) (lf 128107132035269) (lf 61029808365639)) (node (node (lf 10256777031044749778962) (lf 3383707) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 3691405331) (lf 13893198023) (lf 7449960551)) (node (node (lf 12684861595) (lf 126456320278586) (lf 12684861595) (lf 12684861595)) (lf 1116994424628641944) (lf 136903762043033) (lf 17114587327)) (node (lf 99517145063587) (lf 1597507) (lf 9298167940976811344028) (lf 3424553))) (node (node (node (lf 1695903) (lf 3490145) (lf 1695903) (lf 1695903)) (lf 4094042157) (lf 12175256455500821782594) (lf 136904835915977)) (node (node (lf 10330428900450345598984) (lf 126454038577176) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 103916265447573) (lf 123709085573325) (lf 131407411994799)) (node (node (lf 4228112407) (lf 117661166649416) (lf 4228112407) (lf 4228112407)) (lf 105015911211163) (lf 52233044189211) (lf 3326211)) (node (lf 10847144907794660253730) (lf 4899512387) (lf 69825364451359) (lf 3506485))) (node (node (node (lf 1269907) (lf 3162479) (lf 1269907) (lf 1269907)) (lf 3288719399) (lf 5167996997) (lf 13355929156955920744490)) (node (node (lf 50029859676187) (lf 139649252048936) (lf 50029859676187) (lf 50029859676187)) (lf 105015777091751) (lf 981902380739608722) (lf 24831082546)) (node (node (lf 53328528777241) (lf 119861129461846) (lf 53328528777241) (lf 53328528777241)) (lf 103916399665325) (lf 53332555817037) (lf 3326221)) (node (lf 1035927981531652258) (lf 56630151028807) (lf 140202699579599) (lf 3391811))) (node (node (node (lf 117108525703317) (lf 3408249) (lf 117108525703317) (lf 117108525703317)) (lf 12819226791) (lf 15906611405) (lf 68726792478797)) (node (node (lf 837756402579759250) (lf 109963377180726) (lf 837756402579759250) (lf 837756402579759250)) (lf 31339638497305) (lf 1540282755446259734) (lf 1711436585126035516)) (node (node (lf 11208532131) (lf 139653010145376) (lf 11208532131) (lf 11208532131)) (lf 69823216672815) (lf 105181121531399715726917660) (lf 3522841)) (node (lf 128104984289445) (lf 963883583378350274) (lf 15101206689) (lf 3195211)))) (node (node (node (node (lf 13423018121) (lf 3440987) (lf 13423018121) (lf 13423018121)) (lf 102816082649251) (lf 119311039013001) (lf 13208364209366475784230)) (node (node (lf 118208171548823) (lf 3506559) (lf 118208171548823) (lf 118208171548823)) (lf 1482805) (lf 16040714439) (lf 8523735143)) (node (node (lf 12684861589) (lf 139650460008506) (lf 12684861589) (lf 12684861589)) (lf 33539064487979) (lf 136903762026697) (lf 17114800353)) (node (lf 98967590576290) (lf 5033746499) (lf 53332690034767) (lf 3195179))) (node (node (node (lf 1543675923) (lf 3424613) (lf 1543675923) (lf 1543675923)) (lf 11879686315) (lf 129206509478091) (lf 136355080093896)) (node (node (lf 101715094462601) (lf 139648178307096) (lf 101715094462601) (lf 101715094462601)) (lf 103366442524820) (lf 123159329751244) (lf 140203773452463)) (node (node (lf 10805829783) (lf 128656283091016) (lf 10805829783) (lf 10805829783)) (lf 103366643761306) (lf 12765570287955624935450) (lf 3482023)) (node (lf 127004935774371) (lf 5167980613) (lf 123710025195727) (lf 3424567))) (node (node (node (lf 29139004465171) (lf 3408241) (lf 29139004465171) (lf 29139004465171)) (lf 4228243499) (lf 6241755205) (lf 131407411765419)) (node (node (lf 50031738707987) (lf 109963242962996) (lf 50031738707987) (lf 50031738707987)) (lf 104465954168998) (lf 186923151433748) (lf 25233924152)) (node (node (lf 123705863938201) (lf 136353804124246) (lf 123705863938201) (lf 123705863938201)) (lf 139100906021021) (lf 68725718605909) (lf 3260687)) (node (lf 31339370061863) (lf 12027664488512367419458) (lf 9371954918371161194654) (lf 3227973))) (node (node (node (lf 954848893111279762) (lf 3506553) (lf 954848893111279762) (lf 954848893111279762)) (lf 1450033) (lf 6376005711) (lf 892973)) (node (node (lf 1286173) (lf 123157516910646) (lf 1286173) (lf 1286173)) (lf 101717107974313) (lf 122610110881991) (lf 16980484285)) (node (node (lf 1351717) (lf 139653412798566) (lf 1351717) (lf 1351717)) (lf 105015911309487) (lf 139103053766869) (lf 3277083)) (node (lf 6789194545579406164104) (lf 44535120453701) (lf 811075) (lf 3211601))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23724c6c1150061 0x264647a898f85de 0xb024c9c2e9057a 0x6fc3184995832e) (w 0x2666268800e932f 0x225c43a499b899e 0x267636b86dd10ce 0x1bc44cfc73d1119)) (q (w 0x268e3ad80329343 0xcc39788850eb5 0x6c40d989a5800e 0x26a61e0893a934f) (w 0xc24d5c3710e15 0x1ff24d6c68b0d12 0x1b6a4d7c7f51106 0x203c4d8c74510ea))) (q (q (w 0x1eee44b87ba9367 0x26d637082cd10ea 0xa439588830e99 0x1ac4dcc007136f) (w 0x1cac00349bb80c6 0x26f634b861c8e57 0xa44dfc7310e9d 0x5f24e1c75b1383)) (q (w 0x11ac01849c582fe 0x271e331866904a2 0xc24e4c35f1359 0x6444db49cb8b02) (w 0x1d1440149b7800e 0x17542e9803a939b 0x26a64d4894a939f 0x137c4e6c9cd101d)))) (q (q (q (w 0x23416749d189e6 0x275639f884093a7 0x16426f49d78c1a 0x276e432884c93b3) (w 0x277645a806911cd 0x277e0498091134d 0x20f44f0c88b10ed 0x194e336865293c7)) (q (w 0x27961c383850075 0x5f24f3c69712dd 0x9ec01d49e98346 0x213e44b884e93d7) (w 0x19c432749ed910e 0x18e431849ef8bfa 0x19b432849f1837e 0x89433449f38bfa))) (q (q (w 0x27de24f89ea93eb 0x1a4fcc2550429 0x1cc6398872f0bfe 0x18424fdc5fb0c1d) (w 0x225c42349fd8782 0xa341a482ac93ff 0xfbc31b86309403 0x281618182e29407)) (q (w 0x1b844f0c9e10f61 0x281e1ee84f08dc3 0x21cc3f345af8b5e 0x226a504c75d0fcf) (w 0x28364098a0b90f6 0xf74278848d0c35 0x1fce3a087f2941f 0x28463a288750dc5))))) (q (q (q (q (w 0x1e423e1c7450f85 0xf5c30d479190e6 0x21e443d886087af 0x186c4ff88749427) (w 0x285e44b8894942b 0x27543da4a1990ea 0x287618686ec9437 0x1fb450fc88b1009)) (q (w 0x288e41c87b69443 0x21944044a259016 0x28a62708a279082 0xb8a3a0c7411015) (w 0x286436f4a2b85fe 0x1cec43b86de9433 0x1d0c3dc4a2d900a 0x28be37082ac8f73))) (q (q (w 0x2122518c5a10e19 0x222c4444a338e76 0x1bd451bc877146b 0x1cfc3cc4a398dc6) (w 0x28ee18182e08f33 0x22543a2885d0d9d 0x28fe1ad833a947b 0x1c22520c6a50e11)) (q (w 0x27ea521c4f10916 0x22143bd4a458cf6 0xcc071875b0ef7 0x1c34246870a8eb7) (w 0x292631e8a1c948f 0x21e23bcc8830ef1 0xfbc2844a4b8e7a 0x293e505870a949b)))) (q (q (q (w 0x20f23bac8390ee9 0x28643844a519116 0x295644587b094a7 0x1c223e4c7c906a9) (w 0x16ac2f88a578902 0x296e1e8861a94b3 0xea52ec73d1065 0x285c4174a5f84ee)) (q (w 0x28aa531c70914c3 0x26c444a4a65838a 0x18b2534c70b14cf 0x169c3864a6b87de) (w 0x29be1c1833a94db 0x1872538c1c50c5d 0x1882539c5fb0d3e 0x17ec30d4a758bf6))) (q (q (w 0x201a53cc69f14ef 0x267c3d94a7b933e 0x29fe51489fc94fb 0x2a060a782770725) (w 0x1e5a541ca171075 0x1ab4384479790f6 0x1d0e3a1879a950b 0x1bc23cdc3030dd9)) (q (w 0x17a42044a878cf6 0x201444588308bd3 0x2a2e2ce853c9513 0x1d8a546c4b10be1) (w 0x20b439cc0330e72 0x20b623f8a568ec7 0x295e3b688830f01 0x186a547c67b0de5)))))) (q (q (q (q (q (w 0x2a4e3018a9187b2 0x1f3a25bc4b708f1 0xcc1bd875f10b2 0x2a5e4ff883a952b) (w 0x204a54cc897101d 0x2834278481390f6 0x2a762d38a6d1537 0x221a54fc88b0f29)) (q (w 0x21043084aa1942e 0x18ba420c8090e7e 0x287c43b4aa38346 0x2a9e1b88a6c954b) (w 0x17b2554c3d10c69 0x72c1714aab8b3a 0x2abe0d18634955b 0x2ac62e283eb0a11))) (q (q (w 0x1b6a3f8c8650fe1 0x2014559c73b10ee 0x6f41714ab589c2 0x2ae64f186da956f) (w 0x18b23d8ca9f0f61 0x219c36b4a9f87da 0x2af64438abb8e8a 0x2e24e5c5831395)) (q (w 0xf3205cc2f70026 0x7243184abf88e6 0x2b0e0e282069583 0xb6e0bb82db0581) (w 0x2b161d484670799 0x26e23fac8830fe9 0x36c06f84350862 0x83c109853d0a72)))) (q (q (q (w 0x183451384dc8427 0x2acc4444a278782 0x2b1e33786f11567 0x2b2630689a1107d) (w 0x1d0426f4acb8782 0x19c43784acd90fe 0x2b4639d8889159f 0x1caa569c3d909e1)) (q (w 0x28a4306472b8e5a 0x2b56148872a8e5b 0x137a56bc3c10c19 0x268443c4ad980d2) (w 0x2b7617d86de95b7 0xb9a3a6c74d0051 0x18ec3164adf838a 0x5fc33589fa95c3))) (q (q (w 0x26c64d8884695c7 0xaba572c06909c1 0x23427a406580ca 0x270e4e1803295cf) (w 0x2d2397c8850e5d 0x19b430644018802 0x1efa575c5fd15d3 0xaf2527c2cd149e)) (q (w 0xa4c36b4aed8686 0x2bc633886f295df 0x1832579c0590581 0x19ce2fe86730786) (w 0x1be257ac66b0e05 0x1aa430e4af78ce2 0x2bee25886d295f3 0xaf257ec4b10d99))))) (q (q (q (q (w 0x267c41f4aff8606 0x1b3a580c6f9133f 0x169c3844b0383b6 0x1cf441f860e960b) (w 0x1a645824b07911a 0x1d1441d860e960b 0xf045144b09912a 0x17f43074b0b95ae)) (q (w 0x1cec41e860e961b 0x18c241ec6df10ee 0x72c31a4b0f8396 0x2c4e55c860e9623) (w 0x1c3258ac30705c5 0xf442134b1786d6 0x2c6e26a80f69633 0x1eba58ec6990e11))) (q (q (w 0x16742f54b1f9532 0x1372591c4b11643 0x2c7c1574b258782 0x1d1440784f2963f) (w 0x2c9e04684f2901f 0x21d2594ca2d09bd 0x63c1584b2b9532 0x21e652e8878965b)) (q (w 0x297627889cd09b9 0x2cbe408888b10d1 0x1f0640b88390f81 0x6c62fd81b10c39) (w 0x2ca2598c05909c5 0x21ec4254b3380d2 0x1efa59bc89b166b 0x2ce644d87bf90f6)))) (q (q (q (w 0x1b5c30e8a3310d1 0x12c42f54a33835a 0x2cf60d6861c9677 0x1bb259fc0690561) (w 0x21e436d4b418a26 0x28240194b439676 0x2d16335860c9413 0x201639d88051649)) (q (w 0x226c3844b479062 0x1cf6425873d1693 0x1c22425c69f0e11 0x63c4fd4b4b94ce) (w 0xc5403c8316969b 0x1cfc41a85ea862b 0x35429e473f90c6 0x1a5c301861a906b))) (q (q (w 0x2d4618480d0969f 0x1bd45a9ca351061 0x1a7c5a54b558bda 0x2d6656d86dc96af) (w 0x21725adc07901a5 0x1b3444a8b5d912e 0x2b6e33d8ada912b 0x22243784b5f8dba)) (q (w 0x221c378473b8e76 0x20ba3a2c8470e8a 0xd2437a4b619532 0x27b64f6865096c7) (w 0xb3a41bc839106d 0xdc4149870d1672 0x2d9e53085ec96cb 0x1d7c42c878702b1))))))) (q (q (q (q (q (q (w 0x213430d4b698066 0x13c440a884d90ca 0x1b6a5b6c3d916d7 0xf6427a4a15942a) (w 0x2b6e56d86da96df 0x21da3aec75d0065 0x135a402c6db100a 0xb3a26bc009001a)) (q (w 0x2a6c38447c18f82 0x2dce34f83d916e3 0x29da5bac66d1619 0x288c1574b7787b2) (w 0x2a9426e4a239016 0x21944314aa58db6 0x2de61e884f090c7 0x18e45bdc1bf0c5d))) (q (q (w 0x1c24505886a96fb 0x28444234a0b8dae 0x2dfe1e084049423 0xf042724b818962) (w 0x2e1633d86cc9707 0x1fba084c1090bd9 0x1d1453c47ef90f6 0xc4c37647458cf6)) (q (w 0x2136426889c970f 0x205c41c889f0e11 0x20fe43d883e9713 0x101a583cb070de1) (w 0x1cec42f4b8b89de 0x2684403473b8d9a 0x2e361e089a189ba 0x2e32403c87b100d)))) (q (q (q (w 0x19ac3784b8d8cf6 0x2e4605984de971f 0x13725c9c67f0c1d 0xf641e084051442) (w 0x210426e4a218962 0x2e5614682ac9083 0x2543af88590ee1 0x220c42b4b978066)) (q (w 0x1b5c59784f090af 0x186c54b860c9733 0x2e6e1d48450952f 0x1d624ebc9d710d9) (w 0x2cbc59347599106 0x17f44bc4b2f95de 0xec42284b9d8bf6 0x275c36b4b9f8aa2))) (q (q (w 0x23ca5d0c3c113af 0xea5d1c28d0516 0x175c01d4ba58712 0xf044904ba78bb2) (w 0x1b5c41c886e9753 0x219c577480b9016 0xffc2f54867912e 0x222c43486d695df)) (q (w 0x289a5d5c7bd10d3 0x47c03f4bad8bf6 0x1b325d7c2c1057a 0x2ec625886970cde) (w 0x2a025d9c14f0725 0x142417082e30e2e 0x58c0a082e0976b 0x10545da4bb78236))))) (q (q (q (q (w 0xc240508bb701a2 0xb40178364976b 0x2ee623e84f0976f 0x2eee0fd81f90859) (w 0x162e2c5858d0061 0x16362c8858f0061 0x1c2a5dec38113ed 0x26aa426c6d5109a)) (q (w 0x16ec3864895912a 0x42437a4bbf86f2 0x42644688330ade 0xe3e1c88035071d) (w 0xe46016802b0d21 0x23d25e0c1cb05cd 0xdc41954bc39356 0x71416f4bc58526))) (q (q (w 0x184c2ff83c4978f 0x220c3f14bc98c1e 0x1a34017868e8fc7 0xce408b89c68d1b) (w 0x28d442f468f8682 0x18725e5c6cf0de6 0x2d744234bcd8bf6 0x10925aec6cd108f)) (q (w 0x27ca5e7c3b3094a 0x54c2f84bd18416 0x2f56112833897a7 0x17e25ebc6a90e11) (w 0x169c5a54bd98976 0x2f6e35987189697 0x2f7644588890de5 0x2c9a5efcaa10de5)))) (q (q (q (w 0x15643784be1941a 0x6c29580d097c7 0x2f9e0bd833897cb 0x67a240c4810da5) (w 0x4540414be982f2 0x19b44a74beb809e 0x1f7644287dc97db 0xb325f7c2230671)) (q (w 0x1e9c142825904ae 0x1d3e014874f110a 0x1e9a3efc8730fbd 0x26fe1428029137e) (w 0x2522397c72f000d 0x22245474bf18ab2 0x16c427848899116 0xa4415875497e7))) (q (q (w 0xde42d6870c8eab 0x99c13282cc97eb 0x2fe61a886f497ef 0x19825fdc2450451) (w 0x1d640194bfd887e 0x2ffe10e83388eb3 0x21da600c1490675 0x222c4284bdd97ba)) (q (w 0x1ece43d87b290a3 0x1b7a601c01b01a5 0x219442a4bdd97ba 0x219617689d290ab) (w 0x1982602c44b0945 0x1b32603c44b0d6a 0x112c3304c0987fe 0x30361fa86349817)))))) (q (q (q (q (q (w 0x1664607c02f06d1 0x8fc1434c118246 0x2e6e2338b9a9827 0x2fa2117c22f13f1) (w 0xc445f249f98482 0x2a4e34b8a9297cb 0x2a5a599c2fb1665 0x19ec5834a978bf6)) (q (w 0x1cce3998006960f 0x1a39ac735000d 0x1d4c01440078e6e 0x1d463a880288e6f) (w 0xca014c7570051 0x1d8401947538ebe 0x1d5e3b3804a8067 0xa72025c7650095))) (q (q (w 0x1f641d2429d8f5a 0xe963eb83a48ebf 0x1b5a3b0c86d0dad 0x21bc36b476590d6) (w 0x1b5e43886d68ecf 0x20823d6c839102d 0x20e43af47d79072 0x1dde3ea87768ebf)) (q (w 0x1d5a3e3c7d50f8d 0x225c40d47578faa 0x1f1644587c48fab 0x12a3ecc88b1039) (w 0x222c1d2404b9116 0x1d9643d8764874b 0x1e723b6c8830ed9 0x220c3e6479d9106)))) (q (q (q (w 0x1da644287688f9b 0x1e7a3c5c8850f15 0x22143fb479f910a 0x205e44288248fef) (w 0x1dba3a5c8730e95 0x21cc3c6476f90e6 0x1cce43987328f1b 0x1cda39ac8590e69)) (q (w 0x21643a9473790b2 0xce41580328ea7 0x1eaa3b9c7d30ee5 0x1f4c00347ab8fa6) (w 0xa63e98028800f 0x27ea134c2691825 0x91433447d3831a 0x18dc376481b8cc2))) (q (q (w 0x672410c51f103b 0x209616082bf049a 0x63c500482b80e6 0x198440d86929073) (w 0x21ae2fd886890b3 0x20e4436ca7d0de5 0x191241cc3490cf6 0x21be31786350822)) (q (w 0xea415c0091055 0x279c4b8487184e2 0x21ee1e3842490e7 0x176a441c14d0155) (w 0x178a2edc5df006e 0x128436485df806a 0x222e1b8870c910b 0x183244bc5fd0c19))))) (q (q (q (q (w 0x26124f3cb9d0ce2 0x1a5c3274a01912e 0x222c58e890294fb 0x2804338898497d3) (w 0x304e44588f49403 0x242a60ac37111e9 0x180c57c4c179826 0x306624e83fa95f3)) (q (w 0x18d260dc4930981 0x9e40be4c1d8392 0x12a44e14c1f84ea 0x8943474c21895e) (w 0x124c24e842a9847 0x30962ec803a8927 0x25b2613c2930599 0x25b64bb89630b3a))) (q (q (w 0x30a62d085a712ad 0x30a44b285b112b1 0xbe446e496d92da 0x159c4e14c29918a) (w 0x10e252cc5ed14b2 0x1dec4d14c2b8fee 0x137c403881e985b 0x56408081070a7a)) (q (w 0x17b441687530f0e 0x562080c5550bd6 0x1a439580dd0f02 0x14f42f680410206) (w 0x20dc26f85ff0c02 0x227c40387650fb2 0x2cb2617c89b1132 0x16744a34c3180d2)))) (q (q (q (w 0x256a619c94b1292 0x21ac43b4c358bf6 0x30e639987f8986f 0x28ca61dc5fb1299) (w 0xf0c26e4c3d8bf6 0x1d34620c567187f 0x1ac03183450e56 0xac45ca85ff0c02)) (q (w 0xa3450f8a5510d2 0x311600387e89887 0x1e1a623c48307c2 0x312e0ac8c498e6e) (w 0x37c0ac8a570129 0x226252bc12b01b6 0x313e4458c4d90d2 0x2e5a628c76f0eb9))) (q (q (w 0x11643094c5386e6 0x120c6238439077e 0x17ec3008c4688b3 0xa3c399877c98ab) (w 0x4c443480e118af 0x316627884f318aa 0x21a2616cc2d01c1 0x136c1594c5b851a)) (q (w 0x245c359891889b7 0x14e262ec5fb0bfa 0x317e3ec853d18b2 0x1c242458a0907c1) (w 0x1142a14c6186e6 0x56417b8b9498c7 0xbdc0374c65863a 0xd141598b95007e)))))))) (q (q (q (q (q (q (q (w 0xa342ad85570e9a 0x17b406d8c6498cf 0x1dac3c38c670a7a 0x1c2424587530eb2) (w 0x1162632c13706e6 0x14f429c80df1872 0x20fc40987d909e2 0x17fc2fd889b1132)) (q (w 0x24ca22cc5fd0c02 0x37c4dc4c678e1a 0x31361498c4c98d3 0x21a2635c0b30bd9) (w 0x31942794c6d8bfa 0x31c617c86dc98df 0x1ebc4178c6f1731 0x1d9c3eb87ad1576))) (q (q (w 0xa3443488990e1a 0xdd41b989c298df 0x31d6290842298e7 0xfda63bc69f1255) (w 0x22643844c79893e 0x180c3548a0a98f7 0x31f61b882ce9417 0x309a5b6c60316d9)) (q (w 0xdc417581ad1672 0x155426f4c7f9116 0x2d8459d4c8180d2 0x1a7c5318b3a9907) (w 0x2a2654484dc94c7 0x1d32642cc770e11 0x12c449f4c878fea 0x322e0d68af89913)))) (q (q (q (w 0xab23f1c7e30fb5 0xb82646c3450316 0x12ac2f54c8f8142 0x69c4d244ab8aae) (w 0xdd43864c918356 0x325661486dc9927 0x249a64bc39907c9 0x15545924c998b42)) (q (w 0x14f418e82ae9937 0x200c40687d50f72 0xa3417b806915b2 0xa34646431d8aaa) (w 0x270264ec2f9191b 0x310a64fc56b0ace 0x157461f4c43831e 0x1d6e130875a9943))) (q (q (w 0x184a651c4c71245 0x1b845ca4ca5831e 0xbe44974ca7831e 0x32ae0ac85ee9953) (w 0x32b633e84af0d99 0x38a657c0130811 0x1e7c10b832d0082 0x2abc0f44cb18ef6)) (q (w 0xd1c03582ae9967 0x2344514cb5851a 0x310e6218898996f 0x249265cc18f1189) (w 0x1a45c14cbb899a 0x32f62fe895c9707 0x24b265fc5a71975 0x330e4d68cc18d32))))) (q (q (q (q (w 0x24ba662c3c10c25 0x226c5258cc78dbe 0x332e41685ea9993 0x1e043c18759193e) (w 0x2fdc6288096999b 0xee426e4097859e 0x31460318b288773 0x1d3464f83b90e66)) (q (w 0x333e3ac875d1346 0x1d3464f83c309c9 0xcba272c7591346 0x1dfc3ae80e304c2) (w 0x333a668c7350e66 0x333e36f8877143e 0x334e12d826503c9 0x296266ac74b002d))) (q (q (w 0x138252ccccd02b2 0x25403183e10782 0x1ce43ae87e90ede 0x69c00b81e88edf) (w 0x1d44395874b199b 0x335e03580630e9a 0x314a621cc4314d9 0x5ec1134c5386ea)) (q (w 0x2c942f480b899b3 0x1fc403480130782 0x1edc3ba87410f6a 0x212e2d3884a8bd3) (w 0x334266dc69912e1 0x16ec55d86010bfe 0x117c2704cd1891a 0x169c2794cdd89be)))) (q (q (q (w 0x338630081b899bf 0x1cba398c6010e61 0x27f21dcc74d0772 0x1a644754ce38bf6) (w 0x1d641dc89a299cb 0x332e2d58cca8773 0x1cc43b24ce78772 0x122c2784ce99346)) (q (w 0x290e2dc8a4299d7 0x137a676c9db0ec1 0x6046734cef80c6 0x33c603584de99cf) (w 0xaca679c64d042d 0x1b8464e4cf580c6 0x33de02284f28dc3 0x1043b2864d0659))) (q (q (w 0x268c3b58cb100de 0x312c2f8464d8ea6 0x16ac665882d0ada 0x21c643886629963) (w 0x268c0ac84a70be1 0x403744a78f06 0x19363a9864d0ed6 0x1e0e4e08cb11345)) (q (w 0x1bca658c03f09e5 0x1ec40f64ccb933e 0x1ec60c58c8d0472 0x15d62ba8737104d) (w 0x209e09b812d016d 0x38a0f5c25903d5 0x249a098c131008a 0x15a45f84cf98ab2)))))) (q (q (q (q (q (w 0xc8c2438ce897e3 0x1f5429e853901be 0x26d2674c88d110e 0x1a1c37949b5835a) (w 0x31f267ec34b19f7 0x1a1c3e94c7d8526 0xdd41b989a299ff 0x1b8617c86e09a03)) (q (w 0xbe436f89e11969 0x292c638892e9a07 0x21fc41b8a589a0b 0xdd43708d0318e2) (w 0x248c497870d06e6 0x29664628cbf0dc3 0x33bc6468ce70561 0x339e1468a1f14aa))) (q (q (w 0x340e43b8a551659 0x1a417b828d15ba 0x192684c92f1a0f 0x248a032c28d068e) (w 0x296652c88c51a12 0x2702684c217065d 0x1c1c68086cd08c6 0xe842588c609a17)) (q (w 0x2aec41b84f10be2 0xdd43d787b71532 0x1ebe384869f0e1a 0x17c23dbc73110d1) (w 0xcb2630c1591842 0x115c21c4d0d8f8a 0x1f6426e8539073a 0x20cc41888070eca)))) (q (q (q (w 0x25a2080c7f70202 0x248c386831d1a0e 0x296464c88c50dc2 0x181c1de83e08dc3) (w 0x16f427a886909ba 0x270400287e71052 0x314c1dc875d0ea6 0xdc41ba8a1f1a02)) (q (w 0x11744e0400586e6 0x1d6a1dccd011a16 0xcac1948063026a 0x31c23adc28d055e) (w 0xe843b749699a06 0x1b8637089288edf 0x25b252cc4c51249 0x1b84638c4c7098a))) (q (q (w 0x341e4d687029a07 0x1022685c4c7124d 0x325e0098407192e 0x3192687c1c705bd) (w 0x20dc27884f3031e 0x21fc52a87d91532 0x249c36f887710ea 0x1b8426c84c714b2)) (q (w 0x1b8617c8d030e1a 0x1cbc43483a109e1 0x21405a4c65810e 0x34460e686349a07) (w 0x344e2f8845d0bd9 0x2312655cc211955 0x68c55446e18dc2 0x13cc06f8c529a2b))))) (q (q (q (q (w 0x155c40987d90a7a 0x31844e088331062 0xdcc3a987871a02 0x1f1c1964c5386ea) (w 0x14f433188230416 0x156c1a380db135a 0x150a411c28d01fe 0x10e44088c618fb2)) (q (w 0x1bc00180df1962 0x9c1a2818b0566 0x222c1468c530f5e 0x34043fb8769163a) (w 0x1a943a9878702b2 0x1c341ba83730e12 0x314e21c85428f5f 0x24ba3d7c8230f5d))) (q (q (w 0x36c29e46e18dc2 0x345e35b803a9047 0x346e31a8d198d6a 0x2e405b805b0131) (w 0x82c19440998026 0x1b8637089289a3b 0x24ba68fc37113a5 0x1b863708a6794ce)) (q (w 0x12c459d810b0be1 0x5642578c488217 0x31262f685eb0256 0x33c2411c55b1045) (w 0x1041974d218ad6 0x1324265800e9a47 0x1b9c31781cb0997 0x1fbc1df8cae9a4b)))) (q (q (q (w 0x270461084ab1066 0x168417b8065191a 0xf440c78cb29a4f 0x1ed43cc87f1080e) (w 0x24840098d270962 0x34044958d251042 0x1c2434a86a50d3e 0xdd41b989270b42)) (q (w 0x32643864cb385ee 0x34a46598c149a53 0x12ac0aa89c29967 0x208449084b10be2) (w 0x1a9c34f892b1a4a 0x34962d086950d4a 0x154c492845918dd 0x2e541a18703098a))) (q (q (w 0x226c3d984d9031e 0x116649385a105ee 0x129421683b31949 0x21ac4954c6f8d9a) (w 0x31bc335845890d7 0x2274431889b107e 0x21ae31b886a88b3 0x2264146851f08b2)) (q (w 0x24941ea89a288b3 0x13140aa89c10502 0x17c425584070da2 0x116449080130962) (w 0x20dc44e88630fde 0x1ecc6468065113e 0x249c2d082f71136 0x248469389a282ab))))))) (q (q (q (q (q (q (w 0xc4c16788210112 0x34944958c1511ea 0x55435286a70d3e 0x1946468927003a) (w 0x227c3d987bf106e 0x2c417b8cb31136 0x2492044c6e1051a 0x1a5449684c50f5e)) (q (w 0x249c2d08709163a 0x34a0aac08909b2 0x154c59d445997a6 0x330c3d7c3430e06) (w 0x116402c80770566 0x208401089210962 0xc2434f892b031e 0x17ec3b24bd38a46))) (q (q (w 0x2084659c92b18df 0x19b44964d258612 0x63c3d782b29a4f 0x1b3422c866b00b2) (w 0x349401089210962 0x16843d9830917a6 0x2de431844598a46 0x204c31b84c5124a)) (q (w 0x18ba3d7c5a11136 0x155c39b4b798d2a 0x1bc0a9876b0bde 0x16401f83470196) (w 0x21414682b1172a 0x8449084b1031e 0x32340d1892b0f5e 0xbac16782cd18fe)))) (q (q (q (w 0x148c22c8c1511ea 0xa3449388ab0b42 0x20dc44e88630f7e 0x136444d87b3113e) (w 0x226370808902aa 0xbdc0328c8d1381 0x11663ea882e82ab 0x22626380891261)) (q (w 0xfa42abc4d5001d 0x18dc317862d0396 0x1c2434a869f1256 0x32ea2f7cc15197e) (w 0x1b4a3d7c5ef14da 0x2cec64f82830f62 0x1ec6258883310c2 0x5545cac3bd195d))) (q (q (w 0x1ec45e9c7b30fde 0xbdc38486a51a02 0x2e523d8c4b10026 0x55c67389c10fda) (w 0x1b441418c9f0be6 0x1a417b883310c2 0x1c1c6808bd30962 0x248425887b10b56)) (q (w 0x17ce1ba83731246 0x1a417b828d1659 0x101c1da83e48f63 0x1ec43da87f1195e) (w 0x1ce400984b10fd2 0x1a9c34f89231242 0x29b43858a470b5a 0xed63d785f30e1a))))) (q (q (q (q (w 0x1ecc1f2cc311245 0xa3417b83b51136 0x17c40858158876b 0x1dbc27845f38962) (w 0x201c409876509e6 0x1e0449285f31066 0x248c4908759099a 0xdcc2f786a50d3e)) (q (w 0x222c386870906ea 0x32aa2f7ccbf051a 0x268c3a98c9f0f0e 0x18441cc8cd68edf) (w 0x17ec6568a790562 0x1bb431b892b031e 0x22ac18483fd0a56 0x1ebe64f84a68f03))) (q (q (w 0x1a943c089211676 0xa346468cb50ede 0x1ec660a837306ea 0x21a41d0c3a107c1) (w 0x133449284f10be6 0x1d4c39c87870fd2 0x29ca2f9c6a50d3e 0x18dc368892b03be)) (q (w 0x1eba0efc52b0dda 0x2cec368856b0506 0x77e45581df1242 0x1ebe295886b0dd9) (w 0x17cc0ef84b11242 0xdcc60a83090f62 0x77e455828d06ea 0xc242f9cc2711e9)))) (q (q (q (w 0x18dc5bc86ed0346 0x1ec634f892b0a56 0x1ed6050851716a1 0x13cc167892511ea) (w 0x12c42f881530256 0x1dbc3d880211242 0x1dbe45586a50d4e 0x68c5018c431249)) (q (w 0x23d463f82cd1256 0x1e5c41f828d0f02 0x22744318b350f7e 0x1e0644d87b3191a) (w 0x1c0c09483430655 0x327c140866b094e 0x17c436886cd0aa6 0x1e0449084b11676))) (q (q (w 0xa346468cb50ede 0x226c40987bf0f66 0x227443188990f8a 0x2072253c89f106e) (w 0x145c068476f8a56 0x4ac27989250142 0x17c42b5815316d2 0x8449084b11676)) (q (w 0x1a9c34f892b0ede 0x1eba3c0c8ab0d4a 0xd0c26d47af85d2 0x78433587030812) (w 0x1b44366855303c6 0x1ebc49084b11676 0xba417588f50f02 0x226414681df094e)))))) (q (q (q (q (q (w 0x1fbc3d98797107e 0x218c44d8b351026 0x22ac44f8837113a 0xed42f78923197e) (w 0x1a9408089a283bf 0x2c741ba8373063a 0x1684146870d0e12 0x16842aa8c2f0aaa)) (q (w 0x77c1468923124e 0x77e31b8a6a8203 0x1b8404481011261 0x34408d81628113) (w 0x2244624101819e 0x7861a48a8e8113 0x17aa0f1ca990fd5 0x1b3a18ecb6316a6))) (q (q (w 0x1c921dac2830d06 0x22604484a78dde 0x226226dccbb124d 0x33d439845ef9112) (w 0x22449446e1831e 0x1e062f7870c8113 0x24ca3d7c3d309e1 0x118436640898112)) (q (w 0x78c20247b1895e 0x1fb61ec84048fd7 0x2f22044c08911b9 0x20763ee89c1031a) (w 0x21ae1d484670791 0x69e30381a70c39 0x13ca501c1ad184d 0x204c41b84df18d6)))) (q (q (q (w 0x2c0c4fd4b2d900e 0x13ca581ca730cf6 0x2d4640988071722 0x1cc25a9c34d0de9) (w 0x19f4158860f00b6 0x2e560aa8b91831e 0x5c3078ce103d1 0xd1c6398b910cfa)) (q (w 0x1e6464e818f194e 0x1d2c3c88a5114aa 0x34043ae887710fa 0x30a434f86a50dba) (w 0xff41468709125e 0xd1e1b9837106ea 0x226c5258c95125d 0x341444d4347868e))) (q (q (w 0x121a3c3470e1a 0xa3465a83b919de 0x16c42dc8a55143e 0x1d2e5ca89a2800b) (w 0x7a407181731a11 0x337414682ab00c6 0x32d43ad8abb1382 0x1dec64e82f9051a)) (q (w 0x328a071c9a30f3e 0x16c41dc892715b2 0xf92155c0650b72 0x32741558925098a) (w 0x21f450f8a5510c6 0xa3449786dd10ee 0x131c1f242ab85ee 0xee617b828d124e))))) (q (q (q (q (w 0x1a9c1dc85b70e95 0x295450b8a470e16 0xa3443b887514a2 0xbdc1558cc705ee) (w 0xee665189268557 0x162f285b1000a 0x2a6443e886310ee 0x24aa1f2c6dd10ea)) (q (w 0xf441f7874b8c46 0x28417385090346 0x276c64e83e5124a 0x149c43b887d14aa) (w 0x24bc45582f90dba 0x166c1b58707182a 0x1d7466a80e287cb 0x1f143cc892f1246))) (q (q (w 0x21dc43e8875143e 0x1a9c49384c7198e 0xaac1f283fd0d32 0x38e2d885b90b76) (w 0x38c3adccc90e15 0x17ca071c2ab07ca 0x18d428481a30142 0x24ac492852707de)) (q (w 0x331c43a87bb1156 0x38c3ad86950d3e 0x38e15583e50b36 0x38c3dc8881198d) (w 0x38e04483471952 0x604434817303d1 0x56c05b809918ca 0xbe4146801300ca)))) (q (q (q (w 0x1914316409994aa 0x1b342308cae82e7 0x7a63838c73095a 0x56c2568b8b016d) (w 0x1d4c4d1878702aa 0x16e40f4870b0d4e 0x1940098c8d0b76 0x20b42448406816f)) (q (w 0x1d4c3c3815a82ab 0x2e603480b9025e 0x2620adc4450979 0x34043a987710f0e) (w 0x1c241ba83730d4a 0x285c3ba870d1116 0x21fc49087991532 0x1b7443b887d10ea))) (q (q (w 0xfcc5e089988133 0xf4427889250142 0x1a5434f892b02e6 0x1c343848c1706d6) (w 0x21d44558a99142e 0xc6c49786dd0132 0x7a204ccca90bca 0x556490801302aa)) (q (w 0x249426280b91245 0x1c2c3538921016e 0x32340328155148e 0x218c3f88a170eea) (w 0x21f443a887f14aa 0x24bc2f286dd10ee 0x72c3a540659952 0xf44173800f0346))))))))) (q (q (q (q (q (q (q (q (w 0x28428484d1099e 0x22ac00289250a22 0x166c1b58707182a 0x13840318cd0800b) (w 0x248c65a89c1077a 0x16c44d18927098e 0x137205bc28d0b76 0x16f44e083bd0aba)) (q (w 0x2e63a989a31052 0x16dc0aac4cd124d 0x13144918cb50172 0x248435380b7124a) (w 0x32340028a470e16 0x218c4ed8a99142e 0x21d450f8a550f8a 0x179436e887710fa))) (q (q (w 0x32a404c8065125e 0x3292002c08901c6 0x2002032c3c30cfa 0x21a204cc4b30052) (w 0x1a6438540b78c06 0x38e1e08aea8173 0xdcc0b9c6a70e15 0x20b42448b7e83d3)) (q (w 0xd1e43186cc8557 0x1d921f2c9d50ec1 0x2a0c58e45118bfa 0xea2f9caeb0abb) (w 0x12ca3a5c5c90b8a 0x14462475b8ffa 0x2c7434f8978800b 0x289427047718e12)))) (q (q (q (w 0x1e1e0c78b748ef7 0xfda414c81315a5 0x24c24ccc3ad092e 0x140448b758e42) (w 0x2dfe3988aba800b 0x268a2dec7630b79 0x16c4493476396fe 0x1ba5c5c92516ff)) (q (w 0x224a037c0df01b6 0x1f5429c48938f8e 0x15946394b91910e 0x12b43664b958ac6) (w 0x268c45081e897a7 0x159419589c10f8e 0x2d8c67e85370ac6 0x16dc2da8349051a))) (q (q (w 0x1b4c20181e68f8f 0x19340138283078a 0x1cc43c8805f0372 0x1e5c4d1875d0fba) (w 0x32943d9828d0566 0x63c30785ff0c02 0x117c62941b9907e 0x1da43fb8ce900de)) (q (w 0x223c43189a30372 0xacc44387d50f86 0x17fc65287b3051a 0x223441f818f0c1e) (w 0xdc41ba83490cf6 0x2c7441c82f706e6 0x285c38486a50d3e 0x1b84307406f910e))))) (q (q (q (q (w 0xdd44d1818f0cf6 0x22343d9883f06e6 0x1c24352828d0692 0x7840378887142e) (w 0x2062037c3490f02 0x17c39841b98eee 0x20b422d8d011382 0x183c65282b30d9a)) (q (w 0x20fc3d98863142e 0x223444788870506 0x63c33d86f31796 0x1bc3838349051a) (w 0x79e40984f480bf 0xcac34081050ae9 0x2d8c3798cfd0f8e 0xd241468a350f8a))) (q (q (w 0x4d402089a48c9b 0xca419581750bfe 0x1ecc3e1860f0566 0x1bcc4468887107e) (w 0x7a4523818f0cf6 0xa342f2864d1132 0x1b844d141758692 0xcac0f48a47026a)) (q (w 0x1ecc3e18a170c1e 0x1bcc4468887107e 0xd24146818f0cf6 0x224037805f02ea) (w 0xf545b84005800a 0x8c410b405f8d4a 0x2784157406f82da 0x231209ac06915ba)))) (q (q (q (w 0x16d43844005800a 0x5d62da8a8482db 0xaba10bc6031379 0x268a159c05b0522) (w 0x2a2326c4890276 0x1af438c46e1828a 0x137a3c0c5d70ed3 0x157c3cbc2af144a)) (q (w 0x211c36747b38692 0x19ec131825914e6 0x8dc4e047c38d3e 0x1bcc3e1864d0222) (w 0x285c447870b0de2 0xffc306883b13aa 0x19ec36686cf095a 0x1932256c69f0bf6))) (q (q (w 0x4443e187c79382 0x1bcc385823b077e 0x285c4fd860d0de2 0x217c42e883f146a) (w 0x1a7c2fd867b10c2 0x302430644ad895a 0x226c44e883f10c6 0x17ec33d84ad0e12)) (q (w 0x4444df44ad8d3e 0x1b3c11d845f04ae 0x29cc58186f10de6 0x28d443189fb0c1a) (w 0x226444e883f166a 0x1a7c2fd867b1136 0xf7c2d384b28fbb 0x2066244839908b6)))))) (q (q (q (q (q (w 0x1bc422e85e70965 0x206430689d5111e 0x1d6439c87fd0fd2 0x4ec2fd867b0d9a) (w 0x1224256870b0f86 0x12b634f87dd0e12 0x1f1a3fec30305bd 0x1bcc22f81110476)) (q (w 0x28d44fd860d0de2 0x12b4430885f107e 0x1f0c38485fb0cf6 0x12b634f87dd0e16) (w 0x8ec3a6882d0eb1 0x27ec37986cd0222 0x117c5288a3510c2 0x2a5c3a28849166a))) (q (q (w 0x4ec3e184ad0c36 0x1a7c3ee870b0e12 0x21a2256c67b0bf6 0x33ea3a2c601051e) (w 0x6244db47c3869e 0x180414787648f8f 0x206622b83c48fbb 0xab2423c3830671)) (q (w 0x20743ff485d8daa 0xf943c3481d8966 0x294442f43e58bfa 0xcfc1398bfa9143) (w 0x284c36e49b78676 0x90c1a049bd8d9a 0x288c27049e18676 0xd8c0184a2380d2)))) (q (q (q (w 0xf744d24a2586c2 0x1e415f4add87b6 0x2c325b8c30f1607 0x273456c4c098322) (w 0xeec4dc49cd964e 0x6240358c2f8786 0x1bb2618ccef0322 0x18dc1fb4c438c7a)) (q (w 0x29865308b3a98a7 0x58a632cc8315a5 0x31fe06980cf027e 0x2c7e0348b1f164d) (w 0xaba641c5711371 0x6e405a42af90da 0xf043bd82b0816b 0x17a415841b9831e))) (q (q (w 0x180439545e9831e 0x286460b477b8bfe 0x2140a980c890db 0x32560c7883c991b) (w 0x287c434860909b9 0x198a304ca350de2 0x2fdc3854ca78446 0x2acc3794cab86ee)) (q (w 0x17e2dc805e995f 0x1c2265ac3bb1349 0x137a2d5c6a50b56 0x4d265dc111021a) (w 0x180c519413585f6 0x2aec43a4a338d2e 0x332603487b2998f 0xd4e39b87cb06a5))))) (q (q (q (q (w 0x13ca668c56915b5 0x17f44ce4cd58126 0x33761cd843699af 0x2e62670c5710de1) (w 0x1cdc3e54ce78bf6 0x35419d435586aa 0x1684386853d06d6 0x33a659584f48f97)) (q (w 0x117c3784cf58dbe 0x34163428ca519f7 0xde416781390e19 0x349624b86349a13) (w 0x27ca694c1cf0c69 0x63c5834d2b8d32 0x17a603485e8960f 0x1932696c59d164d))) (q (q (w 0xeec3994d2f8e5e 0x34ce31c86ec9a63 0x2b4a09fc13f015d 0xe141a04b2b9656) (w 0x9ec1ca4d358446 0x34e613886629a6f 0xd0269dc4890c35 0x18c3ab4d3d8446)) (q (w 0x35060e186329a7f 0x137a6a1c3850671 0x157c37a4d458abe 0x35261ad82c29a8f) (w 0xab26a5c29710d1 0x21a26a6c17102d6 0x9dc0e84d4f8522 0x354e1c187189aa3)))) (q (q (q (w 0x1c326aac26d050d 0x1c62097c12d025e 0x13726abc6b90ba6 0x16742794d598ad2) (w 0x35762d8870c9ab7 0x109a6afc5b109e5 0x1aa43854d61894a 0x6e436a89fc9ac7)) (q (w 0x9e469c41b9831e 0x29c17349fd83a2 0x35962db870c9a73 0x13c26b3c08505cd) (w 0x35ae1ec8d698b3a 0x35b61e08a290371 0x2aa6b7c5b11639 0x1adc6534d71828a))) (q (q (w 0x35b60348d6c994f 0x6346b9c1831371 0x6ac669861c9aeb 0x79411c89c099a7) (w 0x35ca648cc911346 0x13ca6b9c9fb0fa6 0x32426bbc4f50912 0x17ec6ba8d7319a6)) (q (w 0x34be1318d2e9923 0x1f1e1e183bb0f8d 0x6726b9c5a70bd5 0x35e615f82c3061a) (w 0x28ba6bdc6b30c69 0x89a517c2ef0516 0x45c07b4d7d8482 0x360612482869aff))))))) (q (q (q (q (q (q (w 0x1b6a6c1c467089d 0x361e2fe8d85998e 0x21f26c4c5b10e11 0x11d41e44347868e) (w 0x30c661884de9b17 0x2eba6c6c39909e1 0x24426c7c2c100a2 0x22da501c95b1406)) (q (w 0xb3416781ad011a 0x1a5c4754a039406 0x20602880809b23 0xb7c171814b0155) (w 0x12bc2b38d729b27 0x159e1458ce6895f 0x2aba441c0551105 0xdc44d582cd0d2a))) (q (q (w 0x1b744f18aea955f 0xfa40e5800e99cf 0x1d326b9c62f0c5a 0xd241a7837b0f9a) (w 0x1f360e1862e869f 0x14e409981051859 0xa6443441058a86 0x1dfc399873101c2)) (q (w 0x99c3a9875d1346 0x121c09980410206 0x1f6429c853d0e1a 0x11dc0918030985b) (w 0x365e269800e9b2b 0x742134d9989aa 0xc34187801c9b37 0x1a041a6874c9b3b)))) (q (q (q (w 0x28726cfc6f10dea 0x9640b94da18c72 0x966128803082e7 0x368e1ab83590061) (w 0x47c12c4da5857a 0x199a12cc2c1057a 0x2c03f4da7844a 0xb8c6a882e09b53)) (q (w 0x247c64589189b57 0x19b43274c8b91e6 0x36be1ad83389b5b 0x36c601987930369) (w 0x34c068804d015d 0x36d60d186309b67 0x183214ec7350539 0x12c41e086cd1142))) (q (q (w 0x15a4568885e8e6b 0x15a456748a19762 0x36e62af86f09b6f 0x2b224d0c66f1341) (w 0x2cac36d4dbb8cf6 0x36f62b186f09657 0x183a6dfc6850de1 0x278c3084dc18ce2)) (q (w 0x19b454b4dc38db6 0xb9c0f982e0952f 0xb040268bae9b8b 0x37263368b129b8f) (w 0x19a257ac35b15e9 0x12343664dcb844e 0x285c5214dcd88fe 0x12346754a439532))))) (q (q (q (q (w 0x1bcc11b86ce99d7 0xddc38546838d06 0x5ec1a04dcf8d4e 0xc243764dd1872a) (w 0x15c41de84dc9ba7 0x37562b986f4877b 0x375e386813709e5 0x37662b285631381)) (q (w 0x8241038177033d 0x376e40984f2833f 0x6726eec67f0e99 0x5fc15e4ddf82ee) (w 0x17f4578860f0686 0x6840be4de18ce2 0x379637482e09bc7 0x21926f3cb370e1d))) (q (q (w 0x294430648658516 0x2c4a6f4c8770bf6 0x98c5e64deb82fe 0x37226f6c6af0e16) (w 0x5ac3074dc98bfa 0x15a46dd4def8c02 0xa2c1684df18782 0x37d60bb8bae9be7)) (q (w 0x37d23d5c7ab0509 0x240414df58012 0x37e60de82de9bef 0xb0a6fdca1f09b9) (w 0x8943314dfd80f2 0x296e52d84249bff 0x672700c35b0e05 0xd243794e0382f2)))) (q (q (q (w 0x1e418582c09c0b 0x38261a482ae9c0f 0x2cb64468b2d1121 0x2ebc6e380091b55) (w 0x1f6004807c9c17 0x3836050830105c5 0x113a707c38305bd 0xdc46134e118762)) (q (w 0x38562d284f09c27 0xea6b8c0531ae1 0x1af401d4a9f953e 0x1b8270cc38b1c2f) (w 0x5e46be46e180a6 0x33661388cd89afb 0x315240cc39b1031 0xe7c62343a38746))) (q (q (w 0x31562fe8dac988f 0x325258fc2ed163d 0xa346644c9585f2 0x2db634b8b6c9993) (w 0x1eca002c29f0009 0x17ec56547b3851a 0xd3e1a8834e9597 0x165a62cccf718b1)) (q (w 0x1b0a2c9c593005a 0x30222cbc6c10072 0x191c4f346758cea 0x1b0e1458b1e8d83) (w 0x17a2002c7050009 0xa4c55745e985ee 0x2abe5f886f093cf 0x81a58fc2790075)))))) (q (q (q (q (q (w 0xe2c5d24c098036 0x36b60a589f6974b 0xf3270dc26d040d 0x3876214842b08da) (w 0xc1c1a0817b03a1 0x38860e082de9c3f 0x12fa676cced169d 0x802247c48f08ca)) (q (w 0x8060bf81a304fe 0x2fc44a5855f12c9 0x2fc66c888e892cb 0x36464a685fb1b75) (w 0x3da711c5fb0c19 0xac2cc4e2580a6 0x389e0a5838c8b33 0x1bc2714c18f1185))) (q (q (w 0x15a433d8e2b957a 0x248c717c5fb1c5b 0x2362718c92b1252 0xea719c8db0526) (w 0x22643884e358d7e 0x7343174e3790d2 0x38ee0df82049c73 0xb5271ec20b0ca1)) (q (w 0x1f0271fc3710526 0x13723e0c3710526 0x331a720c88d100e 0xa4c4ce4cc78526) (w 0x391600d852e9c87 0x1b6a723c4a90d99 0xa4c6c34c37986e 0x31b61498c6c9c93)))) (q (q (q (w 0x3892725c0ed067d 0x1afc38c4e25828a 0x393e00580aa9c9b 0x1d5a728c0a505cd) (w 0x2704397806101b2 0x36631c862e80c3 0x112600684490451 0x1d5e24b83ad089d)) (q (w 0x212e4ed889d1095 0x89a729c273044d 0x3956333866104ea 0x1a7c6f3cde714e5) (w 0x16142c480309caf 0x1fae3f584f48b13 0x8dc08687590f91 0xab4158848b026e))) (q (q (w 0xb341688cd303ca 0x1d0c3dc8bcd0c42 0x20ec42289ff0f76 0x6b42fd818f0c22) (w 0x53c600448b85d6 0xce413a87188e87 0x36b431747c9870a 0x1542422c2e30c62)) (q (w 0xccc01889cb088a 0x198a600c35f06ba 0x14ac00e4cd3935a 0x36b631b84270846) (w 0x93472cc12306cd 0x286650c8d5c9cb7 0x25ba72ec4d10151 0x2b2a72fc8ff035a))))) (q (q (q (q (w 0x175401d4acb8ce2 0x398e12782c29cc3 0x2c0a6e0c5fd1b81 0xfb43194e65823a) (w 0x87407680309ccf 0xd4a734c3390676 0x86419c4e6b847a 0x3e4018814706ba)) (q (w 0x1da62e587689cdb 0x1af438c849d0c69 0x2bc433889ec9cdf 0xc5416149ed8bfa) (w 0x11ac3494315857a 0x27d433189c904a2 0x39ce21889c29ce3 0x39d61af835d0061))) (q (q (w 0x3e273bc07b0585 0xb0a73cc33f028e 0xea73dc19906c2 0x7421242218442) (w 0x268c6ec8d9e9cfb 0x1c3452385b70eb2 0x7a443b8a3519fa 0x367a6ecc875142e)) (q (w 0xdd467e8b950eb2 0x2e54352816c972b 0x28d450b81e91bb2 0x18c20b6c87710ea) (w 0xaf25cac62f18f2 0x1cf457c4c79832e 0xe24726473d8d52 0xaf4121822a95f3)))) (q (q (q (w 0x2a245904dd982fa 0x3a544c5550782 0x23d273fcd93037a 0x1bb217ac8ab05ea) (w 0x3a0631e851f060e 0x33625ffc35d17fd 0xc2741c6691036 0x15545944e8580ee)) (q (w 0x3a260e282e29d0f 0x38d2674cce90db5 0xe2416f4e358d7a 0xfda746c1cd1d17) (w 0x28d45f14e8f8922 0x3a4e015819c9d23 0x17e274acbaf00fe 0x12f608e8123097a))) (q (q (w 0x1c6274bc2ff1c41 0x91c1434e998d72 0x1fa74dc207040a 0x1af46064e9d8242) (w 0x2f1a74fc1cb0076 0x38f419c4ea185fe 0x3a8e5e0899a9c7b 0x27123c6c78d0ea1)) (q (w 0x53c4f54ea58416 0xc147444ea78942 0x3aae1f986349d53 0x3ab61bf83810075) (w 0xe2c69c4eaf87ea 0x38d4755800e9a73 0x38d2728cd391ca2 0x1ecc4984eab814e)))))))) (q (q (q (q (q (q (q (w 0xb923d9c0691216 0x399a758c38b013a 0x28c1734e678d7a 0xc147584eb38716) (w 0x3ad60e082e49d63 0xb9a75bc38b0075 0x3cc01d4eb98382 0x3814449832a9d77)) (q (w 0x133c007432b8692 0xe241c58e9f1127 0x3aac5e088929d7b 0x224e2688ebd0e32) (w 0xb9c72885071839 0x1c5c3898c25039a 0x309644985078bae 0x39461c585cd0e31))) (q (q (w 0x73a75ecac5084d 0x36c6344ebf84ee 0xcc3e8837c98d3 0x29aa1bec13b1b9a) (w 0x157c4d047d18d66 0x3b0e14d8aba9d83 0x261271dc1971c75 0x19ac56286610cda)) (q (w 0x3b1e33d8b129d8b 0x268a676c60319d9 0x2f321b6c36d06de 0x1fcc3b3436f9422) (w 0x275a202c3d9080a 0xd023f9c66d0bfa 0x392a508c14b028a 0x11742ba4e4b9b46)))) (q (q (q (w 0x3b261af803088bb 0x2364475898f19cd 0x3b362638ac49d97 0xf2c236840d0945) (w 0x1c5476684c7079a 0x23b2766c5d3001a 0x15a44944ecb9d96 0x3b4637889231d9f)) (q (w 0xb32769c62902f9 0xccc3814ed58516 0x39d43814ed78aa2 0x3b6e76b843d1db3) (w 0x25724d0c5691341 0x339c4b94edd95d6 0x1c345004edf92e2 0x200c4048a1713aa))) (q (q (w 0x3b8e2fe8dc29dc3 0x15a415f82e91dbd 0x3b7e27084dd00b2 0xaf4161830b00fd) (w 0x3b3476d87229dcb 0x3b6c2df87269db7 0x2a0c3064edb9d9a 0x128a774c70d1dcf)) (q (w 0x25ca775cda70b2e 0x3bb64c089511342 0x3ba44bb8d5912a9 0x166c33d836b1dc2) (w 0x2a0c5824ee1973a 0x260c4ba866d0c1a 0x24aa774c98b12c2 0x5f40d189331cae))))) (q (q (q (q (w 0x380438181a10662 0x16fc5ce8ee11dd2 0x18f4775859b0b9e 0x11b46d3840d0c6e) (w 0xf3456283cb005e 0x3b34006836b0766 0x169c4ad43319db6 0x6b46f34ecd92de)) (q (w 0x122e145848a9db7 0xcc263cc30d18f1 0x1b6c4bd4331898e 0x358c54186c09dc3) (w 0x1b064c0897b130e 0x1542774c89b0e19 0x3dc1c98eef8ba6 0x241e68ac5005a))) (q (q (w 0xcc401c8037001a 0x397e72f88ce8663 0x3bc64a786031299 0x20a779c6030c39) (w 0x3bd606780d10236 0x19ec7028ca51185 0x3be657589829def 0x294477c867b0c19)) (q (w 0xcc626383309df7 0x3da77eca171ac5 0xe41c94eff822a 0x9cc0be4f01806e) (w 0x1542781c03b14be 0x3c0c782c14f028e 0x3c1e00683ca9e07 0x1542784c29311e9)))) (q (q (q (w 0x3c2e00480f70e2e 0x184441d8a1718cd 0x3c365ce859b18cf 0x2e746e186c11311) (w 0x2e741b58c668d83 0x19842cd8f0b183a 0xec07b827b0aa2 0xb4781817f0012)) (q (w 0xecc1e68ac51e0a 0xcc4783840d001a 0x9ec139866298cf 0x1c2c34f8ecc9e07) (w 0x27fc10b4f078e1a 0x242450081ad1076 0x235c4c5897f130a 0x3c3e256892a9e17))) (q (q (w 0x20ec4c18efd12f9 0x3c2c5ce86111e1e 0x30740bf86c10c7a 0x9ec1c2837f02fa) (w 0x3cc19b803b14be 0x369c1b58ed70aa2 0x261477189888d83 0x3b8e36d892e9daf)) (q (w 0x5fc76b8a670e19 0x87c2cd863702fa 0x369c4e28f0c94cf 0xbd436e49c586d6) (w 0x87c52f89c49daf 0x27160a7803b070a 0x3bf633d866d1305 0x297c1c28a671389)))))) (q (q (q (q (q (w 0x1034360814f0076 0xecc56283cb1b4e 0x319c198800d06d6 0x1b061c3803a8663) (w 0xcc24e2c21f02f9 0xe9c1e54331898e 0xbc1b343a7881a 0x11b41e7440d805a)) (q (w 0x3bfc06943cf882e 0x261a20bc0530156 0x3bec43b4a679dda 0x3bb65338c678db6) (w 0x261277dc04f1dfd 0x26264c48ab915d6 0x292c36d8ae91301 0x2624386889b107e))) (q (q (w 0xcc61988d989573 0x262c4bb85fd1be1 0x2ba64aa8985128a 0x85a6f8c991125d) (w 0x18e46944eff835a 0x3c2e18582be9a53 0x3c3648c8ce71235 0x2aa771c87d1dc5)) (q (w 0x1cc0074f1180a6 0x3c5601c838c9e27 0x239c47588a111c1 0x24aa78bc8e911be) (w 0x3c6649289211526 0x3c6e4888b271151 0x128a672cce511e1 0x322c4614f1d8986)))) (q (q (q (w 0xa341954c8b922e 0x3c7e59b8d628657 0xb0a790c6370d91 0x3bf45644f239b46) (w 0x3c962698abe9593 0x2542793c29313ad 0x1d0443e86db09ba 0xcc2794c84313aa)) (q (w 0x2e72198c4c71e4a 0x1ae401d4f2b8c6a 0xd261a488dc9e5b 0xb02792c4c71e49) (w 0x28b426e4f2f8602 0x3cc6552890e945b 0xb0a799c2ff0581 0xc2090c1210246))) (q (q (w 0xbcc4da41238afa 0x3cd60a5803a936b 0x198c333844b0d91 0x3ce6781821d1e6f) (w 0x30162e986b91809 0x23bc48388651179 0x874333486592c2 0x2a9457589809e77)) (q (w 0x2bac4a74f3d9e52 0xf32794cf291e7a 0x16fc2514f3d898e 0x3d0659d89209e7f) (w 0x3d0e34f869912f1 0x2afa7a2cacf1259 0x4fc0674f478afe 0xb9a09fc0d31056))))) (q (q (q (q (w 0x2a0c44b4f49839a 0x261c48286711116 0x13c2541c91b1302 0x63c4604f4b87b6) (w 0x3d361b888f89183 0xb7c00781c70075 0xb7c18088829e9f 0x2e8c7194f5185ce)) (q (w 0x38ce77d82c29747 0x3c4173817b001d 0x86c33340f1828a 0x3d4e026800e9df7) (w 0x2e6a7aac0891215 0x3b9c3844f578936 0x24c2773c9891e86 0xaf27acc92b095a))) (q (q (w 0xc147884f5b8336 0xec0e082df05ce 0x253c76f88ea9e23 0x1bcc77b8343112e) (w 0x294450f8a351df2 0x3b7e53386db10ee 0x154407b813d0bf2 0x3bf476f4ef79dfa)) (q (w 0x292c36d8a829dbf 0x1c240d0889b1ea2 0x7244c48695183e 0x16fc01d8d99183a) (w 0x166c76f85c10b86 0x133426386411dee 0x4f407b4a8389aa 0x3b9a76fc5510bf2)))) (q (q (q (w 0x3bb476f859b0b82 0x1064541863b173a 0x2b141d3802d005e 0x2afc1e683cb079e) (w 0xecc77e84c709aa 0x21c46bd4a838662 0x2f6c60385d50e26 0x3b9e01a86c890e3)) (q (w 0xea77bc19502f9 0x9d43334ef98d76 0x12842a84f5d8cc2 0x25ba7afc0f70442) (w 0x170c76f4f618ad2 0x39547af87291ec7 0xbc20c86610cce 0xf2c1e78ac5005a))) (q (q (w 0x131c26a8abf079a 0x17cc4814a839506 0xdc42f989189ecb 0x26264c48ab91eca) (w 0x22fa55ccf1b11e5 0x304c4b18909164e 0x3c6e50b8a991572 0x3c6c7b2c8751dad)) (q (w 0x24456e4f1b925e 0xec60e800e9ecf 0x3dae14988689ed3 0x371455c8b9d11ea) (w 0x3b7427980850196 0x21dc43a8a511532 0x241255cc6410db6 0x19b474b89d70526))))))) (q (q (q (q (q (q (w 0x3a5e48d8981139e 0x1fc15b8f4f1b65 0x19045ce8e971572 0x1c4c0b18bb71ed2) (w 0x133419883b30ba6 0x107420c8703074e 0x3dc2a8859b0796 0x3d1c26a83cd005a)) (q (w 0x1c9c54184c7158a 0xad46d98f1a9573 0x2c7c6cc8c1f1ea2 0x166c26a8f690076) (w 0xbfc7a74e97899a 0x3a5c3208b9d1312 0x17042fa85bf176e 0x1c0c19883b31572))) (q (q (w 0xf2c20e8419074e 0xb407b85510b36 0x2b147a384d5079a 0x39522faca83098e) (w 0x17d433086671ebe 0x2b1426a8a831e8e 0x131c1e6802f005a 0xcb4324892c8beb)) (q (w 0x370a196c7c51b86 0x19b479346498daa 0x260448289898bfa 0xcb43094ab99236) (w 0x21dc7868a510c92 0x34c55c86db05ea 0x5f40bf82b50576 0x51436286271782)))) (q (q (q (w 0x1c645db80d5027a 0xcc41d985d50aa2 0x10643818343158a 0xbc1158037083a) (w 0x3d8c0078727006a 0xb41e584190bea 0x131c1e78ac5079a 0xcb65418f4709aa)) (q (w 0x43e55a810f1549 0x19fc324c78d0325 0x21da3c6cdc30c1a 0x1e3255cc6db1a1a) (w 0x243c62e8f310ad6 0x1b6c43b8a51122a 0x23e4087878c9a1b 0x343455c86d50526))) (q (q (w 0x24bc36d887714a2 0x35407881d9053e 0x21c42a88641176e 0xe9c19883b30baa) (w 0x5a422a87030686 0xb41e584191ec6 0x19847a383cf079a 0x199c26a800f0416)) (q (w 0x2a0c2638ac5065a 0x17d47b187270bea 0xf3c562802d0832 0x131c26a83cd0796) (w 0x2ad2078ca831e8e 0x307c6cc432d80d2 0x25c410b896e8beb 0x251c56989348f1b))))) (q (q (q (q (w 0x23445a4a83929a 0x3a5e0e382e69a1b 0x1fb647b87ed1201 0x3b7647b8ad31201) (w 0x23fc47d84b10fd9 0x3a401847ed91ee 0x197e32f821b0aa2 0x252c4738ae51169)) (q (w 0x1b4411c86cc9e1b 0x1c647ab85508473 0xec74b800e8da3 0x256c59388b69e4f) (w 0x3d5e17f82bc9e63 0x3db60a681450aa1 0x247448a8569121d 0x14e029800e9edf))) (q (q (w 0x2fa65f48b1d1231 0x260c4b88d59129d 0x3dce6478e0a9ee3 0x242a7bac09d0075) (w 0x3de637a8f778692 0xb0c15e830f00fd 0x3df6016840d1ef7 0x25347b0cf6112f9)) (q (w 0x3e062b489309eff 0x1c7c4918f839252 0x2b2442089529f0b 0x6740bc8667173a) (w 0xbc26a8f7d02fe 0x39047bc4ac99f0a 0x17ec0c788409c83 0x39044be88d511de)))) (q (q (q (w 0x21046c889529083 0x2b1431e8f851592 0x3c41d983cd0796 0x1c6c0784841898e) (w 0x18dc26383ca9593 0x21060788ac91082 0x2372564c4d51ef5 0x39064858d91800a)) (q (w 0x9f401d4f7d9266 0x3d8c76f85970b7e 0x5e40bb80090cce 0x10341448ac9033a) (w 0x2b141e6802f005a 0xf3c4208331157e 0xf2c31b863d0832 0x2b26420872501e2))) (q (q (w 0xf2c31e88411ef9 0x3d7a564cac901e2 0x199c26a8f21006e 0x39567ae86611caa) (w 0x2b2276fc1cd05bd 0xe42ef4ac9898e 0x3c862d389248bbf 0x1cb27afcf6d0155)) (q (w 0x3b161d989551d8a 0x1e347c2ccdf12b5 0x226c4098b350c3a 0x2e747628f430ee2) (w 0x166c44280591d06 0x377c2a88f730582 0x1ff40428e250346 0x3c84494478d9476)))))) (q (q (q (q (q (w 0x1d947848c8a910b 0x22145f4889b166a 0x24cc2668e55173a 0x18dc3c686370c7a) (w 0x210419883cb0c7a 0x119c1b087210dce 0x3c43818363144a 0x3c62638ac91e8e)) (q (w 0x1c0c0788bb71e79 0x3a078cac91e8e 0x393475d478d9b4e 0x1da62e087690aa2) (w 0x21067b485f50075 0x39824e2c9c50075 0xcd410f86d11dde 0x30147ae803a9593))) (q (q (w 0x21f45e68ee097d3 0x183441d89d513fe 0x17d414381ff0346 0x2e7477e830b0d2a) (w 0x30140cb8d98980b 0x3cc38c816117d2 0x38042e085510bf2 0x27140dd803a97d3)) (q (w 0x3cc2e185508377 0x165c79f81ba980b 0x2fa40078da7032e 0xf3c26a83b30c82) (w 0xf34017802d074e 0x2b1460283cb083a 0x270a5f4c0f10662 0x2e747764c8b9bda)))) (q (q (q (w 0x13541d9800f1b4e 0x2fa40788e01158a 0x3896653803a97d3 0xcc456287690e45) (w 0x1da65f480f11c02 0x3dc25f4c17b0c69 0x1b6c2fe8877143e 0x3c6d38a671dda)) (q (w 0x135470083b30ed2 0x1b423b4c0f1158a 0x253a368c0f30baa 0x5e47bd4e558ad2) (w 0x2a3c4984e618672 0x3bf430689d5111e 0x369c7308343173a 0xb43b48637001e))) (q (q (w 0x38041d983cd0796 0x3c41988ac509aa 0xb0c06282bc8ed3 0x1bac2948bae9cc3) (w 0x1da420c83ca9d77 0x6fc4e24769957e 0x19c44964ec5832e 0x1da25eecbdd1dc3)) (q (w 0x8941a04769898e 0x153431387189ddb 0x3cf6564834102fa 0x3cf45f38e6f1389) (w 0xcd42a84f3d8da2 0x3d1e31384a102fa 0x154425183351da5 0x3cf40074ed39e8e))))) (q (q (q (q (w 0x1354078833110e2 0x18ec0d083a7158a 0x131c1e6802f0796 0xa2c1f248718ed2) (w 0x3d1e43887229e7b 0x3c42085bf1da5 0x21c43938c0509aa 0x18ec0d08f470e06)) (q (w 0xf3c1e580f10ed2 0xf3401783a7158a 0x319c4974841898e 0x13543c683b3173a) (w 0x210407884c7158a 0x1874673897890e3 0x2e7436d887d13b6 0x24141458a2298cf))) (q (q (w 0x319c45dc9511176 0x6f46018ecb1be2 0x288e32081a303e6 0x3b2c6f88dc31175) (w 0x5fc0fd8e0f1806 0x1c6434a8a2302fa 0x1b440b183410a9a 0x2b14198871d1592)) (q (w 0xb404183cb0832 0x1c0c1a184c7079a 0x21c40078b9d0c82 0x1da426a884101e2) (w 0x7c413e46d18766 0x6ec01d89f903ee 0x1c9c2cb8c051e7e 0x1da4198800f0da2)))) (q (q (q (w 0xe9c56283cf09aa 0x210432080f1098e 0x131c56284d50f1a 0x18dc1e541bb81e2) (w 0x153477589c483ef 0x28ca2cbc33b17ce 0x27cc7b846d18516 0x1c6442787410d2a)) (q (w 0x82c2a6883b1086 0xda419c833b0c1a 0x1c7c5ce84c71dfa 0x1da419883b30e36) (w 0xbc01681f701e2 0x1d060dd84c7079a 0xda419d80f30b2d 0x13540788331001e))) (q (q (w 0xb41d38ac5079e 0x1da41e5863d0342 0x7dc3a083cd005e 0x24221d3c4c70376) (w 0xf3e46b88f10916 0x3c844248a1f1e19 0x27ca2cbc73d0c3a 0x1c2444c884190a2)) (q (w 0x397c0be8f210416 0x24ac5ce85970346 0x122c48145979e86 0xf3c2cb88eb11a2) (w 0x2ac17083cf9256 0x122e041816301a6 0x3db41708ef5079d 0x1b9c39085570916)))))))))) (q (q (q (q (q (w 0xecc3a083a70dde 0x1334078831b0662 0xb456281f709aa 0x18f40d0841d0832) (w 0xbc3b481bb0796 0x2b143c684c7079a 0x3c607884c709aa 0xea0ddc21902f9)) (q (w 0x18d2198c9c50392 0x28f21d3c49d0942 0x28ba1e7cb1d0d32 0x23ac4688903031e) (w 0x3cc1a044199302 0x5f22cbc03b0917 0x7ee0de82df03f6 0x2a423a0c3350ccd))) (q (q (w 0x25744b88f431096 0x1da64bc8985127e 0x23123c6cbdd1261 0x21c647a884385e6) (w 0x24b245dcb271155 0x29ec6ac48d7963a 0x17f434c87349447 0x2a3a564c66d145f)) (q (w 0x35fc7194bdd8686 0x225c65288d098cf 0x38cc44b88ea9c67 0x226c72fc83f1c67) (w 0x397c4464ecb9dfa 0x395672a89709cbf 0x250c4a98a2f12e9 0x3c644964a2f9306)))) (q (q (q (w 0x16fc2e1803a9da7 0x3c3625086c69dd7 0x3d7a517cefd145d 0x134c0784f198612) (w 0x226451a8f4481e3 0x169c4ae4f218e12 0x23240d688f89e7f 0x252c25889349e8f)) (q (w 0x3d7e2a389e09ebb 0x257447d81ad1de5 0x39820d6c8cb12b6 0x30544994ef3944a) (w 0x3dce56789789ee3 0x20ca078cf2501e1 0x17f44964f25907e 0x3e2612683689f0f))) (q (q (w 0x16627c5c7330f41 0x111c01d4599805e 0x48e2bc8122888f 0x1c2a7c6c9db042d) (w 0x197419f4f8f9e86 0x16ec3884f918aa2 0x7ae0d581ea9f27 0x3cda7cac17b13f9)) (q (w 0x3cde4fe8f95038e 0x3a7cac6050c35 0x15c43a6409b8136 0x22143b84f978ae6) (w 0x3e6642a889c910b 0x3e6e01b85c3173d 0x1b327cecbc31215 0x3702644c9711912))))) (q (q (q (q (w 0xa944344f9f831e 0x44c0b04fa195e2 0x11d40784fa3827a 0x294451a8de09f4b) (w 0x3e9e6438cdc9bc3 0x380a242c48519b9 0x2d140784e038482 0x15b46df4b458766)) (q (w 0x37561a88dd49b7f 0x388a7d4c44508f1 0x28d4528868519f6 0x118e231860c8d0b) (w 0x6ae0d586af1799 0x2d4a357ccbf1251 0x28943814b538ae6 0x39a45ff8ec8997f))) (q (q (w 0x39a623e861a99f7 0x3b2635683dd0c35 0x199a725ce4b0061 0x248a7d5ce4b088a) (w 0x17ec4954fad8782 0x3ec61468aba9f5f 0x3a7d9c2a909c1 0x10dc32b4fb58992)) (q (w 0x169c49d4fb7842a 0xa344734fb9926e 0x308c0074fbb922a 0x3efe1548ab49f7b) (w 0x15427e0c00900fd 0x3c423c4b1b9636 0x3f16139833a9f87 0x1caa7e3c0591e5d)))) (q (q (q (w 0xeec434829b0532 0x6740bc8faa9f93 0x3b0e761872a9f57 0x254a7e5c4ad12c1) (w 0x1bc44984fcd895a 0x46c08e82be9f9f 0x3f46112817c823b 0x39fe26984d51cfd)) (q (w 0x1d327e9cf591265 0x8ec2b983531f92 0x3f2651a86f30de2 0x1c0c78580751359) (w 0x3f5e25d8fa89fab 0x3f662bd8a250dfe 0xc2c03a815f1805 0x3f643814c038a4e))) (q (w 0x3f662bd89ad01e2 0x1c0c3358deb0579 0x11041fd4fdb8af6 0x1bfc23c4fdd887a) (w 0x15ec2128fdd1fbf 0x289425d801b0a4e 0x2e747ed8a251f4a 0x3e961858c031fb2))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,92367500042293),(3,224854557343762),(20,224855228514332),(25,222656339492894),(37,15384809751750262292499),(41,106663500800151),(47,69824827482185),(48,71952436469305585431718450693019025430),(50,1603328201755893801),(55,1342130966160039973),(62,810737553594581141),(64,116560313385109),(68,1144037462735388731),(75,421968579764885573702909716409178833223698),(76,29017208394613598349262876),(77,873798943896707223),(90,12654718649889257062408),(91,229255355883570),(92,210015244607550),(108,1121527164602491046),(113,195720251088969),(120,129758010237125),(128,67707815720608279433494664),(130,7017946483096804039786753329315858),(132,1891580569482674205),(133,1585320401457192989),(135,66526158290973),(142,101167217778845),(144,121508182917277),(145,123709890977964),(151,210015244001311),(152,1270064574820999191),(154,4464494904794943995929),(159,35893496849265984064577872120484364424),(170,1761370),(173,8670956117874674589896),(182,1697926886896394299),(185,210015244132399),(186,1720444883556851791),(207,70124486750212318741995656),(211,1612349146650714147),(213,1612358492499599401),(214,886435798775245876927977603158),(216,1612349146650828835),(220,107597534220988089853354004),(221,842268249215500451),(239,1121527164602867913),(240,208915598368821),(241,2810185),(243,231453036691478),(244,210015244214319),(245,89464310964519309100261384),(251,9187528014428355731650),(253,8597038522894575280291),(256,8560118005444689322021),(265,104576031423286146071224363),(267,196819762864166),(272,1058459173606678686),(279,1342104578082299938),(284,202317522141229),(300,1067465274222354596),(308,1450155),(334,19949416089176902293798930),(341,115464517409318824833572937),(343,37782916629923850497703956),(345,11363464596172608577555),(365,6752323574330410852500),(378,100065759666233),(394,74961259975859206752632996),(398,37782510954696409239478325),(405,4612172441275964235802),(406,544982288719847449),(408,8523323606392395554974),(419,207265324695632),(420,98964435607611),(423,309507981736482249234144673822),(425,2804179850670448672796),(426,4575134837390646280220),(438,1765453939111059511),(439,544996034964029478),(446,111225824470493449666609198),(455,139650796044470),(456,15906717853),(464,12027736557651680100423),(465,445897599628140562),(466,15385025950923876761667),(467,127008559980710),(474,1657393389731422249),(476,737364),(478,1531292598487588937),(487,572016533485371440),(491,13208364209366475857993),(498,58827429265449),(512,693268487515769358554996326420),(514,31133455808772301266649138),(518,138552223965370),(523,4381530368947414688892457042763912),(524,74962034712087604405026876),(547,986399931912011934),(548,7637866384454172639403),(556,2892123),(558,29017651170518961557438492),(561,1603335349655412804),(576,1657385693016088624),(578,12175278980096028401733),(581,986392784549527711),(583,15034097867),(585,8560293671679284551816),(595,17047486589),(597,12986944728738533318729),(598,8523849831),(599,12987079838376353505357),(603,71334925383002021839847620),(606,557140121031331029153176068253),(613,1745058),(619,119861130461347),(621,737366),(626,6896259451301740873991538648252436),(643,1148544913539522743),(648,28253708338),(683,14698430626),(686,196271349260382),(691,3800452665382594338869),(698,29017651170518961221894172),(708,123709890928812),(709,139103322218668),(710,139103053717676),(713,1135030266232520916),(715,8080601750274177351850),(716,1135030266232471725),(725,210015244525647),(727,1540287703517159503),(734,29017724957496355705962526),(749,1144037465621479638),(751,1144037465621446831),(756,29319587400939201322360857),(759,25703718972),(761,69826169782340),(762,131406337794212),(772,1878069770264944690),(804,22971509232241996432949276),(806,1765463285496799278),(809,13355938164155175485482),(815,4848077794194713902457427101769887),(825,195720251088973),(826,195720250826797),(833,1711570176929808429),(834,229256563843149),(838,16913375466),(839,1071985916682657962),(855,123160000192607),(864,1148531167496462510),(865,28412966877251568434323481),(872,481941788668895273),(875,28991832114),(880,100065961246871),(917,213859441066002),(918,486442641530585108),(919,216058464321554),(920,26374594578),(921,218257487577106),(922,4058770138858437386313),(923,220457182003228),(924,224855362748446),(925,563010433809350736),(926,572015983461122086),(927,1661881595122647120),(928,8707921659766699942043),(929,122608164495519),(930,27984830499),(933,123710025162926),(934,213310356422684),(935,6287735160944980050885271418634268),(936,217708402933788),(937,220457316237342),(938,222656205258780),(939,119860459299015),(940,213860246470686),(941,14315105791298295660616),(942,217708537167902),(943,15827747808692906000451),(944,28454961202),(945,15237361913145902481426),(946,28253634610),(947,28723396658),(948,628944270603931833339566964834),(950,3186967),(951,1121523314298650777),(952,1720503715952058462),(953,3350807),(954,3514649),(955,3547417),(956,3186971),(957,26106159122),(960,1148544913002586302),(961,520009945263184042463282894520155323465752),(963,195720250826793),(965,3219749),(966,1135035757078478904),(968,3252519),(971,27808430067875769167003668),(972,3481897),(973,1121523865061089461),(974,3186987),(975,3219755),(981,1841999188716781608),(982,3514711),(983,1540282755446284355),(984,1657385142522060869),(985,76169189234391357053116441),(986,9187446923243293974664),(987,229274548584466),(988,3547445),(989,3383607),(991,3449143),(992,12655038424156780027926),(993,208915598319661),(994,3416379),(995,3136257270044453732370),(996,1148539963388158127),(997,945890769034245210117151359067),(998,1071984270166581417),(1000,9408897951063156121801),(1001,1603340847884378153),(1002,3383643),(1003,3514715),(1004,3416411),(1006,28253265955),(1007,3252549),(1009,2679109),(1011,3252551),(1013,3210093796932524212246),(1014,812158187270942526816884654134),(1015,3449161),(1016,3481929),(1017,7181205554),(1018,3187019),(1019,3219787),(1022,1121500773102297254),(1026,66526628192329),(1027,3449173),(1029,22884925490),(1031,227055460081686),(1033,3449175),(1035,3219805),(1036,1459212463790161989),(1037,130857655943341),(1038,59152836550375828698353982977071194140),(1040,1121523315104096440),(1041,12765583799854018551837),(1042,828761848514101396),(1043,10330460438842279403528),(1044,1896072074280755273),(1045,959367887847751827),(1046,210015244394575),(1050,1558330689530331227),(1051,3514721),(1052,562982392772861993),(1054,544994935116857380),(1055,3449189),(1056,229255557242922),(1057,92367097372727),(1058,8560329686730864517286),(1059,1148521271623344298),(1061,1616862092127379543),(1062,4685968447310783823923),(1063,3383659),(1064,3416427),(1066,3481963),(1067,3187055),(1068,1135037963753324746),(1070,11363640238757300838436),(1073,3481969),(1074,767598994579597709721581092926),(1075,227055728287799),(1076,27985199154),(1077,13624737989),(1078,6863008520379243937848),(1079,9150657044279408787622),(1080,100066833408057),(1081,1053968771675185248),(1084,3088737),(1085,65289853509026811628535944),(1089,122609909039255),(1090,14094366441085773463679),(1092,27985420348),(1093,1720444882952609847),(1097,1148544913472413879),(1098,4685968450060233957431),(1099,195720318378052),(1104,4612167960218875633737),(1117,1540314641753366583),(1120,819747494782476325),(1131,210022425419870),(1202,1008926177526521949),(1204,4464364296557258154004),(1206,1144037465285902431),(1220,58828435972151),(1222,112161730027669),(1223,98964167139383),(1224,100067638714425),(1225,846776796510625849),(1226,828761848581218452),(1227,1044962120431902883),(1228,117661368910023),(1229,1761442),(1230,66527030607922),(1231,3121509),(1232,563008783803654212),(1233,215509513912350),(1234,2877989338365145890834),(1235,31132717844420014532444178),(1236,1008922878186094661),(1237,1720444884026351671),(1238,139104127639708),(1239,2761035),(1240,2941049),(1241,2809977),(1242,4464575970687882510377),(1243,8744810636617775857818),(1244,2804202360970796040210),(1245,25692477869176789232009237),(1246,544996035299770424),(1247,2804125800877313556508),(1248,216059135492124),(1249,2878034374362090684444),(1250,7600900822769125843102),(1251,1071985916615409820),(1252,1139541013624758459),(1253,139103053766828),(1254,28413151353713248679927833),(1255,140202699612334),(1256,3468402264857574031380),(1257,93694961032856553415655449),(1258,3481957),(1259,59380205125682),(1260,186926976696405),(1261,3481959),(1262,8264952076524132671509),(1263,31133049939862585220587543),(1264,104466155413658),(1265,3088741),(1266,140201558532283),(1267,945879890288338208386951086135),(1268,93469495549991),(1269,131405465510046),(1270,563010433741979690),(1271,1630371791967707210),(1272,1121523314097201315),(1273,199018987479082),(1274,1071985917487964323),(1275,131404995747998),(1276,12080996517),(1277,195720318345252),(1278,8707921675158453280930),(1279,3383655),(1280,13135225823437870047300),(1281,51512250320768887432064321741725777961),(1282,1121496924677259414),(1283,1540287703718486095),(1284,179775386009630),(1285,572015983461122098),(1286,3137879),(1287,13209409044480025878607),(1288,102815747006615),(1289,3088753),(1290,544996034964373574),(1291,3383679),(1292,4686017980310755983416),(1293,2924853),(1294,1121523865061073065),(1295,3416405),(1296,3800466178931396616265),(1297,1715940184015151172),(1298,139101912670389),(1299,486442642000486473),(1300,196268530368532),(1301,824258248953872534),(1302,544986138151518264),(1303,76170960720871012262994044),(1304,1720444883154198590),(1305,481941788668870697),(1306,3416445),(1307,3121529),(1308,563016480049299512),(1309,1121500773102297238),(1310,210563859578928),(1311,1139515171880214682),(1312,210015244501071),(1313,227057674674255),(1314,195721459195940),(1315,210015244378174),(1316,1121515067961417897),(1317,3449209),(1318,8523395679932774949014),(1319,38387453335714659312222246),(1320,3416421),(1321,572023680512278584),(1322,3416373),(1323,27505239355246035083657239),(1324,1744982),(1325,7261637491075828389910521844654178),(1326,3468402264857574424644),(1327,113262516822174),(1328,1724931989905834057),(1329,4685936918816468205641),(1330,1040432131384615062),(1331,76171477274747670279159876),(1332,69827109437502),(1333,1071984270166909129),(1334,1720444883154165822),(1335,1148521271623344282),(1336,1071984270166646953),(1337,196821105041446),(1338,196819494158374),(1339,196819964190790),(1340,196821105041478),(1341,3121493),(1342,13355929156956256485450),(1343,3615944684552136720404),(1344,1144036913717919911),(1345,103371644043211582743494740),(1346,1720444883556876367),(1347,25502392412),(1348,3579078225700204445769),(1349,12765583798754507153434),(1350,1585320401457192992),(1351,25502392380),(1352,13208364209366475923529),(1353,1612347497383649353),(1354,2877975834164675854366),(1355,495454789795627076),(1356,3383639),(1357,210562785665094),(1358,572010484829044798),(1359,8781695141206379839646),(1360,3137917),(1361,130857454854183),(1362,66526628192324),(1363,14093884482798926389303),(1364,130857387212871),(1365,12986944727639021772832),(1366,1040432681274597526),(1367,14020507397294648033377),(1368,8302007728900203421846),(1369,3121273),(1370,66526158290964),(1371,828762948092846230),(1372,4464382314254302527514),(1373,27716763698),(1374,25569280050),(1375,121510263562434),(1376,1044962120431952035),(1377,70126220762173494508462216),(1378,14228742341),(1379,68727597785180),(1380,572015983058395209),(1381,4612167960218540089417),(1382,207264116547604),(1383,208915598762076),(1384,229256563875932),(1385,1540287703718486089),(1386,1751936542488027170),(1387,1603340847549161545),(1388,1531274456545533977),(1389,8389599324),(1390,31133049908326391303356434),(1391,1040435979809530006),(1392,1071983718397690025),(1393,195728975896679),(1394,1531270607113986073),(1395,1540278906014588953),(1396,76776087758507574543581310),(1397,23891632196),(1398,101167217803325),(1399,106389051217826614434390085),(1400,208915598762044),(1401,101167217803285),(1402,1139531664554631277),(1403,1711436585058926652),(1404,1148544913472151727),(1405,1657384043010400304),(1406,1657385143260422217),(1407,1121499673590669476),(1408,1607853793696514108),(1409,959370087072440473),(1410,1720444883825336407),(1411,563003835665522729),(1412,210563725279268),(1413,486442641530626068),(1414,195720318378020),(1415,1044962120432017571),(1416,1071983718196240547),(1417,66527702040612),(1418,1121496923871953046),(1419,210019539738718),(1420,8560226109437798056007),(1421,67103500542403732950991004),(1422,210015244607582),(1423,131405465313438),(1424,12986944727639021772880),(1425,12986944727639021772873),(1426,186923151433801),(1427,1540282755446136857),(1428,544986138151419924),(1429,544992186069606473),(1430,115153763410032676890648601),(1431,3615985224644760625177),(1432,1531305793096949828),(1433,544986138151395353),(1434,3449191),(1435,3137895),(1436,3137847),(1437,1585320401457348681),(1438,13208364209366475661353),(1439,93090424309049696622772249),(1440,1121523864994128056),(1441,544988887534764105),(1442,1603409575146987618),(1443,194069977014345),(1444,230905965559902),(1445,572023680512303191),(1446,1603340847884443689),(1447,196819762864198),(1448,127242910916704578211946521),(1449,1711436583582261277),(1450,4612122919274463854624),(1451,69827109380190),(1452,563016481123303480),(1453,65289853400927223680278664),(1454,197369720045648),(1455,68727597662264),(1456,2892119),(1457,1711436584052023349),(1458,4685896365526550503446),(1459,1724931989905834016),(1460,2877899259225504448536),(1461,4058747620860099223622),(1462,481941791286419529),(1463,1540287703248609302),(1464,1121513417821560985),(1465,572013783833829449),(1466,16711950460),(1467,1612349146651091017),(1468,127558852329583),(1469,1071984270166532259),(1470,1121527164602491043),(1471,119855291031639),(1472,1477234009796321350),(1473,12544200348022356746265),(1474,202318529019984),(1475,75264192533138454508535960),(1476,188574767890526),(1477,119861129764959),(1478,68725651447881),(1479,208923115102300),(1480,1715923141249425482),(1481,195719646781476),(1482,8560329699376322068646),(1483,23576045938027306682605586),(1484,441404446367858738),(1485,128656686538949),(1486,15705358435),(1487,70730351792736862132076698),(1488,486442641530626098),(1489,102266796671027),(1490,140201558532279),(1491,140202699579566),(1492,13422469189),(1493,20871659570),(1494,486445390779555913),(1495,7822248249101095469202),(1496,13577366647034436395081),(1497,1144036913717919918),(1498,41376947724905584910454605078089375893),(1499,112712626946228),(1500,1540282755446349903),(1501,65289669010055928265121957),(1502,1076469725167837367),(1503,1720444882482815007),(1504,1040435979809480854),(1505,1720475121737383995),(1506,11585127268431583174682),(1507,1040435979876753577),(1508,107606351922296704683540516),(1509,563010433809088560),(1510,196819964190758),(1511,7969898772228406386757),(1512,199023081144427),(1513,1657385143260258377),(1514,1058450378654703779),(1515,1720444883825385566),(1516,68010268698602297154412704),(1517,1148547113099706558),(1518,25502916733),(1519,210564866211900),(1520,1724930340168327193),(1521,1711436585126076507),(1522,9187383865151929393302),(1523,855787295844130979),(1524,1071983718196142243),(1525,116560313409685),(1526,128657088421972),(1527,1058450378654703791),(1528,1053968768722395188),(1529,1540300897656692806),(1530,1720444883153903647),(1531,11437481256048577101871),(1532,1711436584051974173),(1533,1067481766225600674),(1534,1071986469458534605),(1535,1139539911093215405),(1536,76473229060259465408258235),(1537,8301940156211544694937),(1538,8302025745497400500383),(1539,1062978720179642575),(1540,70125113957525223174881433),(1541,1071986469458632911),(1542,1071983719337287846),(1543,1135019818724262044),(1544,9298167940976408502452),(1545,1720475121737252923),(1546,100064081469499),(1547,1720477324451766366),(1548,1035950524204638402),(1549,123160269299912),(1550,1071983718196175011),(1551,131403384914083),(1552,3579033167161190498332),(1553,1071985916682657955),(1554,140203236450487),(1555,11437260581316170539046),(1556,98967321780281),(1557,14499618266382263214146),(1558,8458710629300250970653815149707285),(1559,3136257265096450080786),(1560,12544200348022088310821),(1561,8265123247402617921620),(1562,126458199302230),(1563,8121016370),(1564,181973603860498),(1565,126458065084500),(1566,495452587550982185),(1567,186923151433805),(1568,186923486978125),(1569,1121515067961442473),(1570,179774580604946),(1571,3763473600595984924690),(1572,871539107576435609500718923799),(1573,2804103275731411501080),(1574,210563053871159),(1575,4685914399166714798130),(1576,4464526443736432287763),(1577,75264229494198190269325506),(1578,199018987479114),(1579,1274554981986754578),(1580,567647814427707089190583905157266431770651),(1581,229254751543349),(1582,1148549309102055482),(1583,4650170895791877926315896559753130433489109010),(1584,1878052727767515162),(1585,12765570287404727853075),(1586,3800466180031243804745),(1587,6863004037123065208978),(1588,27505866598602031528951835),(1589,106389051217826611212771349),(1590,229255355523127),(1591,28253675570),(1592,139653010858079),(1593,38386272807148185243189276),(1594,70125556787483129102762137),(1595,15436079215),(1596,1121499673456353443),(1597,228706942304350),(1598,11437553315291949621270),(1599,67707815720607179921850504),(1600,12544222869319833788441),(1601,309513120482894863150660943890),(1602,210022156984414),(1603,181974275031068),(1604,111229809489688655219753066),(1605,7748766872050261587590893558546460),(1606,6789090951241090211863),(1607,968378385838825625),(1608,3992318001811002084079546990054010034137038866),(1609,1720444882952609823),(1610,544994935116832809),(1611,6653437517734143567478510691098649),(1612,119855291048031),(1613,1531277205727518793),(1614,11363739317399145783337),(1615,1769967986112372780),(1616,186923084324941),(1617,1794132),(1618,1603340845535633449),(1619,1062978720179380399),(1620,136343267483689),(1621,115463853326510728799469615),(1622,202317522280525),(1623,68727597793340),(1624,1540282755445858323),(1625,28254715954),(1626,25692551669660033990508562),(1627,6198790603742216781847),(1628,11274723365),(1629,186922681475101),(1630,128657222557782),(1631,1139540462862434485),(1632,15704514671),(1633,1139541008322650223),(1634,1603340846676647972),(1635,207264518987831),(1636,37782289553216984526004249),(1637,196271215050812),(1638,6004246906154133564720970079690776),(1639,164712784203381060304669810682378391371804),(1640,68727597703253),(1641,1139541563380416668),(1642,1540282755446136863),(1643,66527634587698),(1644,102266125508775),(1645,1053965466630742112),(1646,12175256455500821782597),(1647,1540300898059345942),(1648,1711436585125978189),(1649,1603338097897578532),(1650,1144042960293060660),(1651,66527634686008),(1652,66526292525078),(1653,188023938146383),(1654,58830784872498),(1655,1531274456545533971),(1656,1531274456545533981),(1657,90069069184355891866329122),(1658,544983388365717526),(1659,1540282755445907475),(1660,119855156830301),(1661,9335110967619680190651),(1662,208915598368813),(1663,1603350193733214249),(1664,1765480878152605755),(1665,10330856755609085313032),(1666,14021128846211247677481),(1667,1139539913106489500),(1668,115463853326510728799469599),(1669,1744986),(1670,8264825944947636494359),(1671,855785096552505507),(1672,1071983718196240559),(1673,1585320401457225760),(1674,130857386434599),(1675,1076489519061647518),(1676,131407411994782),(1677,1058472919313989790),(1678,11585325427914766245938),(1679,767561210961707746907247755289),(1680,1531277205324603421),(1681,94902964501753398823133203),(1682,1071983718800384166),(1683,1917037),(1684,616566079247609626062098907298),(1685,199020128329770),(1686,12618009845614806229017),(1687,28714607950778122295853074),(1688,1787975785941057554),(1689,1121523315305283753),(1690,1148547110146531482),(1691,1144045709810909342),(1692,1148536114761744543),(1693,13208364209366475989071),(1694,1058450378587496602),(1695,130869356158494408572059667),(1696,8781695141206178521257),(1697,1148521271623278762),(1698,1531292598890307604),(1699,1711436583985127484),(1700,1139513522209980564),(1701,229254751510547),(1702,11363464596172608692259),(1703,229254751494163),(1704,1035932928931324066),(1705,1148548761762881719),(1706,12819243180),(1707,1148547112294277310),(1708,1531292599292960836),(1709,1540284404982276118),(1710,1720444882751512638),(1711,1540300897656692758),(1712,8560194582591139020881),(1713,1720444883825385534),(1714,1720444882751307807),(1715,104465886920727),(1716,1540284404982276166),(1717,12618036870511374032969),(1718,3136275286093304504345),(1719,1720444883825287255),(1720,117658147291287),(1721,8781695141206379913362),(1722,2804202359321729925138),(1723,188022327468054),(1724,9187325324954648723604),(1725,1148547113099509926),(1726,102266259726501),(1727,851282594758877330),(1728,12685025454),(1729,981897982089142466),(1730,8120975410),(1731,8121049138),(1732,1720444884026613847),(1733,130305551278274),(1734,1540282755446251587),(1735,954864288220348568),(1736,98967321829435),(1737,7896035226495579521170),(1738,130306960498860),(1739,14698168466),(1740,1794210),(1741,70125372288515545213763736),(1742,136901614280841),(1743,14316384837782664077356),(1744,1121523315305259177),(1745,112162871140533),(1746,918837140670292132),(1747,1062978718233223331),(1748,954870333856481429),(1749,8486331036854419472534),(1750,75264155603631956639121576),(1751,1139515171880214698),(1752,23576045938032805247467550),(1753,534854781291855223646099546248),(1754,127558852591655),(1755,1711436585058967637),(1756,1711436585126027349),(1757,68726054158404),(1758,1711436585126027341),(1759,208915598680141),(1760,195721459228708),(1761,66527030706212),(1762,1049443179064270998),(1763,7822248249101095469207),(1764,8121049124),(1765,71939757146614470372851874),(1766,202317388046415),(1767,210015244181551),(1768,628930063954438724548272832666),(1769,1121523865061089433),(1770,1711436583582212125),(1771,14094852773211955453983),(1772,579412160225387115235736060067),(1773,231453506592790),(1774,213312571277340),(1775,94569275646117),(1776,1878102211830980715),(1777,6641602579141110317219),(1778,1121515616979050646),(1779,4685968447312394436646),(1780,207265190436932),(1781,90717830348898),(1782,1720571878760570927),(1783,195720317820963),(1784,136351657132089),(1785,11437233557519181594646),(1786,7822248249101296885912),(1787,954862087989067925),(1788,855785096552456355),(1789,229254349103172),(1790,959370086870974617),(1791,1071986469458370723),(1792,1139540462862295221),(1793,11476992165),(1794,1711436585125765173),(1795,959366237774971033),(1796,37782916625420250870333460),(1797,569516497928940579173858312344),(1798,968374537346662553),(1799,1148520721666203814),(1800,119860593524939),(1801,11437553315291949621286),(1802,1540284404713775174),(1803,1148549312122568862),(1804,9408915964909225173166),(1805,70124745022643199228035208),(1806,70125667485961969869537416),(1807,5050889501158213557734320394002586),(1808,855785096552505513),(1809,195720318345284),(1810,8707921675710759395486),(1811,860289795624386711),(1812,837761893560393765),(1813,563009333626634290),(1814,563003836001329202),(1815,563006584780398642),(1816,1035951073825628210),(1817,13135135721761327120452),(1818,140203773452446),(1819,4685968444563615367218),(1820,1071984270166646959),(1821,70126220762172394527023240),(1822,896326019355865019238262333538),(1823,11437553315291882373142),(1824,102266662355071),(1825,544989434941472823),(1826,614085967338297850455674658953),(1827,1657385143260422223),(1828,66527634612279),(1829,8080592741425252499626),(1830,1148544913472209071),(1831,963877533245440151),(1832,1148548761964175519),(1833,860289794953273506),(1834,8634085149369223168093),(1835,572013783833624614),(1836,1135028614817333420),(1837,1135028614817333413),(1838,968373986047230103),(1839,14057472925446804701252),(1840,977384485380456601),(1841,1067456477927940244),(1842,7859141737248313286809),(1843,9408884439712907468966),(1844,13208364209366475874383),(1845,4021732515179359797276),(1846,626463553862685261213461602450),(1847,1148544912465576102),(1848,8781708628914578210979),(1849,264946674347497482404600463388),(1850,139101912670395),(1851,959370086870974621),(1852,65893504672012992762839186),(1853,1139510223138218132),(1854,65289669010057028514939032),(1855,8080637775772392956056),(1856,1121513418693992617),(1857,1071985917487956135),(1858,959378882359926933),(1859,4464548965035050205204),(1860,1040432681274646678),(1861,1148519072331587750),(1862,1148544910922014895),(1863,963885232645791938),(1864,1878069771338784859),(1865,92370051023005),(1866,524942193923181557990164701330),(1867,855784546259722390),(1868,1148547112495603902),(1869,8560118008201522495624),(1870,995412076083191954),(1871,77077544364569200577241246),(1872,1040435979809628329),(1873,1040449724174753942),(1874,91270404202533),(1875,16040845503),(1876,1040432130579177622),(1877,9408915964910835785879),(1878,113262516986039),(1879,8523364145387923792055),(1880,9408663729243554046105),(1881,1148518521434792083),(1882,7010591510958125162646),(1883,1148531167496429742),(1884,855784546259771542),(1885,616564567795124159898008715410),(1886,70125519893996081396629640),(1887,860287595661549730),(1888,563008783401001028),(1889,15238762559019636187170),(1890,69823066983575850637877406),(1891,68727597711396),(1892,13208440770560141221967),(1893,14131340996222555324484),(1894,8486511197879192567903),(1895,123153691680853),(1896,1711491017931202668),(1897,1612417324895879368),(1898,11437260579666835972134),(1899,206720401080441),(1900,1139540462862434491),(1901,38387453520383135225143337),(1902,103371643980144688172294198),(1903,1040435979876753583),(1904,15704498285),(1905,3473656),(1906,64080005230591513344573586),(1907,1144045712428351647),(1908,230905965428798),(1909,123710025195694),(1910,1058450378587398298),(1911,9408830389920309264538),(1912,1053968770869780564),(1913,9335029894578506596505),(1914,534854176828936405283429826696),(1915,779216205366214819),(1916,1148549312391266462),(1917,1062978718233108643),(1918,16913350765),(1919,1612347497383387177),(1920,139651869827258),(1921,129758144225455),(1922,990912328102305951),(1923,14094348423388057296958),(1924,12214296627),(1925,846776247090618516),(1926,1144045712696926382),(1927,15436079229),(1928,64685132263725575039074459),(1929,959373385405841557),(1930,932350138709885086),(1931,579425459885282027936460808244),(1932,5050864751123136243077158024700050),(1933,76775940094462099585171550),(1934,589327166737026156099416948934),(1935,1616862092395864126),(1936,8633648252375605690460),(1937,918837140468826260),(1938,2924897),(1939,62266837902638546922160274),(1940,1117021364676165700),(1941,1071985367463542883),(1942,1148549312391004318),(1943,824258248618221716),(1944,103371644043178590817992759),(1945,824258248953856148),(1946,113262516879511),(1947,628944875251336105736652783783),(1948,628944875251336105737189810349),(1949,1062978718233223341),(1950,58827563507753),(1951,8634040066642430140511),(1952,1585377026507522140),(1953,128658296529007),(1954,208922913775708),(1955,7822239234750920949799),(1956,1040435979809579158),(1957,1540287703718486083),(1958,7822239212209657339963),(1959,62266837902639098355761298),(1960,8228211731660604350630),(1961,106663500767381),(1962,1144037463138140328),(1963,846777347407683748),(1964,16913318015),(1965,846777897163530409),(1966,1008922878185996369),(1967,995415926924337325),(1968,9298194964216057405525),(1969,37389000053846589168923956400073441426),(1970,226511610380409),(1971,255041944849050336551080542231),(1972,71939609590682877617750162),(1973,229254751543351),(1974,990912328102043799),(1975,9298167936026860560442),(1976,139650191056955),(1977,14020579464784290562140),(1978,927842140230459543),(1979,102266662002749),(1980,1711470125062791260),(1981,75263454537274165730443410),(1982,139650460450984),(1983,9298194964223439454301),(1984,138544975421525),(1985,138553498247253),(1986,103371644043164846922670102),(1987,1917027),(1988,1135011022027137180),(1989,164381417816082),(1990,233653402394662),(1991,1720503715952058430),(1992,586854611204517890820402536602),(1993,14093884489945751994399),(1994,1612349146650951747),(1995,1747465381138309164),(1996,3137899),(1997,70730462473201304254800026),(1998,1720477324451766382),(1999,1603350194001715241),(2000,126044536783329894592847909),(2001,10805797016),(2002,344404473754878308753880780420689746403449),(2003,27203708975719463118012444),(2004,71335294317890093301997764),(2005,584378731015118026148848926885),(2006,14227677253),(2007,1884259),(2008,227055728287797),(2009,12544168813477774123045),(2010,14295515282),(2011,270910706263686874688216748756871326630675633920114722),(2012,8265105225301822791752),(2013,1008908583192756275),(2014,8781708631663558746258),(2015,4464494909192990515237),(2016,954852741670437013),(2017,71335220530913798463791306),(2018,846779546028302490),(2019,824258248618221589),(2020,8458074322377180986135917755793445),(2021,1135024762365206614),(2022,1135023662853578836),(2023,208924121595996),(2024,1058448727910678691),(2025,17047716070),(2026,76473229051235223052034201),(2027,584378731236627594714002563268),(2028,626468692867500947237793865884),(2031,76472675594879163495383229)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2451806,get4 s2451806 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2451806 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x392c7c882731dd5 0xd8c01580ed19f6 0x3bae2bd802d197e 0x3c2a8865d02f9) (w 0xb0c0f98071022a 0xb465f8363057a 0x3c6c2cd81f389a6 0x24aa32ec3631eae)) (q (w 0x19740bf8f1b93f6 0xb465f866b1dd6 0x21dc528857b1fb2 0x18fc7e98fa50db6) (w 0x26da32ec4cd0c82 0x3e74772800901ea 0xe44589817f1eae 0x21d450b87030cd6))) (q (q (w 0x3bae7a18b9d0db6 0xd6c7ce82ff1cfd 0x285c32e8f431dd6 0x19047d286db10ea) (w 0x3f4c2bd84cd0c7e 0x285c7ce465d898e 0x19743934eeb90ea 0x37ae5ce8dea8cbb)) (q (w 0x1b7232ec65d125d 0x15ec3934eeb9dd6 0xc147754f919fa6 0x2d1452d4eeb85d2) (w 0x1b3425285fb0d3e 0x21f4528886313b6 0x6c36d869f10ee 0x18fc2938a5b8c82)))) (q (q (q (w 0x3e96335892b168b 0x3f667c88fd30e06 0x24ac7edc5fb1625 0x296e52d863e9fbb) (w 0x3e727eccfd90e4d 0x29cc0d181ff060a 0x21f443a89db142e 0x1b6c34f8249049a)) (q (w 0x47c77580d28493 0x1a7c124836502be 0x3c47eb8e751256 0x190400d865d1fa6) (w 0x18fc2938fd91f22 0x57e49787271f4a 0x24ac0af8d271689 0xd960de81fe8493))) (q (q (w 0x296c28a8b4b1249 0x3d0c494892d0cda 0x24ac124863f02be 0x26c453c415f925e) (w 0x296e62d8c7a8493 0x204c099889b0e1d 0x12c3bf8cdf01ca 0x6443e387370122)) (q (w 0x17ec52d8a5113f6 0x2b62025c3c30516 0x248a072c923143e 0x39446e4135826a) (w 0x21dc2bf85531156 0x57c32e8fd30db6 0x1dfe17d88aa81cb 0x2374485828d0269))))) (q (q (q (q (w 0x1c0c1a18e751156 0x3f5c3934135898e 0x57c07880e5026a 0x3c631f8fd30cba) (w 0x4d64558b331245 0x3c4f4c20b13d1 0x134c26a89f314e6 0x21dc43e885113b6)) (q (w 0x19b458986db02fe 0x1dfc36e4b4591d6 0x1dc46978f8e8eff 0xacc4918ae50776) (w 0x29cc45582fb1a9a 0x29544ed8a1714f2 0x21dc43e8875143e 0x2d1438183430efe))) (q (q (w 0x30e2159cf43098e 0x21a466e839b0522 0x11fc0c4885118aa 0x20f4529887708b6) (w 0x19b436e8ce7137a 0x23a445b897905f6 0x2e747a180e50566 0x19747e9853301e2)) (q (w 0x1fdc32640e582be 0x358c2d58cdd02e6 0x31543678a790ee2 0x218c4ed8a170ce6) (w 0x21d452888511bf6 0x238436d887710fa 0x4d47a188e711d6 0x116c23e809881e3)))) (q (q (q (w 0x388c3668a790322 0x294443189db13f6 0x26634f887710fa 0xf7c0da80630095) (w 0x1e4c39985ad078a 0xe6461087e10fd2 0x12a401487550ea2 0x29cc0c4819104ae)) (q (w 0x1b3c36687b114f2 0x218c4ed89fb1c46 0x21dc43e809914a2 0x237436d804b8d3e) (w 0x76429989ad01fe 0x3f4c32e80e50cd6 0x4d6320863f07fa 0x2002159c5fb1689))) (q (q (w 0x95c23e84b30f56 0x1b3c3668a7914e6 0x218c4ed8023004a 0x1b6c04cc87d0132) (w 0xacc33581d90bca 0xff407281351e86 0x11fe31f865d0c82 0x15ac2f38bd7129d)) (q (w 0x218c50b86cd01e2 0x21f443a804b0132 0x131c36d8f4303b2 0x4d47a182b308fe) (w 0x57c072866b0a66 0x190431f83fd0cba 0x1832025c92f1256 0x2662fd89fb0f8e)))))) (q (q (q (q (q (w 0x262072cc4507bd 0x12c49940f19a9e 0x4d603187c68097 0x1b3a0afcc4909e5) (w 0x218c3518bcd04ae 0x294407842b393b6 0x3c62fd86db10ee 0x1bca23fc4450cc1)) (q (w 0x16ae48583498692 0x24c231fc877146a 0xe147de464d8692 0x248c6db89288cbb) (w 0x24c43bfcf451caa 0x131c36d8877146a 0x251c5bb89348f27 0x39544c147ab929a))) (q (q (w 0x18841658aba8f63 0x246466389028597 0x11dc58d48018db6 0x219c4834ae5805a) (w 0x51c38c4867923a 0x2d167bf8a86923b 0x1b3a5a5c23b06a5 0x18433f8b13046a)) (q (w 0x117c7e4892297af 0x19ec5228e231c0a 0x29442fd8a871216 0x342610c877146a) (w 0xd9a61cc1410296 0x3712622c9c70486 0x24aa624c03b013a 0x24c426386db1842)))) (q (q (q (w 0xf741ed89de9843 0x31ee225885898b7 0x206a5ebcbd71345 0x180c53e4cc78896) (w 0x34be2978e7c94fb 0x353632c80e90aa1 0x1b12605c6b91815 0x1b126a7c037006a)) (q (w 0x319c2fa85510936 0x371618080aa9ac7 0x272c380819b1ead 0x245c2fd899c9bf7) (w 0x23a40c989fa9c0b 0x272c2a2881a9cab 0x88412182269cfb 0x3bae38186631816))) (q (q (w 0x3c649180f111b9 0x24aa7bfc5fb11d1 0x19ac4d680ff01e2 0xe241c58eeb01e3) (w 0x117c2314eeb9cfa 0x198c1a18d1c88c7 0x37c470280f10e06 0x1f141b58eeb1746)) (q (w 0x3c673e86db10ee 0x7ca23fc47f197d 0x11fc4d6800f032e 0x135438c8e7d01e2) (w 0x12c61084c709a6 0x236456c88a681e3 0x3bec007447f91f2 0x134c4e585450d16))))) (q (q (q (q (w 0x197c0fd4d1d89aa 0x1c545db803b001e 0x7ee35d86b90e06 0x154407487151e21) (w 0x1ae40fd89ad0cb2 0x68c1b7892a81d3 0x3dfc42e817f02fa 0xd0c5db865f10d2)) (q (w 0x1b6c43b8a550d2a 0x35344d641fb9746 0xec00781fb0e06 0x135426980e91be2) (w 0x1ae435d84cd1a3a 0x3a60258c2101e2 0x133417f8c491cfd 0x6cc6a58adc83f7))) (q (q (w 0x2f3430d812702d2 0xec488800f11e6 0x197e34a891718ba 0x3541058f091571) (w 0xd0c22285510cce 0x7cc4d68ee5197e 0x7ec32f800f032e 0x276c68e80e90e2a)) (q (w 0x135436d887710fa 0x308426984c7099a 0x12c07886bb0d72 0x30c46e440e98c82) (w 0x243c48c88db01e3 0x7ee1c5871883e7 0x315232fcb9d1001 0x1c62400c8eb17e2)))) (q (q (q (w 0x3c4496485d8712 0xdc78a40f19246 0x3dc1c887029233 0x3de0fd80571afe) (w 0x1b6c43b8a1f01e1 0x3954761878881e3 0xeec6e4866d02d6 0x3c447488e1179a)) (q (w 0x21d45ce890b125a 0x21f44ed887714a2 0x315449640f18db6 0x3ec45f841fb90a2) (w 0x21d45ce81f301e2 0x3ca436d8877143e 0x66c1b08ee481e3 0x272c2c1822d01e2))) (q (q (w 0x3ec2078c1d90aa6 0x200436d8875173a 0x3dc4858551085e 0x3de36d887710a2) (w 0x3dc5d18df11339 0x6f46ec40f7973a 0x217400782ff032e 0x27cc0cb89e883e7)) (q (w 0x24046cc8697042e 0x242c32f88690526 0x134c5ce80f703e6 0x21f44ed887710a2) (w 0x131c26a80f10db6 0x37240de8ea481ef 0x2144496800f13e6 0x21a20f9c6db10ee))))))) (q (q (q (q (q (q (w 0x21dc5ce81f31746 0x65c6b141f38db6 0x1a546a781f31b32 0x131c26980f101ee) (w 0x3a4610804b09aa 0x126c22840e98c82 0x3a6074892e81e3 0x4d207bc5691c55)) (q (w 0x1a2c77d406b80d6 0x24b209ac9cb0a8a 0x10f458d41f393de 0x151601b802d0af2) (w 0x197e4a786a912a9 0x3a354cf4d121d 0x5fc53f478982ee 0xf0415f82bd00b2))) (q (q (w 0x15f62be80829003 0x1e41878523027d 0x27a60bf8af2827f 0x201c53fca4509be) (w 0x15a4543888d107e 0x3a418189231252 0x2bce7848e309573 0x382a55cc90b1572)) (q (w 0x1ff47a78177013a 0x2fc61818ba51476 0xe4a55ccab91261 0x1ff40a58c219e06) (w 0x24ca624cf37140a 0x353638f8c5d895a 0x2ae64988ab901d2 0x25546b1c3c11289)))) (q (q (q (w 0xdac78f82169aff 0x37665028a3b0346 0x38167a186971309 0x1a4a55cc4c71571) (w 0x3174498447788ee 0x395601b8ee698bb 0x237273fc2eb1071 0x17ec3b28ea5851a)) (q (w 0x242c33d8349111a 0x2ae64958ab91262 0xafc0bb80751b25 0x1a244d686ff04b2) (w 0x13542698c49001e 0x30542d38eda9893 0x249447a88c518ee 0x242c4948c159266))) (q (q (w 0x1b9c3908c491db7 0x31260748ab9099a 0x376444d80851bb5 0x249449686af110a) (w 0x337c4b846af9266 0x1334357488592ba 0x31240748ab90e42 0x312612782bc8d5f)) (q (w 0x1abc39084cd1db5 0x2c6a357c0e91572 0x212c5bb4ddb9e0a 0x248449289291097) (w 0x3ea465f4edb8d3e 0x3b9e3908eda9dcb 0xd8c51d84451bb5 0x1fac4008085144a))))) (q (q (q (q (w 0x25dc1e083d90962 0x1c844b1894512aa 0xc3431e8ee70bf6 0x133455c80e91bf6) (w 0x1cd44bb47eb8d5e 0x3b6c400c94512aa 0x38145ce87690cda 0x2ae426687eb0e42)) (q (w 0x1da607486af0c7a 0xf043f682930ec9 0x316c27947eb8fde 0x1fac7dc893711ee) (w 0x2cd43d5861b0c3a 0x17ec5e1889b1026 0x212c48a461b8d3e 0x1a7c30d8911121a))) (q (q (w 0x1da4495461b9266 0x1abe357892a8ed3 0x17c402c80111919 0x13842048f3119be) (w 0x201c3f78813106e 0x12c4536889b113e 0x256c76683710782 0x25fc4b78901127a)) (q (w 0x133430d8917129a 0x1da4357863d061a 0x4655c80e90e42 0x3d52204c80b09b9) (w 0x440748ab90e42 0x24347dc8a5a8d5f 0xf0425884048ed3 0x25144aa8977051a)))) (q (q (q (w 0x3b6c48f88f112c6 0x18f4008892b0bf6 0x1c8426680e90d5e 0x36aa008c0e91572) (w 0x9ec79640a5814a 0x19b447544058716 0x1eae1f288c48d5f 0x1022375c6eb0849)) (q (w 0x1c6c00847eb8782 0x4626380e91572 0x3de2074c5fb0fd5 0x2e0c45547eb957a) (w 0x1fb644688071242 0x1bb2425c9d9057d 0x29b628b89d98622 0x2ae6027811500fd))) (q (q (w 0x134c6c98789175d 0x2b2c4964b8389aa 0x14ac3764acb9242 0x25bc256897698b7) (w 0x15a43f54c8d92ea 0x291415484de8fd7 0x20fc3f58ea511b6 0x15a47bc888d100e)) (q (w 0x24a449585fb1246 0x201c41f8a7f0fd7 0x248c2b48a87111a 0x242a53fc9291256) (w 0x1fac53f830315e6 0x20e446447eb9262 0xbb44554a7f91c2 0x35b617b8d6c9bf7)))))) (q (q (q (q (q (w 0x38161e884a50845 0x1faa752cfcd12a9 0x1fae498892b1a9a 0x374a773c9190e31) (w 0x3ec44854eeb8a52 0x1c6c3f54efb91ba 0x1cd633687349e23 0x248278ac5170dd9)) (q (w 0x3c7e494892d0e6a 0x2402794c3031705 0x337c4944f2d9e62 0xf446b04f37811a) (w 0x3d3678889329ac3 0x296a62dc30f18b5 0x296e49489250b4e 0x242c34f85fb11ba))) (q (q (w 0x23d27a7cf4d1256 0x226c40988ab1e6e 0x3cde492869f1786 0x240444d88131e61) (w 0x3dc479b8f071d9a 0x3d347888f291216 0x447a78c5b1e9e 0x316c76d892a98b7)) (q (w 0x1fac39084cd1e9a 0x316e4ce892e8fd7 0x1d7c27885a50875 0x1a844d1443b8f5a) (w 0x1a8c0d7861c8ebf 0x1cac2d48f4a835f 0x2d8a667c74d199e 0x2d8e1468569157a)))) (q (q (q (w 0x1d344d181af0e55 0x9446ca4ecd9382 0xea61d48d829b2b 0x3372281c5031105) (w 0xe4224488388ae 0x121622b84848893 0x197266ec4ed14b1 0xa34704465d8d76)) (q (w 0x2c862aa8b209b07 0x39c20d7c607035d 0x51420b4e09844a 0x39b673680fa882f) (w 0x3d8a5dac52b1769 0xa4469f4e71980a 0x29600480a49a7f 0x39b25c1c4cd1705))) (q (q (w 0x33f46cf4e6d8012 0x19fc0c889fa9b3f 0x270464f8cf09db7 0x2e62788cc411db6) (w 0x2d8c4944f2987b6 0x3a5a7a5c90b1246 0x2627a6c03b174a 0x1a5c4a74f4f99de)) (q (w 0x3e3e38d89309ec7 0x1a7c52d4f4b9e96 0x50c5f24a5b9266 0x18f424985e3029a) (w 0x296a0a1c52b0036 0x3ebc495890b1e96 0x221c33d834894b7 0xa3414f89311576))))) (q (q (q (q (w 0x242c52d87210693 0x3ad252dc92f1f5e 0x19cc21b4f4b860a 0x2bcc4984f9198aa) (w 0xe246878d9895e7 0x174c46e83030076 0x2bce57987eb0baa 0x2bca687c9df042d)) (q (w 0x3cdc4994af38e36 0x1fac579861b0286 0x2bcc60a414394b6 0x23d20a1c14314b6) (w 0x24a230dc8c51dfe 0x321449941438286 0x13cc409889b182b 0x237451d80850b36))) (q (q (w 0x2bcc3f585df1766 0x242c52d8143124a 0x201c26f41439256 0x50e0a1892e8fd7) (w 0x824102826b03ad 0x9ae1498c4e83af 0x241a579c0931ecd 0xa2c7154907895a)) (q (w 0x313e03582ac9767 0x1c241b586951845 0x387c1734eff8e1a 0x166423b4e1f85c2) (w 0x2af61458abc88ef 0x20fc4038d210131 0xa4433d8ed1111a 0x24ac49189291c62)))) (q (q (q (w 0x27d46cc4e319262 0x3d9e22586b91e6f 0x88c32e844d0cd1 0x18f44ec465d8d76) (w 0x36627d2c52b13b3 0x34d27dec0f31dda 0x3ef232ec65d01ea 0x237269ac03b070e)) (q (w 0x2a4a718c71b1c62 0x2a4e34b84b116ba 0x2d765288a1f1e21 0x23d27e4c3d91701) (w 0x2144ef81a3162a 0x204c59a8cdf14e6 0x55e0ab85ec9f9b 0xf6c1ee8fcd1691))) (q (q (w 0x31dc2d385fb16d6 0x24ac4948e311266 0x23c3994fcd924a 0x6ac0d387511346) (w 0x1947888d2119be 0x201c4098b351db6 0x2dac1ed83dd107e 0x23145a485a70bf6)) (q (w 0x24a463b85a71f9a 0x38c449589251266 0x7b2032c8dd1246 0x1d1c3a680170316) (w 0x62e1ed8f94802f 0xcf20d3c9e10451 0x2a4c49041ab8a92 0x250c5498982867b)))))))) (q (q (q (q (q (q (q (w 0x3dec79c8faa8a93 0x31e419f80ed135a 0x894004835b1b5e 0x38c6752894c9693) (w 0x1946cc8b490e49 0x34d25a4c6d90286 0x2d247b38ea58cba 0x1c3a5a4c6d90286)) (q (w 0x3212788c5a71e86 0x221c50b89330b4e 0x38c449885690de2 0x3c42646cefd191a) (w 0x5e46d7836b1612 0x19ac1c88f7b02fe 0x2d240048b9d1c02 0x1b640a1835b1252))) (q (q (w 0x3dea584cd9900ca 0x242c189cb0332 0x3c4458489329e23 0x1b640a1806506b6) (w 0x2c265a48c8d1b32 0x1b3a2a4cacb0a91 0x218c5228bcd0402 0x2234447883f166a)) (q (w 0x24b2100c9310df6 0x18f410086fb8d2e 0x3e0c495830d0a92 0x2c2438d8efd0686) (w 0x8ba100c0651692 0xa5c14a83bb1f16 0x38ac6dd89ed1796 0x21cc4b888ff12ea)))) (q (q (q (w 0xc6c1a18f830402 0x2c2438d8efd173a 0x8065a486d90286 0x8042a4c3831bf1) (w 0xc344918d9918f2 0x2c2403286d90286 0x20547c687b08403 0x27447b084f313a2)) (q (w 0x16413c8d530b36 0x2d2438d882503a2 0xc0c70781a30402 0x2c241c18a3b010a) (w 0x274603286d90286 0x354c37684951f85 0x174c21e8547017a 0x2fc41a08da51c16))) (q (q (w 0x340bd817705b6 0x383c51d89d10012 0x1c6c34683030706 0x1b640a180651612) (w 0x186a032c2011692 0x24b4567888d166a 0x24ac49489311f02 0x8045a48b090e36)) (q (w 0x281a032c92300ca 0x34c205ec437090a 0x1d9426e8297052a 0x1944924201900e) (w 0xb6e1b58de680cb 0x3cea242c80b15b1 0x28455b41ab8356 0x202e12883688db3))))) (q (q (q (q (w 0x6824e8c26f040d 0x9340d04a07849e 0x1962668064956f 0x39d2565c66d1205) (w 0x3882584c70308f2 0x1bfc71e4b4986fe 0x1cf44964bcb8cd6 0x2284496473d9256)) (q (w 0xc1c6214bf19242 0x24ec0718970991b 0x2d165a2897c9a63 0x3c526f3c63d14d9) (w 0x3d1c72b4e21861e 0x11b425f46a98d52 0x1ec2236c42b0852 0x12fe37a86f30ce2))) (q (q (w 0x250a71ec0a70075 0x3c4647788d51ada 0x17a279cc953117a 0x22ac46288dd0516) (w 0x17a649488f51242 0x25f279dcfc5067d 0x2ce460b4ce399c6 0x3d1e2898c429e87)) (q (w 0x1a4a32fc65f1299 0x23ba7c0c02d0056 0x3e0e47488f1095a 0x3e2e2fc84651f35) (w 0x241e48489071201 0x17e27c6cb8d1241 0x50401b8f0502b6 0x3e56704833e82b7)))) (q (q (q (w 0x30160798f8b1809 0x256a7c5c4ad116d 0x7ac1a74f9b9f96 0x135410f8d9683d7) (w 0x80c0768f88869f 0x9d458f83410672 0xd027e1c0350072 0x2344554fc5869e)) (q (w 0x3f361818b829f97 0x1c327ebcc231b2d 0x3f661a18bdf97be 0x3f864958ad31249) (w 0x3b407a8e031ef5 0x154207ac33b0672 0x368c1998d9508d6 0x249445d88f49fc7))) (q (q (w 0x3f9e25c85f89fcb 0x24ca7f4c28b11b9 0x204c7f24feb9e1e 0x3fbe3908fd29fdb) (w 0x5046024ff180ca 0x180c3284c058b86 0x3e2e7c588bc9fe7 0x30227fac3071691)) (q (w 0x192604c63d0622 0x18c2032cff10e3e 0x272a7f8c62f093e 0x125c3164ff79ebe) (w 0x27c40074ff98936 0x2c7c3164ffb87ee 0x134c7fd4ffd8c62 0x2e0449f4fff89aa)))))) (q (q (q (q (q (w 0x24b42fe8f1ea003 0x1a54801c9231e3f 0x3ffe7ff8064a00b 0x1c0a803c307178d) (w 0x1d042a850098d16 0x33ec34484450e06 0x1bb420982068e83 0x22ac2d386c299f7)) (q (w 0x24a449988dd11ea 0xd0c361c923124a 0x9bc76283391812 0x18bc3638035069e) (w 0x1d04269800f037e 0x401c7ff863909aa 0x8740d54c0980ca 0x39d44e58583135a))) (q (q (w 0x3fdc60441ab8b02 0x30262f489228b07 0x18d47b4817b0915 0x2c246d78a068917) (w 0x3f141a785f50a9e 0xf2c007848b0d8e 0x160c26084d307ee 0x3b16032874109aa)) (q (w 0x18bc0e4817b0b2d 0xd746d781a08b2f 0x1b1c1a785f50672 0x18dc269800f0b2e) (w 0x19426a87411d8a 0x17f440045838b06 0x336c4bb45f5930a 0x200634c894e8e83)))) (q (q (q (w 0x30222c1cff70b05 0x3da24bbc6e50196 0x345c6114cdb9a2e 0x18b413c86c69a2f) (w 0x160c3924ec58c62 0x135435a8fd68b07 0x3f5c802862c9faf 0x3c627ffc0650b06)) (q (w 0x2c445e082df0936 0x32c3614f198396 0x58c041c0830dca 0x18d45f3834306be) (w 0x2bc7ff89f10042 0x1354032800f1e32 0x25da361c583006e 0x15440768beb02c6))) (q (q (w 0x27c401086c30936 0x3c78c80af1ffe 0x160c01b84d500ca 0x1b0c1ad80f48d87) (w 0x1354007806513e2 0xe4466190028d87 0xa2c47a49779266 0x402e63c80f49fff)) (q (w 0x3a3c24b89771611 0x160c7eb83cb0d86 0x331449f46c380ca 0x17f4305894f12ef) (w 0x223472f883f0eca 0x400c672828b1da2 0x1944f88f1911ea 0x33965748a2f1dfa))))) (q (q (q (q (w 0x397c46b8fad1f71 0x6ec44381bf142e 0xce41a18f89097e 0x154407680310432) (w 0x3394747849708f2 0x134c1e584d5001e 0x2ba4517868d1dfa 0x339603285831fae)) (q (w 0x1b343a086991e7d 0x12944318a1711ae 0x10f423c888f110e 0x3d41a18da3097e) (w 0x1a3477e806513e2 0x402a25fcae9145e 0x3a3c24b84791b46 0x1b0c3468ce5097e))) (q (q (w 0x3f5c269800f0796 0x12fe2c1806509aa 0x6ae60381ab08ed 0x3ee45c68d2b129d) (w 0x151c1a0820b11ae 0x223c4438855142e 0x3bf45748a2f0de2 0x12fc2a981ab1fee)) (q (w 0x275a0d5c58300ca 0x23d449685fd1fd2 0x268449844bf9a4e 0x380449689231252) (w 0xecc1e68475097e 0x3c78c89f11b5a 0x1ad41f684d509a6 0x6ac31b8a9f092a)))) (q (q (q (w 0x160c0328039006e 0x27c455f8dac879b 0x12541e68d99001a 0x6ac31b83ed153e) (w 0x160c01c803700ca 0x2c1449f41ab899a 0x25c21e6c9371276 0x59c0a844bfa002)) (q (w 0x3b44d64583815a 0x4d41128703067e 0x3e6438546c39802 0x24b42fe86990c9e) (w 0x154421789331a4e 0x5ec19f8e750b02 0x6ac6cc86c306d6 0x268613d86c68e83))) (q (q (w 0x18bc52f80f30e81 0x1946cc86c31342 0xd6c04147418356 0x5ec19f834306be) (w 0x18d4079814b0282 0x18dc01083f71ed2 0x1b0c4d087410c72 0x36640068ead099a)) (q (w 0x20e0d5806509aa 0x3ff452f89f70c5d 0x275e05c89328e83 0xcfa041c0830e49) (w 0x272c73a89f78432 0x125c58845818b02 0x16042a84abf8936 0x183c2fe88848b03))))))) (q (q (q (q (q (q (w 0x1c2c44d883f1026 0x78c44245f58bea 0x1cb20f1c699097e 0x25144c283c10bfa) (w 0x128c1e8892303c6 0x11c402c85f50d2a 0x364c348808501a6 0x1b9c335824f05c6)) (q (w 0x5f4381817f0dca 0xcdc199854702c6 0x8455f858101da 0x72c7f886390c6e) (w 0xe401b836b072a 0x1b0c26680090106 0x78e0d58d9900ca 0xf322fac6b513e9))) (q (q (w 0x201c50b84dd0782 0x3b3c378888d110e 0x3bf45748923145e 0x3fc431b84cd0bea) (w 0x1941ca81cb157e 0x20c01c80370356 0x17d2041c1e31b32 0xb460741ab8896)) (q (w 0xf366088b9f03c7 0x345a2fac3b506a5 0x3cc7ca46c39f7a 0x1cb611286c30e82) (w 0x17be49985ef0e15 0x15f406548859e72 0x84442852902b6 0x52c1b580651ff6)))) (q (q (q (w 0x17bc498415b8282 0xd0c396869506d6 0x8943a080f3067e 0x20c3908d990d86) (w 0xd5c7d5457d80ca 0x189c0ad817d1fc6 0xcfc1a18e090d2a 0x894006800901e6)) (q (w 0x18dc31c87210d86 0x20c6cc857d099a 0x13341fb8cdb00ca 0x24006857d0c6e) (w 0x235a0adc0651b32 0x1a6449f457d8e0e 0x1cb66e089768d87 0x2216446883f1246))) (q (q (w 0x307c4d081f91f85 0x6fc06c86c704de 0x9be660893283f3 0x165c1b589310bde) (w 0x2adc19880350d8e 0x10b20fcc34303f2 0x12ec1988e711736 0xd6415a8d9d0af2)) (q (w 0x2439081f91b46 0x3b141fb85250dda 0x13346cc800d02b6 0xce20fcc0650106) (w 0x5e431782b59342 0x5ec317497782ee 0xd407986c7067e 0x1940fc89770662))))) (q (q (q (q (w 0x1bca0fccd9902b6 0x3bf40bf8931110a 0x18dc041872102b6 0x22161a1806503f2) (w 0x17bc6608d631c65 0x3aec2bc8c0492ef 0x223441f89771b46 0xdac49189310de6)) (q (w 0xcc401a86c70916 0x18e40048343110a 0x56c04187211dfa 0x1940fc863707ee) (w 0x15e62668d99001a 0x5dc0bc82b50c69 0x1b1c5f4833e856b 0xad4198803501e6))) (q (q (w 0x7e431b83f70af2 0x3664006815b00ca 0x6ac6cc415b899a 0xad6385893283f3) (w 0x248a2bcc18f118d 0x31c00e488592ee 0x12e43768e1d0bf2 0x248a063c52507da)) (q (w 0x3e9c71949779f1a 0x248c0f985730ae2 0x223c42a888d107e 0x35fc71941f38de6) (w 0x22144bb81f30afa 0x223441f8369045a 0x24c43798887142e 0x368a0f9c3431dfa)))) (q (q (q (w 0x31c1e581f3096e 0x3b42a3847b0d1a 0x5ec1ca834117ce 0x3fc47fc81bf0396) (w 0xe401b87210a66 0x194041815b03f2 0x6ea063cd99001a 0xcfc1ca824d0396)) (q (w 0x48c2a382191ebe 0xd0407681f28247 0x6ee299817b17ce 0x3b42a784b70061) (w 0x7ce19c833b0432 0x154424b849b0c69 0x7cc55b817d066a 0x18e423d83950376))) (q (q (w 0x1a3400681f70c6e 0x48c39081f9018e 0x56c01b80391b32 0xb7a0ddc0650106) (w 0x3b2a0f9c1cb0dce 0x3304499870b1752 0x7cc1b589331246 0x18e40fc87210376)) (q (w 0x56c6cc80c70c6e 0x12da0ddc0650106 0x6644c64219887a 0xc0c2a882bd057e) (w 0x368c07a8395157e 0x1a3409181bb0432 0x1c84063863903ee 0x56c0fc8039006e)))))) (q (q (q (q (q (w 0x366400680650106 0x15340e58dd08107 0xe9c01c80371b32 0x18ba063c08300ca) (w 0xd0207ac27104ea 0xfdc60e4123834e 0xd043a0827b0c6e 0x253a0adc03b043e)) (q (w 0x314c24541a7897e 0x53c77686c70b2e 0x13342a6815b006a 0x31c26a8d99001a) (w 0x18b2041c08300ca 0x48a063c49d0942 0x1c7c041414f806a 0x1af41f8862c82b7))) (q (q (w 0x1d04726803a8377 0x20c032800f0376 0x7e62968b868377 0x3b45f581630195) (w 0x1544608833e8433 0x58c37480c8866b 0xcd40768beb0432 0x1c6c7fc815b03f2)) (q (w 0x6fc54f802102f6 0x18b41fa80af1fe2 0xec03280830d7a 0xccc7bd41f98376) (w 0x25dc498421981da 0x7e410c85510aa6 0x3fc40bb871b1ff2 0x20c35e8a9f0e32)))) (q (q (q (w 0x6ee0dd803b00ca 0x1cd20fcc3851c99 0x3b3c7c642198bfa 0xe9e79c8923066b) (w 0x58c0688ab9057e 0xcce01080ed0666 0xe9e0108ef5074d 0x24c42a98b010e59)) (q (w 0x124424b834308f2 0x66431a833f1c96 0x2ebc0bf817702f2 0x1940d580830d7a) (w 0x124608e81628917 0x1244068848b1245 0x13340578333074e 0x1b943738efd0d1a))) (q (q (w 0x1af40d5871b0e32 0x3664006803b03ee 0x6ec31c86370042 0x20c03281f909aa) (w 0x1afc2cb40af82b6 0x33ea0adc03b13ca 0x3fb444641ab861a 0xcce187876e8377)) (q (w 0x174c032815b1b31 0x30720adc083015e 0x3401d83f70d7e 0x18dc25bcd990917) (w 0x2bc2e885d302b6 0x18ba057c08300ca 0x72c71a8e0f0dce 0x20c03280af1b32))))) (q (q (q (q (w 0x3cc1c3814e815f 0x253c4f6895282b7 0x1ff42c183331e3e 0xf34105817b06b2) (w 0xcec1a084cd0686 0x1c6c34a84d502b6 0x3cc38c8bdb0e3e 0x2bc01b85d5070e)) (q (w 0x19a2057c0650106 0x3a54412415b8d6e 0x3fe41d68ffc879b 0xc1c4228bc68a8f) (w 0x1ad463d457d838a 0x1cb635b87cc8b2f 0x24ac494833d1249 0x147c524433d925a))) (q (q (w 0xe3452f8e1a8e6b 0x2c7c4e848859232 0x20fc52249778076 0x27466b882e6931b) (w 0x3d22517c8391189 0x17f45834ae98712 0x2c1e07985829603 0x3b9a5c3cf411251)) (q (w 0xfdc3164b9b8d7a 0x2fa61d6862c9753 0x24a45f5cafd1241 0x231473f88dc9803) (w 0x3016498890b11ea 0x261a607c18f11d9 0x3492338c9810ce2 0x3c24581bf0d7a)))) (q (q (q (w 0xcac4854447888e 0xd1c36d432b9262 0x1afc3e643478cda 0x25cc549897a8f9b) (w 0x19b44a0895f1302 0x276c76949419302 0x304636d8a9390fa 0x2a4c36f49419282)) (q (w 0x18fe31f86da9527 0x24fa629cde90db5 0x247266dc95d16ee 0x336c4bc491d9a9e) (w 0x339618082e099b7 0x256268bc6051e51 0x2bc44774d2596ee 0x19046cd4d2b91d6))) (q (q (w 0x117c22d85ea9ac7 0x32fc5128e6288b7 0x366e24188829b27 0x27861c380f313c1) (w 0x3ae21a7c34f1a85 0x360c4854d438712 0x37461c48e969b07 0x1c626f4c01b0405)) (q (w 0x8a44234e09870e 0x38ce0e28e669c37 0x2562698cd311295 0x392e4b7893b15a6) (w 0x174c2e885d5096d 0x3f1225bc5d11282 0x366c44b454d8a9a 0x3c9407146558caa))))))))) (q (q (q (q (q (q (q (q (w 0x1e1c46749419676 0x15326cdc97111ce 0x18ec6a0454d870a 0x37247d88e289a83) (w 0x2492714c8750bfa 0x18cc1e88e5f89e2 0x2a64714863b0386 0x70e49686db10ea)) (q (w 0x21a40428ae91745 0x23ac47185fd09e6 0x2a6443b86bf0386 0x17442cd86db10ea) (w 0x35020e1c54d096e 0xf945cc88d307a2 0xa344af86bf0bfa 0x70c4c088ed1236))) (q (q (w 0x12dc2e8859b0a9a 0xd1c4d784b28387 0x25bc4398a0f1f22 0xf9657583bb0ce6) (w 0x139410a869b0ca9 0x1d34047879d0fea 0x1ac1f28d210f8e 0x214450f84f109e6)) (q (w 0x21d454c887d13b6 0x19cc33a8aeb0636 0x1b6c43b8a510cda 0x2494272cdc90312) (w 0x1caa32acb9d1246 0x1d344e1808f0e8a 0x3b6c1ee8c4107b6 0x25e469084f109e6)))) (q (q (q (w 0x19544a7897112ba 0x2a6443b8a1f14a2 0x94c46e86db10ea 0x2440da82168cab) (w 0x327c3e389170f1e 0x30c44948d211f62 0x24940c48a9909e6 0x372457587870cea)) (q (w 0x21dc50f8a5110ea 0x248c36d887d13b6 0x195446e892d173a 0x131c2cd853304a6) (w 0x17440e184b707fa 0x277c1738904836b 0x13cc10b80850346 0xf6c1ee88111092))) (q (q (w 0x70e34b860316d6 0x242a0dac1b5125d 0x21457488f518da 0x21d454c887709e6) (w 0x24942a6859b0db6 0x12de497892d0ba2 0x245c4798a0f1a1d 0x1fec05e8a7c8cab)) (q (w 0xa4c14c80071202 0x214432a88690536 0x14bc00e8428817b 0xb846a183010c82) (w 0xeec2a680bd0712 0x19cc3368aeb0766 0x276c5288b9d0a66 0xf4443b8c1110fa))))) (q (q (q (q (w 0x248c279808509e2 0x21d454c859b036a 0x12dc26385d10db6 0x19fc0c38b12817b) (w 0x24c0488ecd15ba 0x2f4496418787b6 0x50a05ec5d1124a 0x2f426385d10a9a)) (q (w 0x18e43e640bd896e 0x12de1818e8c836b 0x15365d187ab11b9 0x38c4ea888f0c99) (w 0x1c6c4908efd1216 0x6d471c854c8c9b 0x6d635f864d0c6e 0x248447a83c11311))) (q (q (w 0x2cba326c4b71216 0x249447a88ab0bfa 0x166c32683331216 0x2bc65181b5096e) (w 0x2f426380650ba2 0x2a6472f40bd925a 0x3d847b941b590ea 0x37243c38b4a896f)) (q (w 0x36dc51a81c28c9b 0x261c4a8895f12e6 0x30746cc41c39302 0x1aec2cd84f107a2) (w 0x249405e88751532 0x195649786db0ba2 0x3a0dac1b50db5 0x3d4426a84d3038e)))) (q (q (q (w 0x50a3d5c3890ba2 0x174405e865d036a 0x2aea0dac4c70b36 0x2440498add0c0e) (w 0x23d449584f30526 0x94c48581b5124a 0x50c36d88751532 0x166c05e865d0ba2)) (q (w 0x197448541b5898e 0xf46cb47cd817a 0xba475a8c2890e7 0x1d240c08ccc920b) (w 0x231464e89c1199e 0x22c68988ab1e96 0x1e6452a82530256 0x2b4c43f883710fa))) (q (q (w 0x287c69084f107ba 0x2a64279808510ee 0x327a0c0c6db10ea 0x2b745998b3f030a) (w 0x21cc0c089a3172e 0xa340428dd1120a 0x237427884f307ba 0x1f3449489251256)) (q (w 0x6d416283890f56 0x21dc43a8a551532 0x50c129859b0db6 0x19742e884c70caa) (w 0x13ca0c0cca3017a 0x21f44ed8a0f030e 0x1b6c43a8a9909e2 0x6d631c872c830b)))))) (q (q (q (q (q (w 0x3e3232acf8f0301 0x20423a4cffd0c6e 0x1d241e884f10c12 0x24a447a85690526) (w 0x6040328ca31216 0x174c2ea80bd0cba 0x249432a84c70b36 0x1b9c74645d18ba2)) (q (w 0x19435d81cd0c5e 0x2f40c085d1098e 0x1a8c5e640bd939e 0x287c2fd8c41030e) (w 0x1b6c43e89db10ee 0xf741ed8093134e 0x13c42f681070122 0x2a6441b84df09e6))) (q (q (w 0x21dc43a887f143e 0x3cac43441818db6 0x1edc4d141879af6 0x33a42d485a50122) (w 0x2a640c383d109e2 0xa4c36d887710ea 0x24a4485892f11ea 0x7e435f838904ee)) (q (w 0x61e12980bd1c9a 0x270a0e6c48f1d79 0x16a42d286751a42 0x17464bc896f11d2) (w 0x17422e9c0bd0e31 0xd3a2e8c9790ce6 0x3714173434f86b6 0xeec21d45d585be)))) (q (q (q (w 0x195600d88848877 0x13923a4c4d50ba9 0x25e447485d101c6 0x21dc50f8a51173a) (w 0x38c1f244e58db6 0x21445288b9d12e2 0x2a6443e89db10ee 0x64a1f2c6db10ea)) (q (w 0x26fc3d38d210f16 0x1b3c0ed8235050a 0x3724336867302d6 0x218c43b8a1f14a2) (w 0x1a5c10b86db10fa 0x1b6c43e89db02d7 0x13941f2892d0327 0x14cc32e834f125e))) (q (q (w 0x85e0c38ca304a6 0x94c494816b1255 0x50c36d887d13b6 0x5ae49684ed098e) (w 0x6060c2856b0301 0x244310843b134d 0x6162d485fb09de 0xb3c174865505e9)) (q (w 0x16a439c87fb030a 0xdac4da88c50302 0xa4c50789210e32 0x23d42fd8fc91882) (w 0x2174495890b1252 0x14cc0b586470d76 0x21fc0088253006a 0x1eec43e89db0fe2))))) (q (q (q (q (w 0x21d454c8877143e 0x85c0a180bd0db6 0x131c27681871946 0x6062d48cd482d7) (w 0x260a0c2c4b712f9 0x6141f2819319a2 0x94c36d8877146a 0x5ac32e81870a66)) (q (w 0x64c4ba41859946 0x27ca10bc2531306 0x1ec47b78697063e 0x21a410b8a8f0de2) (w 0x2d144288b9d1dfa 0x85e36d8877146a 0x28d45a285fb10cd 0xc7e36d887510ee))) (q (q (w 0x245447f85fb1ed5 0x1aec42e831f19a2 0x21dc51a8b45042e 0x614263816b0db6) (w 0x6166518187017a 0x21543fd888314f9 0x16942d4888f0e72 0x70c5338db70cde)) (q (w 0x26044a8897309da 0x50c32e8385130e 0x5ac0c3818512f6 0x94c263853309da) (w 0x24820a1c4cd124a 0x21dc52880e381c6 0x2e04486416b8db6 0x237a0c2c90f122a)))) (q (q (q (w 0x2e0449041879702 0x73472284228387 0x3da10bcac5091e 0x3de49888f50526) (w 0x366431786370915 0x19435f80350072 0x1947268277098e 0x133405e84c70286)) (q (w 0x253c7ae83468287 0x194a18fcf1f12a2 0x131c18f434f8bfa 0xe1605e87190d2a) (w 0x1b6c43b8851069d 0x18ec1a7c419125e 0x10646f4834e8833 0x5ec1a1835f160e))) (q (q (w 0xa1c217820b02f2 0x160451f83410676 0x385c079814f13c2 0x2f438c86950286) (w 0x26720a7c38509aa 0xe162fe834f8516 0x21f43f88dc9034d 0x5f40bf892f0db6)) (q (w 0xf4424b8581066e 0xec00781bf0c6a 0xe1c0a184d309aa 0x2f432284c7029e) (w 0x1066071892c834f 0x3fc221dc3c11569 0xf440e1448b837e 0x34c443e87f10c5a))))))) (q (q (q (q (q (q (w 0x69c36d887714a2 0x385c49784c71246 0x69e0a783870286 0x12de0a1863b153d) (w 0x68c47a8ed511b9 0xfb443a87bb0c6a 0xdac36089910db6 0x13960a781a70286)) (q (w 0x1d543fd87a31f6d 0x2ca4494856b0052 0x12940b486d3046a 0x398406184251b32) (w 0x352415e8059062e 0x5fc1d983bb1326 0x19b46e48aeb0ce6 0xc6c299869d0bfa))) (q (q (w 0x218c43b885114a2 0x11ec1ad86db10fa 0x248c4f2892d07da 0xe1c0d384b7098e) (w 0x13be49784e5029e 0x1092272c4e5125d 0xaf469780c3018a 0x5fc25283b31a92)) (q (w 0xd6c6e4834715d6 0x29444f283ed125a 0x139449786db10ee 0xe1c0d384b7098e) (w 0x50c70b84ef029e 0x2492061c14f070e 0x1b7c43a8a9909ea 0x18ec10b83d1125e)))) (q (q (q (w 0x2741748319063e 0x2f042c08e0f010a 0x28fc1a0812302f6 0x1a5435e803b01e6) (w 0x50c0618d530706 0xd1a061c0bd098e 0x2dec6cc40c58d36 0x3924485414f8c76)) (q (w 0x30c0d3c92d11ea 0x36040ff431f925e 0x3d5c17f8dc70176 0x2ee53281c51e66) (w 0x33921a3c2991d85 0x3cbc45544b7813a 0x15ac26f805900ce 0x2ec1dd88c51aea))) (q (q (w 0x3bec57586730536 0x21d45288a1f10d2 0x372436d817f10ee 0x24b448589230bfa) (w 0x30c26381431252 0x252a05dc92f063e 0x6cc5e640c387ca 0xf961ee8e14863f)) (q (w 0x30a120c2410451 0xaca061c4c70a66 0x1b6c43e81930cda 0x24ac0618923125a) (w 0x24bc49284c70176 0xe1c19d40bb8f26 0x2ec49740c381e6 0x64e177834e8177))))) (q (q (q (q (w 0x382401d844b1e6d 0xea1a7c0bd0286 0x1ae469a44e59f7a 0xea1a7c143069e) (w 0xd3c05d44ef8286 0xe0c6ab84e4869f 0x15ae73e8f0489cb 0x6940d48cb509c1)) (q (w 0x32c2d288c500b2 0x104420a84f10c76 0x22ac31a83d107ee 0xb3c4e981a30122) (w 0x3f52065c293184e 0xbd44218a251cfa 0x32c55141a59322 0x1eec54c81a5184e))) (q (q (w 0x1b6c43b8875143e 0x23d409389291216 0x50471384d306d6 0xd3c1c6856b088a) (w 0x2ec65185d30286 0x26d410b88c48197 0x242c7e482931242 0x15ac1b589291256)) (q (w 0xd3c0088143071a 0x2f436d887d0fe2 0xfec47a84c70176 0x174c2698ca30196) (w 0x17ec6208bd68197 0x62c5e681b313be 0xa4c49583e50362 0x220449481811216)))) (q (q (q (w 0x2a6443e89db10c6 0x1b6c43b8a1f10ea 0xd3c651869511ea 0x32e05d80cb0d66) (w 0x1c620d2ceb717b5 0x6a605e81431d6e 0x2f40a181a51255 0x4d609a8f6c8367)) (q (w 0x123c56284231241 0x3c04e852f026a 0x2f340d18eb305ce 0x13bc34a84c716ee) (w 0x440d984d307f6 0x21f44ed834f0352 0x50c06581a50db6 0x50c75b80bb017a))) (q (q (w 0xcba008c9250196 0x248c4948187051a 0x21f43e287f1030a 0xf441f686db10ee) (w 0x3bbc5888c6701aa 0x82c7298d7d09aa 0x301c66386690dfa 0x24641b580370286)) (q (w 0x2f41a7844b0e32 0x131c05d80110d72 0x35f46338eee8197 0x331c33484d51396) (w 0x4d622586b9006e 0x3544d1808f1a7d 0x19ac77782b30132 0x11ec6638c0b1396)))))) (q (q (q (q (q (w 0x2d74690844b0d72 0x4d4494892b11ba 0x287c52888810286 0x249436d887d10ee) (w 0x4426380cb1246 0x73a008c0bb069e 0x44394409982f6 0x2ee351831e8023)) (q (w 0x32e67e8f971b3d 0x287c52a8c4f09b9 0x1334008892e826b 0x6160e189288023) (w 0x6120c3c7f11246 0x17f45d541858fe2 0x6a6492892d13a6 0x1c620d9c71b0021))) (q (q (w 0x1940a180bd1c2e 0x105a0e1c011098e 0x44e2a88ddb0226 0x27543f880e3097d) (w 0x154c49184df1012 0x5f40d082bf00b2 0x44c2cc822b1cb2 0x1b94373802105c6)) (q (w 0x2c447f880d907a2 0xec00781cb157e 0x19405e84d309aa 0x70c1c687150366) (w 0x131c00880af0286 0x85e31b8a9e8227 0x1940a187150226 0x13340e18011098e)))) (q (q (q (w 0x30e45d783a68227 0x18b43c486e50dce 0x3fec1fb80210c6a 0x1c640a584d309aa) (w 0x6cc2638065017a 0x70e0088113006e 0x3dea18fc3ad07ed 0x40140e1434f8242)) (q (w 0x17f471541c3898e 0x253c48788f90526 0x17f407b43a792a6 0x3de494892d1216) (w 0x15321d3cefd074e 0x2e7c016840d1ef6 0x1e241d385530f62 0x51c26984d50c5e))) (q (q (w 0x2f438c814f0716 0x44c01b81b3015e 0x131c03281c30c6e 0x3dc49141138022) (w 0x4477e84c7015e 0x79c44640f78366 0x21449289310efe 0x3dc5878bc107a2)) (q (w 0x18dc08987151b32 0x6cc26380650386 0x19207bc4cd0022 0x44e26380af1736) (w 0x5dc4918baf0bd1 0x34a401080d10012 0x18b431c86e50dce 0xe341fb81411af6))))) (q (q (q (q (w 0x134c0a181131c4e 0x3dc35980af17b6 0x131c00880bd00ca 0x301c57285968227) (w 0x2f6c0d2838b0896 0x11dc66c8662829f 0x29fc48741c38b32 0x3dec0578c0483cf)) (q (w 0x198c349802b04a2 0x13540df817b02ee 0x70c7828557088a 0x134c08986370c5e) (w 0x1acc0d9814f071a 0x2f403280f717b6 0x131c00880af0286 0x361c4964011899a))) (q (q (w 0x3de288892c817b 0x24ba089c2931215 0x7e435f885d034e 0x1f220a1c0110b82) (w 0x21dc51a893117ba 0x4438e85c10db6 0x21dc08980b6829f 0x24ac47a892d0db6)) (q (w 0x44e4978143029e 0x2bdc6ea828f1905 0xf6c4968a35016e 0x28d4695892b1a7e) (w 0x1b7c67a88771102 0x24c449284c71246 0x3b41b4822d125e 0xd0c174808501aa)))) (q (q (q (w 0x383c17383410baa 0x1c7401a84d5108e 0x9e413a83890286 0x442e0811310ba) (w 0xe2401a8748816f 0x442e0885d04f2 0x24b4337863e829f 0x296c47641b39262)) (q (w 0x44c05b814f0366 0x131c008871d0286 0x1b744448876816f 0x2de26680b68227) (w 0x440a1c71d1261 0x2bc41a180c2829f 0x2dc01d892d1566 0x345416940c3829e))) (q (q (w 0x18ec46241b399ea 0x15c420c864d153e 0xc6c5788acf1976 0x28d452880370d7a) (w 0x328c36f8877143e 0x70e06180b7029e 0x5f422383371ddd 0x122c0df81970c76)) (q (w 0x1af400885c10e32 0x2dc01b84d51b32 0x354c0e1899110e2 0x442e080c30d7a) (w 0x2dc2a98ac6816f 0x321a05bc92d029e 0x15cc2b884370466 0x2b3c5788a7d1fe6)))))))) (q (q (q (q (q (q (w 0x21dc1ed8a3510a2 0x180c34b86db142a 0x14cc491892b0cde 0x2dc061847b098e) (w 0x338205bc925029e 0x2dc49640c38d02 0x37345dc86cc816f 0x7e614087588387)) (q (w 0xb4e46282fd1155 0x3b8c1dd89d515d5 0x2f414d82990e56 0x131c491890b0196) (w 0x24b405b8ab3029e 0xdb416a40b7899a 0x2dc497414f8c32 0x6cc048877a816f))) (q (q (w 0x21d451a87bb0196 0xa4c62d86df10ee 0x4c416a41b3924a 0x9841328131865e) (w 0x9861498ceb0d62 0xa1412b82550261 0x27043d382610d9e 0x1bcc3bc8857069a)) (q (w 0x2a640658cfd0186 0x21d44318a350f8a 0xa4c36d8ee310ee 0x1b6c43a87bb0cf6) (w 0x242c49181b305e6 0x191c3828533124a 0xdac49886b30c2a 0x1c7475285c117b6)))) (q (q (q (w 0x23d42638011016e 0x35dc0a74131899a 0x1cac0488ce900c2 0x32c06186050c0e) (w 0x21a43dd8a9919fa 0x21dc43a8881146a 0x248c49582930db6 0x24c447a89251216)) (q (w 0x4438e8ea5099a 0x18605b8131098e 0x692098c65d09c9 0x21720a7cbdb0712) (w 0x1b541a341a58d76 0x276c065818b186e 0x21dc43e8875146a 0xec72886db0d2a))) (q (q (w 0x249448589231256 0x4c40a784c71262 0x442e081a50e3a 0x18605b8061099a) (w 0x1c7435c854518f5 0x1847b380110b82 0x6a2030c92f016e 0x2de47a88ab0526)) (q (w 0x46030871f0021 0x4ac16740619266 0x13fc762412d825a 0x542098c0110b9e) (w 0xc20d4c7130e2a 0xafc6d2807b049e 0x148c73280d28367 0x358212ac07b061e))))) (q (q (q (q (w 0x13746b485eb0766 0x21fc50f8a99106e 0x3e8212bc87710ea 0x29446e08a350bfa) (w 0xa4402d82b084c3 0x3e6c4b1405b85f6 0x95e2ce825684cb 0xb561f684b5084d)) (q (w 0x178a025c0110095 0x1142179c5dd0022 0x27a427042fd9ff2 0xda661c8490868f) (w 0x3a2431c80c11d35 0x15f21b6cd33038a 0xf1c275438d8c72 0x2dc403c8701144a))) (q (q (w 0xb7c1b480d2874f 0x381c37681f103fa 0x7c618480790a46 0x254a0fec4150041) (w 0x25944b589750aaa 0x8d40ed864886d3 0xeb64fd86cf1bde 0x3bd20abc55b02ad)) (q (w 0x19f46ee43e58142 0x309a20ac77b0823 0x157c49144179ee2 0x250a211c9310833) (w 0x3dc448544278782 0xce40a38d36886f 0x2dc4854447867e 0x252c4d484dc816f)))) (q (q (q (w 0x11de67c893088a3 0x342a25fc00d1729 0x6fc5ca44e58ab2 0x13be26984d5001e) (w 0x136412804d0799 0x134c6cc81cb1729 0x13fe2ac8930879b 0x14465f48ff91751)) (q (w 0x132a2a2cc991265 0xdac34a854d9846 0x1c343848c17125a 0x1bc44cf8ca48aaf) (w 0x242400888fc8ad7 0x18222c0c5a70b3a 0x1dec43445978086 0x1dac2cb806d054e))) (q (q (w 0x434230874d0e6e 0x351c37884dd047a 0x249a036ca35143e 0x1aac32742a78022) (w 0x50424845978866 0x166618787b5191e 0x137c1dd8c2d0e11 0xfbc1d58e1c8b4b)) (q (w 0x16162c28bd88b53 0x7fe4fc826903fd 0x334a134c50d1499 0x21ea2e0c02b043a) (w 0x16c45b945cf8976 0x357c2d88b888ba3 0x17562608fa88ba7 0xa1a11fc23f0405)))))) (q (q (q (q (q (w 0x8f41aa424b8496 0x43615882ad021a 0x2840fa81fd0a11 0x388428b85991c1a) (w 0x8f633d8be283eb 0xab65ca83af0c61 0x15541aacb471675 0x1f6450b87ca8bbb)) (q (w 0x15542f1c831105e 0x1b9c374842c8bd3 0xecc02c82bf1b3a 0x1f2a302c4dd09be) (w 0x18144018a170faa 0x24842f485eb094a 0x249c2aa85a10bba 0x11b22f4c0af1246))) (q (q (w 0x5ec6a844938926 0x281451d833f1042 0x23d404280d50606 0x1f646968d5f0a7a) (w 0x168444d88991026 0x28fc02b8fb48c0b 0x1c34496836b1dfe 0x182638d8933163a)) (q (w 0x18146468d2d11e9 0x296444d88130a3e 0x178c59d89210c12 0x24cc45585e90b42) (w 0xd6c39089290e36 0x24cc26385e88c0b 0xd6c39089290e36 0x51c1148dae8c13)))) (q (q (q (w 0x1a244db80f9006a 0xafc0d9807300f6 0xd6c1868c791eb6 0x1ec73c8dae80e7) (w 0xaf415f882b1c06 0x34b452c41b386b6 0x330c384889b1026 0x24cc39089290b42)) (q (w 0x2f8449246198e36 0x3c8c0ce84c51dfe 0xb4015839100f6 0x6cc18188f50c32) (w 0x18142a98e0100e6 0x17a430489270b42 0x1c84494835b1156 0x226a039c71b1266))) (q (q (w 0xccc63b87090fd6 0x16842f18b3b1242 0x248c02c89270aaa 0xc3c58182bf015e) (w 0xd6c494893300e6 0x380a039c71b0e42 0xc0c15f41b39a66 0x17a61e088ac8bc7)) (q (w 0x492302c0390729 0x13a473d460982ca 0x35bc2ab44e98b1a 0x156439d45578b62) (w 0x99c38646198962 0x336433442678e12 0xe2c719803a8c43 0xa9c49943898712))))) (q (w 0x1936637889a8c7f 0x3572074c0e91241 0x357a329c5b11536 0x73a32acd5d141a) (w 0x68c527465d82ee 0x323a339c6950c62 0x35b44a3467d8602 0x1aae45888cb126e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,92367500042293),(3,224854557343762),(8,2089179),(11,64473561576999749432685049346540142616),(20,224855228514332),(25,222656339492894),(37,136355080093915),(38,64079857656638373778096279),(41,106663500800151),(45,11363739314099469885459),(47,69824827482185),(48,1794174),(50,136904634491092),(53,382843905034723349),(54,126035128795224718052622357),(55,1342130966160039973),(57,139104932552885),(62,810737553594581141),(64,116560313385109),(65,1144051209248342203),(68,1144037462735388731),(75,421968579764885573702909716409178833223698),(76,819750801170038951),(77,873798943896707223),(82,8486470648993630453907),(87,136903896236219),(90,12654718649889257062408),(91,70730056491688950858498104),(92,210015244607550),(93,196819494035503),(94,15704465458),(97,208915598581837),(98,66527634784335),(99,127558852796623),(101,1747605571018334267),(108,1121527164602491046),(113,195726492393557),(114,25994783138088236209160210),(116,900776556497641522),(120,1076488967493869762),(122,127558852403371),(123,28254748722),(128,67707815720608279433494664),(130,7017946483096804039786753329315858),(132,1891580569482674205),(133,1585320401457192989),(134,6247289200000490015721345511735332),(135,66526158290973),(137,68727597400120),(142,101167217778845),(144,121508182917277),(145,8633932013241286017178),(150,11437233557518980227103),(151,210015244001311),(152,70730720777160132119961815),(154,1032469801194075025035036606485),(159,616558824954601489610138919048),(161,17114603644),(167,9408897950512796254391),(170,1761370),(171,12986944728738532925465),(173,1058472919582498986),(175,7140254960792178717257075762888728),(181,109959283826773),(182,1697926886896394299),(185,210015244132399),(186,1720444883556851791),(192,1540284404713578527),(194,1914153000357240902),(195,1914153001163489350),(197,1612349146651091011),(201,66527030599733),(207,70124486750212318741995656),(210,1148547112495407279),(211,128655344189561),(212,9408915925874414665878),(213,616564264678144458866598158502),(214,886435798775245876927977603158),(215,196819493969955),(216,1612349146650828835),(217,9187518998980884521125),(218,1121525515335098537),(220,107597534220988089853354004),(221,1715989117987389534),(225,13578343929803178696783),(230,70125962633868248935350408),(235,574473698252265855907775398024),(239,1121527164602867913),(240,208915598368821),(241,138552223965364),(243,64079931439111066505347128),(244,210015244214319),(245,3300680447681344759038570517230006786559557640),(248,75263897371723026096529561),(249,9187528014426879221923),(250,75263897412273015063224473),(251,9187528014428355731650),(252,1751943139289276446),(253,229263878766666),(254,128106460676233),(255,6789212561077628616840),(256,15533946492997753020471),(265,104576031423286146071224363),(267,9187550532425754198174),(268,495454789393096777),(272,1058459173606678686),(279,1342104578082299938),(284,202317522141229),(286,208915598680155),(287,70124080881306451792134280),(288,1053937981793280162),(292,69827109380166),(293,15906250926),(298,9187437914944326279304),(299,7647042885508448553198579452928085),(300,1067465274222354596),(304,229256563875893),(306,1144052859253997654),(307,210015244501039),(308,8523409194030191943830),(309,572011035054530615),(311,17047568495),(334,19949416089176902293798930),(339,2089050),(341,115464517409318824833572937),(342,1044962121505898662),(343,37782916629923850497703956),(345,233653469503535),(346,210023767457854),(357,124834799207891880714362903),(361,92369178271801),(362,70126220865768382243831944),(365,7047228253789777281062),(377,1008928926440472734),(378,100065759666233),(382,8634121188616904990914),(394,74961259975859206752632996),(398,37782510954696409239478325),(399,963883583579685063),(405,9297996742058094010394),(406,544982288719847449),(408,8523323606392395554974),(409,1121523314298626201),(410,123158725107797),(414,8634112177570030616684),(419,12544614731965438394405),(420,138545042251829),(423,75263786686757732990877842),(425,2804179850670448672796),(426,436900847076155465),(434,55617340003330373889319048),(436,1135030266031145053),(438,75264155495535668366745753),(439,544996034964029478),(446,111225824470493449666609198),(450,544994382542463029),(452,77077581330124838779936937),(454,136904701305001),(455,139650796044470),(456,15906717853),(464,12027736557651680100423),(465,445897599628140562),(466,15385025950923876761667),(467,76473745542068633647620249),(468,119860593516741),(470,7464808180701230906803086768267292),(474,1657393389731422249),(476,737364),(478,1531292598487588937),(486,8560329702126040711351),(487,572016533485371440),(491,13208364209366475857993),(498,4381532852685511190742982399770760),(512,693268487515769358554996326420),(514,1148549312391143607),(516,441403346721996850),(518,138552223965370),(520,26039132188),(522,59930027720722),(523,93701122785810777024946214),(524,116556621914203),(529,138552692940891),(531,1135017065582338117),(539,139650460467263),(541,66526158331924),(547,9372022453122037629098),(548,932356736383549611),(552,12544794893000681193564),(556,2892123),(557,1585320401457225797),(558,29017651170518961557438492),(561,195719647174733),(566,70125962651884296712274056),(571,138553095626845),(575,102766516906484831129141302),(576,1657385693016088624),(578,3615976216345591562265),(581,1044962121035882659),(583,15034097867),(584,1008907483748769950),(585,70125962683414991662006408),(595,17047486589),(597,12986944728738533318729),(598,8523849831),(599,12987079838376353505357),(603,855784546662342809),(606,557140121031331029153176068253),(607,8560329699376321839267),(613,1745058),(619,119861130461347),(621,737366),(626,117106377760861),(628,1139532216055275683),(631,8560329702126040711337),(639,138544975421531),(641,14966522007),(643,1148544913539522743),(648,8781695141207252492488),(674,139652607254623),(675,1044962120767660190),(676,9408681751889541669027),(678,1071985918226186427),(683,14094271839098809049175),(686,196271349260382),(691,3800452665382594338869),(693,4612172457769242632233),(698,29017651170518961221894172),(700,900812289283104805),(702,1121523866067722409),(704,819708464871432246),(705,37222887106805422618046167463530528914),(706,68010268680586249377489056),(708,123709890928812),(709,139103322218668),(710,139103053717676),(713,1135030266232520916),(715,109411771653785653128945743),(716,75263897380730225351139464),(722,8458710693676141160943177408618565),(724,574474001664461022712166916232),(725,1711470125062791276),(727,1540287703517159503),(734,29017724957496355705962526),(736,1139541563380555949),(743,68010047306142167665787016),(744,572013783632502857),(745,572017631923200022),(746,4787230565988221800994001728897220),(749,1144037465621479638),(750,436900847009046601),(751,1144037465621446831),(753,1121499673590669460),(756,900803494062628888),(759,1143983032211324988),(761,69826169782340),(762,7464236252401900280334286007377948),(770,1144028117624864926),(772,554663635456616594537331228820),(780,4612181473766536863817),(781,1612388733431930983),(784,8781708636061336699047),(799,1032282),(804,22971509232241996432949276),(806,25703538738),(809,572007186294161470),(810,572007186294095894),(814,819750800968704165),(815,9371999958215322099796),(824,1135043461243666541),(825,4848070369273749213160211367780402),(826,195720250826797),(830,968378385771700377),(833,1711570176929808429),(834,229256563843149),(838,16913375466),(839,1071985916682657962),(852,524942798422984834207428886612),(853,64685353669682208348749877),(855,128654940938292),(865,1053952272491208776),(872,481941788668895273),(875,28991832114),(876,7932928714643200041113),(880,100065961246871),(885,616564567167862796102271443080),(893,15704383591),(917,213859441066002),(918,1058473471284469929),(919,216058464321554),(920,26374594578),(921,218257487577106),(922,1121513418693976233),(924,224855362748446),(925,563010433809350736),(926,1053968765165486118),(927,1661881595122647120),(928,1044962120968954014),(929,122608164495519),(930,27984830499),(933,123710025162926),(934,213310356422684),(935,6287735160944980050885271418634268),(936,217708402933788),(937,220457316237342),(938,222656205258780),(939,119860459299015),(940,213860246470686),(941,14315105791298295660616),(942,217708537167902),(943,1765472083737165854),(944,28454961202),(945,15237361913145902481426),(946,28253634610),(947,28723396658),(948,4543789650007942059266352194584629),(950,3186967),(951,1121523314298650777),(952,1720503715952058462),(953,3350807),(954,3514649),(955,3547417),(957,26106159122),(960,1148544913002586302),(961,520009945263184042463282894520155323465752),(963,195720250826793),(964,106663836426386),(966,1135035757078478904),(968,3252519),(971,27808430067875769167003668),(972,3481897),(973,1121523865061089461),(974,3186987),(975,3219755),(982,3514711),(983,1540282755446284355),(985,76169189234391357053116441),(988,3547445),(989,3383607),(991,3449143),(992,12655038424156780027926),(993,208915598319661),(994,3416379),(995,3136257270044453732370),(996,1148539963388158127),(1000,9408897951063156121801),(1001,1603340847884378153),(1002,3383643),(1003,3514715),(1004,3416411),(1006,28253265955),(1007,3252549),(1009,2679109),(1011,3252551),(1014,14057319787661210853429),(1015,3449161),(1016,3481929),(1017,7181205554),(1018,3187019),(1019,3219787),(1022,1121500773102297254),(1024,1053958869560975444),(1026,66526628192329),(1027,3449173),(1029,1135037410910306460),(1031,227055460081686),(1033,3449175),(1035,3219805),(1036,1459212463790161989),(1037,130857655943341),(1038,59152836550375828698353982977071194140),(1040,1121523315104096440),(1041,12765583799854018551837),(1042,828761848514101396),(1043,10330460438842279403528),(1044,1896072074280755273),(1046,210015244394575),(1050,1558330689530331227),(1051,3514721),(1052,562982392772861993),(1054,544994935116857380),(1055,3449189),(1056,229255557242922),(1058,8560329686730864517286),(1059,1148521271623344298),(1061,12544632748019657965653),(1062,4685968447310783823923),(1063,3383659),(1064,3416427),(1066,3481963),(1068,1135037963753324746),(1073,3481969),(1074,767598994579597709721581092926),(1076,27985199154),(1077,13624737989),(1078,6863008520379243937848),(1079,9150657044279408787622),(1080,100066833408057),(1084,3088737),(1093,1720444882952609847),(1097,1148544913472413879),(1098,4685968450060233957431),(1099,195720318378052),(1104,4612167960218875633737),(1117,1540314641753366583),(1120,819747494782476325),(1131,210022425419870),(1155,1144052859253735478),(1164,113812272791734),(1166,9408893446363412684955),(1184,3948040132620920201289),(1204,4464364296557258154004),(1206,1144037465285902431),(1211,72241877939066984071413896),(1222,231455587098660),(1223,98964167139383),(1225,846776796510625849),(1226,828761848581218452),(1227,1044962120431902883),(1228,117661368910023),(1229,1761442),(1230,66527030607922),(1232,1144045712696787135),(1233,215509513912350),(1234,2877989338365145890834),(1235,31132717844420014532444178),(1236,1008922878186094661),(1237,1720444884026351671),(1238,139104127639708),(1240,2941049),(1241,2809977),(1243,8744810636617775857818),(1244,2804202360970796040210),(1245,25692477869176789232009237),(1246,544996035299770424),(1247,2804125800877313556508),(1248,216059135492124),(1249,2878034374362090684444),(1250,7600900822769125843102),(1251,1071985916615409820),(1252,1139541013624758459),(1253,139103053766828),(1254,28413151353713248679927833),(1256,7896062248093343768728),(1257,93694961032856553415655449),(1258,3481957),(1259,210023767433278),(1260,1121515067961319577),(1261,3481959),(1262,8264952076524132671509),(1265,3088741),(1266,140201558532283),(1267,945879890288338208386951086135),(1268,101167216762901),(1269,131405465510046),(1270,563010433741979690),(1271,1630371791967707210),(1272,1121523314097201315),(1273,199018987479082),(1274,1071985917487964323),(1275,846779545894019226),(1278,8707921675158453280930),(1279,3383655),(1280,13135225823437870047300),(1281,51512250320768887432064321741725777961),(1282,1121496924677259414),(1283,130304208863397),(1284,179775386009630),(1285,572015983461122098),(1288,102815747006615),(1289,3088753),(1290,544996034964373574),(1291,3383679),(1292,4686017980310755983416),(1293,2924853),(1294,1121523865061073065),(1295,3416405),(1296,3800466178931396616265),(1297,1715940184015151172),(1298,139101912670389),(1299,486442642000486473),(1300,196268530368532),(1301,824258248953872534),(1302,544986138151518264),(1303,756673460834861109),(1304,1720444883154198590),(1305,481941788668870697),(1306,3416445),(1307,3121529),(1308,563016480049299512),(1309,1121500773102297238),(1310,210563859578928),(1311,1139515171880214682),(1312,210015244501071),(1313,227057674674255),(1314,195721459195940),(1315,210015244378174),(1316,1121515067961417897),(1317,3449209),(1318,8523395679932774949014),(1320,3416421),(1321,572023680512278584),(1322,3416373),(1323,27505239355246035083657239),(1324,1744982),(1326,3468402264857574424644),(1327,113262516822174),(1328,1724931989905834057),(1329,4685936918816468205641),(1330,1040432131384615062),(1332,69827109437502),(1333,1071984270166909129),(1334,1121523864993865881),(1335,1148521271623344282),(1336,1071984270166646953),(1337,196821105041446),(1338,196819494158374),(1339,196819964190790),(1340,196821105041478),(1341,3121493),(1342,1630362445917511754),(1344,1144036913717919911),(1345,103371644043211582743494740),(1346,1720444883556876367),(1347,25502392412),(1348,3579078225700204445769),(1349,12765583798754507153434),(1350,1585320401457192992),(1351,25502392380),(1352,13208364209366475923529),(1353,8634112172071532306488),(1354,2877975834164675854366),(1355,495454789795627076),(1356,3383639),(1358,572010484829044798),(1359,8781695141206379839646),(1360,3137917),(1362,66526628192324),(1363,14093884482798926389303),(1364,130857387212871),(1365,12986944727639021772832),(1366,1040432681274597526),(1367,14020507397294648033377),(1368,8302007728900203421846),(1369,3121273),(1370,66526158290964),(1371,103915929796773),(1372,116558635663509),(1373,27716763698),(1374,209463542210613),(1375,1040445327000658083),(1376,1044962120431952035),(1377,70126220762173494508462216),(1378,14228742341),(1380,572015983058395209),(1381,128655075156022),(1382,207264116547604),(1384,229256563875932),(1385,1540287703718486089),(1386,1751936542488027170),(1387,1603340847549161545),(1388,1531274456545533977),(1389,8389599324),(1390,31133049908326391303356434),(1391,1040435979809530006),(1392,1071983718397690025),(1393,195728975896679),(1395,1540278906014588953),(1397,23891632196),(1398,101167217803325),(1399,106389051217826614434390085),(1401,31133049908331339911020567),(1402,1139531664554631277),(1404,1148544913472151727),(1405,1657384043010400304),(1406,1657385143260422217),(1407,1121499673590669476),(1408,563008783467847721),(1409,959370087072440473),(1410,1720444883825336407),(1412,76473265944734366996922555),(1413,486442641530626068),(1414,195720318378020),(1415,1044962120432017571),(1416,1071983718196240547),(1417,66527702040612),(1418,1121496923871953046),(1419,210019539738718),(1420,8560226109437798056007),(1421,67103500542403732950991004),(1422,210015244607582),(1423,131405465313438),(1424,12986944727088997507152),(1425,12986944727639021772873),(1426,186923151433801),(1427,1540282755446136857),(1428,544986138151419924),(1429,544992186069606473),(1430,115153763410032676890648601),(1431,3615985224644760625177),(1432,1531305793096949828),(1433,544986138151395353),(1434,3449191),(1435,3137895),(1436,3137847),(1437,1585320401457348681),(1438,13208364209366475661353),(1439,93090424309049696622772249),(1440,1121523864994128056),(1441,544988887534764105),(1444,842274297670394025),(1446,1603340847884443689),(1447,196819762864198),(1448,127242910916704578211946521),(1449,1711436583582261277),(1450,4612122919274463854624),(1451,69827109380190),(1452,563016481123303480),(1453,65289853400927223680278664),(1455,68727597662264),(1456,2892119),(1457,4612127424522888896565),(1458,4685896365526550503446),(1459,1724931989905834016),(1460,2877899259225504448536),(1462,481941791286419529),(1463,1540287703248609302),(1464,1121513417821560985),(1466,16711950460),(1467,1612349146651091017),(1468,127558852329583),(1469,1071984270166532259),(1470,1121527164602491043),(1471,119855291031639),(1473,8080628768573138313368),(1474,202318529019984),(1475,1585390227559268444),(1477,119861129764959),(1478,68725651447881),(1479,208923115102300),(1480,1715923141249425482),(1481,195719646781476),(1483,23576045938027306682605586),(1486,15705358435),(1488,486442641530626098),(1489,102266796671027),(1490,140201558532279),(1491,140202699579566),(1493,20871659570),(1494,486445390779555913),(1496,13577366647034436395081),(1497,4612172461069388144693),(1498,5050896939075351826467689417875605),(1499,112712626946228),(1500,1540282755446349903),(1501,65289669010055928265121957),(1502,1076469725167837367),(1503,1720444882482815007),(1504,1040435979809480854),(1505,1720475121737383995),(1506,11585127268431583174682),(1507,1040435979876753577),(1508,107606351922296704683540516),(1509,896345061745318422001514012770),(1511,7969898772228406386757),(1512,199023081144427),(1513,1657385143260258377),(1514,1058450378654703779),(1517,1148547113099706558),(1519,4686036004055584063548),(1521,1711436585126076507),(1522,9187383865151929393302),(1523,855787295844130979),(1524,1071984270166810819),(1525,1657434621417980001),(1526,128657088421972),(1527,1058450378654703791),(1528,8633977015147933999189),(1529,1540300897656692806),(1530,1720444883153903647),(1531,11437481256048577101871),(1532,1711436584051974173),(1533,1067481766225600674),(1534,1071986469458534605),(1535,1139539911093215405),(1536,1657447821597327468),(1537,8301940156211544694937),(1540,67707668218726479746629784),(1542,1071983719337287846),(1543,1116991671687782437),(1545,1720475121737252923),(1546,210023768440926),(1547,1720477324451766366),(1548,1035950524204638402),(1549,123160269299912),(1550,1071983718196175011),(1551,131403384914083),(1552,9372008968161947238558),(1553,1071985916682657955),(1554,140203236450487),(1555,11437260581316170539046),(1556,98967321780281),(1557,14499618266382263214146),(1559,3136257265096450080786),(1561,8265123247402617921620),(1562,126458199302230),(1563,8121016370),(1564,7969853728537095381128),(1565,126458065084500),(1566,495452587550982185),(1567,186923151433805),(1568,186923486978125),(1569,1121515067961442473),(1570,9298230999066229555356),(1571,3763473600595984924690),(1572,1067456478129332397),(1573,2804103275731411501080),(1574,210563053871159),(1576,4464526443736432287763),(1577,66527702081604),(1578,199018987479114),(1579,1274554981986754578),(1580,567647814427707089190583905157266431770651),(1582,17047715943),(1583,4650170895791877926315896559753130433489109010),(1584,1878052727767515162),(1585,12765570287404727853075),(1586,3800466180031243804745),(1588,27505866598602031528951835),(1589,106389051217826611212771349),(1592,139653010858079),(1593,38386272807148185243189276),(1594,70125556787483129102762137),(1595,15436079215),(1597,9298230999068242993356),(1598,11437553315291949621270),(1599,67707815720607179921850504),(1600,12544222869319833788441),(1602,210022156984414),(1604,111229809489688655219753066),(1605,7748766872050261587590893558546460),(1606,1121515067961434281),(1607,968378385838825625),(1608,3992318001811002084079546990054010034137038866),(1609,1720444882952609823),(1610,544994935116832809),(1611,6653437517734143567478510691098649),(1612,119855291048031),(1613,1531277205727518793),(1616,186923084324941),(1617,1794132),(1618,1603340845535633449),(1619,1062978720179380399),(1620,136343267483689),(1621,115463853326510728799469615),(1622,202317522280525),(1623,68727597793340),(1624,1540282755445858323),(1625,28254715954),(1627,6198790603742216781847),(1628,11274723365),(1629,186922681475101),(1630,128657222557782),(1631,1139540462862434485),(1632,15704514671),(1634,1603340846676647972),(1636,37782289553216984526004249),(1637,196271215050812),(1641,1139541563380416668),(1643,66527634587698),(1644,102266125508775),(1645,108207494967681382668419178),(1646,1761493),(1647,1540300898059345942),(1649,107603696140611235883851812),(1651,66527634686008),(1652,66526292525078),(1653,188023938146383),(1654,58830784872498),(1655,1531274456545533971),(1656,1531274456545533981),(1657,90069069184355891866329122),(1659,1540282755445907475),(1660,119855156830301),(1661,616564264678144460515865600166),(1662,208915598368813),(1663,1603350193733214249),(1664,1765480878152605755),(1665,10330856755609085313032),(1666,14021128846211247677481),(1667,1139539913106489500),(1668,115463853326510728799469599),(1669,1744986),(1670,8264825944947636494359),(1672,1071983718196240559),(1675,463922444504686642),(1676,131407411994782),(1677,1058472919313989790),(1678,139103993307355),(1679,767561210961707746907247755289),(1680,1531277205324603421),(1681,94902964501753398823133203),(1682,108207125960685133325140041),(1683,1917037),(1684,616566079247609626062098907298),(1686,12618009845614806229017),(1688,13135135745953536475232),(1689,1121523315305283753),(1691,1144045709810909342),(1692,1148536114761744543),(1693,13208364209366475989071),(1694,1058450378587496602),(1698,1531292598890307604),(1699,1711436583985127484),(1700,1139513522209980564),(1701,229254751510547),(1702,136904298176615),(1703,131407344877727),(1705,1148548761762881719),(1706,12819243180),(1708,1531292599292960836),(1709,1540284404982276118),(1710,1720444882751512638),(1711,1540300897656692758),(1713,614087780394927324580592025752),(1714,1720444882751307807),(1715,104465886920727),(1716,1540284404982276166),(1717,12618036870511374032969),(1718,382846104058011673),(1719,1720444883825287255),(1720,117658147291287),(1721,8781695141206379913362),(1722,2804202359321729925138),(1723,188022327468054),(1724,9187325324954648723604),(1725,1148547113099509926),(1726,102266259726501),(1727,1144030867007455301),(1728,12685025454),(1729,6862751804750760943636),(1730,8120975410),(1731,8121049138),(1732,1720444884026613847),(1733,130305551278274),(1734,1540282755446251587),(1735,954864288220348568),(1736,98967321829435),(1737,9335043405377388781716),(1738,15906611389),(1739,14698168466),(1740,1794210),(1741,13135135745951388729440),(1742,136901614280841),(1744,1121523315305259177),(1745,112162871140533),(1747,1062978718233223331),(1748,954870333856481429),(1749,8486331036854419472534),(1750,75264155603631956639121576),(1751,1139515171880214698),(1752,23576045938032805247467550),(1753,534854781291855223646099546248),(1754,127558852591655),(1756,1711436585126027349),(1757,68726054158404),(1758,1711436585126027341),(1759,208915598680141),(1760,195721459228708),(1761,66527030706212),(1763,7822248249101095469207),(1764,8121049124),(1765,71939757146614470372851874),(1766,202317388046415),(1767,210015244181551),(1768,1148518522038804630),(1769,1121523865061089433),(1770,1711436583582212125),(1771,14094852773211955453983),(1772,75262384594575648271196263),(1775,94569275646117),(1776,1878102211830980715),(1777,6641602579141110317219),(1778,1121515616979050646),(1779,1121514518205505689),(1781,1053968767715844204),(1782,1720571878760570927),(1783,195720317820963),(1784,136351657132089),(1785,11437233557519181594646),(1786,7822248249101296885912),(1787,954862087989067925),(1788,855785096552456355),(1789,83566709366837),(1790,959370086870974617),(1791,1071986469458370723),(1792,1139540462862295221),(1793,11476992165),(1794,8560262138234816569415),(1795,959366237774971033),(1797,569516497928940579173858312344),(1798,968374537346662553),(1799,1148520721666203814),(1800,119860593524939),(1801,11437553315291949621286),(1804,9408915964909225173166),(1805,631420149132809441467375648930),(1806,70125667485961969869537416),(1807,616563659809352239834249511062),(1808,1121523864993964185),(1809,195720318345284),(1810,8707921675710759395486),(1813,563009333626634290),(1814,563003836001329202),(1815,563006584780398642),(1816,1144052859253981268),(1818,140203773452446),(1819,4685968444563615367218),(1820,1071984270166646959),(1821,70126220762172394527023240),(1822,968387181864665239),(1823,11437553315291882373142),(1824,102266662355071),(1825,544989434941472823),(1827,1657385143260422223),(1829,103371644088248678528843870),(1830,1148544913472209071),(1831,963877533245440151),(1832,1148548761964175519),(1833,860289794953273506),(1834,139654017630367),(1835,572013783833624614),(1837,1135028614817333413),(1838,968373986047230103),(1844,13208364209366475874383),(1845,4021732515179359797276),(1846,9335034398176925941915),(1847,1148544912465576102),(1849,264946674347497482404600463388),(1850,139101912670395),(1851,959370086870974621),(1853,1139510223138218132),(1856,1121513418693992617),(1857,1071985917487956135),(1858,959378882359926933),(1859,4464548965035050205204),(1860,1040432681274646678),(1861,1148519072331587750),(1864,1878069771338784859),(1865,92370051023005),(1867,855784546259722390),(1868,1148547112495603902),(1869,8560118008201522495624),(1870,995412076083191954),(1871,77077544364569200577241246),(1872,1040435979809628329),(1873,1040449724174753942),(1875,16040845503),(1876,1040432130579177622),(1877,9408915964910835785879),(1878,113262516986039),(1879,8523364145387923792055),(1880,9408663729243554046105),(1887,860287595661549730),(1888,563008783401001028),(1890,9371999959316109574342),(1891,68727597711396),(1892,13208440770560141221967),(1894,59485042142223985992118412634090602514),(1896,1711491017931202668),(1899,206720401080441),(1900,1139540462862434491),(1901,195719982391341),(1902,103371643980144688172294198),(1903,1040435979876753583),(1904,15704498285),(1906,626468995172720309192258781365),(1908,230905965428798),(1909,1121523865665069209),(1910,1058450378587398298),(1912,1053968770869780564),(1913,9335029894578506596505),(1914,534854176828936405283429826696),(1915,779216205366214819),(1916,1148549312391266462),(1917,227061634859106),(1918,16913350765),(1919,14094370921041806483550),(1920,139651869827258),(1921,129758144225455),(1923,14094348423388057296958),(1924,12214296627),(1925,846776247090618516),(1926,1144045712696926382),(1927,15436079229),(1928,76169706144091422052753433),(1929,959373385405841557),(1930,1121523864993988761),(1931,579425459885282027936460808244),(1933,195728505667620),(1934,589327166737026156099416948934),(1935,1053965471529680981),(1936,8633648252375605690460),(1937,918837140468826260),(1939,62266837902638546922160274),(1942,103371644043195086847918174),(1943,824258248618221716),(1944,103371644043178590817992759),(1946,113262516879511),(1948,76170148956027783652507772),(1949,103366643802266),(1950,58827563507753),(1952,1585377026507522140),(1953,1400721750908461150),(1954,208922913775708),(1955,1121514518205628585),(1958,9408767319731363627158),(1959,881516070650818640474148347932),(1960,8228211731660604350630),(1961,106663500767381),(1962,1144037463138140328),(1963,846777347407683748),(1964,16913318015),(1966,1008922878185996369),(1969,1053958868487168084),(1970,226511610380409),(1972,71939609590682877617750162),(1978,927842140230459543),(1979,102266662002749),(1980,1711470125062791260),(1982,139650460450984),(1983,126455917600820),(1984,16913375389),(1985,1144052859253719092),(1986,103371644043164846922670102),(1987,1917027),(1988,1135011022027137180),(1989,1135033560136146968),(1990,109959552139349),(1991,17114800252),(1993,14093884489945751994399),(1998,1720477324451766382),(1999,1603350194001715241),(2001,10805797016),(2002,136902687924377),(2007,1884259),(2008,227055728287797),(2009,12544168813477774123045),(2013,1008908583192756275),(2015,4464494909192990515237),(2016,954852741670437013),(2019,824258248618221589),(2021,83568722632727),(2022,9187464953586265792664),(2023,208924121595996),(2024,1058448727910678691),(2025,17047716070),(2028,6973441285741611827262),(2029,66527702081572),(2030,126451958251556),(2031,76472675594879163495383229),(2032,1540357530759970889),(2034,1540348732519940190),(2035,68010268698602297288630432),(2037,17047535741),(2039,139654688719073),(2040,127558852665510),(2041,13355938164705535516714),(2042,1121499123834806441),(2046,1044962120969011358),(2047,12214247475),(2049,1053965472335724654),(2050,1076488968836120776),(2051,1121523313560445097),(2052,1139539913106489517)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2451806 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x268a35fc01112ad 0x1212360cd011f26 0x286c0dc47018bf6 0x63c175828b167e) (w 0x157c5ac41b980d2 0x13ac26285308e6f 0x18bc7f886c68a63 0x1dae12786928e93)) (q (w 0x1de601c86b51b95 0x188635986211af5 0x6723bfc0c71ff9 0x307c317478b849e) (w 0x8fc77b47938392 0xd44bb4195832a 0x2e445f1423f9d36 0x89419f47a78ab2))) (q (q (w 0x52c0e887fc8f57 0x1ec61818dab006a 0x1ed66dc8a7b1a89 0x22aa3dbc5a11251) (w 0xa2c24247cb95b2 0x24ac47a892d0c06 0x2c8c5b08ad28f9b 0x1df43a287328fd7)) (q (w 0x21a429e839d01c2 0x287c7a7477d8fb2 0x20c47a0482b94a2 0x249a421cad9143e) (w 0x22aa42bc9210bba 0x249446e88f5139a 0x174c049877c90bb 0x14e421786610d2a)))) (q (q (q (w 0x33bc6908933125a 0x24a44b686fd09ba 0x2bc2a985930e36 0x1f6450f828b0636) (w 0x2f947a04093924a 0x13cc2f6808502a6 0x24c4088831124a 0x164c38d892912da)) (q (w 0x2bc49380af0aa6 0x3622049c92311ea 0xc441b6477d8d3e 0x2484632892a86db) (w 0x21ce492892910cf 0x24c7fa8fa506da 0x164c38d896d0aa6 0x51c1ca4093815e))) (q (q (w 0x21ca1b6c33f0672 0x1c6c2a98fa512da 0x24821cac0af0b26 0x25b42a989291282) (w 0x21ce05785930e36 0x255449a8a611609 0x1dbc439894b128e 0x25b42a98093072a)) (q (w 0xc4405785930e36 0x2bc2c9807311ba 0x23d48038c768127 0xe54162885c872b) (w 0xe566c48d5d06d6 0x14e46c68aef18b1 0x348426e84f10a7a 0x201c40987d9106e))))) (q (q (q (q (w 0xe5444d8899113e 0x249c49489250636 0x24cc46e892312da 0x1c6c03985530126) (w 0x392049c0af0b26 0x1d94241839f0522 0x24f42fd8a790e8a 0x20dc44d8b351676)) (q (w 0x22643ec8539113e 0x21ce1aa893c872b 0x249c27683951909 0x34cc2a280af1266) (w 0x154c1888de70a2e 0x24c05785930e36 0x321434a81de872b 0x20c459d89210e12))) (q (q (w 0x1f2c4018a1f142e 0xe5438d89331932 0x154c2c980931246 0x138a049c929015e) (w 0x24c46e42a98552 0x24e057859300e6 0xe564a184ad1279 0xeb676d867f0759)) (q (w 0xf3c4f98213045d 0x1e843fc84390cda 0x14e402484830e66 0x22643ec88510a7a) (w 0x29e43b2870902e2 0xf0c59a8a730d3e 0x18ca0b8c5fb0776 0xe4c6aa827b0356)))) (q (q (q (w 0x7146e3814b0336 0xccc31e8a651d42 0x84e1bf8d3c8357 0x19a21e7cd6d1295) (w 0x1ae43748509092e 0x51c370803b0bae 0x151619c833f06da 0x198c334846b089d)) (q (w 0x1e8626784cd0c67 0x199a3fcc6b51819 0x309a43dc6630936 0x1812440c2931756) (w 0x18040db4605806e 0x39a436648838bf6 0x149439248858d42 0x23b65c886f09113))) (q (q (w 0x2c3c6b9849f0d8d 0x2a040fa49058012 0x7d61848c8f1c1a 0x29b22e6c5cd0075) (w 0x2142e949158c72 0x172e2e585cc922f 0x1652038c071001d 0xafa2cac0110e3a)) (q (w 0x39722e6c0750602 0x124c2368509006e 0x246e611899a8927 0x23417887c1164d) (w 0x25060428dd88f83 0x2a322f4c5e9115d 0x20c243cc6db10f2 0xf04760495195a2)))))) (q (q (q (q (q (w 0x232446688d511a2 0x27c18948c7918e 0x1bb42848eab1c6a 0x18dc1f787250e26) (w 0x3bc459748c98a26 0x2356487894711f2 0x255e4ad85b112cd 0x3a4afc5fd0909)) (q (w 0xa3447840a38146 0x35b4490491f923e 0x24ec1e788b492c7 0x238a1e7c8e7119e) (w 0x6e44a446ab8d56 0x24e446688e51166 0x131c03241b991fa 0x23f61468766919b))) (q (q (w 0x56a4b2c4c51245 0x56e1398d11063e 0x236a139c4331ce5 0x244c48788a91902) (w 0x25bc64088e88867 0x24ca46dc8b712ce 0x37ec46e49138e36 0x1b9427d862c92e7)) (q (w 0x79c66488aa92f3 0x114446e89730866 0x3de4446880708fe 0x2a428441b98372) (w 0x27941c381e787ea 0x1c5c2688f390372 0x1334262871b06d2 0x6e638a89790e3e)))) (q (q (q (w 0x10ce5d283f51621 0x1c542198b7d0371 0x2f6c80241b99336 0x27c40df850101b2) (w 0x6e438f84c51336 0x17643898f6892f3 0x25ee26884cf0a02 0x25e438f84c51811)) (q (w 0x25e40e58d3892f3 0x1e044bd8e4d0076 0x14220dcc99b0372 0xfe458f80a71bca) (w 0x2fc44944781899e 0x24c44bcc92b1246 0x1c6c38c87810d72 0x1e0626281b90e3e))) (q (q (w 0x25e44bdc6b91df1 0xb7c69c83071e72 0x1c6438d871f0f02 0x3c9a3c0c1b9098a) (w 0x1e042ec85d70a06 0x1e823c0c4d1099e 0xa22110c99b0442 0x9f613e817d048e)) (q (w 0x24843e688a11171 0x233c36889708513 0x210c4a946d191fe 0x210e45e88ef12ea) (w 0x1862450c2891251 0x253c4a48f630cde 0x3c5c450894b126a 0x1c4c1b482211086))))) (q (q (q (q (w 0x24ac2ec859b0e36 0x171c26281b9099a 0xa2449148438f02 0x24ac1b48f170da2) (w 0xd435d89771e72 0x1ba438f871b003e 0xbc22742898dca 0x82412582870cce)) (q (w 0x302411f878902f6 0x1ba437282890d8a 0x249a104c71f003e 0x248c45588dd0f66) (w 0x201c23f8973047f 0x3bb44988f79111a 0x142405486e11a9e 0x1c6c38f83690412))) (q (q (w 0x266c1fc88430e32 0x131426684d1099e 0x22aa104c7810372 0xda446e89230f9a) (w 0x3a6438d871f0513 0x13343c082090bae 0x248a104c1b9098a 0x1a42f443f98f96)) (q (w 0x237449184df09ba 0x1c7c38d8369100e 0x8945c786628d8b 0x24c47bc8d530512) (w 0x1c5c1b486c5111a 0x82438d871f0e2a 0x1334262899b0372 0x8262fd8ba08373)))) (q (q (q (w 0x22ac46e82f71189 0x7aa17bc23f0513 0x1c2c0618d47104e 0x285c3cc8777111a) (w 0x200c404880d100e 0x31dc211801309be 0x249c4958933118a 0x131446e80691242)) (q (w 0x7ae2628923099a 0x13140f58f1112a5 0x22ac0dc82c50512 0x1b167c588be83d7) (w 0x250c2138a2919c5 0x5fc36280691fd6 0x7fc0be8e311f06 0x1c840f58307037a))) (q (q (w 0x6e400f84c51336 0x2f0475782f683d7 0x13343908b0f0a0a 0x7ac1c6899b098a) (w 0x29c4f58b1085ef 0x3c0437382e30a0a 0x266a282c99b0396 0x258c45541f383e6)) (q (w 0x1b1646388dd1246 0x141475687f90e42 0x72c1c682f703e6 0x1314266899b03d6) (w 0xdc0f341eb8372 0x1b1c776823e83cf 0xd0411f41f38512 0x52c0f9863502f6))))))) (q (q (q (q (q (q (w 0x142405486e1006a 0x13440f384cd1336 0x18e414481b9098a 0x131426686c48153) (w 0x89411f41f38e42 0x2a431281f30f42 0x133431c82890e42 0x7ac0f384c51336)) (q (w 0x3e22054c4d10a1e 0x8fa17bc1e3097a 0x80c0bc82f70a8a 0x79c26681b5050e) (w 0x654174872109a2 0xc4c0df84c5003e 0x7ac28780a90dda 0xce411f41959336))) (q (q (w 0x1b1c07a879305ee 0x6fc06c81951342 0x1c8437682e90626 0x13444cd81e70152) (w 0x143c0dc84c5099a 0x2a60dc8fef03d6 0x1c840cac1b91fa5 0x3da435b81f2836b)) (q (w 0xec28084d1099e 0x190c05485c50b92 0x79c31c81b483cf 0x1c843bf8194836b) (w 0x2a428085c9036a 0x168442b40a99252 0x24cc4918195924e 0x6e426284cd0152)))) (q (q (q (w 0x6d633d856a8153 0x1314268830907c9 0xf040da41e78a2e 0x248449389310abe) (w 0x231426284cd1246 0x6d6494872111ba 0x2a40da89151255 0x24a438f8c5c836b)) (q (w 0x1c8449441b5836a 0x1b6401041b5836a 0x2a44cd830903ce 0x6560ca893283cf) (w 0x6520f5c27703a9 0x248c26681b50e36 0x131c0574195898a 0x3c401a854683e7))) (q (q (w 0x18b2078c49b0d8e 0x2fa417e420387e6 0x20c7aa40f181e2 0x312411fc4c70022) (w 0x1a4412887210dce 0x4423580f10c72 0x18d2128c4c700ca 0x13340bb83f7200a)) (q (w 0x10f403f800f0582 0x1c8465f83630882 0x131c03286370e06 0x18e47aa82510dce) (w 0x1c8426380650106 0x7ec44c42f78022 0x9f449986951f3a 0x160c01d80f50392))))) (q (q (q (q (w 0xb42178fcd071e 0x2edc266854f0a96 0x94439087030106 0x3c421e8441001e) (w 0x44263806505ee 0xbf6186899484fb 0x2edc03f800f04fa 0xbdc078802d0882)) (q (w 0x4404182510e06 0x3b12128c4c700ca 0x9f6296840f05aa 0x2da16ac8811221) (w 0x10dc13e86ed05d2 0x7439084791f9a 0x1940088083099a 0x32f416a427d898e))) (q (q (w 0x1bfc13e42d591f6 0xd42ef8b1a84fb 0xba416a42f78022 0x18bc54e86ed0346) (w 0x3b1436383d10816 0xdc0638b1a85ab 0x24a449982f705aa 0xf2c3908fcd086e)) (q (w 0x20c266800d04fa 0x9f626380650022 0x130460d80371635 0x9f40fb86371fbe) (w 0x440418e7b0062 0x1c842638065001a 0x7de263807f04a2 0x1ba40bb842d097d)))) (q (q (q (w 0xb0c23a84710dce 0xc40fb8703057e 0x7403284cd1cf6 0x7de6cb84c700fe) (w 0x9f60168391197d 0x7dc16ac2fd1b2d 0x7de263827d00fe 0x122c0df86c701b1)) (q (w 0x20c26682f71b32 0x131c03286390022 0x7dc39082511eaa 0xbde00884c70106) (w 0x3c7868b7d1ea9 0x154426684d30bbe 0xbdc1c88703022e 0x4404181f70e42))) (q (q (w 0x7de263806504a2 0x3d7447c88011129 0x13540fb425192aa 0xbde1838d3283ef) (w 0x20c1998fa51ea9 0xf9626380650022 0x275a1f9cd7f0fe5 0x102e21b883b142e)) (q (w 0x38c5f68251121d 0x7dc1f2892d0816 0x94600884c70106 0x3c041fb89a11ed1) (w 0x72c17182df013a 0x20c26984d5001e 0x133418480650022 0x131c0fb83e504a2)))))) (q (q (q (q (q (w 0x247c1f941f78e42 0x3eec2044251930a 0x8662fe82190782 0x17f410c876911bd) (w 0x248c49682510d32 0x131c0088083099a 0x7dc2bd83e50aa6 0xd3c0cc800e8433)) (q (w 0x2572128c4d309aa 0xd3e49b89591592 0x8641b084c704a1 0x8fa10cc1f71396) (w 0x237211fc1f70af6 0x24b449188ab12be 0x131c0fb82190aa6 0x8642be8ba28433))) (q (q (w 0x44041823f0c72 0x94210cc4c700ca 0x7dc4e5821906c2 0x110407841f7898e) (w 0x143c27742198022 0x1946d086390a4a 0x94617e800e847f 0xf9626a8ab905a9)) (q (w 0x864016807f04a1 0x19431c801101e2 0x154474e82d480ff 0x1fe26a807f07ca) (w 0x104c1f48e3b001d 0x31c0988ec50a5a 0xc3426a823f00fe 0x19431c80111b42)))) (q (q (q (w 0x28d42d5886480ff 0x1c2c44d88990f7e 0x2ac5e08933086e 0x18bc34a80110106) (w 0x19431c800f037e 0x1b1c4d08035099a 0x3c24581bf0c5e 0x3bf403f86390022)) (q (w 0x1354269806503ee 0x24b42fe8efa80ff 0x440fb87248107 0x31c2948d32818f) (w 0x1fe03f831100ca 0x3c629183111a65 0x23ea03fc4c700fd 0x23d2098c8ff0b02))) (q (q (w 0x332c309421992e6 0x94603c8c7e847f 0xa411785a31045 0x1f6c3f0879d0eb2) (w 0x8be2aa8a268053 0xb561f78b0f1335 0xc240508aad1335 0xfbc3398a6a87cb)) (q (w 0x1c6c46443f38c6e 0x102e31b8a6b0e3e 0x33c61c807702c5 0xafa03bc2e101a2) (w 0x2b8c0be440f86c6 0x110629186ec887b 0x4fa245c0791e5d 0x357209fc021098a))))) (q (q (q (q (w 0x166477a44bd8c9a 0x2841848021014a 0x134640d8620814b 0x2a7a26ac50d1561) (w 0x3f62277c03b0d6a 0xa0451e450186d6 0x1cb4277428183d2 0x231417888f48a0b)) (q (w 0x204c7f042f19156 0x2b4c04688ac8a8b 0x151e7968edd09e6 0x2f8a2b5c0550159) (w 0x4922bec9311446 0x236c4a645818282 0x13fe27f8b228b07 0x25ac4ba859d12c1))) (q (q (w 0xd417981a48b33 0x175c11045ab8072 0x8822e2c5090bb2 0x175e780839304f6) (w 0x14561f585150a11 0x2aa2ecc423124d 0x2407e40ab8012 0x177e00480f881fb)) (q (w 0x2b2004c00901f5 0x2c07c40ad8016 0xf601e800e8017 0x3a02ac055001d) (w 0x144007404f809e 0x15e02b800e80a3 0x3a077c0ef001d 0x1acc330400f81d6)))) (q (q (q (w 0x3e62638b8281d7 0x165a07dc4cd0799 0xa4c68f43cd8c06 0x134635984d08b2f) (w 0x105a301c1491239 0x17ec4424417858a 0x151e27685468c43 0x2920d5ce810355)) (q (w 0x9c1d640a587ca 0xeb61ff84dc804f 0x18e14880630561 0x1b650f806d1a89) (w 0x1bc2312c6851915 0x28d42b88a2d08c2 0x2ca2230c6df10ee 0x27c134464d80ce))) (q (q (w 0x13142d4409f8b92 0x7431b83ef0852 0x3312214c5131492 0x28822d4c67f031a) (w 0x2cb411e45c98aaa 0x1372339c59d0abe 0x1df444d880702e2 0x2920b8c5a10aaa)) (q (w 0x16e452040a58a2e 0x1b1e0a580aa8d8b 0xc0c0e582df140a 0x58c390840c8da3) (w 0x9545ad809d0062 0x2dc401080cf049a 0x3c429180790916 0x1dba370c3031042)))))))) (q (q (q (q (q (q (q (w 0xa94379472d8612 0x294451a8869148a 0x147427547698bf6 0xbbc1458d088eef) (w 0x1b6c51b8dd485df 0x1e0642282de8eff 0x1ab654286ad1a75 0x1d3420881910c25)) (q (w 0x14c0a2800a8f13 0x14c0a285de80a7 0x1e4e2dd8dd680a7 0x1b23cec9971335) (w 0x2ce4553406d8abe 0x1f2e2af88048f67 0x21a23e6c56517f1 0xc0458142c7858e))) (q (q (w 0x16cc04584f28fc3 0x1e9c3258e2a8b67 0x28445e0464b8ab2 0x89455f8ead0076) (w 0x1fce65384cb1b4e 0x1dea406c63914e1 0x201c30684e100ba 0x1a44a44827907e)) (q (w 0x3a4c6d448439166 0x21164128d8f00a2 0x3cd205bc2f1016d 0x1a8c3af485784f6) (w 0x219638f89328ebf 0x2cc20dac5e50369 0x21426680cf0bb2 0x33140ee8e3f1103)))) (q (q (q (w 0xf0441f88070f7e 0x13342ec41dd9246 0x2216498888d0de2 0x1efc0ee888118f9) (w 0x19ec1e08885100e 0x231447a89311246 0x1c84485830f1242 0x18e401083e50a1e)) (q (w 0x1c7c49981b51c42 0x143e36c899a83bb 0x22060ee87211eb1 0x25144bf867b0411) (w 0x241c14988811316 0x7743218e310a1e 0x1c84187871f1216 0x138a0eec1b51c42))) (q (q (w 0x24841e08cc513d2 0x1bc4446883f100e 0x248c05785d90cf6 0x6d439081dd061e) (w 0x6d626287211262 0x7762ce8c6b1ab5 0x82631a8e1905cd 0xba418785971155)) (q (w 0xf446da8e3e8a1f 0x14a44558ae7011a 0x242c47a850f0dda 0x1efc2d3892903e6) (w 0x3bac07c450f9026 0x169c494850f0606 0x1d640658ca28a1f 0x143c446889b03d2))))) (q (q (q (q (w 0x1c8449881f31216 0x169c2dc85bb1252 0x242a287c9251266 0x143c44d8c1303e6) (w 0x3d40e748819266 0x235c5bc8c230d1e 0x357460b869506d6 0x220449385b11b12)) (q (w 0x287444d89251266 0x1a942da8a528d1f 0x221631d8a709103 0x1df63be8b3714e5) (w 0x169e2ce85a70c7d 0x1b4c11a825b137d 0x18ec561425b8d9a 0x1641a185e2912b))) (q (q (w 0x22f651a823c9143 0xf0444b48bf9062 0x3a9c24c8668918f 0x36ac1128ead0a2a) (w 0x22da28ac0a1191e 0x1a5c49548c98ce6 0x24aa46dc92d0c6e 0x95412846fb8df6)) (q (w 0x2822128c30f0a46 0x2c8c59d8c970b46 0x9443f788371156 0x12c4491888d1122) (w 0x24842fe822f047a 0x33e40108615124e 0x8be4628efd1262 0x18e434d869d1252)))) (q (q (q (w 0x237212ac6fb11b6 0x231423b89311602 0x18e412a87ef9252 0x9ba12ac92d0df6) (w 0x23da12ac2550e3e 0x2346af48db9a5a 0x31cc2dd8ee891df 0x32c67e8759104e)) (q (w 0x209c2d4874c91f3 0x15cc47c888d107e 0x23e61e08b8d0ae2 0x95612a8cc100c1) (w 0x24842588a891245 0x24cc38d8254920f 0x24763c3892c84ab 0x330412a491f918a))) (q (q (w 0x287c1a3861084ab 0x164585434794a2 0x200c54c8d5e9287 0x4438f87ee928b) (w 0x24cc188830f125a 0x1fbe66089131982 0x3f3a4aeccc11225 0x8bc2288807111a)) (q (w 0x77c0df81b91dfa 0x13141b4899b0c5e 0x257413780110e3e 0x24b434e869b0fde) (w 0x6e637d82550d2a 0x6e431684fb0dd9 0x6e637d82550d2a 0x2c8a117c3090881)))))) (q (q (q (q (q (w 0x2484498847712a2 0x13ee49689271252 0x13c234dc8bf1645 0xa5c14a8813188e) (w 0x2f8c32587a7111a 0x1c6c27d464b8b3a 0x251a137c26f0022 0x9bc49244fb971a)) (q (w 0x13ec4b0426f8372 0x257449844fb926e 0x22fe1c48ea08fdf 0x192a4a8c3d109f1) (w 0x23d449683fd0c2a 0x1fbc13786fb124e 0x2f8a030ccc100c2 0x1e1c49389d5111e))) (q (q (w 0xc0c39288dd0022 0x36b23c3c6ef1042 0x17b425280b312a2 0x20dc1d984df1642) (w 0x22ac2be88071026 0x169c491888d1122 0x249c23b8aaf0e5a 0x1e1c49986ef0022)) (q (w 0x1fbc4628061125a 0x24a466086fb04de 0x401a030c7ef0cf6 0x192c47a43898712) (w 0x185433d8927125a 0x443f7892907fa 0x1bec13780610712 0x186660893304aa)))) (q (q (q (w 0x18603081b91249 0x4fa0dcccc110ca 0x21c4d242558666 0x3ab419c426f8116) (w 0xdb413b862e8afb 0x1c2213bc339088e 0x126c227436d9716 0x1eaa325c6630cce)) (q (w 0x1bee2658225138e 0x21123c3c1470bbd 0x3512422c3030da2 0x2232432cd471142) (w 0x13c2450c23d131a 0x13741d985eb1c0a 0x1e6e444879a92a3 0x143e032850f1fc9))) (q (q (w 0x1cc2444caa11b71 0x138e6dd84e30082 0x138c22b83bb0871 0x1a9409989a30fee) (w 0x201c384870d04ce 0x1bc44438a17111a 0x25aa271c53d0cf6 0x9944ab85b1095a)) (q (w 0x37d42eb87fc895b 0x226c409850e8baf 0x143e49980af1f3a 0x204c4928b7f1fc9) (w 0x143c1b6889b12af 0x10a431b879b1266 0x1a3a287cfd30666 0x18dc3cd852512ae))))) (q (q (q (q (w 0x24cc7e983330852 0x10b42fb81508d1f 0x13bc562854f0a96 0xe3c2b581c91d06) (w 0x18bc34780af1b32 0x24cc28786951982 0x7431b879b0a4a 0x1c947e983330852)) (q (w 0xe3e006864a8393 0x10b676f8f7505c1 0x852277c0a11d45 0xe6c62a86570d3a) (w 0x1d543a887a30e66 0x12a4062450f8bfa 0x180414c8aba818b 0xf843f183c48a97))) (q (q (w 0x1b6c50986d28a9f 0x55c0438ecc8ad7 0x12a42cf85ea8bef 0x167e1828d708953) (w 0x13c2347c51f1885 0x28e23cdc5390746 0x28d40f047e38aca 0xbb61768b6483c3)) (q (w 0x14fa4abc3b309d5 0x1d6421c80d70b46 0x96c14287a50fea 0xa8436f40d7846a) (w 0x1b3c0e181f884b7 0x5ce0b982848387 0xfdc24b881b0ef1 0x34620fcc99b075e)))) (q (q (q (w 0x15545664497814e 0x84128453f8db6 0x381c0cb84ca8ef3 0x371c0cb899a8feb) (w 0xb7c2cf82e69037 0x257600780308b3f 0x30fa4afc6971379 0xbc66c49638ae2)) (q (w 0x34b445e881092d7 0x266c38f8929124a 0x18e4359862f037e 0x1acc40688f51156) (w 0x1c6c4988011124e 0x254c2138a5c917b 0x109e1b489610b32 0x20cc59d823d1271))) (q (q (w 0x204440989a9146a 0x24e22ccc4f114ba 0x254e4d483c10b3a 0x254c26e81851011) (w 0x18b41e880110b32 0x1a6c49a41858d66 0x440c2894b1292 0x18b41e8842709f6)) (q (w 0x1dbc00883690d66 0x266c078871b0e3e 0x1acc188862f037e 0x3e720c2c8bd0c72) (w 0x2a1a1b4c36d015e 0x4c438444278bb2 0xc7c42c41319356 0x24c218fc62d18f6))))))) (q (q (q (q (q (q (w 0x2444a244fb9f1a 0xc144fe459999de 0xc22ecc2e705c2 0x87407780e70886) (w 0x1c6c497469b844a 0x22f60738d068edf 0x22c64718b331161 0x22c4545884311c9)) (q (w 0x287c26f87d913ba 0x2492421c6db10ee 0x64a458c9271516 0x22c447f88e70bf6) (w 0x21dc3ec88430bb2 0x3c2c0ce45d98db6 0x236c49b484380b2 0x2eec1e085e91272))) (q (q (w 0x27f22f4c52f062e 0x1142458c2e705fe 0x22c418b85e91776 0x352415f88430a5e) (w 0x137426f80590bb2 0xce410e833b01aa 0x21d454c8877143e 0x11465ea899b0db6)) (q (w 0x252c4a48a8b128d 0x1f6419d80d508a2 0x2f544cd86db10ee 0x14ec61587e488a3) (w 0x12a42ce8d6907c2 0x25bc4b3895b1646 0x1f6454c883708a2 0x1b6c43b887510fe)))) (q (q (q (w 0x163423784731336 0x1c743b788bd0aa6 0x4432389ad0e36 0x51406a874317b6) (w 0x11545ea80ef072e 0x87419d80e70062 0x56a1cbc3870672 0x56e780839304f6)) (q (w 0x9ee4a3855512b1 0xc0c422804d1b55 0x99c164876288a3 0x24450b8a430e1a) (w 0x1b62164ca9909e6 0xfbc3ce446f860a 0x3a7a297c63b08e7 0x9a457c899b014e))) (q (q (w 0x2c74271453b8b8e 0x1bc44438a170faa 0x138e2af867b11da 0x2f14197823319e5) (w 0xcc02287a310d2 0x32ac684848d012e 0x26ac445837118fa 0x1412119c7c50526)) (q (w 0x1264319448d8c76 0x2e9416f45058cd2 0xb8c36382de8bb3 0x369c234838e8bd3) (w 0x1b1e6e0898088d3 0x1b6649485a71249 0x226a05ac0b51abd 0x24cc4b68c851966))))) (q (q (q (q (w 0x1dbe41b89508ec7 0x1d323cec2cb09e9 0xb6a33bc6790cee 0xb6e17182e10346) (w 0x15d233cc28b1181 0x148427547a38222 0x1d64047872a9087 0x1d6e3ac875a811f)) (q (w 0x132c26281cb0559 0x22f60d18b789163 0x1cfe258873f15f9 0x29ba460c6d10995) (w 0xb0a46dc38313a2 0x13a426548e58f16 0x23b62d9875889d3 0xe9a49ac66d19b5))) (q (q (w 0x39541c943a78a3e 0x1c5438b84a29273 0x1ec47274945974a 0x101449c49499e26) (w 0x22cc2ce88b4880b 0x84410782729167 0x208c22c81568423 0x27fc54c879c84e7)) (q (w 0xe401a82f288b3 0x201c409876e85e7 0x378a3b7c88d1122 0x1a2c0e5879d844a) (w 0x252e03987f30996 0x4fa4a8c6a51345 0x1a9c140413f8dc2 0x254e10e8d788503)))) (q (q (q (w 0x8161028247040d 0x32b436780291031 0xa634b8a7d1fe6 0x1afa027c00b009d) (w 0x91e4b08265047a 0x99636e89e30c25 0xbe44b446bf82fe 0x39d473689f685f3)) (q (w 0x15fe2c7858d0afe 0x163649d8d2512dd 0x29d433181a30879 0x10f65bb83d90d2a) (w 0x116c1e2808f0fb5 0x20dc43e8c530566 0x3a0a047c6db10fe 0x45c02943c5888a))) (q (q (w 0x206620e84ea8fb7 0x1c624b0c79f1345 0xe0c611496785e6 0x90c708866692d3) (w 0x31141b382590d72 0x2bfc160811f081a 0x5dc0e842438022 0x198c235876a84b3)) (q (w 0x9643fe87150cd2 0x14c776476b9c06 0xe0c7078a3b03a2 0x2bfc1608243023e) (w 0x26208fc0110ed6 0xfa4319809984e2 0x1acc317862d07da 0x188407242438022)))))) (q (q (q (q (q (w 0x212442f8a770362 0x1dae2958dd28363 0x31f242fc6050c65 0xe3403247b38f66) (w 0x25d60de8fd092e7 0x14f24bbccb10ef5 0x201c2b084df0206 0x25e644c87d91136)) (q (w 0x25f61dd85ff0c19 0x13724bfc6950c59 0x204c50f889b0b4a 0x83c4dc45a59022) (w 0x194414c84350862 0x83e4278abb0c9e 0x222a08dc11b02cd 0x2562218c5a116ce))) (q (q (w 0x10d64b7893b0ba2 0x183427089770195 0x20fc4038813146a 0x213e33d889b1132) (w 0x1be2121c1850485 0x27544468a45054a 0x200c40488071576 0x18ca152c5fb0cf6)) (q (w 0x6e479046f982f6 0x222e59288f69013 0x106020810301c1 0x38646f80691159) (w 0x14f409984871529 0x1c3438482670a72 0x2512081ca170faa 0x187c2178a3b07a2)))) (q (q (q (w 0x2d340ed89ef11ba 0x6e449588c5125a 0x215425286cf0c1e 0x1cec41f8b3510c6) (w 0x3d14770888d111e 0x24a42b481b9173a 0x1c4c2844133894e 0x2ed406781fd0b8a)) (q (w 0x2847d281330a2a 0x129c1848f150a2e 0x76e237899a8267 0x29626c8133014a) (w 0x144c099c5691f19 0x63c45041fd9252 0x24a449588dd118a 0x11be2538011124e))) (q (q (w 0x5fc243c8a11255 0x11bc1818e0b0a2b 0x24a426c8335191a 0x7f40528011124e) (w 0xc1c23740a5894e 0x4a476d8ecc83fb 0x116c1cd8c3512b6 0x356c29c853d0952)) (q (w 0x20dc26e8cef1a42 0x201c4098b350faa 0x22344438891107e 0x2142b48d4716aa) (w 0x33dc1d1412985c2 0x4a2237cc3509e2 0x2d8c485838303fa 0x204c14f8b3b08de))))) (q (q (q (q (w 0x14e44488837111a 0x351c44387d50a7a 0x29436c89290ad2 0x4a62538011124e) (w 0x137c02c85150581 0x15a46a3888d100e 0x24a409488dd0606 0x4a62538011124e)) (q (w 0x44493851515fd 0x221c11e41fd8686 0x29bc06a853d0faa 0x15a41a181fd1eee) (w 0x1b6400889271252 0x29609484a7014a 0x201c094c88d0479 0x18dc1c48dac88df))) (q (q (w 0x2d4427888ad07a2 0x201c26e83b31026 0x129c44680a50962 0x24942f584a50bda) (w 0x15a444888370db2 0x8f449343899252 0x24a425383890022 0x2f6c219899a8713)) (q (w 0x224c1c444338d66 0xe2428384a7014a 0x129a1c4c0a5094e 0x85c49045158e32) (w 0x1b642b48b3b0716 0x129c49480a507ca 0x2a1c44888370712 0x29457c89290ad2)))) (q (q (q (w 0x10b210bc4a70a2a 0x129c10b86bd174a 0x85e05283890612 0x17b402c815301a5) (w 0x2244403883709be 0x19ec3728aaf111a 0x84216849d0c5a 0xc2400889290ad2)) (q (w 0x129c10b87130db2 0xe241f284d90e5a 0x85c389880d014a 0x85c38b84a7014a) (w 0x135c75f40a5894e 0x3b8439f892081a7 0x18bc26b81ce842f 0x3d121c4c01112ce))) (q (q (w 0x90c2b489250ede 0xcd431b852b014a 0x90e36c8929094e 0xccc121852f0815) (w 0x124a121c4a7066a 0xcd431b851307de 0x102e0528243003a 0x4cc239c63908e5)) (q (w 0x3d12205c40b1252 0x12762b484938376 0x145636c80a51252 0x129c0c282430816) (w 0xe24069862e830b 0x15a424980110d66 0x1b6405284a71252 0x61412184d90816))))))))) (q (q (q (q (q (q (q (q (w 0x34c31b813281a7 0x348464840d39252 0x200c1e1818100c6 0x204442489d50f72) (w 0x2aec20483dd0f2a 0x63c43487610dae 0xa2c68b85fb0ace 0x30d455e413385d6)) (q (w 0x61647d88e3048e 0x90e2788cef0745 0x1d945b18c570081 0x17b46c682430256) (w 0x356c29c853d1676 0x20dc26f8d5919de 0x224440388130faa 0x15a411e888d110e))) (q (q (w 0x120c0c0875c8083 0x204c10082b308b2 0x223444788870f4e 0x23a47bf823d0cf6) (w 0x1b640c2804111b2 0x249c49485690dde 0x34c05284a70022 0x168c21c87a68083)) (q (w 0x6c43fd89a30d2e 0xf0c003872f0c42 0x218c15982970776 0x38ac6dd816f166a) (w 0x2284446888f146a 0x15a411e8b8d0cf6 0x23644748f7f000f 0x129c00889271252)))) (q (q (q (w 0x10427680d3014a 0x228433c8e2a830b 0x24a42b485fb0cf6 0x2942538011124e) (w 0x8063ea853c8363 0x201c3b2828b1115 0x4a62b485fb0252 0x31fa123ce2d1251)) (q (w 0x6c07f81d71bee 0x5fc23f87c70622 0xa4445082a51b76 0x18f428982470516) (w 0x13642fd81b10252 0x34c02081850ad2 0x129c0088927014a 0x106069892b1252))) (q (q (w 0x13c2094c2eb1189 0x17ac49284a51632 0x11e46d1884a830b 0x201c217841d0842) (w 0x124444687a71b66 0x1a347a28ee10dda 0x353c28a852b061e 0x13642c989290ad2)) (q (w 0x34c36c8011124e 0x1bbc02084a7014a 0x351c0618e6a8363 0x201c4468109155e) (w 0x24a42b484d909be 0x1b6414f8011124e 0x16402084a70636 0x14ac18789d9104a))))) (q (q (q (q (w 0x129c008804109ae 0x2b47a9410989b2 0x2b608d8ab902a2 0x15a41a181bb0de9) (w 0xce405689528237 0x24a4084811b0e86 0x10426b80a50db2 0xec1c384d90022)) (q (w 0x129c0d886bb0d72 0x249c2378928815b 0x7320d8c4a70022 0x199424787570dd6) (w 0x3674017821d049e 0xecc15f8d790586 0x6c426f84dd00b2 0x136426b81090236))) (q (q (w 0x1b6400889290ad2 0x2b402084a7014a 0x1640a980cc815b 0x356c26f85ed010a) (w 0xc3c4ec81ad0213 0x2cd441b849d0a56 0x223444888071026 0x249c49485691e8a)) (q (w 0x1b6402084a70022 0x2b40dc80a501a6 0x15a44338924815b 0x2b436c80d31252) (w 0x46e1498e2e815b 0x23220d6c673114d 0x42208dc1ad0236 0x22444038813106e)))) (q (q (q (w 0x14ac5438925111a 0x10436c8569061e 0x24a42538011124e 0x46c4854041866a) (w 0x249c05280d3015a 0x10449484a70022 0x17ec0034041924a 0x2b63c3833e800f)) (q (w 0x249c495800711e9 0x34c05284a70022 0x1e494804109da 0x1c7c020ca490391) (w 0x353400340a58a4a 0x27c58f40d39256 0x29ac31883130d6a 0x18dc1f782d51682))) (q (q (w 0x136400380a501a6 0x2fc558409f8dde 0x133c76283131c3a 0x18dc1f782d51682) (w 0x27c78785250e3e 0x1c052871f1266 0x308a04fc6ef09b2 0x74c0ea81eb04f2)) (q (w 0x27c2398f58814b 0x1bbc003871f1266 0x24942d884e2813f 0x34e7c0880a817f) (w 0x10bc06a86610676 0x14e429e836b0d2a 0x16c46ae8d891012 0x221c50b87d5124a)))))) (q (q (q (q (q (w 0x249c2af86ef150e 0x1c7c49984d9015e 0x2fc4934109800e 0x136404f80bf815e) (w 0x27e003871f1266 0x46e48580051265 0xbdc33d8219055d 0x1c7c49986ef1eb2)) (q (w 0x22ac1468069000e 0x3ddc485811b13b2 0x1c7c2928041013e 0x237437784d9000e) (w 0x1c38f85250082 0x362020c6ef09b2 0x1fb204fc6950346 0x136449384270abe))) (q (q (w 0x360a0d6c0410dde 0x6c6453867b00d2 0xb344d5809f0009 0x7843de88990362) (w 0x2bc4858ba3086e 0x24cc10c81ad00ca 0x16003871f09b2 0x34cc60b80650959)) (q (w 0x46c0f083111132 0x136438f89331216 0x140da85290dde 0x2fc020800711ba) (w 0x1c7c4998005036a 0x237402084d9000e 0x24cc0848e40800b 0x10400381b50e3e)))) (q (q (q (w 0x2fe2af8b8c813f 0x25cc17b8927072a 0x1c7c4998529013e 0x10437784d9000e) (w 0xe347ac409f800a 0x1c38f89330dde 0x2fc4934005800a 0x38433d87b4817f)) (q (w 0x10404f8927017e 0x27c0578e40813f 0x1c7c49984d9000a 0x2740684005800e) (w 0x28d4432409f82ba 0xc7a05fc005143e 0x34631c80d9078a 0x1a9c06888f91189))) (q (q (w 0x1c38f89330d2a 0x2bc48580650dde 0x248433d892509b2 0x28d406540d18082) (w 0xda444d8899104e 0x19ec1e0805f01a2 0x24cc4558921124a 0x242c02080070e3e)) (q (w 0x2da065c4d9015e 0x2bc21b80cb00fe 0x2de003871f09b2 0x2dc493855f09f5) (w 0x3e3205bc0410dde 0x249c065c55f0082 0x36601f82ce81a3 0x8fc2dd818d1385))))) (q (q (q (q (w 0x16ec42740e197be 0xd2c3a68759177e 0xa042b9857101c2 0x23141e08b8d00be) (w 0x104499867b1242 0x2bc4858437124a 0x23d426c80070e3e 0xc3c06880651a66)) (q (w 0x136400380b70a52 0x72c3fe40b7800a 0x24b2068c15b1b32 0x330438588991bc2) (w 0xc0c003871f1266 0x14a404f40e1800a 0xc0c38f80d1108a 0x22246ae41098042))) (q (q (w 0x1c08480e08237 0x136403280b7000a 0x249c05789730082 0x2dc26c867b0236) (w 0x386003871f1266 0x24cc6af80bf1021 0x250a05fc0070e3e 0x24b4412867b0bfa)) (q (w 0x25cc0e581091242 0x2fc4938065015e 0xdac3fe82e1010a 0x10400384d901c2) (w 0x249400280b70606 0x140658154800b 0x3faa003c923000b 0x78c1c740418e3e)))) (q (q (q (w 0x249205bc22517aa 0x142c49086d90fd6 0x1449189290a3e 0x32345d988f4817f) (w 0x32e377892908ee 0x2ec435186a101ad 0x186457d83bf076e 0x1f5406589210962)) (q (w 0x223c44388c510c6 0x17ec33d8dbb031e 0x11dc05f8487047a 0x3c3c4998011124e) (w 0x24ac02089290dde 0x32e0028964817f 0xa2019c0330f51 0x1a744d14029879a))) (q (q (w 0xa6c10740d799d6 0x126c58f40e190d2 0x42633386631caa 0x13c427a808d1165) (w 0x296436f88751532 0x11844e1411b898e 0x57636f88751486 0x33ac6e68bb91379)) (q (w 0x21d454c887d10c6 0x6b63ed8338831b 0x84c19c87db05cd 0x14a0d8c27504f2) (w 0x6d619c834106be 0x6ee6f782950599 0x18920e4c5cb0e51 0x25720e6c5fb0d5a))))))) (q (q (q (q (q (q (w 0x1a6c01d843f0892 0xd020e9c223043a 0x7ae2be81d78fb6 0xc0451f8ab91a91) (w 0x188c3038db0841f 0x1a7c36283d91522 0x91e3ad856a843b 0x872127c1151a91)) (q (w 0x21d450b887d13b6 0x4dc09d84f2843b 0x183c2c58af484eb 0x15f213cc17f0336) (w 0x266c0e582250ff2 0x16c3bd8ec6852b 0x28d43e1818f0e9a 0xa5e36f887714aa))) (q (q (w 0xa962508e550bc1 0x524157c1170bbd 0x39da0a4cbd51dda 0x15fa167c9ad0dfe) (w 0x89443d43138b22 0x210443b431f9336 0xfe01f872e866b 0x57a1c4c2631529)) (q (w 0xa44399415f9a42 0xe8e03c8f0a872b 0x1734537805305c1 0x2ad21dfc3010706) (w 0x404b43c58c16 0x652382930466 0x2c42021c04301b1 0x2844cd8bc11d5e)))) (q (q (q (w 0x3663508e46812f 0x8ce1718df51b55 0x132a1e6c5551245 0x2fac6cd407d80fa) (w 0x2274431889b107e 0x5fc1b284ca87bb 0xe341838b9d0c1e 0x226c41f801f07ba)) (q (w 0x218c0dc86cf04fe 0x3624492427f913a 0x10260dc893306cb 0xcfc2758787009d) (w 0x17cc10583810766 0x148c5ce86511796 0xe440dc893301e2 0x2dd4262896d0dfe))) (q (q (w 0x218c644827f0dde 0x226444e83dd10a2 0x14cc03984c50812 0x13e0dc86ef16ea) (w 0x1f437289570be5 0xc1c499801f033e 0x10bc1d9847880fb 0x3c45ce864f0be6)) (q (w 0x25b46c084a500fa 0x13147fa8c890d9a 0x22741ee885110c6 0x1bbc5ba80731132) (w 0x39d41ae81b91266 0x102203ec70306be 0x14cc027807d098a 0x1f61c6894a809f))))) (q (q (q (q (w 0x2cd44318beb0b19 0x31dc384889b113a 0x13c03e84c512da 0x1bbc5ba85530a66) (w 0x249213fc71b1266 0x1c241eec89b1052 0x1f7456a44099256 0x10442fd818b0eca)) (q (w 0x102446f8937127a 0x226c59a858d0ab6 0x13144b68c770e12 0x2dd4299807300fa) (w 0x9fc38d89330dde 0x9fe4f9892c8317 0x24b2056c0ad0671 0x19ac056820b0ca2))) (q (q (w 0x2b60dc81f70e06 0x14e41dd8c5911bd 0x155426e8b250a7a 0x201c40987d91a62) (w 0x226c44c8979107e 0x249c4b6834f1b12 0x1cc18d8b7509b2 0xd3e00289310fde)) (q (w 0x143f78b751e3d 0xb5631b82d48813 0x20dc26e83b30309 0x226c44f88071026) (w 0x61649285551b12 0x1fbc5ba801d1252 0x174c492440b800a 0xc1c7448421810a)))) (q (q (q (w 0x18dc16a896d0816 0x2dd449384090e5a 0x2492204c0050fde 0x18f45a0840b82e2) (w 0xd3a213c933060e 0x1cc495842703ce 0x24a44918933124e 0x24c21a7c6ef16ea)) (q (w 0x1cc0f34449800e 0x155472b887288b3 0x3c1c44d88131c96 0x2c5417081a306d6) (w 0x24da230c927060e 0x1554531869f0ba6 0x10d4493855510e6 0x11644b68461010a))) (q (q (w 0x2bc4998927191a 0x2dd41c6871b1246 0x67a21ac4490dde 0x3a6c16e8bff050e) (w 0xc1c29684610182 0x248c49980731fea 0x25b41a784350dca 0x2dd41c6871b015e)) (q (w 0x2c22060c4490dde 0x67c25a843f0836 0x1c0c1ae8e751b02 0x2cd4539858288c3) (w 0xdac783889b100e 0xc1c58a82e10346 0x1c6c057893300e6 0x3e943778b75071a)))))) (q (q (q (q (q (w 0x256a237c4490182 0x24cc32a8959084e 0xec22180a288e7 0x106c20f84611612) (w 0xa1c0cf8e751392 0xdac6fc8bff0676 0x3fd4183892708e6 0x10d4372892300e6)) (q (w 0xe34057871b069e 0x2143778b750126 0x3047d2846f1ae2 0x36040cf40a38892) (w 0x92c0cf40c186ba 0x30468387030056 0x28c7a38a6d003e 0x1c6c1a784350dca))) (q (q (w 0x1cc5ba8093071a 0xc1c7fa84490dde 0xa94282401f815e 0x211c16e83eb0a12) (w 0x8947e88bd51d5a 0x27240d0899b099e 0x1c6c36440a38d16 0x266c6ff8ead0362)) (q (w 0x7c05780a3063e 0xb543778b7500e6 0x392051c4590a26 0x12453b8483073e) (w 0x1d943ec853d0a72 0x1c2444d8899166a 0x5a449185551256 0x24cc49485a11336)))) (q (q (q (w 0x28c0308b9d0e36 0x249c22c83fd05aa 0x13b43778b75015e 0x24940b889288093) (w 0x3e144b740a39246 0x21ec4e4833e8183 0x67e2aa892881cb 0x226c40980a30181)) (q (w 0x2dd4042836b1e0e 0x1c6c49980490dde 0x742051c0af124e 0x2bc0da82df0446) (w 0x135c05186e7003e 0x36aa051c0af0092 0x12426b80a30dce 0x1982051c01f015e))) (q (q (w 0x52c34a833b1392 0x1aac6b88e4f0ba6 0x1a2478e40c1810a 0x346416e8661085a) (w 0xec4060809d1a36 0x492060c055075e 0xec429c80570aa6 0xd7c26184a3085e)) (q (w 0x2ff40184125805a 0x22643ec8125135a 0x1aac04081651aba 0xe0452f85c10202) (w 0xb84313862906d6 0x25b42ed80c105c6 0x1c6c37386e51266 0x1bbc5ba8073124e))))) (q (q (q (q (w 0x18dc01080af09ae 0x20602480a3003e 0x18b41e886531249 0xe0c3a089330d6a) (w 0x204493836b0702 0x24da051c0af0092 0x25644a3827b06aa 0x5961e8897e824b)) (q (w 0x204c50b8bf30e12 0xb820d8c833105e 0xf341e740c18182 0x6c45c380c10612) (w 0x1c144b685db024a 0x135c039801f124e 0x3063778b75015e 0xcec0a8835f02cd))) (q (q (w 0x2a7c1f480ef00aa 0x11b2077ce390c5a 0xb84173862b0dd2 0x3bc35a801f003a) (w 0x176c49980c10e5a 0x12426b80a30e36 0x1bbc5ba8081015e 0x1cb407786950842)) (q (w 0x1c6c49985db0182 0x2dd449384d70146 0x20405780490dde 0x2a0c0b8892a8147) (w 0x226c4098e4b0183 0x24cc4b6870f024a 0x2bc493836b0706 0x24aa077c6ef16ea)))) (q (q (q (w 0x21417381a30efa 0x31dc49381250ba6 0x2bc38d893312da 0x24ca0a8c6ef16ea) (w 0x5441c180ef18ee 0x248c63b818481df 0x24cc4b6801d1252 0x28c077876b0e36)) (q (w 0x2dd400f89270102 0x7e05780490dde 0x2bc38d84091265 0x102c495401f803e) (w 0x249c00f871b1266 0x24a44918049015e 0x7e22486ef16ea 0x3f42024c55d1f3d))) (q (q (w 0x12449687f3140e 0x72c462801f053e 0x1ff428087e08093 0x72c02488dd1182) (w 0x24cc49285b10996 0x7c28d82f70cf6 0x24cc4938f0f098a 0x1fcc7704049803e)) (q (w 0x7a040c01f0cd6 0x2f8c49440a3898a 0x24a42ac810281df 0xb1418d80a30db2) (w 0x12404080ef110e 0x2492024c9271266 0x20644d88131ab6 0x24ca024c0491fd5)))))))) (q (q (q (q (q (q (w 0xb6c49540a38e7a 0x150c21786690d2a 0x1eac16e82d701aa 0x22644e487d917aa) (w 0x31c40518eff0212 0x7c0d181cb02f6 0x24c45ba89271266 0xe4405641038092)) (q (w 0x2e7400f83130e06 0x54677f8770815b 0x1c0c056868b0f39 0x214400f831300e6) (w 0x247446e40ad9132 0x2adc7e881b1918a 0x54444c80ad14a2 0x12449880731266))) (q (q (w 0x40240d040ad8206 0x2b20d0cfd1156e 0x24cc49389290b42 0x13a056c04916ea) (w 0x24c400f87ef126a 0x62c41a80e4809f 0x2cd43ec804f044a 0x544756889b1132)) (q (w 0x3a04183896d05be 0x249c49980ad098a 0x124498831316ea 0xb8a027c103003e) (w 0x24cc45886e7122e 0x7ac74b40ad924a 0x24147f8837f01ea 0x13c03e81030c6e)))) (q (q (q (w 0x2b400f80491262 0x13c03e87ef098a 0x7c0248931124e 0x12600f84cb0206) (w 0x2a3c447885504fd 0x7ac46d820b0686 0x13147078e6f0612 0xe0c00f8bc10396)) (q (w 0x12438f80611262 0x5ec0eb8be6809f 0x353c0a68d5280c3 0x1f426280aa80fb) (w 0x7c0308e0f0612 0x177a03ec0490706 0x2f9c70f81170c06 0x13c03e82e71ba2))) (q (q (w 0x132c024871b0706 0x132c00f404f803e 0x2b640580b680fb 0x25ec08b8a111476) (w 0x25a45ea8eed044a 0xe0c38d804f00fa 0x45c70d40498092 0x131c024404f8056)) (q (w 0x25ec69b401f803e 0x1f628d85f88093 0x1a5402483870bdd 0x1eac1a183590df6) (w 0x24c41b5801f0996 0x365423440b780e6 0x2dc06940e5844a 0x34e26587ab1392))))) (q (q (q (q (w 0x33ec7e8851f1775 0x27c40df863907ee 0xb3207ac4c5001a 0x68c46e828b0252) (w 0x226c3df80f50342 0x25b46aa86c90e22 0x5040f1893300fa 0x1a54753803b13ca)) (q (w 0x21ec017846708ca 0xe3c6d38dff1e06 0x1eac26280e501a6 0x131c05b84cb044a) (w 0x1f61b5801f11ea 0x18cc302871b1f01 0x192c0a3801f0092 0x131c2648787005a))) (q (q (w 0x1f6265807d066e 0x12542fc40b78a9a 0x218c60040d38942 0x2f5408b80ac81eb) (w 0x11946d340ad9dda 0x17e40568da308e2 0x3940a4851b0e42 0x2f5408b85df027a)) (q (w 0x1f42658eed098e 0x292411e858c8207 0x1bb47e8862703aa 0x7c27582b70576) (w 0x39401a80b70d2a 0x45c2ef80370752 0x224440f8b3517aa 0x369c21785430fae)))) (q (q (q (w 0x249c08184c50db2 0x132c77680d5098e 0x151c492412980fa 0xbf41608ddf0c62) (w 0x139c37486e507ee 0x204c094851f0a46 0x369c2178543103e 0xdc06a84c9003e)) (q (w 0x249c77681170bbe 0x131449886d9098e 0x132c5ea83570206 0x20fc78d412980fa) (w 0xb04379817f111a 0x4f649884e70dd2 0x1f542c684e50a79 0x1bcc4468887166a))) (q (q (w 0xaec7e880a51492 0x1c94359813d09d6 0x7c094866b08ea 0x3941a180b70d2a) (w 0x131c4938eed01aa 0x40c26289310db2 0x1f42658bd51b46 0x1f426584c7015a)) (q (w 0x10bc6308898814b 0x24cc6388da706da 0x40c052871b135a 0x2f54776811701aa) (w 0x131426389270996 0x1f603e80b70d2a 0x145c28483ef0329 0x2a42898a4c814b)))))) (q (q (q (q (w 0x3a9c42b86c9014a 0x150c06a8eed1e06 0x1cc77f88990fb2 0x10bc43d8dff09ae) (w 0x89438d89331b4e 0x1edc03e80af124e 0x2bc493871b1266 0x12442f40a580fa)) (q (w 0x2f543d580e70e36 0x89405289c9135a 0x1f4057801f001a 0x296694862c8093) (w 0x19a2054c0910e61 0x1f405786330762 0x2fcc0c38814815b 0x2941e883e9024a))) (q (q (w 0x239c0b888e8816f 0x1d8c14588e111c6 0x249c47a896d016e 0x7c4cd80b79266) (w 0x39638d8073015e 0x39419d80510b01 0x2b4111803b01ce 0x26b44e4804900fa)) (q (w 0x3c19d40518dfa 0x14401c8605016e 0x1cc03e80af003e 0x27244d6899b0e36) (w 0x196c223400f8092 0x1c6c4e4801f001e 0x24a409988c4801f 0x14649188f5124a)))) (q (q (q (w 0x1f4057871b12d9 0x7c02888dc815b 0x146056807d00e6 0x317a05bc07311b9) (w 0x34841ce8b250b4a 0x39650f886909ba 0xda41e886950149 0x394408889917e6)) (q (w 0x24a44958599194e 0x12418d8923124a 0xa2c02880ad001e 0x24cc00f88f5016e) (w 0x1c6c03e80af124e 0x21747d283f680a3 0x22641b4897f1246 0x110c21f85390fb2))) (w 0x52c639085e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,4650225376860451096516206047551847865478529048),(2,16711131221),(3,16711843965),(4,981886984288174235),(5,981891931754954907),(7,9335174027912148680891),(8,2089179),(11,64473561576999749432685049346540142616),(15,16711639223),(19,111234309981778952153522204),(20,275403362832059955023611260712606531612782600793718818),(25,167680758104094),(30,13020446739),(31,1769950939722211349),(32,136904634540157),(33,11437260579666835709971),(36,9335174026811898552483),(37,136355080093915),(38,64079857656638373778096279),(39,631420149095897933972839309467),(40,626472924181652068385397473372),(41,119857237680279),(42,13020446871),(43,13020446875),(45,11363739314099469885459),(47,69824827482185),(48,8043636202882110611607),(49,11363577186163292930067),(50,136904634491092),(53,382843905034723349),(54,1878069770197835800),(55,1342130966160039973),(56,873797844385112213),(57,139104932552885),(59,554662427453251291477529772168),(62,136904969986235),(63,136904902926505),(64,1724996311537377302),(65,227064856133812),(68,1144037462735388731),(71,1349342103609390617700497830625709786036191255),(73,9187487476534151176361),(75,8781690628809719996569),(76,100067035119783),(77,873798943896707223),(79,68010047175525681025196168),(81,1144042963648364582),(82,186345389121367836237634069674102059805292290275770459),(84,1769969085221101591),(85,963859941059395735),(86,76473745627643074754076767),(87,136903896236219),(90,314464276250868506788068753416),(92,210015244607550),(93,196819494035503),(94,15704465458),(95,136904633720885),(96,56829162303916410712687232666984734807),(97,208915598581837),(98,66527634923599),(99,136904902967515),(101,16711868541),(104,345768261779980535738209858646722517311646),(105,8818557098110100299936),(107,14463787645890925879326),(108,1657384043413250127),(112,8458787376444641308954336336240668),(113,195726492393557),(116,900776556497641522),(117,1148547663124029642),(119,1711491012092592219),(120,1121523315103834265),(122,1914153000357445740),(123,28254748722),(124,986389485746299032),(125,1044962121841442999),(126,981886984288190619),(128,67707815720608279433494664),(130,7017946483096804039786753329315858),(132,9372008968164564353191),(133,1585320401457192989),(134,6247289200000490015721345511735332),(135,66526158290973),(137,68727597400120),(141,67707704896008302564409399),(142,101167217778845),(143,42374254149429486112108457972829896872),(144,121508182917277),(145,8633932013241286017178),(146,67707742059755859945939030),(150,11437233557518980227103),(151,210015244001311),(152,115460680878412492402704443),(154,1032469801194075025035036606485),(159,616563962889415919327075696793),(161,17114603644),(167,9408897950512796254391),(170,1761370),(171,12986944728738532925465),(173,5152313940969350606445128260706462),(174,21104030033893782720988294599976140828),(175,479174404017760615732338746644401039441944),(178,127558851878983),(181,109959283826773),(182,1697926886896394299),(185,14094681636423095124008),(186,1720444883556851791),(192,1540284404713578527),(194,38551952811110745728239341375152939093),(198,13909390026511380766776),(201,66527030599733),(207,123151544180821),(210,1148547112495407279),(211,128655344189561),(212,9408915925874414665878),(213,5152348603289970918692665712615593),(214,8043636202882311872663),(215,196819493969955),(216,195728774693032),(217,9187518998980884521125),(220,16712024175),(221,107605835413450544845873187),(225,963228584357498801511402381342),(228,1148556460089401518),(230,8458710699116307488826641302667292),(233,8670884048183659610267),(237,118209782292633),(238,871613154393567495822409670677),(239,1121527164602867913),(240,229256563482677),(243,1121514518138511540),(244,210015244214319),(245,65894058083342404176658583),(248,75263897371723026096529561),(249,16711901371),(250,628948803854353911523508134041),(251,139104932937947),(252,71939757277226557825826978),(253,229263878766666),(254,631424684154141483017073074237),(255,6789212561077628616840),(256,1860038329325281306),(257,1071984270166909123),(258,8560118007651766681736),(260,77077544288008006911967382),(263,626461739957447017302272155812),(264,32342123319915156093517852),(265,1058448729051619482),(267,70729539708095723612127324),(268,100067638968377),(270,7646782888479708153755927522377758),(272,1071985918360535198),(279,1121523864859762841),(281,569516497928940579173858214038),(284,202317522141229),(286,208915598680155),(287,563009331613106212),(288,1053937981793280162),(289,56831393084210936064440901572470833205),(291,2454438986107435468576751819800606),(292,69827109380166),(295,9334894773944160854171),(296,9187487472134024011912),(298,75264155626139508274430105),(299,7647042885508448553198579452928085),(300,1035923583082487973),(301,1693419983901974565),(304,229256563875893),(306,544994933103591460),(307,210015244501039),(308,8523409194030191943830),(309,572011035054530615),(311,26297014565956549695709207),(313,3579091738696364564505),(314,188022327336991),(315,76775349875214034392236202),(316,881489780831158486840238186594),(318,1139539363350618269),(320,572016530263760937),(324,98967322034233),(330,8671010164367529828535),(331,309521582631545741180110340121),(334,19949416089176902293798930),(339,2089050),(340,102762089250996397686546469),(341,115464517409318824833572937),(342,1044962121505898662),(343,981888633555632283),(345,233653469503535),(346,210023767457854),(355,1878054924911566887),(356,15237582613719651115038),(357,124834799207891880714362903),(359,9335119983615631859876),(361,92369178271801),(374,38386863026392951834222614),(375,115463853326546462927396895),(376,100066833662009),(377,123160269340847),(378,100065759666233),(380,544964695325745172),(382,1121495824360300692),(394,74961259975859206752632996),(398,37782510954696409239478325),(399,1062978719105802427),(405,9297996742058094010394),(406,544982288719847449),(408,8523323606392395554974),(409,1121523314298626201),(410,207265324687402),(414,8634112177570030616684),(419,15385413319317581897796),(420,138545042251829),(425,2804179850670448672796),(434,1720492713923428443),(436,115461603215632674245828718),(438,1720494918785294446),(439,544996034964029478),(446,111225824470493449666609198),(450,544994382542463029),(452,2877975834164675797022),(454,136904701305001),(458,1787965339506991138),(459,9408979017502830321823),(464,12027736557651680100423),(465,959370086871015577),(466,15385025950923876761667),(467,9335174014715727093913),(470,12544200348022893781063),(474,1657393389731422249),(476,737364),(478,1531292598487588937),(479,77077064627628293817278617),(482,544989986441961492),(491,13208364209366475857993),(494,1724996311940055113),(498,1121523315238166681),(505,5050891984594594748645059640877106),(508,1531340431739813941),(512,693268487515769358554996326420),(514,72241988727621666817368238),(518,138552223965370),(519,1139511872942481556),(520,26039132188),(522,59930027720722),(523,11438125272444625674278),(524,116556621914203),(529,138552692940891),(531,5152348594222363112190563700138069),(532,9187518998432269639832),(536,38386973855495973406957600),(537,9408897950512796328119),(539,139650460467263),(541,66526158331924),(542,886472671197013395021574627401),(544,1121523864859771033),(547,9372022453122037629098),(548,16913473748),(552,616558824917712505062347260056),(557,1585320401457225797),(558,29017651170518961557438492),(561,195719647174733),(571,138553095626845),(576,1657385693016088624),(578,3615976216345591562265),(581,959367338091905177),(582,1058472919515340958),(583,15034097867),(587,8818602140153620652183),(596,1585320401323122767),(597,12986944728738533318729),(599,12987079838376353505357),(603,855784546662342809),(606,4685936915517463314482),(607,8560329699376321839267),(613,1745058),(616,9408897950511454011578),(618,1013428127551529110),(619,119861130461347),(621,737366),(628,139103053717685),(631,1040449724174753945),(639,12987642788330043269193),(641,14966522007),(643,1148544913539522743),(647,60149757574446778172859027705399836690),(648,8781695141207252492488),(663,127008023060649),(664,614085967448973804700899147924),(669,9408879932815282086071),(671,544988887333380116),(674,1896141901322240073),(676,9408681751889541669027),(677,27716444195),(679,252565158334463871949644275778),(683,14094271839098809049175),(693,66527701893168),(698,29017651170518961221894172),(700,900812289283104805),(702,927844889882189994),(706,68010268680586249377489056),(708,123709890928812),(709,139103322218668),(714,9408979009807859679388),(715,93696436884974090198638617),(719,7896062248093545185435),(722,12655038443400649728085),(723,6510338135),(724,1603328201487392809),(725,9408897946663968497839),(727,1540287703517159503),(729,1540281106178498585),(734,29017724957496355705962526),(736,1139541563380555949),(740,3800466178381640802377),(741,140202833862830),(742,846777347407585433),(743,68010047306142167665787016),(744,572013783632502857),(745,572017631923200022),(746,4787230565988221800994001728897220),(747,2832533600501276012874133114265219194678395032),(748,1148531167026667686),(750,436900847009046601),(751,981874339568910491),(753,1121499673590669460),(756,7896035226495579611288),(762,7464236252401900280334286007377948),(763,2194797021600548828694277460433986232430717612258511495191),(769,1148546563276267675),(770,139651869827254),(772,554663635456616594537331228820),(781,1612388733431930983),(784,1657521482702315599),(786,69293758047160790948467864244087668764),(799,1032282),(804,22971509232241996432949276),(806,4464526443736432091161),(809,572007186294161470),(810,572007186294095894),(814,819750800968704165),(815,9371999958215322099796),(824,1135043461243666541),(826,195720250826797),(827,1747465382212231196),(830,968378385771700377),(833,1711570176929808429),(834,229256563843149),(839,1121513418694000809),(852,524942798422984834207428886612),(854,14094924830806597451855),(855,128654940938292),(863,743160466217926712),(864,970660447901479771122325479470),(865,1053952272491208776),(866,210015244443727),(867,13135198801840038674468),(872,75264155630643657657573528),(876,15034138719),(880,75264155626141707432009881),(892,71939757218683060869193891),(893,8781708642108717629594),(896,3800443657082687078425),(917,213859441066002),(918,1121523314298642585),(919,216058464321554),(920,26374594578),(921,218257487577106),(922,1121513418693976233),(923,4612231013362035236920),(924,224855362748446),(930,27984830499),(932,9371999959316109312166),(933,123710025162926),(934,213310356422684),(935,6287735160944980050885271418634268),(936,217708402933788),(937,220457316237342),(938,222656205258780),(940,213860246470686),(941,29017208394613598349279262),(942,217708537167902),(943,215511728971806),(944,28454961202),(946,28253634610),(947,28723396658),(948,1878069771338833973),(950,3186967),(952,1720503715952058462),(953,3350807),(954,3514649),(955,8302025742198462685332),(956,75263897371732371945357465),(957,26106159122),(959,563016479579480093),(960,1044962119492493478),(961,520009945263184042463282894520155323465752),(964,14316276724451961643036),(965,130303403532450),(966,1135035757078478904),(968,3252519),(969,1720563082667417631),(971,27808430067875769167003668),(972,3481897),(973,7018560503774731604522908751822866),(975,3219755),(976,1071985918360535210),(977,29017651170518961222033452),(981,1058449279075770522),(982,3514711),(983,1540282755446284355),(984,75264118597542821405933727),(985,38386973832960382882734102),(987,123153825914971),(989,3383607),(991,3449143),(992,38386863152495940558200857),(993,208915598319661),(994,3416379),(995,3136257270044453732370),(996,1148539963388158127),(997,563016479982395465),(998,1711436583984865309),(1000,9408897951063156121801),(1001,1603340847884378153),(1002,3383643),(1004,3416411),(1007,3252549),(1008,959370087005331609),(1009,4612231004014105788445),(1011,3252551),(1013,31133418946815949517021257),(1015,136904902148207),(1016,3481929),(1018,117110136447129),(1019,3219787),(1020,1058472920455176358),(1022,1121500773102297254),(1024,1053958869560975444),(1026,66526628192329),(1027,3449173),(1028,9187532460847539142748),(1031,227055460081686),(1033,3449175),(1035,3219805),(1036,70428046532839212619825289),(1037,64987585052535419571470487),(1038,59152836550375828698353982977071194140),(1040,1121523315104096440),(1041,12765583799854018551837),(1042,828761848514101396),(1045,126034501655466357584994332),(1046,210015244394575),(1051,3514721),(1052,562982392772861993),(1054,544994935116857380),(1055,3449189),(1057,8117526769666905809044),(1059,1148521271623344298),(1062,4685968447310783823923),(1064,3416427),(1068,1135037963753324746),(1070,64684246774956993242955861),(1073,3481969),(1076,27985199154),(1077,13624737989),(1078,6863008520379243937848),(1079,9150657044279408787622),(1080,100066833408057),(1081,69520613784891155980976213),(1084,544988887534608416),(1085,129758144356522),(1088,572023679237087288),(1089,1324112719359836199),(1090,1071983718397567145),(1098,69822882502625414641688712),(1099,195720318378052),(1112,1044962121438789815),(1117,1540314641753366583),(1118,127558851878951),(1119,77077581330124838243049641),(1120,75264155630660150466355352),(1123,1603340848153141321),(1126,16711991515),(1130,4746653364357915760769616652697625),(1131,210022425419870),(1133,77076917053675704140742808),(1138,8744603467185351049364),(1142,117580653940344504654872601),(1143,12618144953603627343897),(1150,235302065496117),(1155,954873078675628119),(1161,16980582526),(1162,1121523315238051993),(1164,113812272791734),(1165,1071985918360404155),(1167,195728774594613),(1180,9372022476212050280622),(1184,75262384594563002545266711),(1188,338959457099096598894094861594618643013781),(1192,1765480880367058974),(1199,4464598513428252459064),(1200,164382223220766),(1201,186925366026317),(1204,9408911463508352622755),(1205,112712425496743),(1206,1144037465285902431),(1210,8670811988390464225443),(1213,140203773485214),(1214,195720318197827),(1215,127558852591727),(1223,98964167139383),(1225,846776796510625849),(1228,117661368910023),(1229,1761442),(1230,66527030607922),(1233,215509513912350),(1234,2877989338365145890834),(1235,31132717844420014532444178),(1237,1720444884026351671),(1238,139104127639708),(1240,2941049),(1241,2809977),(1243,8744810636617775857818),(1245,25692477869176789232009237),(1247,2804125800877313556508),(1248,216059135492124),(1250,7600900822769125843102),(1251,1071985916615409820),(1252,1139541013624758459),(1257,93694961032856553415655449),(1261,3481959),(1266,140201558532283),(1267,945879890288338208386951086135),(1270,563010433741979690),(1272,1121523314097201315),(1273,199018987479082),(1274,1071985917487964323),(1278,8707921675158453280930),(1279,3383655),(1280,13135225823437870047300),(1281,51512250320768887432064321741725777961),(1282,1121496924677259414),(1285,572015983461122098),(1288,102815747006615),(1289,3088753),(1290,544996034964373574),(1291,3383679),(1292,4686017980310755983416),(1295,3416405),(1298,139101912670389),(1301,824258248953872534),(1303,756673460834861109),(1304,1720444883154198590),(1305,481941788668870697),(1306,3416445),(1309,1121500773102297238),(1311,1139515171880214682),(1313,227057674674255),(1314,195721459195940),(1315,210015244378174),(1317,3449209),(1320,3416421),(1321,572023680512278584),(1322,3416373),(1323,27505239355246035083657239),(1324,1744982),(1330,1040432131384615062),(1332,69827109437502),(1333,1071984270166909129),(1335,1148521271623344282),(1336,1071984270166646953),(1337,196821105041446),(1339,196819964190790),(1340,196821105041478),(1347,25502392412),(1350,1585320401457192992),(1352,13208364209366475923529),(1353,8634112172071532306488),(1354,2877975834164675854366),(1355,495454789795627076),(1356,3383639),(1362,66526628192324),(1363,14093884482798926389303),(1364,130857387212871),(1365,12986944727639021772832),(1369,3121273),(1370,66526158290964),(1372,116558635663509),(1373,27716763698),(1375,1040445327000658083),(1376,1044962120431952035),(1378,14228742341),(1381,128655075156022),(1385,1540287703718486089),(1387,1603340847549161545),(1389,8389599324),(1390,31133049908326391303356434),(1391,1040435979809530006),(1392,1071983718397690025),(1397,23891632196),(1398,101167217803325),(1401,31133049908331339911020567),(1404,1148544913472151727),(1406,1657385143260422217),(1407,1121499673590669476),(1409,959370087072440473),(1410,1720444883825336407),(1414,195720318378020),(1416,1071983718196240547),(1417,66527702040612),(1419,210019539738718),(1422,210015244607582),(1424,12986944727088997507152),(1425,12986944727639021772873),(1429,544992186069606473),(1434,3449191),(1436,3137847),(1437,1585320401457348681),(1438,13208364209366475661353),(1441,544988887534764105),(1444,842274297670394025),(1447,196819762864198),(1449,1711436583582261277),(1451,69827109380190),(1452,563016481123303480),(1455,68727597662264),(1460,2877899259225504448536),(1462,481941791286419529),(1463,1540287703248609302),(1466,16711950460),(1467,1612349146651091017),(1469,1071984270166532259),(1474,202318529019984),(1481,195719646781476),(1483,23576045938027306682605586),(1486,15705358435),(1489,102266796671027),(1490,140201558532279),(1491,140202699579566),(1494,486445390779555913),(1502,1076469725167837367),(1504,1040435979809480854),(1505,1720475121737383995),(1507,1040435979876753577),(1508,107606351922296704683540516),(1511,7969898772228406386757),(1512,199023081144427),(1513,1657385143260258377),(1514,1058450378654703779),(1517,1148547113099706558),(1523,855787295844130979),(1525,1657434621417980001),(1527,1058450378654703791),(1529,1540300897656692806),(1530,1720444883153903647),(1531,11437481256048577101871),(1533,1067481766225600674),(1535,1139539911093215405),(1537,8301940156211544694937),(1543,1116991671687782437),(1545,1720475121737252923),(1546,210023768440926),(1547,1720477324451766366),(1548,1035950524204638402),(1550,1071983718196175011),(1552,9372008968161947238558),(1553,1071985916682657955),(1554,140203236450487),(1556,98967321780281),(1559,3136257265096450080786),(1561,8265123247402617921620),(1562,126458199302230),(1563,8121016370),(1564,7969853728537095381128),(1565,126458065084500),(1566,495452587550982185),(1568,186923486978125),(1571,3763473600595984924690),(1573,2804103275731411501080),(1574,210563053871159),(1576,4464526443736432287763),(1577,66527702081604),(1585,12765570287404727853075),(1588,27505866598602031528951835),(1592,139653010858079),(1593,38386272807148185243189276),(1594,70125556787483129102762137),(1595,15436079215),(1598,11437553315291949621270),(1600,12544222869319833788441),(1602,210022156984414),(1606,1121515067961434281),(1609,1720444882952609823),(1610,544994935116832809),(1613,1531277205727518793),(1616,186923084324941),(1618,1603340845535633449),(1620,136343267483689),(1621,115463853326510728799469615),(1623,68727597793340),(1624,1540282755445858323),(1627,6198790603742216781847),(1628,11274723365),(1629,186922681475101),(1631,1139540462862434485),(1632,15704514671),(1634,1603340846676647972),(1641,1139541563380416668),(1643,66527634587698),(1644,102266125508775),(1646,1761493),(1647,1540300898059345942),(1651,66527634686008),(1652,66526292525078),(1654,58830784872498),(1655,1531274456545533971),(1656,1531274456545533981),(1659,1540282755445907475),(1662,208915598368813),(1663,1603350193733214249),(1665,10330856755609085313032),(1666,14021128846211247677481),(1667,1139539913106489500),(1668,115463853326510728799469599),(1669,1744986),(1670,8264825944947636494359),(1676,131407411994782),(1677,1058472919313989790),(1678,139103993307355),(1681,94902964501753398823133203),(1683,1917037),(1686,12618009845614806229017),(1689,1121523315305283753),(1692,1148536114761744543),(1698,1531292598890307604),(1700,1139513522209980564),(1701,229254751510547),(1705,1148548761762881719),(1706,12819243180),(1709,1540284404982276118),(1710,1720444882751512638),(1711,1540300897656692758),(1713,614087780394927324580592025752),(1714,1720444882751307807),(1715,104465886920727),(1716,1540284404982276166),(1717,12618036870511374032969),(1719,1720444883825287255),(1720,117658147291287),(1722,2804202359321729925138),(1723,188022327468054),(1725,1148547113099509926),(1726,102266259726501),(1727,1144030867007455301),(1730,8120975410),(1731,8121049138),(1732,1720444884026613847),(1733,130305551278274),(1734,1540282755446251587),(1735,954864288220348568),(1736,98967321829435),(1737,9335043405377388781716),(1740,1794210),(1741,13135135745951388729440),(1742,136901614280841),(1744,1121523315305259177),(1745,112162871140533),(1747,1062978718233223331),(1749,8486331036854419472534),(1751,1139515171880214698),(1752,23576045938032805247467550),(1758,1711436585126027341),(1759,208915598680141),(1760,195721459228708),(1761,66527030706212),(1764,8121049124),(1766,202317388046415),(1767,210015244181551),(1768,1148518522038804630),(1770,1711436583582212125),(1775,94569275646117),(1779,1121514518205505689),(1781,1053968767715844204),(1782,1720571878760570927),(1784,136351657132089),(1785,11437233557519181594646),(1786,7822248249101296885912),(1788,855785096552456355),(1790,959370086870974617),(1791,1071986469458370723),(1792,1139540462862295221),(1793,11476992165),(1798,968374537346662553),(1799,1148520721666203814),(1800,119860593524939),(1801,11437553315291949621286),(1809,195720318345284),(1810,8707921675710759395486),(1819,4685968444563615367218),(1822,968387181864665239),(1825,544989434941472823),(1832,1148548761964175519),(1833,860289794953273506),(1834,139654017630367),(1837,1135028614817333413),(1847,1148544912465576102),(1850,139101912670395),(1856,1121513418693992617),(1857,1071985917487956135),(1858,959378882359926933),(1859,4464548965035050205204),(1860,1040432681274646678),(1861,1148519072331587750),(1864,1878069771338784859),(1868,1148547112495603902),(1872,1040435979809628329),(1876,1040432130579177622),(1880,9408663729243554046105),(1887,860287595661549730),(1892,13208440770560141221967),(1896,1711491017931202668),(1899,206720401080441),(1900,1139540462862434491),(1901,195719982391341),(1903,1040435979876753583),(1904,15704498285),(1906,626468995172720309192258781365),(1910,1058450378587398298),(1913,9335029894578506596505),(1915,779216205366214819),(1918,16913350765),(1919,14094370921041806483550),(1920,139651869827258),(1923,14094348423388057296958),(1924,12214296627),(1927,15436079229),(1935,1053965471529680981),(1937,918837140468826260),(1943,824258248618221716),(1944,103371644043178590817992759),(1949,103366643802266),(1950,58827563507753),(1952,1585377026507522140),(1953,1400721750908461150),(1954,208922913775708),(1955,1121514518205628585),(1958,9408767319731363627158),(1960,8228211731660604350630),(1963,846777347407683748),(1964,16913318015),(1970,226511610380409),(1979,102266662002749),(1982,139650460450984),(1984,16913375389),(1987,1917027),(1991,17114800252),(1998,1720477324451766382),(2001,10805797016),(2002,136902687924377),(2007,1884259),(2008,227055728287797),(2009,12544168813477774123045),(2015,4464494909192990515237),(2016,954852741670437013),(2019,824258248618221589),(2021,83568722632727),(2025,17047716070),(2029,66527702081572),(2030,126451958251556),(2034,1540348732519940190),(2035,68010268698602297288630432),(2037,17047535741),(2047,12214247475),(2049,1053965472335724654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2451806 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x217459d8fa51241 0x227c41b89231252 0x29433040b7803e 0x2dc1b48c850d2a) (w 0x1c0c73a871b1266 0x249c00f80510126 0x1f4057800f00e6 0x67c491400f815a)) (q (w 0x2bc493800f00a3 0x1244cd400f80fa 0x1f4491400f801e 0x3c4988049800a) (w 0x3c0248b74801f 0x17f424288aa801f 0x14478f828b1f4a 0x2bc49388dd125a))) (q (q (w 0x3c0dc807316ea 0x14498801f11ea 0x3cf446240499246 0x1cc00788dd125a) (w 0x23d449180051262 0x22e2024c049003e 0x249469687650bfa 0x1f61458813124e)) (q (w 0xdb444d892911ba 0x24cc00781b903ee 0x131400f88f50e36 0x24e02480f10e42) (w 0x1f603e8d0d12b1 0x86446e87bf1be6 0x249c77080ef111a 0x3c00f88f51262)))) (q (q (q (w 0xf4403e84f8814b 0x1b6431c89250c62 0x2940d1888d1026 0x3c4938ee101de) (w 0x12407880931262 0x229203ec01f11ea 0x1f447388e31a5a 0x3b84077888d1026)) (q (w 0x24c498800f124e 0x124078801f11ea 0x1fa03ec00f00fe 0x87c3a440a5801e) (w 0x18e42658277037e 0x24c477086f30686 0xdb444c8a350126 0x3c02481b9014a))) (q (q (w 0x7c03e871f1266 0x3bc07a888e80fb 0x124262807c8127 0x296262804880fb) (w 0x1fc0dc8093124d 0x1cd4498851b1dc2 0x3c03e80731b42 0x34b4465407d8092)) (q (w 0x34b445540939146 0x2044057c925015b 0x23d42148ee11d22 0x7c03e804904aa) (w 0x3c00889271262 0x85a05bc92900e6 0x156400781b90db2 0x249c49480b7098a))))) (q (q (q (q (w 0x12403989310022 0x22647708e90816f 0x24cc00785a111ae 0x342c03980b71262) (w 0x249205bc0491252 0x1c7c49985b1014a 0x17d446240e5816e 0x202437985630aca)) (q (w 0x6e4498829f0636 0x218c44c8a3500fa 0x24cc07288d7113a 0x3c03980b70e3e) (w 0x1cc4988ee11a16 0x226205bc049001e 0xdb446e892d04c2 0x3c0dc8b75016e))) (q (q (w 0x13140f9871f1266 0xa2c07b40e58092 0x23d4077888d11ba 0x24c405b800f003e) (w 0x124263892701ca 0x226c41f81b08093 0x1f4499896d0e12 0x2940dc80e5016e)) (q (w 0x396007804903ee 0x39e399878502b1 0x126024871b01c9 0x1aba072c5591251) (w 0x1c2444d883f123e 0x1f405b89290b42 0x6e40fb892716ea 0x3b84498871b1266)))) (q (q (q (w 0x2fc024c00f0092 0x2de4b0821480fb 0x902077ce911091 0x3bc49340f582f2) (w 0xcf439a88cd0c36 0x24c4002866f1246 0x24ac46e892900e6 0x124007801f125a)) (q (w 0x1247ac4073814a 0x2dd4377871f1266 0x2dd2039c07301df 0x1f403940418082) (w 0x1c6c505893280fb 0x7c47a80730516 0x24ac49680ef0db2 0x24c400780a50092))) (q (q (w 0x2db4490400f80fa 0x249436c892d1256 0x1c7c0078f7c803f 0x226c2ab8d0a8093) (w 0x249445585970f7e 0xc0c18788f5098a 0x3c485871f1266 0x20847ac40498092)) (q (w 0x1c7c499804900e7 0x1ca024cb750dde 0x1c7c499804905d2 0xbc2024cb750dde) (w 0x1d92039c13f1182 0x9bc44d82990c02 0x131c49386551aba 0x242c38f89330d4a)))))) (q (q (q (q (q (w 0x1cc6c8407d801e 0x3c485871f1266 0xba43768643098a 0x38da039c0490a36) (w 0x268c03e87310532 0xf4c043808b04de 0x17c2d886530caa 0x3c485871f1266)) (q (w 0x16404280b480fb 0x1b441b588251476 0x1f0447a830300fa 0x22ac0098d0b0b62) (w 0x19ec6c88281027e 0x249449088c51e1e 0x3c48584c500e6 0x12438f893316ea))) (q (q (w 0x7844e988a48027 0x357444d88990f7e 0x2e8c17484c7124e 0x34cc07888f5086e) (w 0x3c4858041071a 0x146c38f893316ea 0x36847ac40418026 0x24cc28d80130082)) (q (w 0x29645ba86ef0e3e 0x31f465b89248027 0x242c47a82931406 0x4c4914041801e) (w 0x24c2009cb75000a 0x396c40c40498196 0x1e424580210bc6 0x148c009800f04a2)))) (q (q (q (w 0xe9c3bc4073845e 0x22e009892880fb 0x29641289491b55 0x2d637080f104a9) (w 0x3c05a84ed1181 0x2b640980ac8197 0x24c42ac8a87111a 0x3c49380b50116)) (q (w 0x226a077c0cb11ea 0x1c6c4998aa7015a 0x2d4045890b01de 0x32c47a8927001e) (w 0x3f2c3d940b5898e 0xba4187830311ea 0x24cc045800f1216 0x22c2d38fe48197))) (q (q (w 0x304c44d881309da 0x169c007890b01f2 0x4406589330116 0x3bcc33585d481df) (w 0x18b432e8beb0d6a 0x1bb41568ac112fe 0x347419980130116 0x3de6cc89f103ee)) (q (w 0x1d426089ad1dc9 0x1b9408080cf006e 0x2144f8802101ee 0x13c427983cb07a2) (w 0x7dc6cc8d1d09a6 0x13b407783330196 0x218c44d8813016a 0x242c0098c13113a))))) (q (q (q (q (w 0x169c0088933001e 0x19ec76840cf8116 0x226451a80cf1262 0x4c04585a71826) (w 0x44499800f1216 0x30e425b40cf816a 0x3ec06880210dca 0x33c22481f7071a)) (q (w 0x4406580ef0666 0x33e05a84ed001e 0x249c05a89070115 0x3be19980d1819e) (w 0x32e376871b0195 0x16940c2816509e1 0x155431b85a709da 0x33c49389130116))) (q (q (w 0x9ac3ec879a81ef 0x1c2447a80911132 0x24cc0d585a51abe 0x74209897f0e36) (w 0x169c2aa80f71b3a 0x242c06789270116 0x32c1fe80ef001e 0x2d449180d10c6e)) (q (w 0x249405ac0b50892 0x2d402489248197 0x1944108864e8093 0x33e6938bea816b) (w 0x2482068c4c50195 0x24cc2d089230bba 0x22c26689270e36 0x32c024842901a2)))) (q (q (q (w 0x3de009900281df 0x9ac41180df0829 0x248c2aa85a10a7a 0x218c5f584cd124e) (w 0x26ac44c889d0fb2 0xf9438d88f51266 0x242c06880ef0666 0x32c024808b001e)) (q (w 0x248c2aa8f4081a3 0x1684384889f106e 0x7e206fc08b124e 0x18bc1fa84cd0df2) (w 0x77c007897f0406 0x19a2077c6950372 0x16421782c10366 0x201c3ec84df0a72))) (q (q (w 0x15547a088331062 0x22c49985a11246 0x1b9437384cd124e 0x1a540dc81df098a) (w 0x1c6c06580d101de 0x2bb419440498092 0x103a065c20b1c06 0x1aa44a6407580ea)) (q (w 0x10bc065866681a3 0x26b406885550a72 0x22643e287d900ea 0x19449385a1182e) (w 0x23d421b807d0526 0x12404581f50e4a 0x242c4998013061e 0x14ac06640cb801e))))))) (q (q (q (q (q (q (w 0x2484042805902a6 0x2cec32a84df0bda 0x9ac0688c350aaa 0x249c4b68807106e) (w 0x3c1c032889b113e 0x4c187808b00fa 0x124065890b1266 0x336007843711ea)) (q (w 0x33606680130e49 0x1e4988073000d 0x27f43d88c210ff9 0x1f403a84d7135a) (w 0x32c06688cd000e 0xc3c0248013001e 0x226c40980c0800f 0x24cc2d08c85024a))) (q (q (w 0x7d40f880130116 0x249c7d28013001e 0x132a039c049119a 0x1f603c807585fa) (w 0x30ec2aa85fb10e5 0x1cc47a807d04d6 0x23347d289270b42 0x24cc024808b000e)) (q (w 0x1122003c00f1216 0x1f600380738e36 0x2c0c1608e5b09d5 0x4c128800f083a) (w 0x1e4291830f0882 0x30403a80208183 0x1f412880790e36 0x25ea003c013000e)))) (q (q (q (w 0x151441940218352 0x248449286d909fe 0x4c0088927098a 0x10203ac0490116) (w 0x2ce4020407d9e86 0x10dc178807c8083 0x1c9203ec933001e 0x321203ac01300ea)) (q (w 0x4c638892107ba 0x1d438d80cb9266 0x1314024892b0092 0x4c36c807c80eb) (w 0x23d4056808a80fb 0x2b44468a86815b 0x444938559124a 0x1f6045893100fa))) (q (q (w 0x24cc21b80411e0d 0x124009800f0e36 0x1d439a82f1098a 0x1cd4262807d000e) (w 0x1060248075000e 0x2ac72a871b023d 0x1ec4e384051476 0x5ec0e382c115fe)) (q (w 0xc0c05285e902ee 0x1d439a84c50082 0x1060038049001e 0x8cc05385d70099) (w 0x11240078f470e36 0x1c02080490606 0x19426b845080fb 0x1a247088668815b))))) (q (q (q (q (w 0x363c0cd8cd90212 0x28ec0e08f011272 0x321404080851456 0x2b438d893312da) (w 0x22c009844900fa 0x1040328927000e 0x1f6181800f0092 0x321444f88371e81)) (q (w 0x19449389330b42 0x249c00980510116 0x124020807300ca 0x24aa03ec07d0103) (w 0x17ec79840ad81d2 0x24cc4b6826b0b4a 0xbc42aa8f470e36 0x3c48582e91246))) (q (q (w 0x23d4493808b0026 0x204003807d0892 0x206024804100ca 0x2cc1ce89a7116d) (w 0x31f409684a90086 0x20dc26f84dd082e 0x226c44f88070f7e 0x168413584310e1a)) (q (w 0xa4c38d8933086e 0x1554007890b11ea 0x30f446240438116 0x1f402184488167) (w 0x1944938081000e 0x10449180490082 0x1bbc3f78b3c800f 0x6e40594041973a)))) (q (q (q (w 0x3c4858293000e 0x30cc46a404391ea 0xc3439a8f47115e 0x124009800f0086) (w 0x174a021c533000e 0x251c499865f1282 0x3d1c4a784490e36 0xc0c00380490e6a)) (q (w 0x2ac052407d8086 0x28143fe814b098a 0x226c59a861d0346 0x22c49985a1190a) (w 0x6e41818049173a 0x115c6344081800e 0x14f429c81690736 0x131411684cb0db2))) (q (q (w 0xb0457f807b06ce 0x1f54307860d02fe 0x1bdc4468887107e 0x24c477e855903fa) (w 0x1f449180810e36 0x3c48580430606 0x1c5ce808b0026 0x4c06340438092)) (q (w 0x144c5e7407d800e 0x19b4366860d07a2 0x1044968ced0126 0x24c40dc808b003a) (w 0x20ec3b28861000a 0x1eb43b089db1576 0x3c48582930ece 0x1c47a8049173a)))))) (q (q (q (q (q (w 0x10603e89270086 0x3d1c38d81311265 0x1d9444d8041061a 0x3c48588f50526) (w 0x6e40248b9d0026 0x249c02180051262 0x109a020c00700fa 0x24c4493808b0e36)) (q (w 0x120c4d24093800a 0x14f429c80dd073e 0x226414d884d0fb2 0x94c2d08c851c6e) (w 0x52c38d83931266 0x5a46fa87fd06d6 0xc0c0498233009a 0x155449881b90082))) (q (q (w 0x249c02184d9000a 0x22c007890b00fa 0x24ac0248007173a 0x37c49940418092) (w 0x6e40fb80410e36 0x249c38d8081000e 0x124495800703ee 0x24b451988c48087)) (q (w 0x10c47a82931256 0x1c024800f1216 0x169c3f589208087 0x44493855914b2) (w 0x10449189310116 0x24ac0218931000a 0x10c00987250092 0x124009801e8087)))) (q (q (q (w 0x2eb2026c041000e 0x248c028892d0cda 0x4c493892b1242 0x1c03f80490082) (w 0x10602684c50086 0x1c03a81b901ed 0x21466f89248087 0x68c44d8a051026)) (q (w 0x23d40fa80a30ee2 0x1c6c49985a104d6 0x249c49180051262 0x4c007890b00ca) (w 0x1240038b9d0116 0xe9c06040078082 0x1e0208043000e 0x224441b8b231241))) (q (q (w 0x24c42ac8a87124a 0x44493808b0e36 0x24c451788dc8083 0x10439682890e36) (w 0x106003800f1216 0x242c00980070111 0x1060208043801e 0x2fc498871b0085)) (q (w 0x104024c00711ba 0x136078892a8083 0x1d6020838d1255 0x1041c68e810195) (w 0x17ec47e407d80ea 0x24944908d6b0f5a 0x22c03e8011124e 0x242c03a80411d02))))) (q (q (q (q (w 0x10600388dd001e 0x10a03ac00711b9 0x147c7407d871a 0x104491807d000b) (w 0x248c028870080fb 0xa34009892b1156 0x1f4032892700ea 0x1d6007890b0082)) (q (w 0x1f44908fa50091 0x249c04585c900ea 0x2494020807d00ca 0x104491807d1256) (w 0x12649184c50083 0x1d6020800703cd 0x323404480050091 0x242c02080750a26))) (q (q (w 0x160038013001e 0x24ac34f85fb1c6d 0x22c03289270b42 0x1449984371746) (w 0xfca020c00f000e 0x379c10c84371746 0x242c47a89330112 0x140038013001e)) (q (w 0x131403984c50082 0x12626280728083 0x1eec5e188bd082d 0x24cc007890b142e) (w 0x138203ac00511ea 0xf0403480751006 0x248c46e89211156 0x18e402489150432)))) (q (q (q (w 0x13140208007000a 0x1d4024804280eb 0x14405640499256 0x145d180131246) (w 0x1944938041000e 0x3c26280490c2a 0xbac41c8f8e8083 0x1447a88dd118a)) (q (w 0x10c007890b000e 0x24c423b831c8087 0x1c46e800f1216 0x10425880130db2) (w 0x126008871b0116 0x124490868f00e5 0xca2024c0430622 0x312c5b48345041a))) (q (q (w 0x2e8c257818100be 0x226c40984370162 0x1b642f8810b0f8a 0x22647d289210962) (w 0x20dc021800711ba 0x1244998aa7113e 0x2494007890b0026 0x1447a808b0082)) (q (w 0x1342e8892680bf 0x248402f8923098e 0x10c02489331f4a 0x2042021c041124a) (w 0x1c6c6ad893103c2 0xbb44998011124e 0x1b6402188ab011a 0x23d402088dd124a)))))))) (q (q (q (q (q (q (q (w 0x4c0458007000a 0x30ba002c00f1216 0x1e26e84df00ce 0x3e00281c90e31) (w 0x4e33181d30cc1 0x10619c82af0681 0xac02940439422 0x24ba024c1230452)) (q (w 0x248c39b804d800a 0x249c02fcefd1262 0xe0c17082e90022 0x1961c18bc10996) (w 0x5ec02086030681 0xb9c008806503a2 0x13c00540418706 0x6f4091860300ae))) (q (q (w 0x441738041038a 0x1240d640418706 0x34c39440498246 0x3e8c08c89c509fa) (w 0x10c0bc81450b3e 0x140c6a9801100c2 0x141c18df9060a 0x261c4f68980809f)) (q (w 0xd0c3c68065800a 0xba400880430416 0xc142818d530d2a 0x14a033c3831bf2) (w 0x440338a6f009e 0x234464a88ea809f 0x1b7443b88510ca2 0x1a5477e892f173a)))) (q (q (q (w 0x203c43a4067800a 0x135c02686dd14b2 0x19c6a9859b174e 0xb408a8e6f1e46) (w 0x2140a28053138a 0x10c027820b02f2 0x1240308e0f05d2 0x14e00883830082)) (q (w 0xcec1a182e90f19 0x1240308e0f00a6 0x19e00883830082 0x2e9c3638f51181d) (w 0x1a544468d53107e 0x19c446980650de6 0x82c0308067130e 0x440248043009e))) (q (q (w 0x14c19d83430082 0x17a020c0050706 0xba410f89270996 0xe0c0f582711c1e) (w 0x10e02080110072 0xd0402b81170015 0xb9c6e882710672 0x4402080350086)) (q (w 0x1439440418706 0x1417a892e8087 0x21a42ff8c688093 0x13e3ec854b0a82) (w 0x14e5d3871717dd 0x191202bc0050c81 0x14393405f800a 0x196002872280c3))))) (q (q (q (q (w 0xc5a033c0050631 0x144374073800a 0x1f60028ca880eb 0x12a03fc0050629) (w 0x146b1404b800a 0x22e00285308103 0x2f1a002c0051be1 0x71444a82051aaa)) (q (w 0x13cc49240938c76 0x214051c9b30db2 0x145d28c14814b 0x1b6c43a8a1705c2) (w 0x76c36c861505d2 0x1446e82fb1156 0x366449340ad9852 0x249c02882568167))) (q (q (w 0x1b6c5ab89330022 0xdc08085211246 0x6c49482e9015a 0x22ac0ed86d9124a) (w 0x2374614800505f6 0xbec45581db014a 0x296614800511ba 0x24a4491805102bd)) (q (w 0x2b42908076815b 0x20dc76d84f3010a 0x21fc5288a1f1532 0x249c36d887710ea) (w 0x249436c80a50096 0x1417481db0036 0x237417d88ab1852 0x1b6456940778c2a)))) (q (q (q (w 0x1b6c43a8a99124a 0x2b62a88926814b 0x30a400281db0149 0x1dc49082fb1156) (w 0x76c492407791ba 0x99c0978782814b 0x28d450b88370f86 0x21d443f856f0ada)) (q (w 0x1b6c5a1887910ee 0x24e00d8092817f 0x3060e28b1705c9 0x27468c8aa909ed) (w 0x2c1449680c1010a 0x3060ed8925038a 0xf441468d7b0179 0x249c7078d691216))) (q (q (w 0x1b6406089330022 0x285c54c81db124a 0x24ac0e286db10ea 0xbec49488ab00ee) (w 0x30a400282e911ba 0x21dc0f0814280ef 0x306707890b0db6 0x56c5e340c7838a)) (q (w 0x27d404d40cb8636 0xec5de899907e2 0x2f1c5a48e891a36 0x31c0e280cb1216) (w 0xbec45581db07fa 0xdac5e340cb85d2 0x1b6c43a8a170e16 0x31c49980cb1982)))))) (q (q (q (q (q (w 0x14614807711ba 0x27474440c785d2 0x237417d88ab018e 0x248417480051852) (w 0x30a400282e90126 0x27646e82fb1156 0x24ac49689b1169d 0x12f449340c7813a)) (q (w 0x9b442682070096 0x24cc63b82df06d6 0x27449582e91d16 0x76c49281c10036) (w 0x30a446e82fb1156 0xba4060404b800a 0x30a446e80770382 0x14642e740c1800a))) (q (q (w 0x33628c85848197 0x153a068c63b117d 0x141c21940d38732 0x4600883be81bb) (w 0xb2a06fc1350f2d 0x111449340e993fe 0x3c6226892681df 0x249a07bc44b124d)) (q (w 0x16fc49340f98af6 0x4062e1892681f7 0x249a079c0f3124d 0x14cc22940ed81da) (w 0x456299844e8207 0x2a08cc53309ad 0x14cc07e400b8a66 0x47e29985de81fb)))) (q (q (q (w 0x4a004c5330011 0xbc6c940139bfe 0x9e01180268247 0x39d401d82230af9) (w 0x12ec25c8931125a 0xecc2128a451b92 0xa84151890b156a 0xba400d809f051a)) (q (w 0x21dc52889230a4e 0xbec45583d10db6 0x14614807711ba 0x17ec6c2809d1256) (w 0x3612092c09d1256 0x17ec46e8dc30542 0x4a61d9809d1256 0x132c2758ef71d09))) (q (q (w 0x7fc4998f590b0e 0x12e401d81c10182 0x4940658129084a 0x6c04f809d07a2) (w 0x22ac29382e91852 0x1403b88dd05f6 0x32e124892a8183 0x354c38e83491215)) (q (w 0x24ac2fd80cb1266 0x127c1f38c19024b 0x4a627684b9084a 0x1a5435c8a971259) (w 0x49649585cb024a 0xecc09280cb1265 0x6c04f803b0252 0x30402580a50a4e))))) (q (q (q (q (w 0x1404e807705d2 0x237417d88ab1852 0x242c1c189328037 0x98c172832f0e16) (w 0x11431181a304ba 0x1d6404a86a30522 0xcaa025c0850eda 0x2e5c6a9871d008a)) (q (w 0x1a8c365893306fa 0x4e42cd86950d3e 0x542038a77008b 0x1f1423d804b0e8e) (w 0x98c15a409f8272 0x181c0d18db11d62 0x101c0228a910c46 0x22ac0258747002a))) (q (q (w 0x18fa00ac1390f8a 0xec00a85b90b5e 0x2a645958b6f013e 0x218c3f889db142e) (w 0x1b6c43b887d10ea 0x5645581db124a 0x4e40d2821d1265 0x2a645958b6f0b36)) (q (w 0x94c06386db10ea 0x24ac00d8921002a 0x30a403e82fb013a 0x237403b8005131e) (w 0x30a400280a505d2 0x5646e82fb1156 0x248400a83d90149 0x24ac61480050036)))) (q (q (q (w 0x237417d88ab013a 0x6e0e58780802b 0x70a022ccb10f35 0x244397404b81ae) (w 0x21dc070887480fb 0xc7c4f28bd4813b 0x6bc39c409f9336 0xf7c3f287e90e5e)) (q (w 0x195c1928540814b 0x30642887d90daa 0x1dcc04a8cf70a79 0x25623e83e10fd2) (w 0x3434484990229 0x2640e786630cd2 0x1c7433d8930818f 0x132c01585948197))) (q (q (w 0x10fc55f8e53197e 0x198c07584991d32 0x25ac7a8402b8d66 0xac5d2814f022a) (w 0xa9c02180dd0762 0xae359866301d6 0xe0c0098a3f0085 0x19ac35980cb0056)) (q (w 0x154171401391ba 0x4c69340cb8bd2 0xc40908cbe8027 0x19846be821b087e) (w 0x354c5d2887b1336 0x8206bcba70e32 0x45401681670012 0x83c006817b0cce))))))) (q (q (q (q (q (q (w 0xb8417f825903a2 0x1c5469c84b7014e 0xa9c06b86b912f6 0x882004c4c50e3a) (w 0x8601a80390d76 0xb8c06481ef04b1 0x13cc02c80851e5e 0x21d450f8a9909be)) (q (w 0x37f201ac30110ee 0xbfc701403986b6 0x28fc55c82bf0586 0x3d206bc35b1b5e) (w 0x200a070c33f1e76 0x97c05b40eb8402 0x3d607c8e00816f 0x48676f8e3d05c1))) (q (q (w 0x158406d80eb09b9 0x3ae2ce85f681b7 0x214443182b30051 0x21f40c481910fb2) (w 0x1b6c6e48c5310ee 0xcc0b940299202 0x49607b86608067 0x4a636d8a1315f9)) (q (w 0x28d44df82370de5 0x2b6c43b856f0ada 0x4a436d856b0d4e 0x1a9c142412f8962) (w 0x180411d86488263 0xc2099c60d0c26 0x49209ac66101de 0x254438441258d6a)))) (q (q (q (w 0x254209ccdcf17ea 0x116c069413d8d4e 0x5066738970827f 0x50e2fd86a107ad) (w 0x292c3b2825b0c1d 0x21c40264147907e 0x53602487f50293 0x132c3fa81bd0bd1)) (q (w 0x66c169414f898a 0xafc15e807b0062 0x5341748a250fc2 0x53c1694151809a) (w 0x57e0a682e902b3 0x5965ce8d271625 0x2e940b289ad10f5 0x2141b586551266))) (q (q (w 0x342c52c82e305be 0x380c026817f005a 0x6c245802f1bbe 0x1e4174882500be) (w 0x210a00dc14d02a2 0x1e400d8165878e 0xba40a781510b1e 0x5340268159029a)) (q (w 0x12fc0ce401b85d2 0xe8c0918ddf00be 0x53666e80790072 0xb0c15f819700e5) (w 0x566683807b02a3 0x22c0b3c3ab1b15 0x2f9c1388bfa8117 0x5c646d88470706))))) (q (q (q (q (w 0x5e64288bd11b5d 0x452004c0210011 0x592010c669157e 0x35bc685416580f2) (w 0x21d450b84c5124a 0x6c499892d0dba 0x2e745894185809a 0x28c46ae8958830f)) (q (w 0x14740b384ea8313 0x35bc492416780f2 0x285c499818b925a 0x10020cac6e310ea) (w 0x22d40a0811b011a 0x21fc3ba893b11fe 0xa72046ca590dc6 0x36146c680471176))) (q (q (w 0x167449685fd112e 0x29640b4808d1ab6 0x2a6418d829f0996 0x1b8c43b8a5110ea) (w 0x19ac153808b00b2 0xe40a68dea811b 0x1c74026801b011a 0xe60c287030cd6)) (q (w 0x25bc5a783ff12bd 0x361a046c9711276 0x13208dc92d1e12 0x50201cc039034e) (w 0xbfc065408d811a 0x3445881cb00be 0x33a00fc01f0996 0x234496892b0d2e)))) (q (q (q (w 0x218c4ed801f184a 0xe43f086e310fa 0x61438e87030cd6 0x132a00fc04d0036) (w 0x1840b3803982b2 0x3f72046c01f0e06 0x5fc17f805f1162 0x13404682c3057e)) (q (w 0x1c0c3358d0700f6 0xab47ee408d803e 0x1fd40bb817f00be 0x13466e84cb059e) (w 0x22c00f87030cd6 0x1c0c03d808d0e3a 0x249200fc01f1a0e 0x13a400f408b9ad2))) (q (q (w 0x1c242d08958803f 0x2bc494408d9b12 0x3d9454c82a7015f 0x61438e804d11ea) (w 0x8ac1798af8819f 0x32c15c817d048a 0x536265800d0396 0x3aa0a7c2ff029d)) (q (w 0x36422d8d8d0fa6 0x24ac05188c50b66 0x183445589250db2 0x2a644ed8b9d054e) (w 0x294443f883710ea 0x21f4431892910ee 0x534026801b0dc6 0x1c7433580cf02e2)))))) (q (q (q (q (q (w 0x1c0c067814f030a 0x132a067c4e9098a 0x50206cc0cf02a2 0x356c27a8d7701a6) (w 0x1d438a8bc1010a 0x21d454c82a70c2a 0x13ac52c81870dc6 0x1a446ef845508ea)) (q (w 0x136438181230f16 0x7c1fe804d0036 0xb0c0bf8d270e3a 0x36406782bf05fe) (w 0x1a4203ac4e9030a 0x1e40b287030246 0x1d600f807509d2 0x13ac16783b30d7d))) (q (q (w 0x13400d80610a32 0x1ec381866b003e 0x1d2067c0751a0e 0x1acc01040398072) (w 0x380c3c58fdd054e 0xafc264817f05fe 0x1ec06780390586 0x1c0c683866b0d12)) (q (w 0x1702010c075009a 0x2ba01cc39712f6 0x23d437188751532 0x86274802080eb) (w 0x13ac33583b304c9 0x1484026801b0e06 0x8403c82c302fe 0x342a00fc4e9003e)))) (q (q (q (w 0x5840664021832a 0x11e40818499006e 0x132c685800d0dfe 0x163c1b183c70976) (w 0x35744924037944a 0x21d450b8933015f 0x6c26284370dc6 0x7c685835b009a)) (q (w 0x1d2067c71d019b 0x13400d82a7098a 0x9ba066c0cf019a 0x357c5f9854b07a6) (w 0x242c4928a4303d2 0x342c49089331156 0x1b8c43a8a171532 0xd6c026801b098a))) (q (q (w 0x5ec08440cf803e 0x1a2415b80cb0396 0xdc26584eb0992 0x33c26283c70a32) (w 0x33400f8a250b1e 0x32e1918542806f 0x9bc398839f1576 0x268c6b48d5b010e)) (q (w 0x152c52187d91532 0xdd41b9887710ea 0x249436c86df1432 0x24cc45589291216) (w 0x6c01b84c51a16 0xde00f835b009a 0x2d46c6869d04dd 0x24b40c685fd15d6))))) (q (q (q (q (w 0x2144528854b1a4e 0x21d454c85b310ee 0x23a05ac2a70dbe 0x35ac1ed80eb0cfe) (w 0xac49585fb0b5e 0x356c2d980b50d12 0x276c54c88371ad2 0x21d443f854b04e6)) (q (w 0x249436c86df10fa 0x136445589291216 0x11541ad804d0036 0xdc38e82a7144a) (w 0xde262801f019a 0x16c464288b1182d 0x24cc3fa8d0b00be 0x1b8c43a8a1706b6))) (q (q (w 0xdc66e892502ca 0x6c00f8a250b1e 0x2fdc11c408f809a 0x4b41ea8b691896) (w 0x12c44118a8d0526 0x24a436c88f51ad2 0xd6c48589251242 0x1f6415380b108aa)) (q (w 0x1eec43e886310ee 0x21fc41b88751532 0x23c66e871d0dc6 0x28942c7803702ca) (w 0x2d6026801b003e 0x377c0b181ef0191 0x32617082e30716 0x21452c8d5b1251)))) (q (q (q (w 0x2d424583010192 0x1c7437188751532 0xdc03c808f054e 0x13400f836106c6) (w 0x2dc4f9401b8036 0x26141c28908803f 0x285c002818b11e2 0x2ba01bced710ea)) (q (w 0xdc685408f886e 0x16c477f40378036 0x23c057ca590996 0x21d46858a17006e) (w 0x13426289331dae 0x6c0028020806f 0x23e0578d0a8043 0x16dc47d80011221))) (q (q (w 0x305c3858d0b1aba 0xdc058808f086e 0x1eec50b88770042 0x6c00286dd10ea) (w 0x1c7402684c51266 0xf445888c848003 0xd945f985b10d2a 0x21d450b8a991266)) (q (w 0x342c2658a590db6 0x24a000c04d0002 0x13140004005860a 0x1edc43640018e3a) (w 0x3e1c4ce402180ee 0x1f3c46e837b0516 0x3bfc13387930ea6 0x285c54c8a430312))))))))) (q (q (q (q (q (q (q (q (w 0x1dc52c86df10ea 0x131463884cb0036 0x134685831b0002 0x2c4449540379266) (w 0x1a5449083d107b2 0x285c54c808d17e6 0x296436f802110ea 0x342c26284cb00ee)) (q (w 0x401b8933009a 0xe7c08240218036 0x185c43440038006 0x1cbc3f3804707c2) (w 0x13cc4d1875d0006 0x1c34384879317e6 0x285c54c8a4304ce 0x1b7c43b88750fb2))) (q (q (w 0x132c0b4807714b2 0x6f46b340039a16 0x1c3460b84f306d6 0x22443a8a171532) (w 0x1dc52c80030dbe 0x40268c710996 0xdc01083fd0036 0x24407340039266)) (q (w 0x249403a88f50162 0x2b2c01440218256 0x2ec57940299206 0x19d4043850e806f) (w 0x356c0ab84ab19ce 0x1b644968d271156 0x21fc41b88511252 0x21dc52888751532)))) (q (q (q (w 0x237449082a70dba 0x131426581690636 0x403b800314b2 0xc142a440478036) (w 0x366c6c3828b11fe 0x4fa043c8dd12e2 0x24fc044cce7018a 0x247c7548020811b)) (q (w 0x2340858a8d0f5e 0x16746ad8d69010a 0xa9c26c8047010e 0x1314265816911ba) (w 0x21dc5288a590c2a 0x21fc41b88751532 0x403b80030dba 0x2a4a010c04d0036))) (q (q (w 0x4262801b00ee 0x18b2010c04d0042 0x35ec35981bf00be 0x248421e892a808f) (w 0x24a46b483d1008e 0x21d452889db1532 0x296436e887710fa 0xc00d82a700ee)) (q (w 0x132c01082250002 0x72c1044021809a 0x1364044892c810f 0x167443f883707fa) (w 0x1b7c43a8a991ad2 0x226153861500ee 0xd041af8603023d 0xe0c173817b17ce))))) (q (q (q (q (w 0xa2c05e408d854e 0x1364044808d0052 0x21401083fd11ba 0xa9c26589291ab6) (w 0x21d454c8a590006 0x400d80770dbe 0x16742a14029809a 0x10bc3d580d51252)) (q (w 0x1acc66989f506be 0x23d2044c225054e 0x5a449580a3006e 0x1f64044887d13b6) (w 0x131403b86df10ee 0xa4000800314b2 0x3a201bc01b0996 0x13d447f896f0bf6))) (q (q (w 0x22415380371ad2 0x21dc3ec88751532 0x296400d80770dbe 0xc00084cb0052) (w 0x19c02b8c74806f 0xb9c170848f037a 0x5141fd83c71b4e 0x25ec35c8e751392)) (q (w 0xe0c4b488471dda 0xdc112800d0036 0x1b7c43b87d90112 0x6c000807714b2) (w 0x8426584c50006 0x20c010c04d0052 0x403b86df10ea 0x374404340298036)))) (q (q (q (w 0x35a46ad83d1010a 0x246408a4037854e 0x31c6698bdb005a 0x35ec5708c1d0132) (w 0x35a41e884d1008e 0x1acc15384cb14b2 0x21d454c89290992 0xc00080770dbe)) (q (w 0xa6014801b0042 0x249449480370995 0x131436f88751532 0x6c00080770052) (w 0xa3461b40018006 0x8446e890b1256 0x602680010036 0x26da001c28f0729))) (q (q (w 0x7a00dcfc11572 0x2e434c8dcd0276 0x4491401f963a 0xa633e80d68043) (w 0x134496816b0041 0x31cc2b0864c805b 0x348c39840378b6a 0x331456b806f0daa)) (q (w 0x1be4fa80b2808f 0x1eaa041c2ab14a5 0x39d401880b301da 0x1704037c06f01de) (w 0x21e4d68134810b 0x56a044c73115ad 0x2367508a650296 0x266c30282250f41)))))) (q (q (q (q (q (w 0x196476c408f9236 0xec07980ad01de 0x214048c6b70d6a 0x1044044408581f2) (w 0x244080803a8113 0x341a048c6b70d6a 0x2be1ad80d70b9a 0x13bc03380a715bd)) (q (w 0x1adc35a81210076 0x1044023890a80cf 0x166c3ac879f010a 0x1e4c63b86a7027a) (w 0x10ec087870b0e1a 0x29443238a431aba 0x2a6450b88770f8a 0x248c1e086db10ea))) (q (q (w 0x1a5404740478002 0x222053c047124a 0x43c4d1875900ba 0x25c2db88ab0876) (w 0x21dc52880a7010a 0x291c02389250782 0x1c2c3538c770d2a 0x21d450b870d0b36)) (q (w 0x22600089230db6 0x4cc36a8231064d 0x1e242d48ad7198a 0x1d6429b874d0822) (w 0x32842db8805021e 0x1a9c044890b09b6 0x11c3858a470e1a 0x21dc3e28a1f14a2)))) (q (q (q (w 0xf0436d8875142e 0x2492023c0011246 0x1a5438382c9011e 0x24aa044c8f506f2) (w 0x29e6c48b77010a 0x16f404281431255 0x331205ac59b0bca 0x2de20886cf046a)) (q (w 0x16d408787590e9a 0x166c05380b51942 0xddc1bc80890e12 0x21dc50f8a5111ea) (w 0x285c43e89db10c6 0x248c1e086db10ea 0x22aa044c0470002 0x24941968097812e))) (q (q (w 0x1a943538a9504ea 0x4491869518ee 0x25a05ac2c50636 0x29cc495832d00ce) (w 0x29c54a892504c6 0x1c24041859b0276 0x2bc00a88dd016a 0x2241628bff0b16)) (q (w 0x21f44ed87f10636 0x1b6c43a8a99142e 0xdac00089230782 0x152c01f4067808e) (w 0x2a643d784f30876 0x237475088c4807f 0x36c63987890b52 0xfc49281551942))))) (q (q (q (q (w 0x1a94383813d0eb2 0x21dc50f8a5118ee 0x285c0f4836b0782 0x449186db10ea) (w 0x10445e9403f86ea 0x43c3ac88170aee 0x290c26e8d890d82 0x21f44318877143e)) (q (w 0x21d450b81e90782 0x2dc63940838db6 0x32842da810f0eb2 0xfc384808309b6) (w 0x10dc48581e906ea 0x1bbc1e0804700ce 0x21dc50f8a510bca 0x21d450b887d10c6))) (q (q (w 0x248400089230db6 0xd6c14a402d805a 0x11e0778cbe807f 0x3cea016c02d1265) (w 0x21c01d835f01da 0x24408080fb0b82 0x111a033c0f9010a 0xfc047899b044a)) (q (w 0xb4026403f86b6 0x20e6608a68805b 0x1b6c1b5817910ed 0x24cc660892d0106) (w 0xc2c00d4085809a 0x6e1ad8d49057a 0x7a034c0691a05 0x51c42988611136)))) (q (q (q (w 0x37242fe828f0322 0x24cc49688dd1b0e 0x214693831b009a 0x1b6c1908334803f) (w 0x17f40418d851216 0x13400f892d0d32 0x1a2c037401f9266 0x3b419f406f81ea)) (q (w 0x3d40378d070cb6 0xaa2037c35b01f2 0xeec1d286110a6a 0x287c52888690006) (w 0x1e4c1648a948107 0x1a9c03385b11aba 0x285c18d8c770d4a 0x21636d88751532))) (q (q (w 0x1c2c3c981930711 0x23742fd836f1d92 0x19c037892b002a 0x285c54c80851b12) (w 0x1b6c43e887513b6 0x19e18d801f124a 0x270420883c31c45 0x132037c9a30eb2)) (q (w 0xbc65f406780ce 0x3612017c9ad010e 0x24941498c7d0152 0x21636d88750f76) (w 0xf44674897d04dd 0x10442e68b111156 0xbc07f83630166 0x21e000892301f2))))))) (q (q (q (q (q (q (w 0xf846c2839f0195 0x16c46ae8bf30742 0x285c43b87d9124a 0x22636d88751532) (w 0x249444280871b21 0x21e36d887714a2 0x21c40248c03005d 0x21c47a8085002a)) (q (w 0x1ce43f4808901f2 0x152c3c9813d0eb2 0x1b6c43a8a171532 0x31dc34f86a50d4e) (w 0xb41fe89251216 0xbe34a8067003e 0x64455806911b9 0x7640028ea115be))) (q (q (w 0x1964023401987fa 0x2cc5e08d71015a 0x1adc35a803b096e 0x5400c8d90808f) (w 0x21fc3ba8087008e 0x3e400089230db6 0xa6c6c240198e8e 0x24ac2fd8a7715ba)) (q (w 0x166c1b587590032 0x1c2c7ce81e90f26 0x290c2a58d890e12 0x21d44ed8a171532) (w 0x249448586db10fa 0x19c00f802d005e 0x9e47ab4019809a 0x66c2c5402f86b6)))) (q (q (q (w 0x6600c8932808f 0x19e1f78b111335 0x128c40d8ac50101 0x12e41f580a105b2) (w 0xe041bf803b09aa 0xdfc3a540698052 0x10aa034c02900d2 0x15c00e86c90972)) (q (w 0xbc0348e0d06fe 0x9a200ec50d0052 0x18d2017c067092e 0x1adc3a5405787de) (w 0x1cc2017c067005e 0x325409e806380c6 0x19ac46e82ef031e 0x2644858663007e))) (q (q (w 0xfbc02b88c513ce 0x295434a8c770a5e 0x21d43dd8a1710ee 0xb400f80190dba) (w 0x23d449980011246 0x63c03180828103 0xfc1f188c511ba 0x13b41fe86150a5e)) (q (w 0x554000892314aa 0xb1c539403f8fce 0x1d7401f892b0bf6 0x1c2c384813b1346) (w 0x242c0aa88811b9e 0x21dc47a80811356 0x21d450b887d13b6 0xb400f80190dba))))) (q (q (q (q (w 0x4ec1c4403f9266 0x554440870b0e12 0x1b7443a8a170636 0x9401b88aa80c7) (w 0x14242de806f0142 0x1c2c356859b06ea 0x18c48581e9190a 0x29e4539802707a2)) (q (w 0xbc4958c770bf6 0x248c499803f058a 0x294443189db142e 0x1b7443b887d10ea) (w 0x143427685e50002 0x96016801f0032 0xd6c70080470579 0x20fc16e801c804f))) (q (q (w 0x1c2c3a5889b0a12 0x1a41b58bbd06fe 0x76017850d0052 0x17ec4858c4d1f39) (w 0x26b44958c77004e 0x1244388c030a5e 0x9e00a82e911ea 0xd1c4ed83bb0149)) (q (w 0x21f424485b70536 0x2d5c50a8d8510ee 0x7448585fb0db6 0x5544958c770bf6) (w 0x24cc00a8027005e 0x401282e91246 0x7c00c84ed07fa 0x33c200cc04d005a)))) (q (q (q (w 0xc3a8401d8ac2 0x30bc7d986108007 0x64030401f8522 0x5fc7e388aa8033) (w 0x2c3414d800709be 0x21a42a580230ac2 0x21d404e8a51143e 0x1c7400c402390ee)) (q (w 0x35d400d88ce804b 0x15846a5827d1c02 0x3a1c26f88ff0aa6 0xd6c6a4899300b2) (w 0x5fc2fe8a1f1942 0x294457583bb1b92 0xa9c01086db10ee 0x242c01280010032))) (q (q (w 0x35a00dc11b125a 0x41ad83830022 0x309404540278032 0x152c14d892b188e) (w 0x242c01186970182 0x21a456b892900a2 0x2a645288d270bfa 0x248c36d887710ea)) (q (w 0x400c892d054e 0x6e012801b004e 0x266c0bb824f0f55 0x27a011c35b0ff2) (w 0x1f2401d8023135a 0x8e1ad839700a6 0x94153800100a1 0x4640ce40298032)))))) (q (q (q (q (q (w 0xa9c000848d0072 0xb61ad8019072e 0x24ac08380bb16d1 0xb405885ed0302) (w 0x23d403a86d9124a 0x21f44ed88051242 0x12a46a488751532 0xa436d887f106e)) (q (w 0x14fc02c82bf05d2 0x24a400c801b054e 0xb61ad8021004a 0x24ac7ed866b013d) (w 0x35240bf802d0046 0x84494853f00b2 0x641ad8025054e 0x11449240238036))) (q (q (w 0xa0c027402d8db2 0x524462842f03ca 0x15c31d84d10346 0x1acc01687d107de) (w 0x1f643cc8a991256 0x21d41e185fb0c16 0x14fc6c2887710fa 0x248414986db154a)) (q (w 0x201449488f51216 0xa9c00080291246 0x8c01280190036 0x1c453288e48047) (w 0x89c33483b100aa 0x46437f868b135a 0xa9c00086b30056 0xae00c85ab004e)))) (q (q (q (w 0x22a2016c0251251 0x2aac0ee8153006a 0x21d454c89110b3a 0x287c26f887f106e) (w 0x77452b402f90ee 0x249405185ed0a7a 0x16ac015802f0db2 0x2a643ec8027058a)) (q (w 0x137c43f883710ea 0x9436d8877143e 0xa9c014801b0046 0xae01680210032) (w 0x1e2c69c80fd0c11 0xb0c2e682ff1bbe 0x1bf434589ad057e 0xac06e80090dfe))) (q (q (w 0x21dc50f84df00b2 0xa9c01480210db6 0x9c01280190036 0xeb404a40098046) (w 0x356c59081dd1b1a 0x137426f859d1ad2 0x13200dc12b0aaa 0x3408a40098012)) (q (w 0x21a2006c9191d7e 0x8e36f88771ffe 0x9e4dd83c50561 0x249464d82430a71) (w 0x8c49480510db2 0x2a6443b87d9143e 0x2312011c6df10ea 0x1cac2978237002e))))) (q (q (q (q (w 0x24841dd80df1376 0x13741458ca10e8a 0x32047438c9b18a2 0x8c494805111ea) (w 0x287c00e887d0f32 0x248c03b86df10ee 0x43200bc8dd054e 0x17ec415806b1f62)) (q (w 0x24ac74384dd0516 0x3284494805111ea 0x248c00e8a5510ea 0x5c36f8877143e) (w 0x1bbc03b88dd054e 0x2401280190002 0x247c00283f8802f 0xa9c496805101c6))) (q (q (w 0x1b7c43b8a1f14a2 0x17b400d8d5a800b 0x248403386d9124a 0x1acc49480511936) (w 0x1f6454c8837000a 0x21dc43a887f143e 0x1dc46e82a70dbe 0x240128615058a)) (q (w 0x840008019002e 0x2e4c001810c800b 0x20ac3e383bb1f62 0x310467784dd0bf6) (w 0x7449480511256 0x294450f8a550042 0x1436f887710ea 0x237415380010dde)))) (q (q (q (w 0x2401280770032 0x18ec5354001809a 0x162d98a948007 0x21da004c0011261) (w 0x1e4c0ae401780da 0x1b7c43a8a99142e 0x5e00b86da8033 0xa446178fbf1b85)) (q (w 0x28d43e1877f1b0a 0x21dc3a286db10ee 0x375400f401b8dc6 0x28d43a288690f86) (w 0x9a00eca51143e 0x7e30085ff12c6 0x1b7c43b86d50039 0x7400f801a803b))) (q (q (w 0x287c52a8a350f86 0x2400a86df10ee 0x47e9401b91ba 0x6e00d8922803b) (w 0x268c09e882d1709 0x6e00d804c803f 0x183c231823b0ae9 0x100c40e40218222)) (q (w 0xa0c30986d303da 0x218c43b8a510476 0xd4c36e887d0f32 0x22040b6823d0ac6) (w 0x21dc51a86f30222 0x8e5af867b0dba 0x384c65581bb036d 0xd4c3c7829306e2)))))))) (q (q (q (w 0x285c43b8a511382 0x9636e88750f76 0xb34168870718c5 0x1cc43c884391106) (w 0x342400f875d0fee 0x20f436786d50bfe 0x19ec11d82371b82 0x218c43b87d914a2)) (q (w 0x285c6e787bb10fa 0x2d7c2b186dd10ea 0x4444408563004a 0x1b7443b8a350de6) (w 0x24b200fcb5f0cf6 0x3414467402584c2 0x15e45e440279b7e 0x231468287a28053))) (q (q (w 0x294451a87c30de6 0xae36e8b5910ee 0x9636f802510ed 0x4c2016c1251c49) (w 0x2f245c286d3031e 0x1ea43ff87df0966 0x158c3aa89c10ea2 0x2944440867b16be)) (w 0x1f0c3e6887d10c6 0xbe36e8877146a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,253),(1,1071983719337238697),(2,6936809415833035776652340806139929),(3,102762089250983202271731730),(4,124),(5,878288799226093659),(6,505140896061274600344032436315),(7,1148556459418042542),(8,9408686257138436579481),(9,1148544910854299700),(10,12080586809),(11,563016479982395416),(12,2576175541246799648558141430661148),(13,1736884),(14,2080998),(15,2576175541247353077901951085477928),(16,881445952584314585860524376125),(17,314474553374871486573136216105),(18,1053911040402063413),(19,114861087954068936694800437),(20,7221340064497941170518525580214325),(21,3407754334997292948749364683538485),(22,8707921675709484089434),(23,2576175541247131716988460874530869),(25,945824576286716071671379591198),(30,13020446739),(32,1148556459149582519),(33,2064608),(36,12215058489),(37,7951667793215812295981084895944734),(38,120),(43,1071983719337238694),(45,11363739314099469885459),(47,15638003880),(50,2081020),(54,1878069770197835800),(57,101717040758936),(62,14499532691390863786007),(63,7859159752197920850084),(70,5152313940969350606442379280294057),(73,8523301086746266378393),(76,100067035119783),(77,873798943896707223),(85,963859941059395735),(89,1327194),(95,314474553374898513669599436824),(97,208915598581837),(104,9408879919618994905257),(112,1053945679448416410),(114,123153691680859),(120,129206240960602),(123,129206509461594),(137,68727597400120),(142,101167217778845),(143,734173611150237787),(148,544996035299909705),(151,38388007003777838734712872),(153,881445951772531728233001189404),(156,14463967798671442690103),(158,215512802779166),(167,117110270763177),(170,1761370),(175,959366236633767993),(178,8117526771866264838297),(182,1697926886896394299),(185,14094681636423095124008),(186,1720444883556851791),(230,8458710699116307488826641302667292),(240,229256563482677),(244,210015244214319),(253,229263878766666),(265,1058448729051619482),(286,208915598680155),(287,563009331613106212),(291,2454438986107435468576751819800606),(304,229256563875893),(307,210015244501039),(314,188022327336991),(331,309521582631545741180110340121),(339,2089050),(345,233653469503535),(361,92369178271801),(380,544964695325745172),(408,8523323606392395554974),(425,2804179850670448672796),(474,1657393389731422249),(476,737364),(478,1531292598487588937),(518,138552223965370),(524,116556621914203),(529,138552692940891),(558,29017651170518961557438492),(576,1657385693016088624),(581,959367338091905177),(603,855784546662342809),(613,1745058),(616,9408897950511454011578),(648,8781695141207252492488),(669,9408879932815282086071),(677,27716444195),(693,66527701893168),(708,123709890928812),(724,1603328201487392809),(727,1540287703517159503),(729,1540281106178498585),(741,140202833862830),(748,1148531167026667686),(784,1657521482702315599),(786,69293758047160790948467864244087668764),(804,22971509232241996432949276),(827,1747465382212231196),(833,1711570176929808429),(834,229256563843149),(854,14094924830806597451855),(863,743160466217926712),(865,1053952272491208776),(866,210015244443727),(893,8781708642108717629594),(921,218257487577106),(930,27984830499),(934,213310356422684),(935,6287735160944980050885271418634268),(936,217708402933788),(938,222656205258780),(940,213860246470686),(941,29017208394613598349279262),(943,215511728971806),(948,1878069771338833973),(955,8302025742198462685332),(957,26106159122),(969,1720563082667417631),(977,29017651170518961222033452),(983,1540282755446284355),(989,3383607),(993,208915598319661),(997,563016479982395465),(998,1711436583984865309),(1007,3252549),(1008,959370087005331609),(1009,4612231004014105788445),(1018,117110136447129),(1024,1053958869560975444),(1042,828761848514101396),(1064,3416427),(1068,1135037963753324746),(1073,3481969),(1077,13624737989),(1080,100066833408057),(1088,572023679237087288),(1099,195720318378052),(1123,1603340848153141321),(1133,77076917053675704140742808),(1142,117580653940344504654872601),(1143,12618144953603627343897),(1204,9408911463508352622755),(1210,8670811988390464225443),(1213,140203773485214),(1247,2804125800877313556508),(1248,216059135492124),(1261,3481959),(1280,13135225823437870047300),(1291,3383679),(1295,3416405),(1306,3416445),(1313,227057674674255),(1320,3416421),(1322,3416373),(1324,1744982),(1336,1071984270166646953),(1347,25502392412),(1354,2877975834164675854366),(1356,3383639),(1369,3121273),(1373,27716763698),(1389,8389599324),(1406,1657385143260422217),(1416,1071983718196240547),(1422,210015244607582),(1449,1711436583582261277),(1452,563016481123303480),(1455,68727597662264),(1469,1071984270166532259),(1474,202318529019984),(1508,107606351922296704683540516),(1512,199023081144427),(1517,1148547113099706558),(1531,11437481256048577101871),(1553,1071985916682657955),(1554,140203236450487),(1593,38386272807148185243189276),(1609,1720444882952609823),(1610,544994935116832809),(1618,1603340845535633449),(1623,68727597793340),(1628,11274723365),(1629,186922681475101),(1643,66527634587698),(1662,208915598368813),(1663,1603350193733214249),(1669,1744986),(1683,1917037),(1698,1531292598890307604),(1710,1720444882751512638),(1711,1540300897656692758),(1714,1720444882751307807),(1727,1144030867007455301),(1732,1720444884026613847),(1745,112162871140533),(1758,1711436585126027341),(1759,208915598680141),(1760,195721459228708),(1764,8121049124),(1767,210015244181551),(1775,94569275646117),(1782,1720571878760570927),(1790,959370086870974617),(1791,1071986469458370723),(1793,11476992165),(1799,1148520721666203814),(1825,544989434941472823),(1832,1148548761964175519),(1837,1135028614817333413),(1857,1071985917487956135),(1861,1148519072331587750),(1872,1040435979809628329),(1899,206720401080441),(1904,15704498285),(1954,208922913775708),(1958,9408767319731363627158),(1979,102266662002749),(1984,16913375389),(1987,1917027),(2007,1884259),(2035,68010268698602297288630432),(2037,17047535741)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2451806 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x357c09e807d1529 0x35743a2827504ce 0x16c43d785b11b12 0x179426c802f14b2) (w 0x21d454c8a171102 0xbe36e887703c2 0xd6340856316b1 0x2446e802f0035)) (q (w 0xde0728b5e805f 0xaa017c02f0012 0x237426c85e50cf6 0xae004801b005e) (w 0x13641fe8cb91791 0x294451a80270036 0x2fa01cc6dd10ee 0x4a414b813d0b5a))) (q (q (w 0x1f7c01c8029025e 0x1e8c1a887511382 0x19ec5af80270de6 0x2944017801b09b2) (w 0x1b7443b8a350f86 0x9e01588dd0012 0x96004802511b9 0x49c01e83311eed)) (q (w 0x3c407b87590ef6 0x5cc0bf88590f4a 0x184c34a86a70d4a 0x115422f8b850da6) (w 0x841a887a308ba 0x218c50b87c30de6 0x21f443a8a51146a 0x19ec5af86dd10ee)))) (q (q (q (w 0x2446e801b09b2 0x942f2802703b2 0xca010c001005e 0x1b4c36287930d4e) (w 0x19ec22e8959170a 0x4dc27988fa804b 0x4f4386813914e2 0x1b4c36785e70d2a)) (q (w 0x1d544e087a902e6 0x18ec26280251b7e 0xd443e181d909b2 0x2482012c67b0de6) (w 0x2a640128929025e 0x21d451a8863142e 0x2d7c36e887710fa 0x9c01081d90cf6))) (q (q (w 0x6c46e802f0012 0x26fc24086b08043 0x963aa885b17ee 0x96012874f0d9d) (w 0x8449940278516 0x1643bb88aa8043 0x1dec1d982f900b6 0x63c64a8ca50daa)) (q (w 0x383c18288da8053 0x9c47a402b838a 0x131401488c50056 0x294438286151216) (w 0x21f4431887714aa 0x1d3436e88750f76 0x154c13083431252 0x1f0c11e87cd0de6))))) (q (q (q (q (w 0x19ec5af803503c2 0x1b7443b8a350012 0x8446e82a70036 0x160028d5c8037) (w 0x1a143128c731ac9 0x28d467e85fb0d5a 0x841a687e28043 0x285c43e89db10ee)) (q (w 0x183a010c6dd10ea 0x9e34386f30476 0x1b7443b867b0ed1 0x6c46e892b0012) (w 0xa600086928037 0x10a015c00106cd 0x4032402f8002 0xd6000840c8067))) (q (q (w 0x396a01cc0010845 0x47c0403b8002 0x3e000800e807b 0x1d32000c0010081) (w 0x324a01fc6771b7a 0x5400d40418b76 0x6e14f8015809a 0x35142a5805d000d)) (q (w 0x840aa40078abe 0x24499892b1216 0x1e003806c8087 0x342a022c5fb1c85) (w 0x248a010c90b0042 0x249402081cd16a6 0x285c01380211216 0x21d45288a3513b6)))) (q (q (q (w 0x17ec36e887710fa 0x24499892b0086 0x3b840728b588043 0x10e3fa80148083) (w 0xa9c023c03916b1 0x14620c8a86809f 0x14e36e8877146a 0xa9a02ac0e5150d)) (q (w 0xde0048021006e 0x543f083430225 0x1d7c2598b8480b3 0x29643ff85b30b5e) (w 0x21d454c887d10c6 0x2704455892b0dba 0x179402c890b19fa 0x8415385650ac6))) (q (q (w 0x21dc51a8a8707fa 0x23d202cc0370dba 0x116485892b008a 0xeac1e4405980b2) (w 0x1e43f084eb006a 0x249201ac0150a3a 0x19ec31082b311da 0x2a6443e89db10c6)) (q (w 0x22ac15384c510ea 0x242c67e874d1256 0x158c2a98037006a 0x21dc51a8a870aca) (w 0x16401082a70dba 0x14c1534037808a 0x8600480370042 0xc201bcb7b0995)))))) (q (q (q (q (q (w 0xc600a858902ca 0x11651a80391e89 0x335a02cc0390de1 0x5b4487405b8536) (w 0x1acc01b405d92aa 0x11ac00640378c76 0x2642e3866317b6 0xc02b84d1005e)) (q (w 0x1acc15383ef184a 0x2ac1f68f4c8007 0x1acc26587e11622 0xd0c7288047002a) (w 0x21dc51a86f300aa 0x1acc15380130dba 0x6c01080330006 0x19a423580288007))) (q (q (w 0x1fc70181990cc6 0x132c33d86f30686 0xdc36e8877146a 0xc01980210d66) (w 0xcc1538053002a 0x27042d9804a8007 0x22ac4628925007e 0x24b4068890b0696)) (q (w 0x10429d81130222 0xa9c5ac85630042 0x21d454c887d10c6 0xcc36e8877146a) (w 0x3600a80031dc2 0xd0c00687e10089 0xa9c36e811310ee 0x3600a80030066)))) (q (q (q (w 0x2dec0be869517a1 0x24b426581bf032e 0x1fd476b887710a2 0x3400180210c76) (w 0x5fc03f4013802a 0xd0c4968a511b82 0x4c36e811310ee 0x3600a800d0006)) (q (w 0xc770804f0065 0xf040994003801a 0x4e0468014801b 0x44449180191249) (w 0x19ec3798cfd03d2 0x28d45438875142e 0x242c49986dd10ee 0x6615381551a16))) (q (q (w 0x8430a801f11e5 0x7e36e816d0036 0x243a011c01b0045 0x248a014c90d0f96) (w 0x21d450f8cfd000e 0x21dc51a84c50052 0x1e00c80030dba 0x13140ec8013003d)) (q (w 0x64543855f00ba 0xc36e8877146a 0x8c46140138042 0x2a1c2af816d0026) (w 0x6436e8877146a 0x53c00a40139266 0x23d41498024803f 0x7c485867b19fa))))) (q (q (q (q (w 0x218c323861503b2 0x159443a87bb10fa 0x1c1400c8a870ac6 0x1b7443b8a350026) (w 0x144474140238042 0xc011805f0c5e 0x1c00980210d66 0x21dc51a8a870072)) (q (w 0x2802003c0190dba 0x231c49140139afe 0x3b84528892d1242 0x1b0c1de800c8033) (w 0x3600d8ee11002 0x2bf4366853508b9 0x2c7426c81fb0d06 0x24b400c89210d32))) (q (q (w 0x28d44318a171266 0x44443b887d10ea 0xc08986dd16b2 0x1cca00cc0071dc2) (w 0x225c0c183b700b6 0x248446287511b82 0x1bcc496890b0696 0x15942b18a51146a)) (q (w 0x3b8436e8b5910ee 0xc00c82a7000e 0x37242a586488007 0xc0ec890b0696) (w 0x44449688750ac6 0xa9c08986dd16b2 0x6c0038ee10032 0x14415340038012)))) (q (q (q (w 0x1b6c43b8a350066 0x665598058800f 0xcc153867b0086 0x2acc02a40218012) (w 0x3f9a011c033054e 0x8c28e80350b96 0xac74585d9023a 0x20940cc8ddf0076)) (q (w 0xba403c848b0fc2 0xc43880090066 0x2b6a010c0150042 0x84011c9230abe) (w 0x57c01982a70012 0x2400380150006 0x540cb89748007 0x5c49140218166))) (q (q (w 0xd6401840178162 0x5424587e1049a 0x199c770823e804b 0x13ac1d9886b08ea) (w 0x9341a18da30b12 0x122c3f0817f1c06 0x5400180790a3a 0xae18580148053)) (q (w 0x52018c3010029 0x1e400a4035857e 0xee03d8014806f 0x5201fcea10029) (w 0x6c1a9404180fe 0x11e25b8014808b 0x52025c01b0c91 0x37f400a40118022))))))) (q (q (q (q (q (w 0x6e00d8132802b 0x349a027c2a71fd5 0x2d62016c66b005a 0x131400c405190e2) (w 0xa2029c67b02aa 0x960178003004a 0x19ec0218019009d 0xd0c35f80148053)) (q (w 0x21dc1d98a350de6 0x21c42a986dd09d6 0x19ec012801580a2 0xbc28e80370052) (w 0x4408b800a80ab 0x25a4007809b0426 0xe0c170804712f6 0x142005c0310002))) (q (q (w 0x13c7f5800b0072 0x154014867b0006 0x4c006870a8017 0x285c37881110042) (w 0x32bc5288a1f146a 0x1b6c016887710ea 0x24c01f836b0702 0xac0ec8d0b054e)) (q (w 0x2492005c00b0006 0xf04123400d80a6 0x11400d8dcf046e 0x1794001831b11ea) (w 0x32ec5218a51005e 0x28d40618caf143e 0x2a6450b879310ee 0x24cc00686db10ea)))) (q (q (q (w 0x764153867b0772 0x1a9c3ad400b8016 0x16a414183b50ad6 0xc18d88c5008a) (w 0x218c528802f0bca 0x287c65d8a4310fa 0x21dc51a80c3195e 0x21d454c8a170f26)) (q (w 0xee4005800d0db6 0x2e153867b1266 0x132a006c0430049 0x5a007c6b31bfe) (w 0x52006c00b001a 0xbc01b80430a3a 0x19ec00c800d0cf6 0x12005c0090016))) (q (q (w 0x249449581751bda 0xc18d89331156 0x22ac49288ef0016 0x285c54c800b1266) (w 0x1b6c43e887513b6 0x2aea002cd0b098a 0x183c013804b02de 0x2d64006c5650ac6)) (q (w 0x21d451a8faf054e 0x3b5c43b8a510092 0x19ec0ec801f0016 0x741538023000a) (w 0x24ac67f8044800b 0x1594001831b118a 0x19ec5ac86f30ac6 0x21dc5288a3505a6))))) (q (q (q (w 0xa9c002800b0db6 0xe1c08f4005803a 0xf461186fb0023 0xa9c00786b30996) (w 0x29447c3800c801f 0x3b5c43a8877146a 0x2c0248b59054e 0xcc0078ee10002)) (q (w 0x132a006c003000a 0x38401d83390022 0x1cc02080351c06 0x44c1a1800d03b2) (w 0x4153800b0092 0xc0198005001e 0x268009000e 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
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
  intro h32 h44 h50 h52 h58 h59 h61 h64 h96 h105 h114 h120 h122 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u56 := (R (R (R Z4098 u32 32) u96 96) u120 120)
  have good : Claims4 f s2451806 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3696,(R u1 Z15 1),(R u1 Z15 1)⟩,Z999,Z1803,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R Z471 u66 66),Z3864,(R Z471 u66 66),(R Z471 u66 66)⟩,(R u56 Z1170 56),(R u7 Z1968 7),(R u56 Z2767 56)⟩,⟨⟨(R u6 Z635 6),Z4071,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1404,(R u105 Z2207 105),(R u128 Z3200 128)⟩,⟨⟨Z847,Z4159,Z847,Z847⟩,Z1572,Z2363,Z3469⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3739,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1043,Z1844,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z510,Z3886,Z510,Z510⟩,Z1271,(R u71 Z2004 71),(R u56 Z2812 56)⟩,⟨⟨(R u70 Z677 70),(R (R Z4090 u32 32) u96 96),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1439,Z2264,(R u128 Z3302 128)⟩,⟨(R (R Z897 u66 66) u114 114),(R u1 Z1656 1),Z2385,Z3521⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3780,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1089 70),Z1883,(R (R Z2695 u114 114) u120 120)⟩,⟨⟨Z562,Z4033,Z562,Z562⟩,(R (R Z1319 u89 89) u122 122),(R (R Z2062 u72 72) u120 120),(R Z2853 u120 120)⟩,⟨⟨(R u71 Z720 71),Z4110,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2301 u41 41) u61 61),Z3337⟩,⟨Z929,(R u50 Z1707 50),Z2411,Z3578⟩⟩,⟨⟨⟨Z428,Z3828,Z428,Z428⟩,(R u7 Z1126 7),(R u6 Z1924 6),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z601 u5 5),Z4052,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1371 u89 89) u123 123),(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z4130,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,Z1525,Z2336,Z3388⟩,⟨Z962,(R Z1769 u3 3),Z2432,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3712,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1003,(R (R Z1825 u44 44) u52 52),(R u50 Z2547 50)⟩,⟨⟨Z480,Z3874,Z480,Z480⟩,(R (R (R Z1215 u72 72) u96 96) u120 120),(R u7 Z1976 7),Z2787⟩,⟨⟨(R u6 Z647 6),Z4076,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1411,(R Z2221 u123 123),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u50 Z854 50),Z4166,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1578,Z2368,Z3488⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3754,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R Z1053 u69 69),Z1849,Z2630⟩,⟨⟨(R Z521 u67 67),Z4018,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1277,(R u56 Z2019 56),Z2817⟩,⟨⟨(R u7 Z688 7),(R (R Z4094 u32 32) u96 96),(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1450 u61 61),Z2268,(R u128 (R (R Z3316 u96 96) u120 120) 128)⟩,⟨Z903,(R u65 Z1673 65),Z2389,Z3550⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3786,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u70 Z1097 70),Z1890,Z2707⟩,⟨⟨Z574,Z4037,Z574,Z574⟩,Z1334,(R u121 (R u105 Z2098 105) 121),(R Z2857 u120 120)⟩,⟨⟨(R u71 Z727 71),Z4114,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1488,Z2311,Z3352⟩,⟨Z937,(R (R Z1742 u66 66) u114 114),Z2415,Z3598⟩⟩,⟨⟨⟨Z437,Z3835,Z437,Z437⟩,(R u71 Z1139 71),(R u70 Z1940 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z610,Z4057,Z610,Z610⟩,Z1375,(R u105 Z2150 105),(R u128 Z3097 128)⟩,⟨⟨Z792,Z4137,Z792,Z792⟩,(R Z1533 u96 96),Z2341,Z3413⟩,⟨(R Z975 u52 52),Z1775,Z2450,Z3651⟩⟩⟩,⟨⟨⟨⟨Z141,Z3718,Z141,Z141⟩,Z1019,Z1833,(R (R (R u50 Z2565 50) u52 52) u58 58)⟩,⟨⟨Z490,Z3878,Z490,Z490⟩,(R u57 Z1226 57),(R u71 Z1991 71),(R (R Z2802 u114 114) u120 120)⟩,⟨⟨(R u6 Z653 6),Z4080,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1421,Z2256,(R (R Z3237 u59 59) u61 61)⟩,⟨(R u50 Z863 50),(R Z1583 u96 96),Z2374,Z3501⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3759,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u6 Z1063 6),Z1860,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z527,Z4022,Z527,Z527⟩,(R Z1293 u58 58),(R u56 Z2028 56),Z2832⟩,⟨⟨(R u7 Z697 7),(R (R Z4100 u32 32) u96 96),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1456,Z2274,Z3320⟩,⟨Z913,(R u105 (R u65 Z1684 65) 105),Z2394,Z3564⟩⟩,⟨⟨⟨(R u105 (R u65 Z403 65) 105),Z3803,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R u70 Z1103 70),(R Z1901 u69 69),(R Z2722 u61 61)⟩,⟨⟨Z578,Z4043,Z578,Z578⟩,(R Z1346 u59 59),(R u121 (R u105 Z2106 105) 121),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨Z735,Z4120,Z735,Z735⟩,Z1500,(R Z2326 u125 125),Z3375⟩,⟨(R Z947 u67 67),Z1746,Z2420,Z3611⟩⟩,⟨⟨⟨Z453,Z3841,Z453,Z453⟩,(R u71 Z1148 71),(R u70 Z1947 70),(R u50 Z2758 50)⟩,⟨⟨Z619,Z4062,Z619,Z619⟩,Z1383,(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z806 1),Z4142,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1547,Z2346,Z3427⟩,⟨Z981,Z1784,(R (R Z2460 u44 44) u64 64),Z3656⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3724,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,Z1035,Z1839,Z2610⟩,⟨⟨(R Z500 u3 3),Z3882,(R Z500 u3 3),(R Z500 u3 3)⟩,(R u57 Z1234 57),(R u71 Z1999 71),(R u56 Z2808 56)⟩,⟨⟨(R u70 Z668 70),Z4085,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1427 u96 96),Z2260,(R (R Z3263 u123 123) u125 125)⟩,⟨Z876,(R u1 Z1644 1),Z2381,Z3512⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3763,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1073 6),(R Z1875 u5 5),Z2682⟩,⟨⟨(R Z553 u44 44),Z4027,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1309,Z2042,Z2846⟩,⟨⟨(R u7 Z704 7),Z4104,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2297 u41 41) u61 61),Z3328⟩,⟨(R Z924 u3 3),Z1698,Z2399,Z3570⟩⟩,⟨⟨⟨Z421,Z3823,Z421,Z421⟩,(R u7 Z1118 7),(R u6 Z1915 6),Z2729⟩,⟨⟨Z586,Z4048,Z586,Z586⟩,Z1354,Z2117,Z3052⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z4124,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,Z1513,Z2332,Z3382⟩,⟨Z951,Z1754,Z2427,Z3629⟩⟩,⟨⟨⟨Z463,Z3860,Z463,Z463⟩,(R u71 Z1155 71),Z1952,Z2762⟩,⟨⟨(R Z628 u69 69),Z4066,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1390,(R (R Z2196 u41 41) u59 59),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u65 Z824 65),Z4153,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1553,Z2357,Z3441⟩,⟨Z991,(R Z1795 u67 67),Z2483,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3707,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1000,Z1812,(R u57 Z2499 57)⟩,⟨⟨(R Z472 u66 66),Z3866,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u56 Z1176 56),(R u7 Z1971 7),(R u56 Z2768 56)⟩,⟨⟨(R u6 Z638 6),Z4072,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1405,(R u105 Z2209 105),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u50 Z849 50),Z4160,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1573,Z2365,Z3470⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3741,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1045,Z1846,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z512,Z4015,Z512,Z512⟩,Z1272,Z2005,(R u56 Z2813 56)⟩,⟨⟨(R u70 Z679 70),(R (R Z4091 u32 32) u96 96),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1440,Z2265,(R u128 (R (R Z3312 u96 96) u120 120) 128)⟩,⟨Z898,(R u1 Z1659 1),Z2386,Z3524⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3782,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1091 70),Z1884,(R (R Z2696 u114 114) u120 120)⟩,⟨⟨Z567,Z4034,Z567,Z567⟩,(R (R Z1320 u89 89) u122 122),(R (R Z2063 u72 72) u120 120),(R Z2854 u120 120)⟩,⟨⟨(R u71 Z721 71),Z4111,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1481,(R (R Z2302 u41 41) u61 61),Z3339⟩,⟨Z931,(R u50 Z1710 50),Z2412,Z3589⟩⟩,⟨⟨⟨Z431,Z3829,Z431,Z431⟩,(R u7 Z1127 7),(R u6 Z1925 6),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z602 u5 5),Z4053,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1372 u89 89) u123 123),(R (R Z2142 u41 41) u58 58),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z4131,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,Z1526,Z2337,Z3390⟩,⟨Z968,(R Z1771 u3 3),Z2433,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3713,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1004,Z1827,(R u50 Z2551 50)⟩,⟨⟨Z481,Z3875,Z481,Z481⟩,(R u57 Z1220 57),(R u7 Z1977 7),Z2788⟩,⟨⟨(R u6 Z648 6),(R (R Z4077 u32 32) u96 96),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1415,Z2252,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z856,Z4167,Z856,Z856⟩,Z1579,Z2369,Z3489⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3756,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1054 u69 69),Z1850,Z2639⟩,⟨⟨(R Z522 u67 67),(R (R Z4019 u32 32) u96 96),(R Z522 u67 67),(R Z522 u67 67)⟩,Z1286,Z2022,Z2818⟩,⟨⟨(R u7 Z691 7),(R (R Z4096 u32 32) u96 96),(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1451 u61 61),Z2269,Z3317⟩,⟨Z905,(R u105 (R u65 Z1675 65) 105),Z2390,Z3551⟩⟩,⟨⟨⟨(R Z391 u41 41),Z3787,(R Z391 u41 41),(R Z391 u41 41)⟩,(R u70 Z1099 70),Z1892,Z2712⟩,⟨⟨Z575,Z4038,Z575,Z575⟩,Z1336,(R u121 (R u105 Z2100 105) 121),(R u56 Z2862 56)⟩,⟨⟨(R u71 Z729 71),Z4115,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1490,(R u105 Z2313 105),Z3353⟩,⟨Z939,(R (R Z1743 u66 66) u114 114),Z2416,Z3602⟩⟩,⟨⟨⟨Z440,Z3837,Z440,Z440⟩,(R u71 Z1142 71),(R u70 Z1941 70),Z2753⟩,⟨⟨Z612,Z4058,Z612,Z612⟩,Z1377,(R Z2169 u122 122),Z3098⟩,⟨⟨(R u1 Z795 1),Z4138,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1534,Z2342,Z3417⟩,⟨(R Z976 u52 52),Z1777,(R (R Z2456 u44 44) u64 64),Z3652⟩⟩⟩,⟨⟨⟨⟨Z161,Z3719,Z161,Z161⟩,Z1022,Z1834,(R (R (R u50 Z2567 50) u52 52) u58 58)⟩,⟨⟨Z493,Z3879,Z493,Z493⟩,(R u57 Z1229 57),(R u71 Z1993 71),(R (R Z2805 u114 114) u120 120)⟩,⟨⟨(R u70 Z661 70),Z4081,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1422 u96 96),Z2257,(R u128 Z3245 128)⟩,⟨(R Z866 u2 2),(R Z1584 u96 96),Z2376,Z3505⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3760,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u6 Z1065 6),Z1866,(R Z2645 u123 123)⟩,⟨⟨Z528,Z4023,Z528,Z528⟩,(R Z1294 u58 58),(R Z2033 u8 8),Z2843⟩,⟨⟨(R u7 Z700 7),(R (R Z4101 u32 32) u96 96),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1457,Z2276,Z3321⟩,⟨Z916,Z1693,Z2395,Z3566⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3805,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1110,(R Z1904 u69 69),Z2723⟩,⟨⟨Z579,Z4045,Z579,Z579⟩,(R Z1347 u59 59),(R u121 (R u105 Z2107 105) 121),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨Z739,Z4121,Z739,Z739⟩,(R Z1502 u32 32),Z2329,Z3376⟩,⟨(R Z948 u67 67),Z1748,Z2422,Z3613⟩⟩,⟨⟨⟨Z457,Z3854,Z457,Z457⟩,(R u71 Z1150 71),(R u70 Z1949 70),(R u50 Z2759 50)⟩,⟨⟨Z622,Z4063,Z622,Z622⟩,Z1384,(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z808 1),Z4144,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1549,Z2348,Z3430⟩,⟨Z986,Z1786,(R (R Z2461 u44 44) u64 64),Z3658⟩⟩⟩,⟨⟨⟨⟨Z187,Z3733,Z187,Z187⟩,Z1037,Z1840,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z503,Z3883,Z503,Z503⟩,(R u57 Z1235 57),(R u71 Z2000 71),(R u56 Z2809 56)⟩,⟨⟨(R u70 Z670 70),Z4087,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1428,Z2261,(R u128 Z3291 128)⟩,⟨Z882,(R u1 Z1647 1),Z2382,Z3515⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3775,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u6 Z1074 6),(R Z1876 u5 5),Z2683⟩,⟨⟨Z555,Z4029,Z555,Z555⟩,Z1312,Z2048,Z2847⟩,⟨⟨(R u7 Z706 7),Z4105,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1477 u89 89) u125 125),(R Z2298 u41 41),Z3331⟩,⟨Z925,(R u50 Z1701 50),Z2401,Z3572⟩⟩,⟨⟨⟨Z424,Z3824,Z424,Z424⟩,(R u7 Z1120 7),(R u6 Z1918 6),Z2730⟩,⟨⟨Z590,Z4049,Z590,Z590⟩,Z1356,Z2135,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z763 u8 8) u32 32),Z4126,(R (R Z763 u8 8) u32 32),(R (R Z763 u8 8) u32 32)⟩,Z1514,Z2333,Z3384⟩,⟨Z952,Z1760,Z2429,Z3632⟩⟩,⟨⟨⟨Z466,Z3861,Z466,Z466⟩,(R u71 Z1156 71),Z1958,(R u56 (R u50 Z2764 50) 56)⟩,⟨⟨(R Z631 u69 69),Z4067,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1391,(R u105 Z2198 105),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u65 Z830 65),Z4155,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1555 u32 32),Z2358,Z3443⟩,⟨Z992,(R Z1798 u67 67),(R u57 (R u50 Z2490 50) 57),Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3708,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1001,(R (R Z1820 u44 44) u52 52),(R u57 Z2502 57)⟩,⟨⟨Z474,Z3868,Z474,Z474⟩,(R (R Z1184 u8 8) u32 32),(R u7 Z1973 7),(R u50 Z2770 50)⟩,⟨⟨(R u6 Z642 6),Z4074,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1409,(R u105 Z2211 105),Z3211⟩,⟨⟨Z850,Z4161,Z850,Z850⟩,Z1575,Z2366,Z3471⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3743,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1048,Z1847,Z2626⟩,⟨⟨Z516,Z4016,Z516,Z516⟩,Z1274,Z2011,(R u56 Z2814 56)⟩,⟨⟨Z682,(R (R Z4092 u32 32) u96 96),Z682,Z682⟩,Z1445,Z2266,(R u128 (R (R Z3314 u96 96) u120 120) 128)⟩,⟨Z900,(R Z1661 u41 41),Z2387,Z3545⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3783,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1093 70),Z1886,(R (R Z2699 u114 114) u120 120)⟩,⟨⟨Z569,(R (R Z4035 u32 32) u96 96),Z569,Z569⟩,Z1322,(R u121 (R u105 Z2093 105) 121),(R Z2855 u120 120)⟩,⟨⟨(R u71 Z723 71),Z4112,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1486,(R u105 Z2307 105),Z3341⟩,⟨Z933,(R Z1715 u2 2),Z2413,Z3591⟩⟩,⟨⟨⟨Z433,Z3830,Z433,Z433⟩,(R u7 Z1129 7),(R u70 Z1935 70),(R Z2750 u125 125)⟩,⟨⟨(R Z604 u5 5),Z4054,(R Z604 u5 5),(R Z604 u5 5)⟩,(R Z1373 u123 123),(R (R Z2143 u44 44) u58 58),(R u128 Z3095 128)⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z4132,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,(R Z1528 u96 96),Z2339,Z3403⟩,⟨(R Z973 u52 52),(R Z1772 u3 3),Z2435,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3715,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1006,Z1828,(R (R (R u50 Z2562 50) u52 52) u58 58)⟩,⟨⟨Z484,Z3876,Z484,Z484⟩,(R u57 Z1223 57),(R u7 Z1978 7),(R (R Z2800 u114 114) u120 120)⟩,⟨⟨(R u6 Z650 6),Z4078,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1416,Z2254,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u50 Z858 50),(R Z1581 u96 96),Z2371,Z3491⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3757,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1057,Z1851,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R Z524 u67 67),Z4020,(R Z524 u67 67),(R Z524 u67 67)⟩,(R Z1291 u58 58),(R u56 Z2023 56),Z2823⟩,⟨⟨(R u7 Z694 7),(R (R Z4097 u32 32) u96 96),(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1453 u61 61),Z2271,Z3318⟩,⟨Z907,(R u65 Z1679 65),Z2392,Z3559⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3789,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1100 70),Z1895,Z2713⟩,⟨⟨Z576,Z4039,Z576,Z576⟩,(R Z1344 u59 59),(R u121 (R u105 Z2102 105) 121),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨(R u71 Z730 71),Z4117,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1491,(R u105 Z2315 105),Z3372⟩,⟨Z942,(R (R Z1744 u66 66) u114 114),Z2418,Z3606⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3839,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u71 Z1144 71),(R u70 Z1944 70),(R u56 (R u50 Z2754 50) 56)⟩,⟨⟨Z616,Z4060,Z616,Z616⟩,Z1378,Z2170,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u1 Z798 1),Z4139,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1545,Z2343,Z3422⟩,⟨(R Z977 u52 52),Z1778,(R (R Z2458 u44 44) u64 64),Z3653⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3721,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R Z1025 u5 5),Z1835,Z2594⟩,⟨⟨(R Z495 u3 3),Z3880,(R Z495 u3 3),(R Z495 u3 3)⟩,(R u57 Z1231 57),(R u71 Z1994 71),Z2806⟩,⟨⟨(R u70 Z664 70),Z4082,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1423 u96 96),Z2258,(R u128 Z3246 128)⟩,⟨Z872,(R Z1585 u96 96),Z2377,Z3509⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3761,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1069 6),Z1869,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z551 u44 44),Z4024,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1306,Z2038,Z2844⟩,⟨⟨(R u7 Z701 7),Z4102,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1462,Z2278,Z3323⟩,⟨(R Z919 u3 3),Z1695,Z2396,Z3568⟩⟩,⟨⟨⟨(R u105 (R u65 Z409 65) 105),Z3806,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,(R u7 Z1113 7),Z1905,(R Z2724 u61 61)⟩,⟨⟨Z580,Z4046,Z580,Z580⟩,(R Z1348 u59 59),(R u121 (R u105 Z2109 105) 121),(R u57 Z2927 57)⟩,⟨⟨Z746,Z4122,Z746,Z746⟩,(R Z1505 u32 32),Z2330,Z3378⟩,⟨(R Z949 u67 67),Z1751,Z2424,Z3620⟩⟩,⟨⟨⟨Z459,Z3858,Z459,Z459⟩,(R u71 Z1152 71),(R u70 Z1950 70),(R u50 Z2760 50)⟩,⟨⟨Z625,(R (R Z4064 u32 32) u96 96),Z625,Z625⟩,Z1385,(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z811 1),Z4145,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1550,Z2351,Z3437⟩,⟨Z987,Z1789,(R u128 Z2471 128),Z3661⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3735,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1039,Z1841,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z506,Z3884,Z506,Z506⟩,Z1237,(R u71 Z2002 71),(R u56 Z2810 56)⟩,⟨⟨(R u70 Z673 70),Z4088,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1431,Z2262,(R u128 Z3293 128)⟩,⟨(R (R Z894 u66 66) u114 114),(R u1 Z1650 1),Z2383,Z3517⟩⟩,⟨⟨⟨Z368,Z3776,Z368,Z368⟩,(R u6 Z1077 6),Z1880,Z2693⟩,⟨⟨Z557,Z4030,Z557,Z557⟩,(R (R Z1317 u89 89) u122 122),(R (R Z2060 u72 72) u120 120),Z2849⟩,⟨⟨(R u71 Z714 71),Z4107,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1478 u125 125),(R (R Z2299 u41 41) u61 61),Z3333⟩,⟨Z926,Z1704,Z2404,Z3574⟩⟩,⟨⟨⟨Z425,Z3826,Z425,Z425⟩,(R u7 Z1122 7),(R u6 Z1920 6),Z2736⟩,⟨⟨Z596,(R (R Z4050 u32 32) u96 96),Z596,Z596⟩,Z1365,(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z772,Z4127,Z772,Z772⟩,Z1516,Z2334,Z3385⟩,⟨Z953,Z1763,Z2430,Z3633⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3862,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1158,(R u7 Z1965 7),(R u56 (R u50 Z2765 50) 56)⟩,⟨⟨(R Z632 u69 69),Z4068,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1395,(R u105 Z2200 105),(R u128 Z3198 128)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4156,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R Z1559 u32 32),Z2359,Z3445⟩,⟨Z993,Z1799,(R u57 (R u50 Z2493 50) 57),Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3710,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1002,(R (R Z1824 u44 44) u52 52),(R u57 Z2503 57)⟩,⟨⟨Z478,Z3873,Z478,Z478⟩,(R (R (R Z1213 u72 72) u96 96) u120 120),(R u7 Z1974 7),(R u50 Z2771 50)⟩,⟨⟨(R u6 Z644 6),Z4075,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1410,Z2214,Z3231⟩,⟨⟨(R u50 Z852 50),Z4165,(R u50 Z852 50),(R u50 Z852 50)⟩,Z1576,Z2367,Z3472⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3746,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1051 u69 69),Z1848,Z2627⟩,⟨⟨Z519,Z4017,Z519,Z519⟩,Z1275,Z2016,(R u56 Z2815 56)⟩,⟨⟨Z686,(R (R Z4093 u32 32) u96 96),Z686,Z686⟩,Z1449,Z2267,(R u128 (R (R Z3315 u96 96) u120 120) 128)⟩,⟨Z902,(R u65 Z1670 65),Z2388,Z3546⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3784,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1095 70),Z1889,Z2700⟩,⟨⟨Z570,Z4036,Z570,Z570⟩,Z1333,(R u121 (R u105 Z2096 105) 121),(R Z2856 u120 120)⟩,⟨⟨(R u71 Z726 71),Z4113,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1487,(R u105 Z2309 105),Z3351⟩,⟨Z935,Z1730,Z2414,Z3596⟩⟩,⟨⟨⟨Z434,Z3833,Z434,Z434⟩,(R u7 Z1130 7),(R u70 Z1938 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z609,Z4055,Z609,Z609⟩,(R (R Z1374 u89 89) u123 123),(R u105 Z2147 105),(R u128 Z3096 128)⟩,⟨⟨(R (R Z791 u72 72) u96 96),Z4134,(R (R Z791 u72 72) u96 96),(R (R Z791 u72 72) u96 96)⟩,(R Z1531 u96 96),Z2340,Z3410⟩,⟨(R Z974 u52 52),Z1773,Z2437,Z3645⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3716,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1013,Z1830,(R (R (R u50 Z2563 50) u52 52) u58 58)⟩,⟨⟨Z487,Z3877,Z487,Z487⟩,(R u57 Z1225 57),(R u71 Z1988 71),(R (R Z2801 u114 114) u120 120)⟩,⟨⟨(R u6 Z651 6),Z4079,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1417,Z2255,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u50 Z860 50),(R Z1582 u96 96),Z2372,Z3500⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3758,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1060 6),Z1852,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R Z526 u67 67),Z4021,(R Z526 u67 67),(R Z526 u67 67)⟩,(R Z1292 u58 58),(R u56 Z2025 56),Z2824⟩,⟨⟨(R u7 Z695 7),(R (R Z4099 u32 32) u96 96),(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1454 u61 61),Z2272,Z3319⟩,⟨Z911,(R u105 (R u65 Z1681 65) 105),Z2393,Z3563⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3801,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1102 70),(R Z1900 u69 69),(R Z2721 u61 61)⟩,⟨⟨Z577,Z4040,Z577,Z577⟩,(R Z1345 u59 59),(R u121 (R u105 Z2104 105) 121),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨(R u71 Z732 71),Z4118,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1499,(R u105 Z2320 105),Z3373⟩,⟨(R Z945 u67 67),(R (R Z1745 u66 66) u114 114),Z2419,Z3610⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3840,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u71 Z1146 71),(R u70 Z1946 70),(R u56 Z2755 56)⟩,⟨⟨Z618,Z4061,Z618,Z618⟩,Z1379,Z2188,Z3158⟩,⟨⟨(R u1 Z800 1),Z4141,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1546,Z2345,Z3425⟩,⟨Z980,Z1780,(R Z2459 u64 64),Z3654⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3722,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R Z1027 u5 5),Z1837,Z2606⟩,⟨⟨(R Z496 u3 3),Z3881,(R Z496 u3 3),(R Z496 u3 3)⟩,(R u57 Z1232 57),(R u71 Z1997 71),(R u56 Z2807 56)⟩,⟨⟨(R u70 Z667 70),Z4084,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1426 u96 96),Z2259,(R u128 Z3247 128)⟩,⟨Z873,Z1640,Z2378,Z3510⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3762,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1071 6),(R Z1874 u5 5),Z2681⟩,⟨⟨(R Z552 u44 44),Z4026,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1307,Z2039,Z2845⟩,⟨⟨(R u7 Z703 7),Z4103,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1468,Z2280,Z3327⟩,⟨(R Z921 u3 3),(R u50 Z1696 50),Z2398,Z3569⟩⟩,⟨⟨⟨(R u105 (R u65 Z412 65) 105),Z3818,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R u7 Z1116 7),(R u6 Z1912 6),(R Z2725 u61 61)⟩,⟨⟨Z584,Z4047,Z584,Z584⟩,Z1353,(R u105 Z2112 105),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z752,Z4123,Z752,Z752⟩,Z1512,Z2331,Z3380⟩,⟨(R Z950 u67 67),Z1752,Z2425,Z3623⟩⟩,⟨⟨⟨Z460,Z3859,Z460,Z460⟩,(R u71 Z1153 71),(R u70 Z1951 70),Z2761⟩,⟨⟨(R Z627 u69 69),Z4065,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1389,(R (R Z2195 u44 44) u59 59),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u65 Z821 65),Z4146,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1552,Z2353,Z3439⟩,⟨Z990,(R Z1794 u67 67),(R u128 Z2481 128),Z3663⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3737,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1041,Z1843,(R Z2617 u52 52)⟩,⟨⟨Z507,Z3885,Z507,Z507⟩,Z1269,(R u71 Z2003 71),(R u56 Z2811 56)⟩,⟨⟨(R u70 Z676 70),Z4089,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1433,Z2263,(R u128 Z3296 128)⟩,⟨(R (R Z896 u66 66) u114 114),(R u1 Z1653 1),Z2384,Z3519⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3778,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1086 70),Z1881,(R (R Z2694 u114 114) u120 120)⟩,⟨⟨Z561,Z4031,Z561,Z561⟩,(R (R Z1318 u89 89) u122 122),(R (R Z2061 u72 72) u120 120),Z2850⟩,⟨⟨(R u71 Z717 71),Z4108,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1479 u89 89) u125 125),(R Z2300 u61 61),Z3335⟩,⟨Z928,(R u50 Z1705 50),Z2410,Z3575⟩⟩,⟨⟨⟨Z427,Z3827,Z427,Z427⟩,(R u7 Z1124 7),(R u6 Z1923 6),Z2742⟩,⟨⟨Z599,Z4051,Z599,Z599⟩,(R (R Z1370 u89 89) u123 123),(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z778,Z4129,Z778,Z778⟩,Z1517,Z2335,Z3386⟩,⟨Z956,(R Z1768 u3 3),Z2431,Z3635⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3863,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1163,(R u7 Z1967 7),(R u56 (R u50 Z2766 50) 56)⟩,⟨⟨Z633,Z4069,Z633,Z633⟩,Z1403,Z2201,(R u128 Z3199 128)⟩,⟨⟨Z845,Z4157,Z845,Z845⟩,Z1571,Z2361,Z3446⟩,⟨Z998,Z1800,(R u57 (R u50 Z2496 50) 57),Z3690⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
