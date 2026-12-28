import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s2460678 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 12483354682) (lf 286725) (lf 286725)) (lf 819750800901554310) (lf 9371806279240076607646) (lf 123709622460577)) (node (node (lf 1433759) (lf 102265856147496) (lf 1433759) (lf 1433759)) (lf 8707709976289488486564) (lf 1646665) (lf 132507192090831)) (node (node (lf 18143619768341) (lf 14228095060) (lf 18143619768341) (lf 18143619768341)) (lf 101167217803412) (lf 14027448519) (lf 141303956250849)) (node (lf 10671579287) (lf 270248416591036442) (lf 136903762026697) (lf 3244363))) (node (node (node (lf 73733) (lf 1106044) (lf 73733) (lf 73733)) (lf 101716705222793) (lf 141300197744817) (lf 132506789159081)) (node (node (lf 3422724115) (lf 123157382692916) (lf 3422724115) (lf 3422724115)) (lf 16040452267) (lf 8560262142083443769540) (lf 132507192107241)) (node (node (lf 7969822190145161576596) (lf 17047568490) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 855785096552431766) (lf 62128917192781) (lf 3211529)) (node (lf 123708011454623) (lf 68723570860061) (lf 14967070875) (lf 3342703))) (node (node (node (lf 1630343) (lf 13422960712) (lf 1630343) (lf 1630343)) (lf 102816082665643) (lf 5570601027) (lf 129758144315562)) (node (node (lf 46731190542357) (lf 17047142454) (lf 46731190542357) (lf 46731190542357)) (lf 132503030849705) (lf 129207314800843) (lf 679987)) (node (lf 120409073868947) (lf 66524279119897) (lf 8855446076609772716176) (lf 3227925)) (node (lf 11476967587) (lf 864795044787683500) (lf 6510338139) (lf 12214255621))) (node (node (node (lf 1679493) (lf 2080913) (lf 1679493) (lf 1679493)) (lf 3288703013) (lf 117111747289283) (lf 110016824881924623630434348)) (node (node (lf 7822230220957683957892) (lf 131954281152576) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3959840803) (lf 15906513101) (lf 8389492796)) (node (lf 1286293) (lf 136901614280857) (lf 14564368581) (lf 3244331)) (node (lf 810740302977712260) (lf 140200686117051) (lf 1144036915530023070) (lf 16107217008)))) (node (node (node (node (lf 9518817198302440767492) (lf 14227767303) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 252227970163589156) (lf 35738221944865) (lf 884804)) (node (node (lf 1187857) (lf 123156577386536) (lf 1187857) (lf 1187857)) (lf 4228259887) (lf 43985364631560) (lf 140203773485263)) (node (node (lf 252219172996694024) (lf 131956025983066) (lf 252219172996694024) (lf 252219172996694024)) (lf 34638307680279) (lf 14966972619) (lf 1157564758855909600)) (node (lf 14966579351) (lf 104466222637226) (lf 123709622395033) (lf 3178833))) (node (node (node (lf 1122437) (lf 10201735192) (lf 1122437) (lf 1122437)) (lf 8560118009301034123428) (lf 141300197728433) (lf 136355079848104)) (node (node (lf 3025491222364862709779) (lf 12080611380) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 8781505959783715651750) (lf 8560262142083443769480) (lf 132507057856721)) (node (node (lf 1269787) (lf 16644014200) (lf 1269787) (lf 1269787)) (lf 31339772813337) (lf 101553901350691461298487312) (lf 3244301)) (node (lf 7084274890716363292816) (lf 68723839311901) (lf 15101288661) (lf 1105925))) (node (node (node (lf 79791760533807327459983364) (lf 14630920282) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 129205167038635) (lf 13624729795) (lf 68727060930667)) (node (node (lf 83418980732527781374738436) (lf 119859250413626) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 132504104607917) (lf 5436448843) (lf 2089143)) (node (lf 1286173) (lf 66524279021593) (lf 5704933395) (lf 3195163)) (node (lf 2751766563) (lf 1564735) (lf 6376087631) (lf 12885426181))) (node (node (node (lf 918828892453732484) (lf 102264782405656) (lf 918828892453732484) (lf 918828892453732484)) (lf 7315365933) (lf 954875284410613892) (lf 131957302050988)) (node (node (lf 2080563219) (lf 116561655005256) (lf 2080563219) (lf 2080563219)) (lf 33538661834789) (lf 1695823) (lf 17249067199)) (node (lf 2214846487) (lf 136901614182553) (lf 118761551593620) (lf 3211569)) (node (lf 3154452519) (lf 140200686117039) (lf 53332622835744) (lf 1089660)))) (node (node (node (node (lf 1204359) (lf 15033491552) (lf 1204359) (lf 1204359)) (lf 128104447402149) (lf 292766964886405152) (lf 7248314404)) (node (node (lf 663569) (lf 11275305000) (lf 663569) (lf 663569)) (lf 4228243495) (lf 128107132035271) (lf 1080995317913600174)) (node (node (lf 119307817394327) (lf 128657893703776) (lf 119307817394327) (lf 119307817394327)) (lf 252231819058266134) (lf 16040845519) (lf 3187075)) (node (lf 53328528793625) (lf 104466155389082) (lf 1117015867454554264) (lf 3318163))) (node (node (node (lf 1105927) (lf 12080783412) (lf 1105927) (lf 1105927)) (lf 8560118009301034107016) (lf 9445602264933595545776) (lf 495455339819909162)) (node (node (lf 84672462880915) (lf 109963377180726) (lf 84672462880915) (lf 84672462880915)) (lf 35737416605737) (lf 12175328513094859710530) (lf 132506789224625)) (node (lf 102815008792731) (lf 66524816023607) (lf 132505178595529) (lf 3162383)) (node (lf 1335331) (lf 95509714816837451367415836) (lf 14698586269) (lf 1089553))) (node (node (node (lf 7379382255801213173892) (lf 15704662122) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 129205167022243) (lf 46734412128323) (lf 7315742765)) (node (node (lf 99516339626131) (lf 136351925076026) (lf 99516339626131) (lf 99516339626131)) (lf 8855301943827497287824) (lf 7315529805) (lf 16712016057)) (node (lf 10805813403) (lf 106115288719529) (lf 6107586627) (lf 3178789)) (node (lf 3557105701) (lf 35738356211759) (lf 140202833862875) (lf 14228168788))) (node (node (node (lf 647199) (lf 123155503644696) (lf 647199) (lf 647199)) (lf 12684992683) (lf 5302198343) (lf 7584211051)) (node (node (lf 87421443301523) (lf 136352864600136) (lf 87421443301523) (lf 87421443301523)) (lf 33538930286613) (lf 7449747535) (lf 17114587327)) (node (lf 6375596059) (lf 9150418326558640242840) (lf 6308905030) (lf 3277119)) (node (lf 3691372583) (lf 140200551866551) (lf 17248821471) (lf 1105937)))) (node (node (node (node (lf 1597587) (lf 16107233392) (lf 1597587) (lf 1597587)) (lf 101716705222821) (lf 141300197744829) (lf 573478)) (node (node (lf 1712273) (lf 105565196386356) (lf 1712273) (lf 1712273)) (lf 11879702695) (lf 128107668906181) (lf 62129789829200)) (node (node (lf 101715631349897) (lf 17047486560) (lf 101715631349897) (lf 101715631349897)) (lf 12416639143) (lf 53331750412361) (lf 3260675)) (node (lf 53330676293661) (lf 68723839311931) (lf 51683154083914) (lf 3211631))) (node (node (node (lf 581639) (lf 12483436602) (lf 581639) (lf 581639)) (lf 10994520702001000833058) (lf 9445602263833815416992) (lf 131407411765419)) (node (node (lf 29139004465171) (lf 128655075131446) (lf 29139004465171) (lf 29139004465171)) (lf 91882494582086001678942224) (lf 129206375243971) (lf 8892402629997261095088)) (node (lf 120409073885339) (lf 35737953542185) (lf 132506252353741) (lf 3293455)) (node (lf 2886000675) (lf 103916399665325) (lf 123159933714588) (lf 11274616837))) (node (node (node (lf 1286289) (lf 16644186232) (lf 1286289) (lf 1286289)) (lf 1053944579064422562) (lf 5704884293) (lf 68727060930637)) (node (node (lf 117110136316053) (lf 116561118134336) (lf 117110136316053) (lf 117110136316053)) (lf 3557187603) (lf 1679563) (lf 1153058409375531192)) (node (lf 10805813397) (lf 106115288703129) (lf 5704925252) (lf 3162407)) (node (lf 99517145063587) (lf 11732417495893935505438) (lf 140202699612367) (lf 15033475168))) (node (node (node (lf 1695889) (lf 10201563160) (lf 1695889) (lf 1695889)) (lf 15906250925) (lf 113812943986883) (lf 7449960527)) (node (node (lf 819738705199775878) (lf 123159530176596) (lf 819738705199775878) (lf 819738705199775878)) (lf 252230719546621972) (lf 6375989319) (lf 141304358969537)) (node (lf 10805829787) (lf 33539064487963) (lf 51682550005782) (lf 3293509)) (node (lf 100617059377319) (lf 140200551833759) (lf 141302345490593) (lf 12080021511))))) (node (node (node (node (node (lf 286739) (lf 12885426183) (lf 286739) (lf 286739)) (lf 1384489) (lf 1581121) (lf 141302345375905)) (node (node (lf 1695903) (lf 105564391079976) (lf 1695903) (lf 1695903)) (lf 1433647) (lf 44535120453641) (lf 132507192090799)) (node (node (lf 18143619768329) (lf 17047388244) (lf 18143619768329) (lf 18143619768329)) (lf 103366241058964) (lf 14966989007) (lf 141303956250817)) (node (lf 12819095707) (lf 105016045559979) (lf 119311307448473) (lf 3260747))) (node (node (node (lf 172037) (lf 2080775) (lf 172037) (lf 172037)) (lf 128105521225897) (lf 106115557171377) (lf 136904835670185)) (node (node (lf 1812127763) (lf 128654940913716) (lf 1812127763) (lf 1812127763)) (lf 12819226791) (lf 7969930299079227113608) (lf 141303419363561)) (node (node (lf 7969822186296669536392) (lf 136355548954736) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1515577) (lf 62128917192777) (lf 3227913)) (node (lf 106113677893785) (lf 35738221977645) (lf 14698504347) (lf 3252619))) (node (node (node (lf 1122313) (lf 14227767313) (lf 1122313) (lf 1122313)) (lf 129204361732267) (lf 369335856072785987) (lf 130857655943338)) (node (node (lf 46732801155093) (lf 105565599039546) (lf 46732801155093) (lf 46732801155093)) (lf 132504104607919) (lf 129207314768067) (lf 671794)) (node (lf 837756402579759250) (lf 35737953443865) (lf 696403) (lf 3277077)) (node (lf 11476983971) (lf 864795044787683484) (lf 53332690034719) (lf 12214902838))) (node (node (node (lf 1417373) (lf 92369177608216) (lf 1417373) (lf 1417373)) (lf 7315267629) (lf 117111747322053) (lf 132507057873101)) (node (node (lf 1237015) (lf 136352327729216) (lf 1237015) (lf 1237015)) (lf 3959840787) (lf 1679557) (lf 8389492796)) (node (lf 1548445) (lf 106115288604825) (lf 14564368533) (lf 3260715)) (node (lf 810742502000967812) (lf 106115691372719) (lf 1843297) (lf 16643981317)))) (node (node (node (node (lf 1204357) (lf 14228185172) (lf 1204357) (lf 1204357)) (lf 252227970163589128) (lf 292768064666533936) (lf 884772)) (node (node (lf 139273) (lf 128654135607336) (lf 139273) (lf 139273)) (lf 7449485359) (lf 43985364615176) (lf 140203773485231)) (node (node (lf 252219172996677640) (lf 136354072559706) (lf 252219172996677640) (lf 252219172996677640)) (lf 30239992635415) (lf 16040714443) (lf 1157564758855778496)) (node (lf 14966841503) (lf 104466222637210) (lf 136904298930329) (lf 3211601))) (node (node (node (lf 1220741) (lf 11274616849) (lf 1220741) (lf 1220741)) (lf 8560081976655523119240) (lf 141300197728417) (lf 1925227)) (node (node (lf 10134659219) (lf 17047126068) (lf 10134659219) (lf 10134659219)) (lf 1450033) (lf 8560262142083443753096) (lf 132507057856689)) (node (node (lf 32437539397651) (lf 17047683192) (lf 32437539397651) (lf 32437539397651)) (lf 66524279136309) (lf 114912858317001) (lf 3260685)) (node (lf 8264866511433774596240) (lf 68723570810925) (lf 15101288653) (lf 1089543))) (node (node (node (lf 79791760605864921497911300) (lf 15033171985) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 102816082649251) (lf 111063963566275) (lf 62129722712109)) (node (node (lf 83418980840616371454885892) (lf 123157785346106) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 132504104607913) (lf 5167996997) (lf 17047683254)) (node (lf 2214830101) (lf 106115288719541) (lf 745555) (lf 3277083)) (node (lf 3020202019) (lf 35738356244535) (lf 6376087583) (lf 12885991488))) (node (node (node (lf 253969) (lf 105563317338136) (lf 253969) (lf 253969)) (lf 3984766962290204688420) (lf 954875284611965060) (lf 130307833036972)) (node (node (lf 3691175955) (lf 119860189937736) (lf 3691175955) (lf 3691175955)) (lf 33538661834773) (lf 5436465227) (lf 141304358756543)) (node (lf 4228128799) (lf 7084382990303170461848) (lf 6376022039) (lf 3309873)) (node (lf 3691323431) (lf 140200686117023) (lf 53332622835744) (lf 2080773)))) (node (node (node (node (lf 1335431) (lf 15704342535) (lf 1335431) (lf 1335431)) (lf 101716168335497) (lf 106115691421881) (lf 7449665575)) (node (node (lf 1187977) (lf 17047027752) (lf 1187977) (lf 1187977)) (lf 7449468967) (lf 119310502125705) (lf 1144046262788145326)) (node (node (lf 88520954912905) (lf 131956428636256) (lf 88520954912905) (lf 88520954912905)) (lf 279253966913847318) (lf 8781650092566125297862) (lf 3195139)) (node (lf 53330676293663) (lf 1548349) (lf 1117012018828214424) (lf 3342687))) (node (node (node (lf 73735) (lf 12214255633) (lf 73735) (lf 73735)) (lf 1400875) (lf 9445602264933595545760) (lf 60480320782378)) (node (node (lf 1220629) (lf 116560447045686) (lf 1220629) (lf 1220629)) (lf 62126769446957) (lf 12175328519692063703115) (lf 141303419117745)) (node (lf 120407194837147) (lf 31339772715033) (lf 132506252353743) (lf 3211535)) (node (lf 2617548835) (lf 106115557187765) (lf 15101239501) (lf 1187973))) (node (node (node (lf 7379454313395251101828) (lf 16107044881) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 837765199746654370) (lf 5704818755) (lf 8389533805)) (node (node (lf 117110136283283) (lf 12483264570) (lf 117110136283283) (lf 117110136283283)) (lf 3691421747) (lf 7315497029) (lf 16711884985)) (node (lf 10537361557) (lf 136902151184567) (lf 6107586579) (lf 3195173)) (node (lf 3557138469) (lf 35738356211743) (lf 123710025195679) (lf 14630469637))) (node (node (node (lf 9961593105864873607174) (lf 128653061865496) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 15906218155) (lf 598087) (lf 62129856929871)) (node (node (lf 100615582834835) (lf 13422788680) (lf 100615582834835) (lf 100615582834835)) (lf 33538661720085) (lf 5302214727) (lf 140203773386943)) (node (lf 4228112407) (lf 9150449853405433495704) (lf 6308904982) (lf 3350935)) (node (lf 88858040197222780681601030) (lf 140200551866543) (lf 123710025179345) (lf 1187975)))) (node (node (node (node (lf 1597603) (lf 16643981319) (lf 1597603) (lf 1597603)) (lf 128104984289445) (lf 106115691389105) (lf 7382548518)) (node (node (lf 1204243) (lf 109963242962996) (lf 1204243) (lf 1204243)) (lf 12819243183) (lf 128106595131529) (lf 62129789829168)) (node (node (lf 119309428072601) (lf 131957099724906) (lf 119309428072601) (lf 119309428072601)) (lf 105015642742935) (lf 62128917192783) (lf 3326211)) (node (lf 53330676293657) (lf 33539064504349) (lf 51683154083866) (lf 3244399))) (node (node (node (lf 1122439) (lf 12885426193) (lf 1122439) (lf 1122439)) (lf 10994736874783114616866) (lf 1597507) (lf 130857723322570)) (node (node (lf 46731190509587) (lf 131953610063926) (lf 46731190509587) (lf 46731190509587)) (lf 106114751783085) (lf 129207314784459) (lf 9445818464107209818288)) (node (lf 102815008776339) (lf 35737953542169) (lf 132506252353737) (lf 3326223)) (node (lf 3422871587) (lf 103916399665309) (lf 119860996178076) (lf 11275378728))) (node (node (node (lf 1417361) (lf 1015825) (lf 1417361) (lf 1417361)) (lf 1417261) (lf 97926090784102505085681668) (lf 68727060930605)) (node (node (lf 117110136348821) (lf 119859653066816) (lf 117110136348821) (lf 117110136348821)) (lf 3959873587) (lf 15906480331) (lf 1024108)) (node (lf 12684894365) (lf 136902151184565) (lf 5704925204) (lf 3211559)) (node (lf 99517413499043) (lf 106115691405495) (lf 140202699612319) (lf 15704342533))) (node (node (node (lf 1302663) (lf 17046896664) (lf 1302663) (lf 1302663)) (lf 12684992677) (lf 109964519030918) (lf 7449960495)) (node (node (lf 819742003801809030) (lf 128657088397396) (lf 819742003801809030) (lf 819742003801809030)) (lf 103915996881045) (lf 7449731143) (lf 141304358904033)) (node (lf 10805829783) (lf 2287666513556575436826) (lf 123709622493385) (lf 3342661)) (node (lf 100617059360931) (lf 7084410014100092207262) (lf 15101272273) (lf 12080701492))))) (node (node (node (node (node (lf 548883) (lf 12886007872) (lf 548883) (lf 548883)) (lf 26940786663461) (lf 35738356162593) (lf 9445746397715736690848)) (node (node (lf 1695919) (lf 116559507521576) (lf 1695919) (lf 1695919)) (lf 3288719403) (lf 43985364631620) (lf 140203907735759)) (node (node (lf 252219172996694036) (lf 123159932829786) (lf 252219172996694036) (lf 252219172996694036)) (lf 846777897163456660) (lf 16040730831) (lf 141303956119745)) (node (lf 14966579355) (lf 105016045559963) (lf 136903762026649) (lf 3293515))) (node (node (node (lf 303109) (lf 2080903) (lf 303109) (lf 303109)) (lf 128105521160329) (lf 141300197728441) (lf 136355549880520)) (node (node (lf 3422740499) (lf 131953475846196) (lf 3422740499) (lf 3422740499)) (lf 16040452263) (lf 8560226109437932765320) (lf 132507192074417)) (node (node (lf 7969822190145161576584) (lf 16107143280) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35737953558581) (lf 101553310987325458780586000) (lf 3178765)) (node (lf 123708011454621) (lf 68723839311925) (lf 122610245001371) (lf 3187075))) (node (node (node (lf 40134926082057) (lf 14228267092) (lf 40134926082057) (lf 40134926082057)) (lf 102815948431523) (lf 13356277955) (lf 1941613)) (node (node (lf 46732801187861) (lf 109963645616186) (lf 46732801187861) (lf 46732801187861)) (lf 106114751766697) (lf 981897982156300482) (lf 2089209)) (node (lf 981871590655615122) (lf 66524816023593) (lf 6107603027) (lf 3277079)) (node (lf 93469629776035) (lf 864795044787617948) (lf 6510338127) (lf 12482723845))) (node (node (node (lf 1679517) (lf 98966247473176) (lf 1679517) (lf 1679517)) (lf 4094009381) (lf 918844288368394372) (lf 132507057873069)) (node (node (lf 2080579607) (lf 12885917760) (lf 2080579607) (lf 2080579607)) (lf 1482805) (lf 15906480325) (lf 17249067247)) (node (lf 1302559) (lf 136902151184553) (lf 119311307415701) (lf 3309867)) (node (lf 1368103) (lf 106115691372703) (lf 6510329936) (lf 16644087928)))) (node (node (node (node (lf 1335429) (lf 14630469639) (lf 1335429) (lf 1335429)) (lf 252227970163572744) (lf 292768064666533920) (lf 557092)) (node (node (lf 270353) (lf 131952670539816) (lf 270353) (lf 270353)) (lf 3154468903) (lf 128106595147973) (lf 1144046262788374734)) (node (node (lf 88520954929301) (lf 14630748250) (lf 88520954929301) (lf 88520954929301)) (lf 279253966913945638) (lf 14966972615) (lf 1157561459784024256)) (node (lf 8191210140627843104918) (lf 855787295844155546) (lf 136903761928345) (lf 3244369))) (node (node (node (lf 1351813) (lf 11275477032) (lf 1351813) (lf 1351813)) (lf 8560118005452542083208) (lf 141300197630113) (lf 60480388161610)) (node (node (lf 10403094675) (lf 102266795671606) (lf 10403094675) (lf 10403094675)) (lf 35737416622121) (lf 1663051) (lf 141303419314385)) (node (node (lf 10404224882845128286226) (lf 2080892) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35737953558569) (lf 132505178595533) (lf 3293453)) (node (lf 8265006124671624773776) (lf 68723570810909) (lf 15101288605) (lf 1106053))) (node (node (node (lf 110512261243017) (lf 15033573472) (lf 110512261243017) (lf 110512261243017)) (lf 129204361715875) (lf 1613893) (lf 8389501035)) (node (node (lf 99516071190675) (lf 128655343566906) (lf 99516071190675) (lf 99516071190675)) (lf 7084346957107568115856) (lf 7315497035) (lf 2039929)) (node (lf 4093911069) (lf 101717107974313) (lf 680003) (lf 3211553)) (node (lf 3557072931) (lf 35738356244527) (lf 12913153249393756454942) (lf 13422862408))) (node (node (node (lf 385041) (lf 116558433779736) (lf 385041) (lf 385041)) (lf 11879686315) (lf 1630279) (lf 131957301805228)) (node (node (lf 3691241495) (lf 128656283091016) (lf 3691241495) (lf 3691241495)) (lf 29140480991253) (lf 5436465223) (lf 17114718431)) (node (lf 6375612447) (lf 9150449853405433594024) (lf 5570617367) (lf 3326257)) (node (lf 3154436131) (lf 105015911309487) (lf 6510215200) (lf 2080901)))) (node (node (node (node (lf 1597575) (lf 15704580202) (lf 1597575) (lf 1597575)) (lf 128105521160359) (lf 106115691421873) (lf 901190)) (node (node (lf 1319057) (lf 100067638165556) (lf 1319057) (lf 1319057)) (lf 7449600047) (lf 128107132035269) (lf 1144045712696787118)) (node (node (lf 101715631349909) (lf 136354475212896) (lf 101715631349909) (lf 101715631349909)) (lf 279253416822489110) (lf 1712209) (lf 3219847)) (node (lf 35736342732825) (lf 35738222026805) (lf 1117015867454455960) (lf 3244397))) (node (node (node (lf 188423) (lf 12215001142) (lf 188423) (lf 188423)) (lf 58827831877675) (lf 9445602264933595480224) (lf 131407546245323)) (node (node (lf 29138736029715) (lf 119858981978166) (lf 29138736029715) (lf 29138736029715)) (lf 62126769446953) (lf 129206509478091) (lf 9445818464107210014928)) (node (lf 102814874558611) (lf 66524279136297) (lf 123709085556937) (lf 3244303)) (node (lf 2885984291) (lf 106115557187757) (lf 15101239453) (lf 10200743941))) (node (node (node (lf 630813) (lf 16107315312) (lf 630813) (lf 630813)) (lf 1053937981860438178) (lf 5167980613) (lf 7584194637)) (node (node (lf 99516339658901) (lf 17047175226) (lf 99516339658901) (lf 99516339658901)) (lf 3959857203) (lf 14027432139) (lf 141303956185273)) (node (lf 12684861595) (lf 101717107875993) (lf 1744981) (lf 3227941)) (node (lf 88253503491431971867082756) (lf 34638576148527) (lf 140202833862863) (lf 14630821978))) (node (node (node (lf 1302673) (lf 131951596797976) (lf 1302673) (lf 1302673)) (lf 11879686309) (lf 581699) (lf 7584211023)) (node (node (lf 100615985504407) (lf 17047289928) (lf 100615985504407) (lf 100615985504407)) (lf 270246767524986916) (lf 6375989323) (lf 1153061708313116862)) (node (lf 6375596055) (lf 1531963) (lf 5503500310) (lf 3178821)) (node (lf 96218610196643) (lf 140200551866527) (lf 123710025179297) (lf 10201653272)))) (node (node (node (node (lf 873787397950718084) (lf 16644104312) (lf 873787397950718084) (lf 873787397950718084)) (lf 101716168319113) (lf 141300197744825) (lf 136905372803273)) (node (node (lf 1543675923) (lf 116560312827956) (lf 1543675923) (lf 1543675923)) (lf 11745452199) (lf 128107668971721) (lf 62129789599792)) (node (node (lf 6789122479188201341064) (lf 136355146301546) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12819292327) (lf 53331750395977) (lf 3350935)) (node (lf 87045020344130017658339344) (lf 68723570860085) (lf 50033282596890) (lf 3285391))) (node (node (node (lf 1237127) (lf 12886089792) (lf 1237127) (lf 1237127)) (lf 10994736881380318609451) (lf 4765294659) (lf 130857723322538)) (node (node (lf 46732801122323) (lf 136351656640566) (lf 46732801122323) (lf 46732801122323)) (lf 132503030849709) (lf 120410416439491) (lf 9445818464106941382832)) (node (lf 120407194820755) (lf 66524816023605) (lf 8265082710607389065360) (lf 3178773)) (node (lf 225203073663139875) (lf 106115557138605) (lf 123159531061404) (lf 12080021509))) (node (node (node (lf 1679505) (lf 1187964) (lf 1679505) (lf 1679505)) (lf 3288703019) (lf 112713432342723) (lf 8389501005)) (node (node (lf 6641530511650192507012) (lf 123158187999296) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3691405347) (lf 14027432133) (lf 8389492796)) (node (lf 1319069) (lf 101716973658265) (lf 46734747664404) (lf 3227943)) (node (lf 99517413531813) (lf 106115691405487) (lf 1008928926708908190) (lf 15704563818))) (node (node (node (lf 1433735) (lf 98967321215016) (lf 1433735) (lf 1433735)) (lf 15906218149) (lf 113263121064070) (lf 13503521126143666798638)) (node (node (lf 819742003734659206) (lf 131955623329876) (lf 819742003734659206) (lf 819742003734659206)) (lf 103366442524836) (lf 7449862223) (lf 141304358904001)) (node (lf 12819112095) (lf 279256166205636650) (lf 136904298930389) (lf 3162443)) (node (lf 783718705347707014) (lf 9371810785588751483038) (lf 17248821465) (lf 12214919222))))) (node (node (node (node (node (lf 548899) (lf 13422878792) (lf 548899) (lf 548899)) (lf 31338833174565) (lf 35738222010401) (lf 7315431461)) (node (node (lf 927837191354318982) (lf 119858042454056) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288719399) (lf 40136872591368) (lf 140203907735727)) (node (node (lf 252215324504653832) (lf 128657491050586) (lf 252215324504653832) (lf 252215324504653832)) (lf 1499191) (lf 13893198023) (lf 141303419248833)) (node (lf 12819095703) (lf 105015911211163) (lf 136904298930377) (lf 3342667))) (node (node (node (lf 565253) (lf 10200743953) (lf 565253) (lf 565253)) (lf 6789194545579406164104) (lf 106115557105825) (lf 136355549880488)) (node (node (lf 3422773267) (lf 136351522422836) (lf 3422773267) (lf 3422773267)) (lf 16040583343) (lf 8560262138234951729288) (lf 141303419347177)) (node (node (lf 7969822190145161560200) (lf 17047617648) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 31339772813353) (lf 101553901283135817486237712) (lf 3195149)) (node (lf 123708011454617) (lf 68723839311917) (lf 122060489179290) (lf 3219847))) (node (node (node (lf 79790579942186610048679940) (lf 14630469649) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 129204227498147) (lf 13624713411) (lf 7584194667)) (node (node (lf 83417800140907063963435012) (lf 116560715481146) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 132503030833321) (lf 1053955576194228418) (lf 2039991)) (node (lf 981886983952629915) (lf 66524816023577) (lf 5704933443) (lf 3162395)) (node (lf 1351717) (lf 864795044384964764) (lf 6510338079) (lf 12483338298))) (node (node (node (lf 1679533) (lf 100065759117336) (lf 1679533) (lf 1679533)) (lf 7315234853) (lf 954873085387358340) (lf 131957302051020)) (node (node (lf 3691192343) (lf 17047224384) (lf 3691192343) (lf 3691192343)) (lf 31339638579237) (lf 1941709) (lf 17249067231)) (node (lf 2214846491) (lf 136902151184537) (lf 14295802005) (lf 3178801)) (node (lf 2751782947) (lf 140200686117047) (lf 6510329888) (lf 1015813)))) (node (node (node (node (lf 1597573) (lf 14630838362) (lf 1597573) (lf 1597573)) (lf 97318121824421) (lf 292768064398032928) (lf 7248314404)) (node (node (lf 401425) (lf 136350717116456) (lf 401425) (lf 401425)) (lf 4228243499) (lf 110514274869385) (lf 1144046262788374702)) (node (node (lf 119307280507029) (lf 17047437402) (lf 119307280507029) (lf 119307280507029)) (lf 279253966913945622) (lf 16040714439) (lf 3162371)) (node (lf 1318945) (lf 103366643761306) (lf 1117015867454554312) (lf 3342673))) (node (node (node (lf 1613957) (lf 12080021521) (lf 1613957) (lf 1613957)) (lf 8560118009301034123400) (lf 7121298999747529801888) (lf 60480388161578)) (node (node (lf 10403111059) (lf 105565330604086) (lf 10403111059) (lf 10403111059)) (lf 62126769446959) (lf 12175256455500821782594) (lf 141303419314353)) (node (lf 10404368998033204142098) (lf 35737953558553) (lf 123709085573321) (lf 3326221)) (node (lf 8265006124671490523280) (lf 95507501207548606221221916) (lf 14698586317) (lf 1187845))) (node (node (node (lf 6198790635083801870468) (lf 15704342545) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 129205167055019) (lf 4899512387) (lf 7315742797)) (node (node (lf 117108257235091) (lf 131953878499386) (lf 117108257235091) (lf 117108257235091)) (lf 8855234388183685070992) (lf 5436448837) (lf 17249018041)) (node (lf 4093878293) (lf 101717107974297) (lf 679955) (lf 3277089)) (node (lf 3020234789) (lf 35738356244511) (lf 123710025195727) (lf 14227767301))) (node (node (node (lf 647185) (lf 119856968712216) (lf 647185) (lf 647185)) (lf 11611234469) (lf 4899528771) (lf 1957999)) (node (node (lf 84022336846697872777953286) (lf 131954818023496) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 33538930286629) (lf 6376005711) (lf 17114718399)) (node (lf 2080595991) (lf 9150449853405433594008) (lf 6375923735) (lf 3277117)) (node (lf 3691307043) (lf 105015911309471) (lf 15101321425) (lf 1187847)))) (node (node (node (node (lf 1335443) (lf 16107044871) (lf 1335443) (lf 1335443)) (lf 128104447402121) (lf 106115691421857) (lf 901158)) (node (node (lf 1450129) (lf 102266661453876) (lf 1450129) (lf 1450129)) (lf 11879702699) (lf 114912455598217) (lf 1974385)) (node (node (lf 119307817394325) (lf 15033401440) (lf 119307817394325) (lf 119307817394325)) (lf 12819308727) (lf 62127843434573) (lf 3227907)) (node (lf 53328528777241) (lf 35738222026797) (lf 1794139) (lf 3162479))) (node (node (node (lf 319495) (lf 12482723857) (lf 319495) (lf 319495)) (lf 58827831894059) (lf 9445602264933327044768) (lf 130307900137643)) (node (node (lf 46730922074131) (lf 123157516910646) (lf 46730922074131) (lf 46730922074131)) (lf 91880723694654925561987088) (lf 120410282221763) (lf 9445818464107210014896)) (node (lf 120407060603027) (lf 66524279136281) (lf 132505178579145) (lf 3260687)) (node (lf 3422855203) (lf 106115557187741) (lf 1008926177527169180) (lf 10201636888))) (node (node (node (lf 9887797121271134814212) (lf 16643981329) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1053944579064430763) (lf 5704851525) (lf 7584194605)) (node (node (lf 117108525703317) (lf 109964048269376) (lf 117108525703317) (lf 117108525703317)) (lf 3557187619) (lf 13758980293) (lf 136904835801273)) (node (lf 1286299) (lf 106115288703145) (lf 46734814781461) (lf 3326245)) (node (lf 95119098552483) (lf 34638576148511) (lf 140202833862815) (lf 15033171973))) (node (node (node (lf 1433745) (lf 136349643374616) (lf 1433745) (lf 1433745)) (lf 12685025453) (lf 647239) (lf 7584210991)) (node (node (lf 100615985488019) (lf 119860995244116) (lf 100615985488019) (lf 100615985488019)) (lf 270246767524986900) (lf 7449731147) (lf 141304358969585)) (node (lf 6375858207) (lf 33539064487979) (lf 6308806678) (lf 3227973)) (node (lf 100616656707747) (lf 140200551833775) (lf 123710025113761) (lf 11275395112)))) (node (node (node (node (lf 1089541) (lf 1015815) (lf 1089541) (lf 1089541)) (lf 128105521160357) (lf 106115691323553) (lf 136905372803241)) (node (node (lf 1812111379) (lf 119858847760436) (lf 1812111379) (lf 1812111379)) (lf 12819226795) (lf 119311039013001) (lf 62129655382064)) (node (node (lf 7969714099905612644488) (lf 15704490090) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12282290327) (lf 62127843418185) (lf 3178761)) (node (lf 106113677910169) (lf 68723570860077) (lf 14967070923) (lf 3309935))) (node (node (node (lf 1368199) (lf 13422362641) (lf 1368199) (lf 1368199)) (lf 96218878664867) (lf 5033730115) (lf 1071986469458493610)) (node (node (lf 29139004497941) (lf 12214829110) (lf 29139004497941) (lf 29139004497941)) (lf 106114751783081) (lf 129206509461699) (lf 9445818463007429755056)) (node (lf 120409073901723) (lf 66524279119913) (lf 8855446076609906966672) (lf 3195157)) (node (lf 11208532131) (lf 106115557138589) (lf 1826911) (lf 12080685108))) (node (node (node (lf 1286277) (lf 2080785) (lf 1286277) (lf 1286277)) (lf 7315234859) (lf 117111478853827) (lf 8389500973)) (node (node (lf 7822122132367603810436) (lf 128655746220096) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3691405331) (lf 1712333) (lf 1024060)) (node (lf 12684861589) (lf 136901614280873) (lf 5704810516) (lf 3162411)) (node (lf 774711505958748292) (lf 106115691405471) (lf 1144037465621381278) (lf 16107044869))) (node (node (node (lf 1695879) (lf 100066832859176) (lf 1695879) (lf 1695879)) (lf 15906349229) (lf 113263053914246) (lf 140203907735787)) (node (node (lf 1253401) (lf 136353669906516) (lf 1253401) (lf 1253401)) (lf 103366442524820) (lf 14027448523) (lf 141304358772929)) (node (lf 14966595743) (lf 279256166205636634) (lf 123709622493337) (lf 3195211)) (node (lf 819750800968704134) (lf 9371810785588483047582) (lf 15101272225) (lf 12482723847))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24be19583311131 0x24bc457833d1129 0x22bc1a2887e9263 0x24d619e88ae9267) (w 0x49249bc0d90ad1 0x111c31d493986aa 0x24f639980729277 0x1cc38987a70e65)) (q (w 0x7bc0f8893f8012 0x11e425e844a9283 0x25161d286dc9287 0xecc1c549478ca6) (w 0x1df43d287889293 0x25360e3860a9297 0x15c38787a50e49 0x3144a8c009129f))) (q (q (w 0x2556261864092a7 0x185a387c70f0011 0x1c5439349578ce2 0x1ccc393c0570e2b) (w 0x256615181c48e67 0x190c13f84db00d1 0x74c4a7495b8c7a 0x1764043494f8012)) (q (w 0x7ac186495d8bb6 0x2586073830e92bf 0x1ca4b1c0b30ab5 0x1c4407689658e62) (w 0x3b4075894092cf 0x25ae153808692d3 0x190a4b6c1c70605 0x143c4b5496f84a2)))) (q (q (q (w 0x1df43d2877492d7 0x25ce1de806892e3 0xbe24bac4570c19 0xbd24bbc2d3064e) (w 0x1d8a4bcc2d5073a 0x15723b1c74b0f3a 0x11dc2b8497b8a8a 0x18524bec54b0b92)) (q (w 0x25fe23b857109fa 0x2606012802305f1 0x18323aec7a30eb9 0x1f7a4c1c027004a) (w 0x10e24c2c6210ca6 0xf844a449878596 0x9c011897a9313 0x262e1cc86de92f7))) (q (q (w 0x1aea4c6c5430ab9 0x2646342898f8a66 0x264e01380231319 0x182a4cac2cb086d) (w 0x1e9c3a449978ca6 0x1d1e3d287468e93 0x21a4ccc46d0c29 0xfc41c5499b8546)) (q (w 0x267e4c987ce933b 0x17aa4d0c4730c31 0xb4c17c49a38b7e 0x269e32986da934b) (w 0x1cea4d4c1410b4d 0x10ba38ec0730e3a 0xbf239dc3570596 0xd5c4c349ab8766))))) (q (q (q (q (w 0x26b62b38302930f 0x269601280231349 0xe644d7c6530db9 0x26ce23986149363) (w 0x26d639b879d0ee1 0x8024dbc27b0601 0x19343ed49b9853a 0x26f62e085e69377)) (q (w 0x18124d2c32b1349 0x69c09249bf8b12 0x14c435e49c186c6 0x138c23449c38d0a) (w 0xf0c03183c0938b 0x111c26b84688783 0x1df63d2877c8787 0x1b6a4e3c4570c11))) (q (q (w 0xe9436f49c98c92 0x20d41f384369397 0x273e32686da939b 0x1c3a4e8c4730ae1) (w 0x30c2ad470f8e22 0x27561f0843493a7 0x271a392c72500ad 0x191430549d78c8e)) (q (w 0xb541ca82f493b3 0x79430b49db867a 0x277e2b1830293bb 0x12ba4f0c0bf05ed) (w 0x18ce319862f099a 0xc424f1c2d3061d 0x98420849e581ce 0x39c2ba49e784ca)))) (q (q (q (w 0x27ae236857493d3 0x664399c73300e5 0x1c4e3d3871293db 0x27924f7c6470c11) (w 0x39c08449f185a6 0x27d616d86c293e7 0x22405b80c112a1 0x1b724fbc7ef0f5e)) (q (w 0x116430449f98c9a 0x15244a849fb8c9e 0x7ac30c49fd8a8e 0x28061e5830e93ff) (w 0x121a501c54d0e1d 0x1822502c44f08de 0x19bc30b4a0788aa 0x282e1a584389413))) (q (q (w 0xc3a506c5230d3d 0x150c2ad4a0f85b6 0x284e26385a69423 0xb6c50ac5430d85) (w 0x2866326860a942f 0x182a50dc66f0c29 0x17042f24a1d8c8e 0x28862a18558943f)) (q (w 0x1a6a511c4570ab1 0x39c2b94a25856a 0x28a62a18572944f 0xbe2515c19b0bcd) (w 0x11b42514a2d83a2 0x28c60e8860c945f 0x2842519c3930dbd 0xcdc4e64a358166)))))) (q (q (q (q (q (w 0x273604b80950646 0x289c51bc6c91069 0x28ee2a189d09473 0x15c251ec2d30d85) (w 0xe541bf4a3f88da 0x290e0f786169483 0x1642de85d10b75 0xbd2522c86100ba)) (q (w 0x148c2f24a4783a2 0x292e0f586169493 0x182a526c6450c11 0x11342b44a4f83a2) (w 0xdb406c837294a3 0x2956069830294a7 0x286a528c0b314a1 0xb4c17a4a5788da))) (q (q (w 0x1c440f8896494b3 0x259633886148e23 0x1b7a52dc5a10715 0x191436d4a5d873a) (w 0x2986519843494bf 0x1782531c9a710a9 0x1e403a85df0b52 0x19fc35d45e1948a)) (q (w 0x273c4284a4590a2 0x299e42e867f14cb 0x299c534ca5f0d75 0x178442e8099012e) (w 0x20e4519838a94cf 0x177441e85a11316 0x299c2f886eb0dfa 0x21742f0807900ea)))) (q (q (q (w 0x21722f0c85d14c6 0x194c30445f19466 0x299e336863a8dd7 0x5c00c8255098a) (w 0x17402d8059028a 0x29ae03c807700ea 0x168c02e805b14cd 0xe2c372838914d6)) (q (w 0x272442e4a678be2 0x299e42a8a6710a2 0x112c416846d13fd 0x18240e3844d0456) (w 0x18ec32286a70c16 0x168c0a0801d0402 0xe241c5883504a2 0x16e4532867f0d92))) (q (q (w 0x1ecc53386fb10ba 0x1dc3f9805d00b2 0x17c62f880970126 0x2102532c44d0c11) (w 0x5045094a678946 0x1ba42f84a6b8032 0x29b60e3860c8be3 0x29be2a585c10ae5)) (q (w 0x21342a585c11471 0x274251cc8611052 0x2104538c54b0b82 0x21342db8a390b06) (w 0x28e6424805900ba 0x26ca539c3790d85 0x11cc2ba4a758cde 0x298c53a8a6894ef))))) (q (q (q (q (w 0x21744208099012e 0x17f651c85fd0af6 0xc3239ac73500e5 0x16ea51cc30f12d2) (w 0x17f602c805d0bfa 0x1212531c5451445 0x2742534c4730a46 0x1bec4304a798a96)) (q (w 0x181442e89a710aa 0x25402c805d0b72 0x1662f080990bfa 0xb4c02ec54b0d85) (w 0x29ee0cd85ec8bfb 0x10ba53ec0af0715 0x194c4e34a7f86c6 0x640578a129503))) (q (q (w 0xb4c195830e9507 0x2a1e0a685e6950b 0x299a544c1d112ed 0x264049846d08e6) (w 0x2a2e15a869e94cf 0xbd2546c1e50c31 0x1e743a24a8f85aa 0x3be03980ef0e6e)) (q (w 0x131a3a2c7a50f2d 0x1e943984797888e 0x2a4616a86c28e63 0x22b2549c81d010d) (w 0x15a254ac2d505a6 0x1af254bc02b005e 0x266a54cc2c10d0e 0xf2c186499b807e)))) (q (q (q (w 0x14f254ec2db1537 0xe6446f4a9f89c2 0x57c06f4aa1919a 0x1a62551c30105fa) (w 0x2a9629186710c92 0x87610f821d0955 0x1b7a4b5c3ef12d5 0x39c2bb4aa7950e)) (q (w 0x2aae23985769553 0xadc03987310ecd 0x1a6c305851b04c2 0x19a2556c6530d32) (w 0x18f2333c66700ce 0x5544ad46698c8a 0x1af2557c3910712 0x23da558c7070a76))) (q (q (w 0x194c47e4ab38a96 0x2ade1c986dc956b 0x2ae622685150945 0x240a55dc6090d32) (w 0x5440d54abd8d92 0x7941134abf82f2 0x185c0e382ab1583 0x23f2561c60b0d36)) (q (w 0x2afc2174ac58596 0x9441c44ac78716 0x1cc4da83d89593 0x2b2e33a8677136b) (w 0x2402566c1e50621 0x2b2c5564acf934e 0x89c02680fb02ca 0xc4418781e503e2))))))) (q (q (q (q (q (q (w 0x26ac44e82d30656 0x23e4329860b038e 0x202448186ff1202 0xdd4101880b1086) (w 0x38c55e88b30806 0x188c47f862111fa 0x2b4e329890095a3 0x29f407e81810715)) (q (w 0x202c5688a7d8852 0xcac1884ad1957a 0x26ac0f2889d05a6 0x194c30581c70452) (w 0x1bf447f88fd1202 0x38c55e88b30df2 0x9bc1c44ad195a2 0x29f4568890295ab))) (q (q (w 0x42253ecabd1016 0x13443680e7066e 0x70c1c44ad18086 0x184c0bb857695af) (w 0x1b144814ad99596 0x2abc12889b895b7 0x71c338822711f6 0x2404329860b1586)) (q (w 0x1f4437e86e511fa 0x1b2c55e880b108a 0x26e655e8adb009a 0x24045638653156d) (w 0x211437e86ff11fa 0x2af456d86cb1372 0x71c569860a9373 0x2b40a980e11356)))) (q (q (q (w 0xe2c16588fd0fa2 0x472070c9b90852 0x2b6434d4ac7809a 0x210c40489010ca6) (w 0x7040f14add8806 0xc3c56e831095bf 0xcac563886d01ce 0x38417f889d05a6)) (q (w 0x2b6c47f8a7d06ea 0x10b41558abd1166 0x26e421482cb11fa 0x3b4565861681c3) (w 0x79447e8311061a 0x71c11882270c42 0x2b024dcc32b05ea 0x163436c4a7d838e))) (q (q (w 0xb4c4dc4ac18c46 0x10c41c983b3113a 0x100c1ba88431012 0x23fc0268abd1166) (w 0xc324dcc0e11582 0x15c407686131596 0x257447b854b0ae6 0x211433786f50b7e)) (q (w 0x257640588431012 0x2274169832b0d36 0xdd410d86cb1356 0x23fc55e88b30806) (w 0x23f456982bf0556 0x38456089b90596 0x71c100822c95bb 0x23ec557860b04a2))))) (q (q (q (q (w 0x1f44561866f0ce2 0x2b74561c80b108a 0xb2c15f88fd15a6 0x26e655e804d1372) (w 0xb4c17a8a7d0621 0xecc0c7889d15a2 0x22cc21884370726 0x1b045134a7d957a)) (q (w 0x19bc37a85bf12ba 0x100c1ba869b0d96 0x23f456982bf0556 0x23fc19b8a7d0596) (w 0x26e443680e715b6 0x3860708abd1166 0x2aea4dcc24f0711 0x164430a865308da))) (q (q (w 0x202437f8ad91202 0x1dda53ec4031086 0x1c543b447778f46 0x23f238ac2b700ae) (w 0x2b6447e4abb959e 0x100c42188090dfa 0x5ac5684acf8d96 0x240447c8aad14fa)) (q (w 0x202437e86ff11fa 0x23fc20182031086 0x240c148886d01ce 0x39c188830f159e) (w 0xb4c1b1886d06ea 0x2af44598357113a 0x29f6070832306ca 0x39c18886130aed)))) (q (q (q (w 0x2ab633786f50b7e 0x223bcc7910ef1 0x2d439087138e26 0x2b3e08481050096) (w 0x11d4567816b1369 0xa44521861508ee 0x2ab40738311061e 0xdd442187cf1012)) (q (w 0x1204191890305a6 0x22cc53e82030806 0x21b41ab889d157a 0x1af2070c0e106c6) (w 0x1afa53ec6b709c2 0x3843124acf8c02 0x1cb2568cadb0d2e 0x2832396c0570f22))) (q (q (w 0x80411782ab0ca6 0x10c557824f04a2 0x11cc552848911f6 0x240447c852314ea) (w 0x202c42287d10dfe 0x2b4455e80e111d2 0x289c36083108087 0x2b461d686de954b)) (q (w 0x26d2021c0431205 0x17ac2bb819108e2 0x171c2e289b48323 0xc3c18882910322) (w 0x1bfc47c852301ce 0xdd442188091206 0x227416983230806 0x21b455e88b306ae)))))) (q (q (q (q (q (w 0x384474804306c6 0xa54149830c8087 0x26d60c785ec8323 0x240a56cc2650c15) (w 0x10e02188fd0dfa 0x17ac33785bf0de9 0x2b0a56ec5230d3a 0x69c0288ad30c4a)) (q (w 0x63c47e8add11f2 0x10cc15582cb057e 0x21143e883b30862 0x2af407088e91016) (w 0x268a561cadb0086 0x19bc21b86f5031e 0x148c50686990556 0xb2c55b84309347))) (q (q (w 0x23a402189a311fa 0x240432989a381c2 0x16fc28a85ea956f 0x63c53a86f50d76) (w 0x2adc47e82cb086e 0x23a448089a30c8a 0x89a4d1c04301c2 0x1440e380e7159a)) (q (w 0xe4c0d382f510da 0x21143e88431086e 0x257255bc2d31016 0x2b4c34d495d86ea) (w 0x2b14169840312ba 0x23e455b82ab057e 0x2b0c44e832b1346 0x22cc56d88ff01c2)))) (q (q (q (w 0x26ca4aec043157a 0x21b444e82d3155a 0x2574191836306ae 0x2af445980e111d2) (w 0x1ca021c9030086 0x9241c440e18e62 0x198c33280688e63 0x6160c2838a92bb)) (q (w 0x49a4d1c1510865 0xca44b04aad809a 0x2af61248640956f 0x12a2561c4c10a25) (w 0x141435f4ac5809a 0x130431d4acd8d6e 0x2b76260864095a7 0x492570c9a711f9))) (q (q (w 0xf844814ae3809a 0x19c1e340438086 0x1032572c1630b7a 0x95219dc19b0676) (w 0xf0a573c1d903ba 0x135c3cb43c3805e 0x2afe04a8abe8f2f 0x77a0f0c02d03c1)) (q (w 0xb40f141df805a 0x11ae017846a83c7 0x11a2232c02f08c9 0xfc0fe4469805e) (w 0x80601f820083fb 0x3f20d6c0950359 0xfc0ff40fd807a 0x3e601e80f883ff))))) (q (q (q (q (w 0x6aa07dc03d01f5 0xec02841ab812a 0x6be04a81ae80a3 0x6a2027c03b009d) (w 0x25c16841a9812a 0xb3604b82cc85a3 0x37a167c097059d 0xac06e40df8056)) (q (w 0x14fe04c853e81bb 0x150229ec0990a79 0xec02945418132 0x119e017846680a7) (w 0x11ea23ec04108f9 0x10423f447b8082 0xbe01789c488ff 0x26aa4e2c099153d))) (q (q (w 0x9bc56f4a9f86b6 0x31e01180c695bf 0x149a025c0210095 0x24429445278122) (w 0x11e01080468a53 0x1492010c0210091 0x9c22d40498122 0x7ce01b81f288b7)) (q (w 0xada0eac02503a9 0x8c06542b7811e 0x32601180c88197 0xae20cec08d0339) (w 0x1044b542b9811e 0x25ae1b48ac08a4b 0x2502560c6711365 0xd44b44941806e)))) (q (q (q (w 0x1c5e38b800892d3 0x2238cc7190011 0x1cac02b40098e36 0x1ca639480568e37) (w 0x1ca02bc72f00ad 0x1ce4039472b8e6e 0x1cbe3d2875880e7 0x1cfa39bc7a50ebd)) (q (w 0x1e9c3a947398f4e 0x1d4e3d3877e8e7f 0x1d02391c7a30e45 0x1e8c3aa47418f46) (w 0x1c5e3d187168eab 0x1c623acc79d0f05 0x1e7438d47198f3a 0x1cae3ce872a8e37))) (q (q (w 0x1ca3afc7910f09 0x1dcc3ab40738f22 0x1db63b9876c8eaf 0x15a004c7730011) (w 0xf400e40578ee6 0x1fe03f801c807b 0x723b9c7a90039 0xec00e40318062)) (q (w 0xfe01f801c8077 0x72020c0410039 0x1f400e407b80f6 0x1dfe3f8801c80fb) (w 0x723c1c7f30039 0x200400e4785901e 0x1e763fb801c8f23 0x723d1c7f50039)))))))) (q (q (q (q (q (q (q (w 0x201c00e47a58ff6 0x1ea640a801c8f4f 0x723f8c8250039 0x204400e47f3903a) (w 0x1fde410801c8feb 0x723fdc7fd0039 0x202c00e47fd900a 0x7640c801c9003)) (q (w 0x21a008c011010d 0x5404340138026 0x21e3d68086802b 0x11a025c0330095) (w 0xcc01040478066 0xce045804a8043 0x82023c08b008d 0xa402840218116))) (q (q (w 0x13e014804e8097 0x2b7a028c02900a5 0x7c3b94053805a 0xc63d580308ee7) (w 0x1dfa01dc0290075 0x1ecc3c1477f8f62 0x21e3d980868f07 0x1e423c2c7d50f09)) (q (w 0x1eec3ce47918f8e 0x1e8e3db87a28f3b 0x1e9a3d2c7bf0f49 0x1f743d447a78f9a) (w 0x1eb63f687f08f53 0x1fd23d9c7e50fe5 0x1fa43fb47d58fb2 0x1f963e187fa8fbb)))) (q (q (q (w 0x20023f4c7cb0ff9 0x1f8400e47f18fa2 0x1f860e7860a803b 0xb6c1e5832d12bd) (w 0x18ec13986428fe7 0x1fde261844a8feb 0xce616a8339148d 0xc0417f827b03bd)) (q (w 0x1a23fec0d30ff7 0x20062cf85b10fea 0x19b2402c1d112f1 0xc42403c63b0fea) (w 0x7ac36186190ada 0x1ff600b87fc8adb 0x2002405c26d0c79 0x15a22f0c5e10b5e))) (q (q (w 0x203e2dc880182c2 0x204643780e71169 0x219a40ac8051129 0x218a1a1c343065a) (w 0xd0e1a1887f065e 0x2442028c09300a1 0x62407e48198ce2 0x1a8c353863a903b)) (q (w 0x1fc03d85de9043 0xb40158300904b 0x1a4c04085de92f3 0x27fc4604adf8a22) (w 0x193448d4ae99126 0x19343044aeb8ca6 0x2bbe326892095db 0x143423f4af18c12))))) (q (q (q (q (w 0x2bd60c480fa95e7 0x142432187f504a5 0x257431d4af7810a 0x9444ae863c95f3) (w 0x2bf60bf81aa95f7 0x218a57fc64d1171 0x219a580c337066a 0x2c06580887f0692)) (q (w 0x2c0e06d83bf05fd 0x1cca582c9f90f51 0x2aba583c5210a36 0xe642054b0984a2) (w 0x14342544b0b8796 0x90c31f450d8a06 0x2c3e16d830c961b 0x2c4648c85c1121d))) (q (q (w 0x21fa19cc3950671 0x2252589c87d0656 0x2c4e5898335067e 0x2c56441833f1131) (w 0x2c541a2833d10f9 0x28b60618a2c962b 0x23e458bc5c111ed 0x2c6e16a8a149633)) (q (w 0x156258ec2db0ad9 0x1c6c3a74b1f88b2 0x1f82591c19d1643 0x19441354b258ca2) (w 0x44009878484d7 0x17aa424c849002a 0x1ca2593c091011a 0x8d41354b298e82)))) (q (q (q (w 0x9ae0e783970562 0x1b62595c2b51419 0x14643994b2d86ce 0x2cc615a840a965f) (w 0x1792599c18f0869 0x14542f24b358a3a 0x2ce61ca82f6966f 0x2cee0f481e7127d)) (q (w 0xbe259ec5510d85 0x29460e8860d14a2 0x1c3a2a9c5530e2d 0x183259fc5470a92) (w 0x7445474b418aae 0x19542908698951f 0x54008803e9687 0xe6c06282f6968b))) (q (q (w 0x64c2064b4785aa 0x18f25a5c3951693 0x1d8c11d4b4d848e 0x1b1c457423b825e) (w 0x151c22885588ec7 0x152405e855a88a3 0x1c9422c855e969f 0xa4c1044b5181c2)) (q (w 0x1b1c4604b538516 0x239c1e588c096ab 0xcee1ca833a96af 0x1c920e1c1c304a5) (w 0x38439a871708a2 0x151c2a4871288a3 0x1c9405d871296b3 0x156c2ac845908a6)))))) (q (q (q (q (q (w 0x2d66070893d16b2 0x24b25adc4fb0ae1 0xcfc5474b5d94ba 0x2d7e0b585e6951f) (w 0x2d862a780a30ae5 0x15ca5b1c4bb0a79 0x3225b2c09d0a9e 0x26943e040c99652)) (q (w 0x2ca600987b2934b 0x24f25b3c0130f39 0x4225b4c1770b8a 0x12220b9c17302d6) (w 0x4ba238c51908e2 0x49a0b7c16f0146 0x4c3d2451982ba 0x2dae4188011002a))) (q (q (w 0xe645b6c19b0819 0x2dc626a853c96df 0x22aa5b9c65f0db9 0x197c3f04b5d96ba) (w 0x1b7412f837c96eb 0x2342f6425f873e 0x8cc31e4b778122 0x2dee023848896f3)) (q (w 0xe6e16a839b13c1 0x3724f0c1eb161d 0x18ea5bec153015a 0x15343614b7f895a) (w 0x674395874e9703 0x2e0e119837c8e9f 0x5a40ce85211641 0x2842590c5e70bca)))) (q (q (q (w 0x9c431e4b85818a 0x11142468464970f 0x2e2e2a185709713 0x2c1a5c6c39d135d) (w 0x15342b84b078122 0x2e460cc85e6971f 0x15625c9c46f171d 0xf3c49f4b958a8a)) (q (w 0x11cc24243cd879a 0x2e661ce8a8e972f 0x2e6e22384d708c9 0x1b725cec1e70c2d) (w 0x2e7e1cf865b8cb6 0x2cd65538b350e49 0x1b6a5d0c3a10dbd 0x2e8439286598cb2))) (q (q (w 0x1e3a5d2cb9f1747 0xd42ba4ba780ae 0x23c34e4ba98072 0x191c34c4bab8122) (w 0x2ebe0e88a1c975b 0x1a7a5d8c5431109 0x2ece048808f0ca6 0x166a5dac2c90d75)) (q (w 0x2d043614bb78a8a 0x15343894bb985f2 0x4c00a803c9777 0x2efe02684a6977b) (w 0x15d24b9cb0312e5 0xc42237c54d08de 0x24f25e0c30f0522 0x2f0e27c817782ee))))) (q (q (q (q (w 0x2f0a5e2c3591355 0x1b0a5e1c0390e4e 0xeac5b94bc785ae 0x253e0e6894e96e7) (w 0x213400980110fa9 0x2f26265845a8fab 0x3825e5c3f10711 0x2f361878bc107a6)) (q (w 0x2f3e1d481950821 0xa3614681b90471 0x2cc06185691205 0xe2c138839097a3) (w 0xd940e8889297a7 0xbe417b83a511ce 0x1b1c46082d30646 0xe4413883c697ab))) (q (q (w 0x2f544964bd78716 0x1b4e369887b17a2 0x239c0e883a505e9 0x1b4c1b483671126) (w 0x23041698323125a 0x28c444946d38d8e 0xb4c19182f497a3 0x2f5649688e7074a)) (q (w 0x15e422184f51799 0x1c9438b854d08ea 0x2aa22bcc65d0e52 0x15e43714bd98b8a) (w 0x39c42f88230fd6 0xe9416980bf016a 0x11fa05fc1d3039a 0x2fc17b4579888a)))) (q (q (q (w 0x239c43d83a517aa 0xc8c5e8836506d2 0x113436388c105a6 0x24fa05fc92d0da6) (w 0x12aa369c47508ee 0x11cc4f4493f8c3a 0x194031866a97ab 0x2f7606c82fe97b7)) (q (w 0x1b8a5efc1d30c15 0x6b25f0c65f074e 0x150c5134be382fe 0x2f9e329801c97cb) (w 0x2fa622c845312a1 0x74c0e68beb818a 0x7ac3ce4bed969e 0x48c0bd81ac97df))) (q (q (w 0x1743c24bf1824e 0x2fce127863c8f0b 0x2fd60fc83e30641 0x17b25fbc39d0db9) (w 0x2842202c69d080a 0x52c5084bf9829e 0x28825fdcbf9081a 0x5342054bfd899e)) (q (w 0xd8c3dd4bff881e 0x300e2a2855a9803 0x1f721e7c3cf1695 0x3c006800b134e) (w 0x30161d983889697 0x1a145a5cb4b0039 0x21c007800d0016 0xcac4bc87be810f))))))) (q (q (q (q (q (q (w 0x345a549798646 0x21c343800f0016 0x185c23b8940810f 0x7c2a7854d0c2a) (w 0x19bc04381650f62 0x2e941ec4b4b8f86 0xc3c39580e10ee2 0x1ec43d5801f1782)) (q (w 0x2f04369857487b3 0x1edc08f877181c6 0xa400f89d3169e 0xb4c3d887ab0056) (w 0x300408e4c078656 0x15d430d80e303d6 0xa42c487cd08e6 0x2a43694c018056))) (q (q (w 0x6345e085750252 0x1e8c07c80e70186 0x7c0058c071802 0x1ec43d5800f001a) (w 0x290c0d082d302ca 0x1f32600c7c30656 0x15fc2bd87a317aa 0x175c60087f1152e)) (q (w 0x1b143d983eb0cde 0x2d2c007800d0016 0x41a600c7c3010e 0x38405a871f0066) (w 0x171424081eb0da6 0x16545e083110aea 0x7c07f80e7144e 0xcac16987b10f56)))) (q (q (q (w 0x3c00587b30fb2 0x26cc3e64107801a 0x290c08387b70b06 0x5943378a97020f) (w 0xf543694c078d8a 0x1e740f5861b161e 0x4fc08e87c706c6 0x3400f800b0302)) (q (w 0x1eac0158029001e 0x290c0cf81650f62 0xf543b8818c87ab 0x176c3db819f1486) (w 0x1f442db89d3169e 0x17c00f8061180e 0x59433787b10f56 0x1ecc19582d307d6))) (q (q (w 0x34007800b0d8a 0x1f0c0438b4b1802 0xc042128302803f 0xeba043c02b005a) (w 0xc421d7c71b0ede 0x1f1c0f580e705b6 0xd641d9879d0f46 0x25e4180830306ae)) (q (w 0x3c006800b005a 0x1b143d983d58056 0x1efc007800d0016 0x1bd200fc7c3003e) (w 0xc0418180870826 0x1b8a043c02b005a 0x3b42b944258c8a 0x17c03085bc8b6f))))) (q (q (q (q (w 0x1862e38b5e80bf 0xf6456584770c29 0x1ec43d5830f00c2 0xc341b18bee87b3) (w 0x41c0c78acb023a 0x2924291856b0bda 0x39c3db85830f9a 0x2a5c1ec80e301da)) (q (w 0x744bc8a5d00be 0x1bf43ec87dd0f66 0xac01486ff0df2 0xb4c20187b10f56) (w 0x2c00780870f4a 0x107c08e405f801a 0x1eec3db8363044e 0xc3418781eb01ce))) (q (q (w 0x1ecc07e89790402 0xf241f483eb0d8a 0x1e94169805f0dea 0x34005802d010e) (w 0x1f0c0158029001e 0x3c3c2401f803e 0x296a014c00b001a 0x1e4401486df0726)) (q (w 0xf543d282d314ba 0x1f0c00f86c50f66 0x2c006800f0fba 0x17e21f84ae8053) (w 0x21e18084130605 0x7e00f86f10051 0x1fb2014c65d0db5 0x1c6c3b7401f803e)))) (q (q (q (w 0xc34147823c820f 0x72147c1ef037a 0x27c09643d5934e 0x104e0618a8887b3) (w 0x186e381861d0db1 0x289a37cc6eb0039 0x1f723b7c54b0b82 0x2c007800d1396)) (q (w 0x3f200fc01f0f96 0x3b4187477182f6 0x1e16169832507a6 0x1eae12783f30721) (w 0x102a3d8c2a707fd 0xe8c17a87b784c2 0x1eee0f8830c8747 0x282437a47c387a2))) (q (q (w 0x3c36f87dc8f8f 0xc0c1c9800b001a 0x7c3df802b005a 0x17b427785268017) (w 0xb7c2a486c2801b 0x7e143840a801f 0xae0dd81b305e9 0x18ea00fc291003d)) (q (w 0x150c2ba402d8a22 0x2c36487ec8523 0x1304340863a8017 0x1f2e28786f48f7f) (w 0x12923e6c71f008d 0xea436f47d18a2a 0xac40e782088fb3 0x3942e58a288563)))))) (q (q (q (q (q (w 0x152c2e085708fdb 0x26d628a89b492f3 0x412504c61f0db1 0xd441904a5b81ce) (w 0xb5c17c43e787ce 0x1b243f24a89839a 0x2542565c2d3152f 0x73e0e78b4b8392)) (q (w 0x3942b9816d0209 0x7a45a9861696bf 0x824131872696a7 0x2d2a5f7cb3b127a) (w 0x15ca5a5c60b0fc2 0x2fba600c57509f2 0x2fbe0e78b4b16a6 0x25fc23a84b30885))) (q (q (w 0x1164229894e980f 0x30260b082fe929f 0xbfc181835f03bd 0x13bc0bb4c0b82c2) (w 0x29661958a5882ef 0xc0a606c15d0355 0x56421a4c0f83be 0x304e13782529823)) (q (w 0x131260ac34716d9 0x160c08f4c1789ae 0x2fb65f68a109833 0x256a60dc2d31429) (w 0x2c034495b8016 0x2a8e0058aa280d3 0x2aba4aec00b12b9 0x2c0204aaf8016)))) (q (q (q (w 0xfe005803e8083 0xf203fc00b00fd 0x2c03d403d8016 0x178600585e080f7) (w 0x209257cc00b15f1 0x2c03e48258016 0x2c260058b0880fb 0x2d1257dc00b15f5)) (q (w 0x2c5de4b458016 0x2e0058972977b 0x2e3a4b9c0e7146d 0xacc3994b8f887a) (w 0x119e24c8466983b 0xc3260fc6711145 0x1e8a610c2d3064a 0x20a400980150022))) (q (q (w 0x12c43ac874a8f47 0x34c06d81448eb3 0x3c16e87169847 0x9c0128610984b) (w 0x234c54d88be8c23 0x543f24c2791ca 0x30a641a80130022 0x1b0a503c65d140d)) (q (w 0x15442a94c2b85c2 0x139c0b180688aa3 0xd7c1b0804e8aa7 0x58c1388068985b) (w 0x2aba617c38b0722 0x18d631a827d12b2 0x1a23d0c71d0f41 0xeec034495984fe))))) (q (q (q (q (w 0x30ce17e8c318772 0xc0417e815f12b1 0x30d6128864092b3 0x18b261bc01901bd) (w 0xe644564c398c8e 0x11fc224863a9877 0x12a42bc84aa987b 0x49405580fc987f)) (q (w 0x2544ea4c41824e 0x19fc4284c43812e 0x19143268a44988b 0x8aa522c099012e) (w 0x1e2c2934c478402 0x2e9e5d385269893 0x1d040634c4b8296 0x313e0a0838e989b))) (q (q (w 0x1e0a628c2630815 0x253417e47838362 0x13bc27e869898a7 0x315e06f830298ab) (w 0x1e0a62cc3990db9 0x269c42e47838986 0x2d6e27e8b5a98b7 0x173262ec3a70cb5)) (q (w 0x1b0a2e6c71d0f26 0x9a44fb879385ba 0x156c36f86db09a6 0x15644b98575087a) (w 0x1b2441a85431052 0x288a4b9c85d10c2 0x162442089f78a86 0x2cc071811e98bf)))) (q (q (q (w 0x24c5338a110aea 0x317c4b94093812a 0x150c510844d0126 0xabc60e409392e6) (w 0x25ce1988312855f 0xe9c36e82630821 0x21142d4805884c7 0x71c17e40598126)) (q (w 0x19344fc860b0726 0x299e26885ec8127 0x12a260ec543163d 0x2ada62fc93f0af2) (w 0x1de43b54ab785a6 0x31861ac8bdc8ef3 0x1a6a631c66f1495 0x6cc3054c658c8e))) (q (q (w 0x31a6169831098cf 0x310a51bc3cb146d 0xe4c1d2883d0dfa 0x31ae5fb86dd1072) (w 0x1c9c14487690571 0xae2636c40d0822 0x31be20684110512 0x7441d28ad118d9)) (q (w 0x197c0cd80890f5e 0x16442683470cba 0x217452286f710b2 0x251462d885510c2) (w 0x11dc5ec4c6d90ba 0x1d9c639c0e118e3 0x1044637828907a6 0xdcc1c98203081a))))))))) (q (q (q (q (q (q (q (q (w 0x31b441883010606 0x39c08289e70166 0x1b243628835065e 0x1fbc04484030336) (w 0x3fc4308059109a 0x310a082c1c718b6 0x278441a42898766 0x261c1a583c9105a)) (q (w 0x1b741c98439086a 0x20e45228097012a 0x316c42a86fd0512 0x21744308105107a) (w 0x1bf43628859139a 0x21544308105107a 0x31ac5b5409598b6 0x20f437e8a45012a))) (q (q (w 0x1dc03a8079020a 0x217462d885510c2 0x2184522860a812b 0x21542f8810590ba) (w 0xa26430809518b6 0xa2441c8a3716dd 0x1bf442c883d068e 0x217404a81050dee)) (q (w 0x1644268c5b10aa 0x194c527405990c2 0x194c5228854812b 0x364556410590c2) (w 0x283a144c35d0b06 0x41436d45f18796 0x311435c410590ba 0x26404b86450c9a)))) (q (q (q (w 0x18f204bc6db10c2 0x272c41e409984a2 0x215443081050dfa 0x1dc03a807916d6) (w 0x2cc18246f790ba 0x25d422b81c70abe 0xe4c5ee8845105b 0x18841ae88410dbe)) (q (w 0x1bdc42e8855012e 0x2122418c0591052 0x300c3928b3f0f06 0x33442287d90ab6) (w 0x1ebc03c80b301b2 0x1fbc044807700ea 0x303a02cc0591052 0x262c1c9883904a2))) (q (q (w 0x1a9c31e805b0dbe 0x25c41080590d46 0x197c32e864d10a2 0x218437e883d0db6) (w 0x215442e8831020a 0x128a02ccc5b0dee 0x41c1d8405b8b06 0x1de0e081de80eb)) (q (w 0x36403cc35d0601 0x30c19482f68113 0x4160c989ec812f 0x266a083c0131689) (w 0x33c05843b180b2 0x4400a87e88def 0x12aa3c1c0590026 0x304a280c4a70a02))))) (q (q (q (q (w 0xa740e147af8382 0x2fe36280be8387 0x2fd23f7c43f1791 0x2440bb482986a2) (w 0x20c62888af682ef 0x2cea3a7c08d0e9d 0xe43694835806e 0x20e6012894e8da7)) (q (w 0x2c820e7c025039d 0x214347483d964e 0x19445ef468d8d1a 0x41e02c81068d1f) (w 0x1341174841854a 0x21360268230908b 0x11a2428c1c7132d 0x11fc25384a909ba))) (q (q (w 0x5400887dc90ab 0x16f242cc0590026 0xf0c2d3815709c6 0x13fc26a853e90bb) (w 0x253e26f85bc90c3 0x254e2a381cd12a5 0x2ef24cdcc1f1149 0x2dba4e6c0590022)) (q (w 0x50a4f3c32f0796 0x194c46749ed815e 0x28de03185bc941f 0x29162d381570285) (w 0x21fa57bc18707f5 0x7444404815902a 0x233c04a88809643 0x2d1626c84c69677)))) (q (q (q (w 0x2dbe44b82db1129 0x24fc2548445005d 0x186c1b38365009e 0x16430e853b0b0e) (w 0x1a431a807c977b 0x130c25d81390282 0x29c096463580b2 0x6944ae86ba814f)) (q (w 0xb325e4c0590bee 0x303e35b8bf584da 0x2dc2609c5150d31 0xda45564b7189fe) (w 0x164110804e983f 0x1ad2621cc5f0443 0x2c2622c6450a2a 0xfa45b54c5b830e))) (q (q (w 0x188435f4c5f87d6 0x16640b883d898d7 0x309436143d98b3a 0x1646026859098db) (w 0x1212637c1a70c09 0x75228fc51f08aa 0x211263ac1eb03de 0x4e41c748458c42)) (q (w 0x27b60c089ec98ef 0x16425d85ad00d1 0x6c25f825498f3 0x141c22484c498f7) (w 0xd943818a0898fb 0x282614f82528e07 0xf2c63fc3311471 0x320e377863a9903)))))) (q (q (q (q (q (w 0x4c00880150f21 0xa841294c8580b2 0x1ca2643c6410c76 0x16d40344c89984a) (w 0x612645c0590b66 0x55c4f641858316 0x16400a8b66991b 0x17945c88ba696cf)) (q (w 0x31c39c874c974f 0x2d940a58101033a 0x6762a1855b0bce 0x1ce613f827d0609) (w 0x2c13d81630789 0x2e02c8bdd0602 0x22da3a6c0591861 0x176c5494b6583d6))) (q (q (w 0x2ca2549c0590bb2 0xc0a594c059002a 0x9ec0f14c3184fa 0x16c42d78068991f) (w 0x9a417a4c9180b2 0x1ca20e9c1d30c16 0xbe4306814f09a6 0x9a41d74c9385ea)) (q (w 0x256e02c895a992b 0x12a034c05900d1 0x164027404b80b2 0x257602c895c809f) (w 0x1492557c059155d 0x16400a452580b2 0x4602c8010802b 0x2be2009c0590025)))) (q (q (q (w 0x1645844af980b2 0x2bee02c8afa9613 0x2562619c0591865 0x164617495980b2) (w 0x30b602c8c2c985f 0x4202cc0590aa5 0x1eda2a9c6810d06 0x9a462847b784ca)) (q (w 0x308e611830298a3 0x294e17e8a530605 0x325e1db83b500d1 0x2e8a126c24d0025) (w 0xbf25d1cb9f01c2 0x16d44ae4c9983b2 0x95e13882569937 0x3276439834711bd))) (q (q (w 0x327e1a38337115d 0x327c435833110cd 0xefc1de8068993f 0x1abc35382809943) (w 0x329613983889947 0xb3a653c1df0609 0x27e44764ca984ea 0x1c7c0194cab91e6)) (q (w 0x32b62618c868067 0xb32657c7550e51 0x32c635e86b504f2 0x32ce00880150f59) (w 0xe2a65ac29b0d75 0xe942064cb787b6 0x32ee261863a9973 0x37265ec2bf044d))))) (q (q (q (q (w 0x1c3a06ec5691002 0x1d1c0964801839a 0x33061e184a4997f 0x1d3a598c3451661) (w 0x1d9c15b4cc38296 0x331e0ee8304998b 0x112a4dfc53b137d 0x332622e84a509aa)) (q (w 0x2d3c2af89530ab1 0x115c4fd895392ea 0x32ce0098cb29997 0x7a60f4867b0c2d) (w 0x31ba666c3570609 0x2bc07e4ccf8e0e 0xa8c1ff41818302 0x31de3a68c7699a3))) (q (q (w 0x334e31e866312ba 0x335603484bb15f1 0x1e9266bc4e70c75 0x3366191832b05fe) (w 0x320a66dc9410619 0x31a66ec4c514be 0x31b4002843d13d2 0xe9c26987290e82)) (q (w 0x150c36f86db1396 0x16c43f88a211422 0x32cc1f0878319ba 0x1dcc617838f04aa) (w 0x52403280310efe 0x30a40b1815700c6 0x2d9a66ec0150022 0x1e9417f895f06ae)))) (q (q (q (w 0x1e441fd82db14ba 0x446148cd90792 0x5840b18cdd002a 0x1e441ed87e899bf) (w 0xbfc5b58a5d1396 0x4400a8cdf062e 0x279266fc16302c2 0xd5c3d1879d03d6)) (q (w 0x1fa43d282ff06b2 0x1e4416d898b14ba 0x546148cdd19b2 0x27960b081630022) (w 0xc843f4834b0f49 0x273466f898b14ba 0x27940088015020e 0x2794617879093cb))) (q (q (w 0x54008815719be 0x27bc45149e580ca 0x27bc48f4cd9914a 0xb4c4af4cdd924a) (w 0x22944e488a299bf 0x23f2671c8a919c3 0x247a672c8fb13de 0x28844814ce7943a)) (q (w 0x33ae23988ee99d3 0x22aa676cac1123d 0x22a204ac893012a 0xbf2677c8911462) (w 0x33b44924cf186be 0x293c4554ced91e6 0x71418e86ca99e7 0x33d61ed86ca863b))))))) (q (q (q (q (q (q (w 0x240a5e8cbd11155 0x2bc44964cf78ab2 0x33e64e588a295e3 0x106c35d4cfb91be) (w 0x7444454cfd883a 0x33fe3068aed1146 0xbf2680c543118d 0x34166508d038696)) (q (w 0x292a5b2cb651111 0x224445f8d078ce2 0x23f2684c925123e 0x1b240ff4d0b8a86) (w 0x2bac3044d0d838a 0x268447a4d0f99ba 0x344e0a981429a23 0x1aea68acb5d11a9))) (q (q (w 0xa7c31e4d178e0e 0x257c4334d19854e 0x191c4924d1b90c6 0x4a68ecaeb123e) (w 0x2bc268fc3f307ea 0x76c1404d21889a 0x125426e846a9a47 0x239419c88909a4b)) (q (w 0x1b72693c8d31152 0x2b46894d2995d6 0x34ae0e382269a27 0x233a696c34b0ff5) (w 0x24d2697c8cd13de 0xc944714935925e 0x1ea249ac935117a 0x4400e4d3195da)))) (q (q (q (w 0x7860f082809a67 0x34d624a84dd0a79 0x2fda69bc35d05fd 0x33646978cdd15d6) (w 0x34be1c98d2899b3 0x22aa69cc9b311e9 0x21e269dc8c10656 0x22fc69ec8a9156e)) (q (w 0x2c8659088969a7f 0x29026a0c3f11a41 0x2b0447e4a4185aa 0xc0a474c8fb11d2) (w 0x328452a4d439942 0x351e153863a9a8b 0xc0a6a4c095124d 0x60c0a14d4b8e9a))) (q (q (w 0x1bc42d34d4d82ae 0x24026a7c0191a9a 0x35342d34d519442 0xbc6aac0191aa7) (w 0x347436d4d578786 0x11346a78af09ab3 0x33726a7c02f0786 0x248a6adcd1d0dba)) (q (w 0x356a375c9290dd6 0x33640ee82810726 0x1ba436286bb0c4e 0x1134153829f0536) (w 0x33666a784951922 0x20c0c187970b4d 0x1e5c0088d529ab7 0x305443c4d5d9ab6))))) (q (q (q (q (w 0x357e36f891711ca 0x358648e8aed1251 0x1b241fd4d5f9abe 0x1bf43428bb49ac7) (w 0x33646ae8d631a1e 0x138c2268465092a 0x33666a78d5b1922 0x336400c84471aa5)) (q (w 0x4c0088d3099b3 0x3362698c859002a 0x119266ccd210de2 0x353e2718b9b1aaa) (w 0x32d26aacca105fd 0xff43858cb5854e 0x100668c84009abb 0x2164642898b0f05))) (q (q (w 0x238a1fcc3f907ee 0x27844484d639316 0x20526b2c8d3117e 0x183468d8b2112c2) (w 0x2c541a188e29a37 0x35a6058807a9acf 0xfec57b8d6b8306 0x2ed21fcc3f91a32)) (q (w 0x2d341fc8d6d8dfa 0x11a42b38c911586 0x138c5c4867f1276 0xfe666c8d4f092a) (w 0x1be642c80110df1 0x168c1fd8af71ad1 0x35a65a68c831a32 0x35be1ce83991131)))) (q (q (q (w 0xe9460a4d718dbe 0x230c43488d1112e 0x30526b8cd711196 0x24a44548879072a) (w 0x35c4469891711ca 0x32443778d689ae3 0x441ea4d698d92 0x2b0c5a68d7390b2)) (q (w 0x1a240098d729aeb 0x4c37c4d779aea 0xfac1f48d769af3 0x138c5c483f91ad2) (w 0x117c6488567092a 0xfe666c8d4f1aae 0x2d726b4c1871ad5 0x33f4642841905fe))) (q (q (w 0x35a46ae83e3176a 0x345220ccac3169a 0x35a4123831d03b6 0x34b45ae431d9aba) (w 0xc741f28c850026 0x1b2c20c86830d02 0x32442d4861d0c42 0x106668c8d74863b)) (q (w 0x2b761238add0025 0x1902696c3d50fb9 0x48c55f843904e2 0x169c162835113da) (w 0x34b400884c10c4e 0x106415383fd15ba 0x1a4c5a644198e12 0x34b604180811ad2)))))) (q (q (q (q (q (w 0x106669686c70831 0x10646488d2d0801 0x324422f83f9063a 0x355c2d485b10ace) (w 0x353c24c849b092a 0xc7666c84e31712 0xbc00d88310029 0x100637985e087f3)) (q (w 0x18fc3d78d451a29 0x177c1fe88250a22 0x2b742d484e30802 0x351c0c583f91922) (w 0xfe666c831d0b3e 0x24ec1fec5110029 0x62c2cf8d4707f2 0xc0218eccd9063a))) (q (q (w 0x1bfc63743f9869e 0x231c68085588803 0x1bce07388688833 0xc0a412c34d0601) (w 0x37a418c16102c6 0x31be18182fd069e 0x240266cca5d19c1 0x16b40344ce18a86)) (q (w 0x642618d529a03 0x305660a87a29a5b 0x5f408f82250241 0xf241fd8af71ae2) (w 0x353e4c588d89a8f 0x354e4688a5d114d 0x1a4a233c56108cd 0x355e2cf863b0a22)))) (q (q (q (w 0x169a6aec9e510b1 0x13043494d69870e 0x3464124863d0c82 0x35c633f863c9ad7) (w 0x33bc67f8d758492 0x47c60a4d7b8c42 0x2dac42c87b3074a 0x443c187d5139a)) (q (w 0x92456e863d0d12 0xfcc1e48d7b1a1e 0x257a08fc3f507c2 0x2dac5b38c291596) (w 0x19fc31f84c10022 0x359c67f824915ba 0x1884677836d024e 0x17643448ac292bf))) (q (q (w 0x47e6a5811e9587 0xe3c1b981811831 0x18844af8c1585fe 0x9ec0ee8c1492bf) (w 0x66c65c4c1584de 0x2dac42c8c290652 0x2b0c3d187830faa 0x189c10f8d0f024e)) (q (w 0x9ec137895f182a 0x119424d8495023e 0x138c1e4844d1712 0xfcc648856708ce) (w 0x16c41fa81ad07e2 0xbc2d4831d07c2 0x19042608cb2823f 0x1b2c1f78af10492))))) (q (q (q (q (w 0xc74226870b196a 0x47c0178c910b52 0x33d42718465092a 0x32d2233c11f063a) (w 0x189a4afc0851a6a 0x62c6ad446788ce 0x356e3108464982b 0x11346488d6b1a1d)) (q (w 0x138c2338d5b063a 0x144a08fc02f023e 0xfd400a85d90d0a 0x1a0400a446787e6) (w 0x62c5788d191276 0x11146928467089a 0x35ee18e811f088e 0x1a946bec5130029))) (q (q (w 0x29b46518281196a 0x4fc1c3838500d2 0x35ec42e85a70b5a 0x111c2228d25089a) (w 0x328e271831d023e 0xe14536ca6d0501 0x1ac428185a7070e 0xe161f98467002a)) (q (w 0x3504385895f07fd 0x11142d48c15070a 0x47c226831d088e 0xe1467a8ca31922) (w 0x111c18e844d182a 0x47c6518c91088a 0xc746518c91157a 0x521c2c11f088e)))) (q (q (q (w 0x3392233c3f30bb2 0x62c1fe46b19442 0x346449d83870b4e 0x343a0c5c4470c82) (w 0x47c0c5844d070a 0xa6c140411f863a 0x18742324385853e 0x257e2268d0e87fb)) (q (w 0x328e271811f07fa 0xfd45618add0df1 0x324424a8d6b07e6 0x11345c4846908ca) (w 0x138c08f83fd063a 0x173c28946f99946 0x11343628af095bb 0xc7437c818b023e))) (q (q (w 0x1b7c4e78aa0823f 0xc764d088f28317 0x119237cc6e70d75 0x2a8436f49a189c6) (w 0xcd41e58d649947 0x24a444888bf11ca 0x33d60c58ce591a6 0x10d26a0c5a9005d)) (q (w 0x35ee6508c61157e 0xdc26bfc0110285 0x35fc0bc84371832 0x159c2d381811af6) (w 0x1a1435287970b62 0x217437a84630d0e 0xdc637e86210936 0x35ee2ec85db1a61)))))))) (q (q (q (q (q (q (q (w 0x1a1c6c0c2c30d75 0x33d437e83711af6 0x1b24310811f089a 0xdc64d084951a82) (w 0x34824d0c1d11151 0x2bfc304437186e2 0x1ff43b881229b07 0x24d444a4127824e)) (q (w 0x26cc4794771925e 0x2a5654a8b6e925f 0x7bc5b7c70f1669 0x361e1e588be9b0b) (w 0x1ea6c4c9d111e5 0x201444c4d8b969a 0x205418783cb1106 0x2056590860c900b))) (q (q (w 0x201654a8b13100a 0x2ca45b58d6f151d 0x2a3e0088b67190a 0x234445e83cb11c5) (w 0x3c44028d671a36 0x2a3c03d80b101c6 0x9bc1388303152a 0x208431e85a30486)) (q (w 0x356c2b3844d0dea 0x19fc0178c91169a 0x119424a8ac3023e 0x17841b884e31712) (w 0xbc6ad86c919ca 0x35b41b884e30cfe 0xbc6488465092a 0x20161b8867f09c6)))) (q (q (q (w 0x71240acb5d1029 0x30a24eec1db13ba 0x362c0344a8f9496 0x1aea099c133027a) (w 0x262c3c84b219016 0x4c68dc7dd0fd2 0x2c8434185530d02 0x1c2c59045538e16)) (q (w 0x35b612386409acf 0x4f42d381890161 0x7fa6c5cd6d00f6 0x76c0e283010632) (w 0x3dc07883728633 0xc6403d80b10ff6 0x362c2d18639102a 0x12542a980811ace))) (q (q (w 0x32446a084651ab6 0x1134271802f0ace 0x18f207bc80506e2 0xe741c04465849a) (w 0x18f41378d428703 0x138c0178c910ace 0x10c41ac8c0c8aa7 0x47c2a986a3086a)) (q (w 0x32441648d4106e2 0x154e2718ca1005e 0x1ec6a2826f0c79 0x1b2a6b3c815169a) (w 0x359c35184310696 0xb2440a8ca10aa6 0x138c0178c911ab6 0x47c226880501ee))))) (q (q (q (q (w 0xdc631380f786e2 0x1e5a2a9c2710605 0x77417e48058a16 0x359e07b895e902b) (w 0x362e34582430c79 0x269c4678a5d1149 0x1c945ec80e09b1b 0x7341cd86550da6)) (q (w 0x22a443c86091782 0x216c4928917117e 0x946c688d3103e 0x3c454a83230c1a) (w 0xc0c113809b01c6 0x9b4100807b0162 0x2d34099827104de 0x363e0b2825b0c7a))) (q (q (w 0x22fc43c83cb16d9 0x1b7c46988e5122e 0x350c1c9832306ba 0x2db60ee83030602) (w 0x26c03d82470389 0x7940f886150da6 0x183430b81c7039a 0x1f9c42d88bf1152)) (q (w 0x363c3378b6d1b1a 0x1b246c58d7702ca 0x126c22685671922 0x21742318495091a) (w 0x3dc6b383710c4a 0x48c1b181ac8937 0x75c0e24d779832 0x7744128b6c9b1f)))) (q (q (q (w 0x2db46c6892c96db 0x217423185671922 0x3dc1b8849b0c4a 0x159c5b68c908937) (w 0x36463458b0c96db 0x36446c9cd8d10b1 0x176c5b68c910b3e 0x1254561802f08c6)) (q (w 0xdc4312849b091a 0x177a1b8c0f71ace 0x126c1b88adf15a6 0x355a246c0f71ace) (w 0x126c1b8848d0102 0x219a07bcd6701ee 0x19021b8c32b0682 0x3da246c63b0542))) (q (q (w 0xd5c18040f79a82 0x126e1b987fa892b 0xf256fc3cb11b1 0x2f9443d40ab8156) (w 0x22f25b6c9031182 0x2b7c4594d6785b6 0x32be65781d495bf 0x1e5c40285d90de9)) (q (w 0x10d41b18abe9b23 0x262c46e4d958862 0x1fcc45e4d979196 0x3666468888f11c6) (w 0x94a6cdcb271095 0x4de031813700fa 0x22c20afc15f1821 0x11cc4ff4c1193a2)))))) (q (q (q (q (q (w 0x5560aa89a29b3b 0x1bd24c0c9810f79 0x2b0445c49a38cfe 0x230a6cfc8b11176) (w 0x362c0344da1874a 0x12c1b782269b47 0xd361a682fc9b4b 0x369e455833d11cd)) (q (w 0xa02016c4c10059 0x150c4814da98576 0x2d5e5ab88d49b57 0xbf26d6c0b30605) (w 0xc0a6d7cca106ae 0x23ea211c3010846 0x262c4704db19442 0x2a843248db3919e))) (q (q (w 0x225a324c6df0db6 0x23ca6b7cd6f1b42 0x29a6492891714d2 0x34d26b7cd6f0dbd) (w 0x1bf45da86f50a06 0x368651088d88a07 0xc0c17e836101bd 0x2cee59d88969b6b)) (q (w 0x23026dbc6c501ed 0x235444988e70fe6 0x21f452588948fe7 0x36ee36883009b73) (w 0x1b446dd827b05fd 0x3dc01785671922 0x1a4a07bcdb71a2a 0x335268ac63b091a)))) (q (q (q (w 0x2f1462b4cd58cfe 0x1ec6bc4bc58766 0x237a62bc07d00fe 0xecc6304db78c9a) (w 0x1d3456a8d4a9b77 0x138c2b38c9115ab 0x36f607b811f005e 0x22a26dfc2510721)) (q (w 0x22426e0c891149e 0x84415449a19342 0x1e94518879c8423 0x370e51e88c09463) (w 0x7126e2cbd510f5 0x74452c4dc7848a 0x2474451888b1172 0x182432689a09b93))) (q (q (w 0x153c5dd4dcb8c1a 0xc843f24bbb927a 0xf401f83230656 0x1a1c37e8d809b9b) (w 0x33bc5768dc89b03 0x374667f8cee9b9f 0xafc6e9c1f50551 0x375e12083889bab)) (q (w 0x220a6ecc1cd0c19 0x24ce4998331066a 0x84612082110501 0x376e4548aed1145) (w 0x37764768a3b11f5 0x36a61da82411b51 0xaa237cc2bd0df1 0x377e15f842f042a))))) (q (q (q (q (w 0x28526f0caed1945 0x1c946f1c70f05c6 0xe2414b84309bcb 0x37a61d9835b1bcf) (w 0x22426f5c0df0ff5 0x285c4804ded944a 0x3da6f7c8d3117e 0x138c08f85a1185e)) (q (w 0x37ce12283909be3 0x24b26fac5a1185d 0x262c4734df79ade 0x37ee4968df991aa) (w 0x5fc08f8821086a 0x324413682710492 0xb400a85db12aa 0x34546f8859f091a))) (q (q (w 0x123401680150bb6 0x33a20bfcdf10b3e 0x176c0bf8dfd889a 0x167c016848d002a) (w 0x28ac43c417f9be2 0x62c48b88e51bff 0x34d434386f89c03 0x113469085d91af6)) (q (w 0x1be60bf85a91922 0x343a690c9cf1145 0x1be60bf844d0df2 0x5fc22685d115e1) (w 0x35441c58de09af7 0x176c69a80151b02 0x47c2268dfd0bb2 0x58c0bf8df10b42)))) (q (q (q (w 0x138c37c8d7b0b7a 0x5fe0bf844d1a1e 0x1b5621a86d5085d 0x224c4908d071181) (w 0x341e30e846a8df3 0x324432085a317a5 0x5041228a309a6b 0x356c64b838b0712)) (q (w 0x47c22680f71b7a 0x36526bdcc9109c6 0xb244aa882104e2 0x117c2d3862915e2) (w 0x47c2268d7b088e 0x35ee2d48c9102fe 0x34d664882491a69 0x3dc6de8d5b1ba2))) (q (q (w 0x3746271811f089a 0x378636f839911a9 0x2bc42238abd1bf5 0x32442268d7b1ba2) (w 0x1a8c1208d7c9af7 0x325c6ca83890d5a 0x7d46c74d7d858e 0x34d669a8d0e9ba3)) (q (w 0x35ec312845f01ee 0x30ba6bdc11f089a 0x37c66488abd0b46 0x37f600e89c90f51) (w 0x9141c483931b9d 0x5042d18abd1462 0x3dc6de8d5b185e 0x1b242718c91089a))))))) (q (q (q (q (q (q (w 0x144a518cd7b023e 0x1ab634286f50d5a 0x27e463480e710e5 0x48c3b8831d1b06) (w 0x85410b8d611bb6 0xaa41c983b903ca 0x5434382410422 0x113455e813f1afa)) (q (w 0x169c0c085a90ace 0x18a416385610d92 0x111c3568c9108be 0x35ec2718b891462) (w 0x24ea108c11f02fe 0x1b7c49747718cfe 0x140c21a866f0726 0x140e31482c70dfa))) (q (q (w 0x113428183c114d9 0x234a281c629058e 0x357c0c588e51b0e 0x125403c83030726) (w 0x1dc412c850303ba 0x8440a1808102f2 0x111c22f85a70c52 0x1b2451880190036)) (q (w 0x16c40bf811f089a 0x35ec2d48c910ace 0x3dc6f88d0e8423 0x1134108862508be) (w 0x37da108c4e3023e 0x540bc86d50606 0x1a04352827104de 0x24ec4aa848d157a)))) (q (q (q (w 0xff46488567023e 0x2e6c0bf85a709c6 0x113457882110c3a 0xff613b82a884b3) (w 0x96408f844d1a69 0x20c68a8d0e892b 0x111c2d385038286 0x113424a80f70032)) (q (w 0x1b140bf82590b62 0x7ac45940f78422 0x1d346da4211910a 0x10644c58da084b3) (w 0x9dc21b44199aa2 0x33fc6a844958866 0x9bc63786ca8dab 0x113436a874d0712))) (q (q (w 0x1a455e8019023e 0x11a40bf885d0b5a 0x138c23586210786 0x113455e8d0f01ee) (w 0x21742d680690786 0x1b5627180f702fe 0x24ee68787070831 0x181449d88211a29)) (q (w 0x1b540a1808302f2 0x11ac24c8d25089a 0x16b41e185a70032 0x3dc234817f10ba) (w 0x1a1c37a46d589c6 0x343c35686fb002a 0x169c226813f157a 0x1b542d680690786))))) (q (q (q (q (w 0x11a40bf885d1712 0x47e08f84e301ee 0x5e430286ff0831 0x16b436a811f0286) (w 0x5fc226885d0b4e 0x11ac24c8d250786 0x3dc27184690032 0x1a455e8d0e823f)) (q (w 0x5fc226885d0b5a 0x138c08f8d070786 0x16b4281441981ee 0x5fc226885d0b4e) (w 0x341c23480190786 0x106407b84e3023e 0x247a07bc11f0d8a 0x17b448a411f99f6))) (q (q (w 0x5409f85a682ff 0x126619a8cde8833 0x1e943f287b30f3a 0x1ab613d83c68a07) (w 0x22fc454834519bd 0x1b56448892911ca 0x28da3f2cbb500d1 0x12f400a482180ce)) (q (w 0xb5c0f381bc9277 0x79e13d8c90837b 0x3402518cbd31921 0x34644dc4a378b56) (w 0x2e263418bf294db 0x2ca25cdc54314ed 0x2b5c6e34bf38022 0x250c03f4ad7876a)))) (q (q (q (w 0x31be26c85bc9287 0x169c6488a3702c6 0x33ee0a08bd30716 0x340648f89651249) (w 0x130431e82a50d25 0x341e61a8251038a 0x112c31d850f1a29 0x14b435d4d258986)) (q (w 0x34d634286ba8a5b 0x2f526adc47311e5 0x12645b54bd58a86 0xfd46148b2916ce) (w 0xfcc00883c907e6 0x329224cc3f507e2 0x18dc1c74b29876a 0x358664b8cb69abf))) (q (q (w 0x121c24484cf0a51 0x1a72243c71d0f1e 0x1c8c5bd4529856e 0x35ee0ab85a696f7) (w 0x24da6bec0f30079 0xd1c43149378b06 0xf6c1c44863868a 0x1c5c11e81bc9b0f)) (q (w 0x2d3c39687290eca 0x1dec22d41bd95a2 0x2b4402b8b8f047b 0x36f60d389be971f) (w 0x2fe436f4dcf8e0e 0x37c613780769bb7 0x1c9c03a8b491279 0x113452680f69693)))))) (q (q (q (q (q (w 0xe401b86189bef 0xe241248a369c07 0x381e12480689c0b 0x1c1c51b86651769) (w 0x11646a84e098a76 0x17b44254e0b9202 0x17b2706c091011a 0x53c4fe4e0f8a4e)) (q (w 0x724303855f0ab2 0x17b4267860893fb 0x381a533c19b14ce 0x381e1c583890272) (w 0x25743f24e118e9a 0x26e664b89b88fcb 0x1852709c5a3071d 0x445b34e1589da))) (q (q (w 0x3244124863c9c2f 0x234047840e9c33 0x386e3328c90881f 0x348a70ecc971c0d) (w 0x64c2f44d23848e 0x238a2f4c93d0a4e 0x387e45389291396 0x1ece5848cbb0f65)) (q (w 0x1c9c276878b0bd1 0x297c4944cbb8bca 0x9240ee82809c43 0x122a711c3b9058e) (w 0x1a2245c04709a2 0x12ec3204c7798ee 0x30240344e2598ee 0x1efc5c484189c4f)))) (q (q (q (w 0x316c0084e298986 0x12ec61a4c5b99f6 0x23cc4e389009c57 0x89c1ab87829c5b) (w 0x1fc01d803f1316 0x235a717c79100f6 0x231a718c8c51316 0x6844c34e339a9e)) (q (w 0x27dc4804e358e0e 0x130c3fa4e3791e6 0xd8c0d384389c73 0x1984061848a9c77) (w 0x18243ca871f0abe 0x15242a38717167e 0x115c4ba8559039a 0x207c47989011152))) (q (q (w 0x91c14040c38fce 0x295c57c448b83ae 0x22822a3c4c30896 0x261a330c8cb14ba) (w 0x1a0c232471f8e0e 0x38c422b88d88f2b 0x32b26d0c98b1b42 0x87c17f4cad8036)) (q (w 0x4a10fc1611062 0x20523cac7bf0f2a 0x19947114e3d8772 0x254e22b89529c47) (w 0x247271fc665146d 0x32842184e41939e 0x16ac16583570e0e 0x226c52e88c49c87))))) (q (q (q (q (w 0x391e2398aa89c8b 0x24404584730911 0x39262d885468123 0x197c30582650db9) (w 0x39362a786c29c97 0x89a146c28d0c65 0x10d2727c35703ba 0x2c32728cc9707ba)) (q (w 0x1f52729c95d0d06 0x150c45947d5802a 0x13c6fb84a29cab 0x17d621a85f5034e) (w 0xec40d28e4f00d1 0x16ac721871f1c6a 0x1a0c5e44e358596 0x9c44ad4bc98586))) (q (q (w 0x395e14f838a9c87 0x38a45a68c4f0f59 0x4fc1c74e598492 0x92434086831966) (w 0x28dc4ae8e599cb2 0x93c6274e5b8b5a 0x39763ca8cb30f5a 0x2c42d3816118dd)) (q (w 0xe3c0c382510f5a 0xe3a637c13f0716 0x31bc6488e5f8492 0x13044d44c6f827e) (w 0x31bc3ca8e5d0f5a 0x22aa637ce5b1c52 0x5844e5860b12da 0x24b4637864512ba)))) (q (q (q (w 0x31be57786da92db 0x25b446a4e5d925a 0x24b44738e5d1316 0x26a64d487ac92db) (w 0x168c0a08d6d0f59 0x24b4519896c9adb 0x35b66b68e5e92db 0x3843c581931c1d)) (q (w 0x31ba730c7250e4e 0x26a272dc92d1cb6 0x52403484d91c56 0xebc0a4895d1c52) (w 0x26a61ba87eb10be 0x398e0ef81c11c49 0x100c4d4c9a90dbd 0x273c490802905ca))) (q (q (w 0x39964b6889316ea 0x23d44e3865f1351 0x25b42018e650c42 0x273c490802905ca) (w 0x20b641688f49353 0x24b472d88211351 0x26a6481896d0766 0x2484724895d1ad9)) (q (w 0x16c46488df7139e 0x25b41d989a91adb 0x2d4c0de49a9925a 0x224c5e881d108a6) (w 0x2dcc4a988f50c42 0x22ac41187eb10be 0x37320dec9cf0052 0x2b240ab81410a8e)))))))))) (q (q (q (q (w 0x6f469d83db196e 0x24ac6fb89cf1242 0x22ac1ba892d12da 0x254e4968a331352) (w 0x31bc1da86651cb1 0x25b44a989031922 0x198c7154953925a 0x378c1708a149353)) (q (w 0x224c4fe860d08a6 0xe7c39286db1046 0x2e8401487eb10be 0xd5c41649fd9206) (w 0x1b7c1c989fd0c42 0x254c46a892d12da 0x2974455482d9206 0x2354496882d17a3))) (q (q (w 0x2c74460482d92a6 0x1ff644987fd0696 0xd243fe8d230f59 0x2484322887b0a8e) (w 0x37dc4e786db126e 0x16c464882c9077a 0x224c314892d1256 0x23544b687fd96ba)) (q (w 0x20525aec82d12a6 0x31be1ab8c91077a 0x2f445ae882d12da 0x20b6496895311aa) (w 0x16b451b8e531cb9 0x173c2e98cb30b3e 0x169409c8e5292a7 0x16ac127838f18ee)))) (q (q (q (w 0x1b0c0528b4a8b4b 0x1fac42f8aef0fb2 0x22aa4b6c0291046 0x1d342d24b4b9396) (w 0x11d44b685ab1696 0x240c6d58a290ae2 0x174c65988930b7e 0x239c49685a90b9e)) (q (w 0x149c2788e148b4b 0x2e442f287270f16 0x16fc3f5885f0052 0x239c5ba85a51232) (w 0x224c496882d0d2e 0x2ba22d2c6290902 0x379c2fa834b08da 0x174c65983dd0766))) (q (q (w 0x1a0c68b45f58b9e 0x25b6161864515de 0x25b444985f519e5 0x1c1c29d8cb30586) (w 0x24b441685cf0ba6 0x6722fac5a50c52 0xcd40f5831302d2 0x32dc1c588c10792)) (w 0xecc17284030b7e 0x151c3ca87ac833b 0x67409c814112ba 0xcec3b3030a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,15089733908562725355524),(5,64382827003831774958788756),(6,101553901355202757373001760),(7,5704704019),(8,113261375897747),(9,113261375938718),(10,113262785314974),(14,1080970574069645424),(15,292766964886396967),(16,145140366901257),(20,1024077),(21,270246767524896803),(22,1062978719642771663),(23,14228693186),(24,106663500726279),(25,213310087954441),(29,106663500726409),(30,106663500767378),(31,106663836401810),(32,109414427410578),(33,954869236425367636),(35,145138219417609),(36,12396644407632502292552),(37,13423018121),(39,11275534473),(40,13423149193),(41,12080996517),(43,15089778950057228369924),(44,15906349228),(45,64382974645346056633786504),(46,745522),(47,12175256455500821782597),(48,6510075935),(52,13691617436),(57,14942214005766452543494),(58,2515206976177037316018260806860804),(59,94569476980901),(60,815244452293714068),(61,106663500832914),(62,106664373272722),(63,113812473921682),(67,869299743591006356),(68,959366237774971033),(72,598033),(73,101167217483883),(74,1144013272673919089),(75,3136216738748392947737),(76,1071986469458370723),(83,10404224894390134603803),(85,106663500767381),(95,16711622709),(97,524947029589368342484961558568),(99,10182836931263069331474),(100,1703910586891928834940339568640004),(101,10182981059645553156114),(110,7969952814327376576658),(111,954848893111279762),(112,14351918195407746891782),(119,1582161660512826952449269436645382),(123,129758010237125),(124,100065759912082),(125,100066162573463),(126,100066162565266),(130,16118471665027722502496899308154044420),(131,113261375971486),(143,128655746826346),(147,4381527892462799515929387417632904),(153,589330793994154389098380648603),(155,66195846798365096429199515),(170,9445602264933326889115),(175,9445602264932790018197),(183,1270064574820999191),(185,283757564930498568),(187,14462675240287337824262),(191,1117015860943912992),(192,12215083159),(194,122608164495519),(197,128655746875517),(200,499930348655099951),(206,190087381420662688521992159163503062974135428224196641),(212,864779649745649816),(213,1008894837821505688),(214,1008911880453079196),(215,1008911880453062808),(222,628946386334598416063290359864),(225,102266125508775),(231,188186834760201105790816354310),(233,30789882757165),(234,10773132750418941878306),(239,94569275629730),(240,584364524697841972512619298978),(241,98967590576290),(243,120410818977957),(244,7181033513),(249,10846928735012546469922),(254,95668787273890),(255,100067236446375),(256,100067236438178),(264,954863187835650087),(270,65289669010055928265121957),(271,1049442079418425501),(272,101716705083529),(285,17614096474918247351157474233877225490),(286,15052921508301967499330),(294,1058459173606678686),(299,1053946229137195179),(300,616558220159672806966648078482),(303,562984042241605677),(305,562985691307679776),(309,481920898216337449),(324,7859218298442515480729),(326,54836699256568818684291979652108746791),(327,6044420522708016954428408249745443),(328,5704826902),(343,18776927656597554358921924727409786884),(344,292764765124894758),(347,11215908654132681343016),(348,11216124826914795126824),(358,864788446912544936),(359,1080961229026328744),(360,1080969475564880040),(396,54710313583715826378498196),(398,13422788646),(412,35738087759913),(413,3578961118364252413977),(417,819747501359243321),(422,846777347407683748),(440,819738703185780789),(448,4611951759945816686618),(450,8707723493685574607012),(461,265743167897444377),(465,2398355983549021437997),(471,1541621604640814286542195166150660),(472,113262516822174),(480,105565801365684),(481,14228742341),(486,12961311758888018636687398484442136580),(487,3578961116714783645727),(490,1080970574069645437),(492,85232627959588627222331413),(499,9408708772936610529430),(508,824258248618221716),(510,71938096881094993976311974),(512,77077323035183657678020761),(514,4169459609949052608575),(519,35738289111057),(521,382836208453361689),(524,67103463590368790980288686),(529,869294245764432020),(530,15905824828),(552,115708965659177771275718529090860410257412),(557,11953868503918762827842),(562,8781713157804248031390),(563,77077249234685017944711326),(564,116561924366530),(565,116561924391109),(567,4899495958),(568,53331616145416),(573,13423403202),(574,13826064583),(575,13826056386),(579,18611139245451484388492640042694541318),(581,71335294173751263377039523),(582,129758144315567),(586,9445602264933327020192),(588,77078171513339708974727336),(589,614076294640320205283031974036),(640,8560262141533687939208),(641,614076899103225508997991907390),(646,8560293671679284551816),(652,7969822188495894118536),(655,62127574949958),(658,1076469725167837367),(659,12396716465226540220488),(660,752701700098559339786603429928),(662,77380144857966262764544176),(670,1008921229322191048),(671,1080987069898670284),(672,1080987069898653896),(675,8892389109850114121884),(680,14647124667723489001476),(681,815246651786821780),(694,30790016974889),(700,13826056389),(712,74961665934849711573115017),(722,628948502250169389308177768616),(731,51682549882911),(742,237713202851774099552966148102),(752,1071985918897512661),(756,4371403417024303444512576232959259943127613446),(760,292766415130648598),(762,628948502250169392608524591272),(766,6107357237),(776,884741),(781,9187564034978299257016),(793,99740438883837766401540138),(794,586854611093760847591421329563),(804,1080992566315794557),(812,8389533773),(813,68727060529197),(816,1008908583192993888),(819,16108069098),(820,130857655681133),(838,139654084813034),(839,7181082669),(854,864795044384907420),(856,131957100544068),(873,21460130551753330342887428),(874,74960485185585412802838590),(885,136355548954692),(889,837753097467387927),(891,959351393294139539),(892,1144042960427745393),(897,1121528812863496361),(903,14351864145614343290884),(904,117570913897317607925743622),(905,14499438098204019703812),(906,1541621601013594069809542570573828),(907,14647012050793696116740),(908,14794586003383372529668),(909,14794631044877875544068),(910,15089787958356128956422),(911,72846082535912671397879968),(913,3252489),(914,14315015698961427202052),(915,14499483139698522718212),(916,14610163604140780027908),(917,14794640053176776130566),(918,14942204997467551956996),(919,3186983),(920,1058450378654703789),(921,1582216129875072045039775274549252),(922,14610172612439680614406),(923,3186987),(924,1067454278904684692),(925,72844901930781155104465056),(927,3219749),(928,3252501),(930,3187055),(931,3186971),(932,3219739),(934,112162871140533),(935,193137990638882247014594314246),(937,3219787),(938,3252517),(939,3350821),(940,10441334570166161858626),(942,3252519),(943,3318091),(945,136902083084342),(950,3350833),(951,53332421304345),(952,9408924974860211888323),(953,106663500726277),(955,3252549),(956,2662705),(958,3187019),(959,106663500726289),(961,927847088032825408),(962,35737819324447),(968,873800593164091450),(969,5503377443),(970,8892393622247377756318),(971,128656686538949),(974,873790697559441448),(976,13540261456164526620678),(977,927837191354384408),(978,873797294629208116),(979,900826588974825544),(980,1053948976305422442),(981,1148547110146531482),(982,139650997174418),(983,102266259726501),(984,9372022455321329320094),(985,5030626912499608419520319648317560),(987,292768064398008357),(989,279253966913945647),(991,1085497268340744399),(993,292764765796057135),(995,1153061707239112742),(997,9445881505703953752254),(998,213307940339721),(1000,8560194582591139020881),(1002,1008919577906888800),(1004,8389140509),(1006,106663500726396),(1008,7248125993),(1010,633898146676455121517207363740),(1012,873803891698974784),(1014,50033483571225),(1015,1459212463790161989),(1016,954869784503271508),(1017,1144019870952112296),(1018,130857655943341),(1019,1058466322244468931),(1021,828761848514101396),(1022,5152346130433387637224137555247163),(1024,117570471166451539324747780),(1026,131407344656581),(1027,1080994768224878794),(1029,1071986469458288813),(1031,8265123248502197551300),(1032,981884784526180375),(1034,846777897163530409),(1036,1053965465691218016),(1038,122607761547410),(1040,15034122413),(1042,824258248953856148),(1044,869295345141883030),(1046,9372063014658829435099),(1048,12148048029),(1050,193138594917351635189179219972),(1052,210470662604424519479910858758),(1054,2292152473992378264038368631513092),(1056,131405465313438),(1058,72845197051658138817970329),(1060,981897980142665818),(1062,70125113957525223174865049),(1064,11073986673),(1066,70125667485964718849933448),(1068,113261375897724),(1070,1008928377020252357),(1072,131956429430987),(1073,756688308402659385),(1140,1080992567658086484),(1175,13422788718),(1176,864791196093849657),(1177,864791195288543289),(1178,9150449851756030926901),(1179,959377234703327385),(1180,65288746528717261354745992),(1181,986399931912011934),(1182,14462598659850004201478),(1183,75264524574546076341141640),(1184,193138595433860469253046665220),(1185,8080606259921722556562),(1186,68726725025845),(1187,68727060570165),(1188,869299194237984922),(1189,2761035),(1190,1351788),(1191,123159531102364),(1192,1541626551262151142884897198227460),(1193,1144046811604574427),(1194,1062978719374139562),(1195,7584178214),(1196,1067465274222354596),(1197,1071985916615409820),(1198,132507057873052),(1199,16108044485),(1200,279253966913945625),(1201,9999917138),(1202,7584178246),(1203,117570913897321455746678790),(1204,23576488700422420093337604),(1205,1153058407294771353),(1207,1071985917487964323),(1208,2711877),(1209,4464404833902042333206),(1210,5704851492),(1211,247727119315271700),(1212,6510305350),(1213,6107602949),(1214,745551),(1215,671823),(1216,98959805005829),(1217,5),(1218,8597088054790874570757),(1219,77380144655277889508679840),(1220,1148524020402397338),(1221,8389140539),(1222,5704810516),(1223,77380144857966263972520112),(1224,77380661380311126722076848),(1225,696325),(1226,77380144655278989221634208),(1227,8389533732),(1228,1630318),(1229,1080992565509873716),(1230,1148521271623344282),(1231,1736709),(1232,98967321804837),(1233,9445881516151193452734),(1234,100063678734341),(1235,1024113),(1236,8892389109850718036131),(1237,869297544769216676),(1238,959375035143200932),(1239,8389533756),(1240,68727060570171),(1241,901193),(1242,14027071585),(1243,851281496790900884),(1244,8670888555083097137327),(1245,128651249950725),(1246,6510305312),(1247,77380144799411770624311449),(1248,68010047216050380687458440),(1249,77380661380308926490812592),(1250,1067476271016558792),(1251,7248453705),(1252,8389533803),(1253,8389140533),(1254,113261375897751),(1255,1024107),(1256,6308905033),(1257,46734747541529),(1258,77380661164111953778835616),(1259,62129588314185),(1260,1941540),(1261,544971292999589924),(1262,815246651719704686),(1263,977398229745705124),(1264,279255616248537129),(1265,279253966913970198),(1266,62266099906761065011060857),(1267,4612122903329330618393),(1268,45084674809881),(1269,13355335702),(1270,102265051635863),(1271,7584178244),(1272,252231819259592729),(1273,252231817850200072),(1274,5503410231),(1275,696393),(1276,8389484604),(1277,7181344845),(1278,9371900844932820607035),(1279,4698071081),(1280,2398342472750273544214),(1281,14351940706808008589316),(1282,4899495944),(1283,8389238857),(1284,860289794953273506),(1285,77378373745326066475860128),(1286,508966138030923824),(1287,1080966173539803194),(1288,696340),(1289,70730351788226115544826010),(1290,696370),(1291,5704736823),(1292,8389484580),(1293,1957958),(1294,7584178212),(1295,6510305360),(1296,696388),(1297,5704925257),(1298,508967238280683561),(1299,51682549882905),(1300,6308929558),(1301,53332622712857),(1302,3136198723250170437657),(1303,7969930299079092404295),(1304,986405429134712986),(1305,1548413),(1306,1220693),(1307,15101288620),(1308,1582191375910432450352648332296196),(1309,6308929609),(1310,5503377461),(1311,13355434066),(1312,292768064599400474),(1313,7382425635),(1314,8191340768108593004690),(1315,270246767524986921),(1316,62128917299273),(1317,7382425641),(1318,1941572),(1319,7248191529),(1320,7969952737353038970921),(1321,614082641869839596455638401188),(1322,959370086870974611),(1323,1958087),(1324,544968543952085028),(1325,252231817850200084),(1326,8389091381),(1327,1941629),(1328,9445602264932790042749),(1329,6107603017),(1330,1613932),(1331,53331481862169),(1332,1080987069294018628),(1333,70730351788226115544768659),(1334,1062978717293699247),(1335,6510305302),(1336,6510305353),(1337,45084070862875),(1338,1957961),(1339,5503524886),(1340,6308978761),(1341,53331683188761),(1342,9445818464106941358256),(1343,58337681405927365620793497),(1344,68727060734025),(1345,70730351788226115544473747),(1346,544969643463712790),(1347,53332622680093),(1348,30789882634260),(1349,508966136890007593),(1350,1368134),(1351,7600878309168632414249),(1352,5503410229),(1353,9408956492909703970936),(1354,102266796671027),(1355,1148524568480202806),(1356,77380661380308926557708457),(1357,2398342472750273544230),(1358,292766415130648614),(1359,1121502422638174372),(1360,8633941019887496151101),(1361,7822248249101095469202),(1362,3468240117675648557078),(1363,68725987065885),(1364,51681744576537),(1365,6308831254),(1366,65289410679062857581273236),(1367,1071985916682657962),(1368,72846562326919315621159088),(1369,119860995194963),(1370,1080980467190964308),(1371,34088551882777),(1372,7969898772228406386757),(1373,16107864148),(1374,1062978718233223341),(1375,123156108107928),(1376,7584178249),(1377,9408897943914786971846),(1378,70125667467947571359850649),(1379,60755311598650549368701076),(1380,1058450378654703779),(1381,9408713264989821378611),(1382,9445818463007429746864),(1383,633898146602654643770208157857),(1384,8389042205),(1385,1071986469458632911),(1386,7527127368819182772372),(1387,7121298999197035692195),(1388,7248257069),(1389,16711843924),(1390,71939388288306286689861830),(1391,7822284278442500808763),(1392,131955623436372),(1393,65289410679062857581273238),(1394,1008922877649985716),(1395,8633891473697612832933),(1396,139650191917126),(1397,131957099831405),(1398,8389484612),(1399,139653681225837),(1400,17047568452),(1401,14966907074),(1402,122607761555607),(1403,7084410014100092207255),(1404,1085498367852232860),(1405,8892402629444485013660),(1406,1008928922883293336),(1407,1053942376752324662),(1408,819747501359702073),(1409,959372835851509917),(1410,8633950013894020800572),(1411,2292152470062705267505270049783812),(1412,1071985916682657955),(1413,4611978784842518552624),(1414,8781713157803979694253),(1415,279255616248537126),(1416,139653010899039),(1417,819754099503210553),(1418,864790095776915513),(1419,981901273509650516),(1420,1008926177526276180),(1421,5704736821),(1422,32439351566377),(1423,5704925261),(1424,77380144857966264643616941),(1425,1541621599501957116888347532460036),(1426,7181017129),(1427,6510329873),(1428,1067459227311104173),(1429,4169450602749328105513),(1430,9445854489604351598745),(1431,132043018340425329124535490640242781765636),(1432,4464621008333893500969),(1433,9445602264933595480097),(1434,960679252996409779283183140868),(1435,14026547294),(1436,2398342472750139326484),(1437,8855274923878597500986),(1438,6107455538),(1439,14351949740946371952644),(1440,46734814511125),(1441,62129789739085),(1442,128656686538946),(1443,382838407678042141),(1444,760190379412465274497683776122182905763226390841354403844),(1446,1071986469458256035),(1447,5704687635),(1448,14124629597067598885097520321049706500),(1449,30789480030244),(1450,17047691318),(1451,1144019870952112191),(1452,1724197948860790897544003651158020),(1453,7449755727),(1455,369325957850538004),(1456,6308454419),(1457,71032657030107717078442184),(1458,1008906383364194343),(1459,7600842277073078861864),(1460,118478309418460561077829638),(1461,927840490963058740),(1462,1144030865799708766),(1463,170157302256645385774538437999818730160132),(1464,123159329726664),(1465,8389042221),(1466,8388976681),(1467,794641),(1468,130857723322411),(1469,14647075122632445984792),(1470,98966449619093),(1471,130857723322443),(1472,548914),(1473,770149625167831090),(1474,5704687645),(1475,1071986469458387117),(1476,1085497268340482223),(1477,6308929606),(1478,68727060521013),(1479,20771094188638952618300324624348610564),(1480,53332622712861),(1481,6308831299),(1482,6107603012),(1483,5369307204),(1484,563016477834649641),(1485,5704851478),(1486,7382310947),(1487,68727060521005),(1488,8389091357),(1489,2535580998481567704403576853938180),(1490,14315236413278399889412),(1491,18611159567476680676047792791345037316),(1492,671751),(1493,7584202769),(1494,62129789821008),(1495,62129588052009),(1496,116559507513384),(1497,8389533713),(1498,77380144857966262831554733),(1499,51683154108442),(1500,382836758209249316),(1501,205521622272109204564518944772),(1502,9187564039926839845057),(1503,70125667436420724566597785),(1504,252231819058339862),(1505,1927017100693637863179502787624964),(1506,64080189725060445274079378),(1507,5503361059),(1508,633898146565729629324275212449),(1509,1148521271623344298),(1510,7890050474113739166037813344993286),(1511,4611978783192714027033),(1512,139650057347131),(1513,104466155413658),(1514,46734143578137),(1515,7084405511050086285466),(1516,436892599262306329),(1517,15906717853),(1518,959370087072440473),(1519,7248191533),(1520,8389140525),(1521,1008928924963709084),(1522,51682751209497),(1523,8855310942778535420013),(1524,1724175665335251888982071854546948),(1525,14124447072712326717601454937149063172),(1526,25692219556204164170170372),(1527,106180727484070452819372256062149490688004),(1528,554662426678488025538321612936),(1529,1117005968963780728),(1530,864788446912536744),(1531,68726724976693),(1532,5704753181),(1533,382841706615603229),(1534,5704917069),(1535,292768064398032925),(1536,5503574038),(1537,6107602964),(1538,869299194237984938),(1539,99740291233319584879116355),(1540,103366442524829),(1541,9187325324954648723613),(1542,123156108132504),(1543,5192893617573557357036902855041192),(1544,900819987341131830),(1545,114906549305452),(1546,1053962722549948575),(1547,981897982089142466),(1548,64382716206256697879199880),(1549,5704704053),(1550,696397),(1551,75263602169766953224446100),(1552,292768064330965030),(1553,65894316328748937045590171),(1554,119989023840512291612180484),(1555,58035302350020925999956006),(1556,927841590474686518),(1557,5503410211),(1558,136901614280841),(1559,112162938249370),(1560,1067456477927940244),(1561,918837140670292132),(1562,1062978718233223331),(1563,954870333856481429),(1564,62129789821002),(1565,6863008519275973943350),(1566,1071986469458526407),(1567,8560262142083779338376),(1568,65288783480752204265234568),(1569,41377110003989454494152190267160404120),(1570,9445818464106940571729),(1571,574459190847246546381307134088),(1572,14462751801482010001480),(1573,18610835009308336381578962550992797700),(1574,14646948997100780822546),(1575,986391685037899923),(1576,490928097672495149),(1577,103366442524780),(1578,62129655504975),(1579,1080970574069645380),(1580,68726725025851),(1581,549711573732233570169027461267),(1582,68727060570157),(1583,9408767325230800994356),(1584,959372836119945369),(1585,16039469097),(1586,62129789820976),(1587,7248076835),(1588,252231819259592726),(1589,77380144848943669944123561),(1590,119989023912575933232496644),(1591,986405429335990441),(1592,53331615997977),(1593,963146669044500538814267260934),(1594,10773146265616138952741),(1595,8080592741425252499626),(1596,1058469622188695724),(1597,7637866384454172639403),(1598,119860459299015),(1599,20106155627623669925846074291468156932),(1600,20106155627623669815165609849210847236),(1601,1148547663123792063),(1602,927843789497942074),(1603,8707921659766498492578),(1604,14124589081769318474011136740628152324),(1605,15101239468),(1606,12483518615),(1607,103915929772194),(1608,14698586284),(1609,8032104090901542755463834217086980),(1610,2210970833029067331860461986643972),(1611,112163139592379),(1612,846777897163497635),(1613,1085497818096607445),(1614,8633941001195530043449),(1615,864791194214801465),(1616,112163139592373),(1617,1053947878404235370),(1618,1067457577909444781),(1619,56826302738952798155849876),(1620,1080961229026295973),(1621,128656282812476),(1622,8707921669112951423148),(1623,1541591888941272553707278082113540),(1624,633898146676441610717519790248),(1625,139651802579102),(1626,9445818463005819003055),(1627,869298094726373530),(1628,4611978786491785977888),(1629,10231593175417248251390275869612305034063055470596),(1630,58337459986447837458366600),(1631,14351828114618972332050),(1632,70125519893996081396629640),(1633,193137990638882247014325854214),(1634,14314961658515886014504),(1635,6936804533563641110676),(1636,8560212598639050645640),(1637,264944860774201539430549864452),(1638,7121289988698977632404),(1639,72846082666532455566549145),(1640,9371810785588482990238),(1641,72846562340426815028764842),(1642,9408924974309382127772),(1643,130857655967946),(1644,1080992565509988411),(1645,12961311751458262633288902835557236740),(1646,131957099823172),(1647,279253966913970217),(1648,14228095059),(1649,131957100281908),(1650,9150449853955189309564),(1651,128651182874660),(1652,17047388228),(1653,131954818023495),(1654,131957100445820),(1655,98967321804868),(1656,1121499673456353444),(1658,9150639008438342303912),(1659,139652204478532),(1660,1053941277240672321),(1661,999919526551707795),(1662,72846562344924367744917689),(1663,1053941280126509124),(1664,131957099823174),(1665,869298094457921700),(1666,918840439138066596),(1667,628946084214071726511651848355),(1668,1080992565644558460),(1669,131955623329875),(1670,9408623197396797784227),(1671,16108044356),(1672,17047289894),(1673,102265185853589),(1674,9372026983113165488330),(1675,72846562344933714600403120),(1676,129758144225455),(1677,873803893309718674),(1678,16108044397),(1679,1148531167496462499),(1680,128654941069364),(1682,76775645045663052552765635),(1683,864793395117490300),(1684,131957099831356),(1685,6789194545579405934629),(1686,8670969634170376544442),(1687,131957100355709),(1688,1053955574180593732),(1689,72543150109230114912059504),(1690,77380661380311125581226160),(1691,846776247090618516),(1692,17047289966),(1693,1144014372990820409),(1694,810731504132407351),(1695,819754098429493310),(1696,123709756580034),(1697,918840439003709588),(1698,7859231815839272698003),(1699,2765609585006532942077118289541867153057456276),(1700,1144046258828411005),(1701,918837140468826260),(1702,105015843971218),(1703,954868682508107835),(1704,14228095044),(1705,1116994974249885816),(1706,918840439205175444),(1707,76775645045663052821389486),(1708,16108044413),(1709,13422788679),(1710,7600842273774544068729),(1711,8744815148463807750298),(1712,918840439406518426),(1713,1116998269093740603),(1714,6863008542919433371704),(1715,1116992771199557683),(1716,8191340768108928786603),(1717,628946084214071726511920472237),(1718,628946386334774104834182701181),(1719,105565599989885),(1720,1148550411970240682),(1721,8855365003568129261726),(1722,9408924974860211806381),(1723,304928894237698004548296326711805285138568),(1724,8855365003568129228868),(1725,122060489179293),(1726,873798943896707223),(1727,7600896323567142273179),(1728,9408924974858399916207),(1729,1053942376751988790),(1730,1393928620086439000268343799127913434250788868),(1731,869298094726373546),(1732,109959485046866),(1733,1148547663123570861),(1734,131953879056509),(1735,779216205366214819),(1736,77380661348776582005170366),(1737,8855364999170485502110),(1738,633893007081312119729128022171),(1739,1008911882130530400),(1740,9150449853955189309560),(1741,15033155601),(1742,4899397673),(1743,1080992566852632630),(1744,7822320312743923523643),(1745,9408902456310238666908),(1746,41210124826677110246101892497390469272),(1747,1144019870548959289),(1748,8707732500335073534116),(1749,17047388243),(1750,103366241058837),(1751,918840439003750564),(1752,128657088397380),(1753,1080969476168458352),(1754,75263454537274165730443410),(1755,1053947874310463552),(1756,819754099503120436),(1757,959372836052836505),(1758,77380144799411770624581785),(1759,1058450378587398298),(1760,98967321804908),(1761,139650191212597),(1762,1143997873739341879),(1763,842268249215500451),(1764,74962034712087604405026876),(1765,98967321665604),(1767,8892344075503443386521),(1768,788225053955530915),(1769,71938096822548198619160739),(1770,71938207566063035659657379),(1771,855787295844196525),(1772,4563836963),(1773,8389304349),(1774,1053958874459881566),(1775,4827790424065085954034364730122400),(1776,139650460000321),(1777,117571172201285231145172996),(1778,14124589081770527141531298341595430916),(1779,77378373754336014912389295),(1780,77380439803184168775884975),(1781,524942193923181557990433161362),(1782,6198664517249993113665),(1783,116560716284028),(1784,11476992165),(1785,855786745148760218),(1786,1004423127118627003),(1787,15638159557),(1788,139650863153277),(1789,17047224506),(1790,8855491104356890198141),(1791,684615319591567425),(1792,8634085138378200907870),(1793,7),(1794,8670983144968923087035),(1795,8670956115124821655739),(1796,72846562340430115711295681),(1797,14228095053),(1798,1835025),(1799,101553901355193411524165664),(1800,8670956115124821647541),(1801,986399931442356394),(1802,7382638671),(1803,927837192025522216),(1804,8781713157805120856251),(1805,1085497818096558293),(1806,8670956115125022998715),(1807,136352328220792),(1808,16644939896),(1809,8892389092256921264297),(1810,71335294313368899676373162),(1811,918837690426106028),(1812,72846488553452171605598395),(1814,116561655332972),(1815,32237551874157982506215014756483481725),(1816,900825491073638472),(1817,954868686602084436),(1818,4888617853694020545052402139865224),(1819,14228717692),(1820,1071985918628880557),(1821,77379554359467530467483801),(1822,842274297536159913),(1823,1085497818096607451),(1824,136355146342520),(1825,1071985916615434396),(1826,900822192136101960),(1827,51681945903129),(1829,1024045),(1830,409619),(1831,58337349310489194053025928),(1832,77378779596215884910551200),(1833,8892389100502855819420),(1834,116560447037494),(1835,846779546028302490),(1838,2081002),(1839,1058449279075852442),(1840,1248973773637594820365643699342456467914539012),(1841,584378731015118026148848926885)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2460678,get4 s2460678 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2460678 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x674455833f0379 0x37dc4e785e71242 0x20b42df892b1206 0xecc6b6419d86ea) (w 0x197c5c7860c837b 0x22ac0e88a4f0cba 0x24640ce8555037a 0x1fac42f85a50bea)) (q (w 0x224c496882d0b7e 0x37ec0cec6290902 0x23544fe86de837b 0x67446a81bd0ffa) (w 0x254c416419d925a 0x16962a480c6837b 0x1ca467b855f0e82 0x115c4e58a2b17c2))) (q (q (w 0x1fac42f89031722 0x39722fac919125a 0x239c2fa8c911c46 0x188447a892d140e) (w 0x153c5b745f58b7e 0x34444e88b930056 0x22ac6d383a516e6 0x208c3f5885f0bea)) (q (w 0x24ac48c892d11ce 0x67431088f5037a 0x239c6f0882d0b7e 0x333445545f5925a) (w 0x71c1c980b305e6 0x115c4ba86df0abe 0xd441ed832085e7 0x2cd438781ef1182)))) (q (q (q (w 0x153c0f280e316e6 0x34444e88aab1726 0x1fac42f8c6f1156 0xbcc48185bf1046) (w 0x1ff649688f51232 0x5bc38781b90701 0x34445558b930a9e 0x2dcc3618b350e8e)) (q (w 0x2a9c63788ab05aa 0xbcc48187fd11aa 0x23d40de89190bea 0x165c496819d0c42) (w 0x16fc41187eb10be 0x262c43c419d905a 0xbfa0dec86910d6 0x7120adc15902b6))) (q (q (w 0x7d465e42f384a2 0x17d640a80688703 0x14a23fec2ed0c19 0x1ce0398b070ed6) (w 0x674294c9a7124d 0x269c496419d925a 0x2514455482d924e 0x25b63fa8c9092a7)) (q (w 0x15d423a89410621 0x2d2e29f84a293fb 0x2a125aec64518a5 0x50403f4b6f92d2) (w 0x314e1248c4e971f 0x31be44b834110d1 0x182258dcb1b11a1 0x1daa65ec60b1072))))) (q (q (q (q (w 0x1e140f9475f8ebe 0x20e2397c72f01c2 0x1cbc3ba476b817a 0x7b60f686168e5f) (w 0x1c92603cc070e1d 0xa1c34d4ccd8736 0xc0a143c6770c2e 0x28dc138826f146a)) (q (w 0x4cc1c383fa99e7 0x33de7198900870f 0x18f451b8cf30492 0x89471a4cf38cfe) (w 0x38243d7862905fa 0x18f467983e11942 0x1bd471f87bf1a32 0x19fc2e886fb0b56))) (q (q (w 0x25fc5d34225833a 0x33ce593898316ea 0x20c2688c82119a9 0x1dc181483183be) (w 0x34440b081630c7a 0x8940ce88210cfe 0x58c10f4d238c42 0x23ca6e6cd111adb)) (q (w 0x37343144de19c62 0x896112819d1a46 0x347c00a80110fe1 0x16844a44d2387ea) (w 0x22ca6e6c3e10dea 0x176c37a4dfb8d92 0x3541b94e0987d6 0x267403b89590606)))) (q (q (q (w 0x25741dd813918ee 0x339203bc6630cca 0x191403b86c90db6 0x257203bc19d044a) (w 0x1de11280771ada 0x35921ddc3e11c21 0x282c19183c90db6 0xefc0ae8439086a)) (q (w 0x56417f49598776 0xefc4ac8357130e 0x1aac4ae866300ee 0x67411286450d4e) (w 0x18f41378a5280ef 0x1dc33f8b870d92 0x27846424159833a 0xfa461480d316ce))) (q (q (w 0x282c2b483230792 0x14c424e8439086a 0xeec1648bb50356 0x56437e8e091942) (w 0x16a449b8c9100c6 0x67433f86290b5e 0x346a0acc0f700ee 0x18ec18184c301a6)) (q (w 0x19fc72181dd169a 0x3352112c0691c46 0x67411283bb80ce 0x12760318c90844b) (w 0x261c18280d90355 0x12740ee83bd0b52 0x1bf47048cd506ae 0x19fc0ac849d044a)))))) (q (q (q (q (q (w 0x1dc70d819d00ee 0x566008850280ef 0x2c82112cd750339 0x208433f86fb0a76) (w 0x25660ce86290a07 0x18ec24c84d91c0d 0x28dc572867f0f7e 0x256603b8959033a)) (q (w 0x1b244cecd6f19c9 0x2564590c19d13c3 0xedc703495980ee 0x89431d8cd50976) (w 0xede0ce867f07c2 0x24025b3c5e50cc1 0x2c40718b671452 0x16fc2e8851502be))) (q (q (w 0x1bd46c082c300fa 0x18f45048253026e 0x32b433f8e090f2a 0xedc28186fd19aa) (w 0x1dc0ce862912b2 0x21644e58782826f 0x272c3f4415f96d6 0x33ec281c7dd0f4a)) (q (w 0x1e9633f8b091c52 0x54281c0110a05 0x93c3d285d90bb6 0x19fc5848ae50712) (w 0x33523d2c6fb0dd2 0x1e546ba87bf1aba 0x57a3f4c3f307ea 0x1bd42ec85db1712)))) (q (q (q (w 0x67433f87a50fd2 0x2d8c31d415f80ee 0x1aec37a85d90ba2 0x57c37e82cb07c2) (w 0x4dc310819d0cfe 0x1ba6374819c82bf 0x1e966b78b9b1201 0x2c40c687951a35)) (q (w 0x5840ae87a501c6 0x130c25d85a30b7a 0x231a3d2c67f0c76 0x28ec48047e99b42) (w 0x1ba437387a492b3 0x1dc0ce86fb1bc2 0x1ba60af81370c42 0x2cc0618a110fd1))) (q (q (w 0x96c5a68d1b0162 0x130c1c38af718f2 0x1b24641863d1a32 0x1a5c2e885ab0dea) (w 0x1ba40af82030c56 0x188403b819d0cfe 0x5846a340c3826e 0x1bd43648d191a22)) (q (w 0xe1e33f86210b1e 0xe1c2df8d6f12b1 0x188403b80c31bc2 0x674374815f026e) (w 0x21641ce8b828187 0xfa462f863d190a 0x1b2437a8a950792 0x1bf470485d11322))))) (q (q (q (q (w 0x1efc5b143878cfe 0x163e33f86f51906 0x14f21ddc0650775 0xe1c2c7c58f0bb2) (w 0x1bf416586bb0776 0x4dc310815f0186 0x30e03b819d0cfe 0x4de06182251921)) (q (w 0x57e03b86211642 0x32440ce82431ae1 0x5468d42258186 0x1ba63df83878022) (w 0x2c410080f11b49 0x4dc6b747a58d92 0x2cc3d247e980ee 0xbdc0e38d1b0266))) (q (q (w 0xcf416a89db0a8e 0x239446988a9072a 0x2d3411286e90fd2 0x19fc2d88c910b5e) (w 0x18a435780c301ee 0x4dc0af8077033a 0x163c310899c82bf 0x16a4648826d0d76)) (q (w 0x30c03b86c90c7a 0x6740af83bb0cfe 0x34b40ac4137826e 0x1b2437a83c907d2) (w 0x188429885e11c12 0x16a42d887e50b1e 0xeec33f8e090f2a 0x30c03b819d0dfa)))) (q (q (q (w 0x30e09b83b7026e 0x278209bcd6f1c59 0x1dc2d881370c42 0x674061895d0c8a) (w 0x5663648ce4826f 0x57e1f98b0900f9 0x357a112ce1b0185 0x140a1dbc5a715ca)) (q (w 0xe2c4b783f308ce 0x176c2ec8ae50b3e 0x19fc03b8225076e 0x30c09b895d0272) (w 0x30c3328a37033a 0x89600989e4826f 0x55c2d384c110b2 0x317c5fb8858876f))) (q (q (w 0xfa41db43bb990a 0xeea1dbce090dea 0x5740b1843507d2 0x32145fb8b6a8777) (w 0x17641dd446790b2 0x6747048645076e 0xeee1f08e1c876f 0x25743318137076e)) (q (w 0x1dc06186a70d56 0x22fa03bc19d0cfe 0xdf41e580c38d92 0x240464882810466) (w 0x71c3108de11996 0x276c16a868f1122 0x22a448f83950672 0x207c42d88e511a6))))))) (q (q (q (q (q (q (w 0x1dc1e0818b0fce 0x4de0ce86a70d5e 0xcc416d8b811471 0xd7400543b7917e) (w 0xf2c4b0887901b2 0x339445f833105b6 0x62c47288d30d92 0x4dc03b819d0b5e)) (q (w 0x17a42e38b588017 0x22443c481e904d6 0xb8c3108de30e26 0x1b0c4bf88f305c2) (w 0x35442a1845708a6 0x245c48f890113f6 0x207c42d88e511a6 0x1a5c005818b0fce))) (q (q (w 0x2e03b819d0df6 0x22e409bc19b14b5 0x9ae46f891110e6 0x150c36182db0185) (w 0x21ca1e0c8d31202 0x140e46f89111456 0x2eea2a3c0770315 0xe541e786c30056)) (q (w 0xeda015c2d5067a 0x1f9c37a86c90792 0x1aea1dbc85b103e 0x14f41ae80d90e72) (w 0xedc2df85d91c02 0x22a464885af058e 0x19bc33c867b0056 0x23cc23989b30c32)))) (q (q (q (w 0x216c40f87e70c52 0x2c48f88d311ca 0x1dc2a38917033a 0x163e3108158879f) (w 0xf3e0ce8547079e 0xf3c0c5858f1c6d 0x16a41e7c077033a 0x26cc33783b68b1f)) (q (w 0x2404479854312fe 0x17442a388e511a6 0x67400583cf0b1e 0x18840c581588017) (w 0x2e03b819d0016 0x5666bf80151425 0x21434283fb0de9 0x26cc3d343b78106))) (q (q (w 0xf3e0098011002a 0x281c61081f10209 0x244447688b91972 0x213c40987db11be) (w 0x2502082c91f1146 0x1864361854d0a9e 0x11cc16987850cf2 0x23cc45f88a91366)) (q (w 0x273c3f3885b11ca 0x1b242a3c11f07f7 0x22fc09b88788b1f 0x273c09bc8e5122e) (w 0xc8c1ae80b304d6 0x1d3471e8d4b069a 0x32442d7858f03ba 0x67437d800b00ee))))) (q (q (q (q (w 0x115c6d8458f8c52 0xc322f4c8fb11da 0x273c71b430d83de 0x163c357c5e90d57) (w 0xc2c361458f80ee 0xe946e446e98c32 0x247c451873991be 0x2244169856c8f2b)) (q (w 0x2c544e788a9117e 0x1e5636487950f4b 0x67403b858f0c42 0xc040ed8c908fcb) (w 0x24c09b47e98ff6 0x2c043f480b304d6 0x3dc37d893706e6 0x256631086c90d4e))) (q (q (w 0xc4c3ec83d11785 0x7ac67986190ade 0xcc4014854316ea 0x244447d888b1172) (w 0x247c42787db11be 0x1ca42e38b909323 0x3c16e8c250da6 0x18641588475142a)) (q (w 0x224419881e903d6 0x240448b8e0b117e 0x1f9c40f885b11ca 0x1bec31086c9139e) (w 0x1f944ac8991033a 0x1b242c784810c42 0x67437d80770d2e 0x18642a78d848563)))) (q (q (q (w 0x11cc5b98b9313a2 0x1f6c48888ed1172 0x366c48f88a31026 0x1f964a086188b1f) (w 0x1e145c9854f0cf2 0x22fc6c489b308e6 0x1f9c47288f31152 0x25662d08a308f0b)) (q (w 0xf242c785c50209 0x19bc5b986f50d92 0x244447689b3067a 0x41648f88a311be) (w 0x1dc08286c907f5 0x163a082c19d0562 0x1b243c243fb8d92 0x16fc6cd83fb139e))) (q (q (w 0x16a40ce8077020a 0x67403b8794820b 0x1aba082c1050c42 0x1e92082c10500ee) (w 0x414310811f0d92 0x9aa082c19d00ee 0xd34191835d0166 0x7741dc8e3d1a96)) (q (w 0x47e3148c910b5e 0x38439382ad179d 0x17b429387890f16 0x17140cd8b7514ce) (w 0x140c64e88730b8e 0x120431089371116 0x244448f8df7023e 0x213c40987db11be)))))) (q (q (q (q (q (w 0x41400580770d2e 0xab60598136823f 0x352c1a6832306ba 0x273c0ee83b91c7a) (w 0xd363148c910b5e 0x2c043f480930559 0xab66fb893706e6 0xab2281c0ed0da5)) (q (w 0x4141a686210d92 0x47e08f819d0016 0xab616e82df0a05 0x1abc08fc5a9023d) (w 0x1b244c8434d80ee 0x47c0ce80770d2e 0x140e1a686210902 0x1bd41e48bfb1691))) (q (q (w 0x2c94525897f0cde 0x22fc2a1834503d2 0x240448b88911c16 0x1f9c40f885b11ca) (w 0x6743648375139e 0xac408282e50016 0x140c1a68621023e 0x25fc07687328017)) (q (w 0x28a45c881e9164a 0x224470588bf0a86 0x207c4728901122e 0x16fc4e78d9b0fce) (w 0x1884281800b0d92 0x2e0ce811f069a 0x114c3ec8c891429 0x18844458b751b62)))) (q (q (q (w 0x22e401489f711da 0x1f6c46f88fb123e 0x47c03b884f1026 0x20fa082c19d0d92) (w 0x1884355434d8122 0x163e082811f0a07 0xf246128bfb0e51 0x114c33786f50ada)) (q (w 0x22fc6a883311496 0x239448088911c16 0x273c3f3881f10b6 0x47c2c78a3704b6) (w 0x2c2e886c90562 0x12a005c105033a 0x393c4c383050226 0xd5c64883bd03ba))) (q (q (w 0x297446641058596 0x16fc1fd4113923e 0x228c08983e10dea 0x186433781e5020a) (w 0x188447684731366 0x67400586fd00ee 0x47e36488b88227 0x24dc4398349163a)) (q (w 0x247c4668b991146 0x19f430a42b19116 0x110421e897f07f7 0x15c3cc877b08b6) (w 0x2b445a9865d0e4e 0x33fc19f81d1149e 0x2dd43ed884f1146 0x1a946e644419116))))) (q (q (q (q (w 0x36ec4a48abf086a 0xac41f084410766 0x37dc08986290902 0x1bf448f85550d2e) (w 0x16a403b819d0016 0x2dba158c9cf0227 0x1b2437a88bf0792 0x20a445f44418fce)) (q (w 0x2aac42c80e312d2 0x153422085bf0bb2 0x19e430c86c31c12 0x26cc23982d50cde) (w 0x1f9c46988f31152 0x18841a681130562 0x163e0ce800b0dfa 0x4140f289cf0639))) (q (q (w 0x2aac5c98968820b 0x1bd436485bf117e 0x11cc33786790c32 0x273c3f388f31366) (w 0xd34082858f07c2 0x67400586fd0c42 0x153422d41058226 0x324c32786c30eee)) (q (w 0x268419f8a4f05aa 0x216c3f38dcb1152 0x2c74061458f9122 0x163c49b88790692) (w 0xac44698891164a 0x120408985551bee 0xac60ce81050c52 0x1b2437a8c63117d)))) (q (q (q (w 0x273c44889590b1f 0xf8408281130dfa 0x416005819d0562 0x25a44a085c71555) (w 0xb6c361854d0a9e 0xac619a8b1c8227 0x1b0c32f82e11bc9 0x150c36d84531742)) (q (w 0x247c6d888cd0052 0x213c40987db11f6 0x193c4e783c08c9f 0x193e082819d00ee) (w 0x1b2437a8c631171 0x179c62585e48d4b 0x222c5ba86a50b7e 0x156c22b862112fe))) (q (q (w 0x36c42f480290a86 0x1f6c47d891f1222 0x17a637e8697109e 0x1bf44e7858f1121) (w 0x15b416e8b588b1f 0x1b2445f833501da 0x28a459281e912fe 0x207c48088910a86)) (q (w 0x16fc6cd89cf0fce 0x1dc2f485030b1e 0x67432783e1020a 0x285c45c41e98016) (w 0x17a647d88cd0a07 0x22fc357c2b11121 0x1884476478591a6 0x19bc35289b31116)))))))) (q (q (q (q (q (q (q (w 0x163a352c6fd0dea 0xf8435286ab0c42 0x1dc0f485d10c9e 0x2e082819d0016) (w 0x31641be864516f1 0x22f41e582db0732 0x67448e867f0d92 0x2c471892911a2)) (q (w 0x7ac310888e80ef 0x26cc30b88bd11e2 0x41637a866f0d92 0x238c1cc89f900ed) (w 0x1de00588d11252 0x25020f4c95d0f7d 0x39022c7c54f0b8e 0xfa45f985b103d2))) (q (q (w 0x24a403b819d07d6 0x11b430c464f8016 0x67434385e08d4b 0x193c0828a931c82) (w 0x67403b89290dfa 0x285447f40778016 0x1dc36488bd05b6 0x1de00588d1033a)) (q (w 0x23fc2a189f511a1 0x1aae260896c8c9f 0x1e5648e89cf1251 0x1e662608d7b03d1) (w 0xfcc1fa8bf31c82 0x2c0ce80771252 0x1a8c3d98e408f4b 0x1e9467d81050d4e)))) (q (q (q (w 0x2c0ce80771252 0x1a8e1f98958820b 0x2e244ae81390f55 0x1dc0828a930f2a) (w 0x3212005c00b033a 0x22ca03bcb6b073a 0x4164638211161e 0x1732108c4d90b4d)) (q (w 0x5446bf417582ea 0x3604129415182f2 0xfd467d807a873b 0x1a1c1f486f48d4f) (w 0x674344863a8f4b 0x139c40347b38982 0x67434484c10f66 0x1de43f747b38016))) (q (q (w 0x1a6c61c8237056e 0x234c48f86710c5e 0x343c12d86db124a 0x347424082031922) (w 0x16a438684030aaa 0x2c3d986250c4e 0x20fe67389248fd3 0x67436486db1bdd)) (q (w 0x1fa400587b31a3a 0x1fa60268a2e8f67 0x23c64678c5911c1 0xec00e8d2b132d) (w 0x5400881070026 0xfa41f58421083a 0x38bc03b441d8e1a 0x18f46c587af0022))))) (q (q (q (q (w 0x10863fa84c308ca 0x16e606821700b5 0x36bc2338ddf0552 0x1084322827304fa) (w 0x324416286df0726 0x3da10bc5af0a7e 0x130c23f821714be 0x363210bcc910fea)) (q (w 0x18f403d87af1a8a 0xe4c16280810916 0x1fd42618a5f0dbe 0x85e10b8c910b5e) (w 0x54008801307a9 0x85e37282168843 0x85a233c2c5085d 0x18943d9870d083a))) (q (q (w 0x85e0ce800b0c4e 0x10761f483eb10b1 0xaa413f805b1bbd 0x107442c8d8b0486) (w 0x250202dcc91058a 0x1714245c5750a9a 0x2c1c0f785e50da6 0x39c1cd83111782)) (q (w 0x3c437b496d85b6 0xcac4b688790def 0x1ebc04d8d451152 0x1f9c5a6863d0fba) (w 0x16bc469885b103e 0x1fd42d184c304b6 0x261e0b280811922 0x363c4b6809b0fb9)))) (q (q (q (w 0x1f9c1b1821510f2 0x85612d885b103e 0x17b443c839b160d 0x854217818f033e) (w 0xa1c6d788a90656 0x191413f827304fa 0x11fc02d8165130e 0x1b243fa88bf0986)) (q (w 0x245c469881f0fce 0xb1412d85af083a 0x754306405b9922 0x1dd4054845b0172) (w 0x3842a7812b0ea2 0x7c44b4894100e6 0x207c3f382db1486 0x11dc5a1861710b6))) (q (q (w 0x1ce48b861508ea 0x16bc29f86e500b5 0x1c3410b8df7124a 0x2c3128627033a) (w 0x356402dc5a90f66 0x86c17e40a98016 0x1fbc4b8805e8173 0x18b434c8b4309d6)) (q (w 0x155424085971a1e 0x245c48f89251a3a 0x2a4492891f0ce2 0x16a4005805b0c4a) (w 0x2a625d8cd680b7 0x2a42de821f1b19 0x233a095c6df0726 0x27d445d4215934e)))))) (q (q (q (q (q (w 0x4ac31342179a16 0x87e005805b0257 0xf021cdc3571aa9 0x87e02d819d043e) (w 0x1d46008801317cd 0x87e0ce86e5043d 0x35623d9ca950d85 0xada3f7c00b043e)) (q (w 0x17c11a875f8ebe 0x18bc34c869b09d6 0xa1c66e89fb0c5a 0x234c48f89010ce2) (w 0x87c68e87ef124a 0x80c2cb870d0806 0x87e02d800b0c4e 0x283c329839911c1))) (q (q (w 0x316211ac6db0dbe 0x1d4664287830ea2 0x1fbe0be81870249 0x9c64ad82710789) (w 0x1bfc1e2c00b0469 0x28824b6c19d043e 0xb6c640497188a6 0x1b2445f8971130f)) (q (w 0x207c3f3854312fe 0x16c48088d310b6 0x67410f86ff11ca 0x11d44b4405b92da) (w 0x25b62608806843f 0x25c62d78d590d12 0x8d41f483eb0841 0x2c4b8805b0dea)))) (q (q (q (w 0x11dc3884971833a 0x185442988bb0e4a 0x185c329865d1c06 0x2e421847118cde) (w 0x1b7c1c98d8d06ae 0x1bbc02d8627078a 0x2e60ce800b12e2 0x2c05c812b1ab1)) (q (w 0xe844c287108173 0x59436f86db073e 0x1a2434582150842 0x6743648d590172) (w 0x2e600586250c4e 0x12b423685150a25 0x19c431689650d32 0x24944b68d1d123e))) (q (q (w 0x22a40598b388257 0x21e42c189370ad2 0x1074472833112c2 0xb6c6fb85af0256) (w 0x1bd41e486c9117e 0x16c0058625033a 0x1822095c0b911a6 0x38432b877508b6)) (q (w 0x1ce42d881f00e6 0xcdc454893710f1 0x1cc1eb8a39150a 0x11d44c3896903e2) (w 0x2d0c30b861508ee 0x207c3f384811bee 0xb6c2aa891710b6 0x4ac33786c9117e))))) (q (q (q (q (w 0x189c1018625033a 0x2e4469800b124a 0x1ce0ce80b90782 0x1cc6ac85ab12d9) (w 0xfa421040b98016 0x1bd405c82351c12 0x2e60ce800b00b6 0x1fc2095c6891ab1)) (q (w 0x4c0088c29142e 0xfac1cfcc85002a 0x29821e2c2a70743 0xe7c0d08a37058a) (w 0x8d41e28d590d16 0x2e409585a90d92 0x2c02d80730c4e 0x1cc2d483c1033a))) (q (q (w 0x13043fa405b833a 0x2bc1088a8280e7 0x2e63448ad2815f 0x233c4628ac11199) (w 0x20c04086908257 0x142c225807e846b 0xf2c61443c58a1e 0x59c11d46918f06)) (q (w 0x8ee205840d050a 0x1c464cd8c651149 0x6425e81430b4d 0x2a4445244bd8106) (w 0x258443949659a16 0x261628584c692e3 0x264645189db11bd 0x278649189a71251)))) (q (q (q (w 0x2fca02dc05b0016 0x22f24f2c3e907d6 0x752327c6c90c9e 0x3143b547578eae) (w 0x281e369861493ef 0x169a504c3330621 0xc9c4534a13991a 0x8d611a8e08945f)) (q (w 0x2ba2518c5071425 0x28e647a86c708e6 0x49462081870865 0x49a092c1a70b16) (w 0x49e06c83610b0a 0x28e21a1c34312c1 0x16c362861d0c3e 0x296c362852894b7))) (q (q (w 0x1b144964a5b80b6 0x23d202dca5b00b6 0x2bc252dc9031502 0x298648188f508ae) (w 0x2a0e13a82770605 0x2a16481845711e9 0x2d2a549c0131a65 0x19b2569c04100fe)) (q (w 0x2544964ae589ce 0x25944674095924e 0x644c285a692cb 0x2ba632388a2930b) (w 0x271e44e89c71135 0x22fa578c3bf1811 0x258c17f4af7942e 0x54c06f49638d82))))))) (q (q (q (q (q (q (w 0x19bc62240ad815a 0x115c4d98b970c12 0xb6c1978960962b 0x2c864e588ae963b) (w 0x10da58ec3cb1639 0xa9415186bd0c02 0x8bc11881bf0402 0x9f456746018596)) (q (w 0x6fc64781e30872 0x2b3e165822f0462 0x1afc35e86650d29 0x20c0408c431673) (w 0x18140ae8a370352 0x35025a5c7010a76 0x46449f84a9088a 0x466380853b137e))) (q (q (w 0x2352222c653124d 0x162c5964b598d8a 0x4645a54b2d8e0a 0x46638085870db2) (w 0x22fc44889a112ed 0x2d2e0e3830492ef 0x1b625b1c3690db1 0x2d8a5b3c58b06c2)) (q (w 0x163460f4b638b16 0x280e2a78a0296df 0x14f246bcb1511ad 0x2d5258ac6bf159a) (w 0x1b1446a8dab13ea 0x1f4623687d096f3 0x19ec5c0c1f10c2d 0x1c943c38c069707)))) (q (q (q (w 0x74c0e6876b00ae 0x2f605e8543163e 0x215c40d86471979 0x1714259476b9246) (w 0x7b2221c4430ae2 0x64c2f341ed8cee 0x1042259c5c70327 0x2132208c08d011e)) (q (w 0x7b4387481b86c6 0x7b63938725127a 0x305a02cc27f00b1 0x132c02f4447888e) (w 0x21360428c7a80bf 0x1e9249ac2e51269 0xb1472747a58dfa 0x57e345815e970f))) (q (q (w 0x2b525c4c0631ca5 0xf746f44ad580ce 0x1e662ec8798972f 0x18d22fcc5f91791) (w 0xf746f346358c6e 0x2b4e01d8ad29733 0x316a5cdc5831aed 0x1c1c5674bb58282)) (q (w 0x2eee00a8d78959f 0x2e9a5e1c02717d9 0x103c5a44b27964e 0xae01b802a9693) (w 0xc3c07680eb19b5 0x2f262a2859c974f 0x2c9a5cdc04d1735 0x195c5ef4b278046))))) (q (q (q (q (w 0x316062855a979f 0x2f7e58f8bcf0e4e 0x2c6e5bc8b1b11fd 0x2b162c4853b1589) (w 0x1fc25f3c61f0d6d 0x4c3d34bed8026 0x2fb23d3c011002a 0x23025f6c011002a)) (q (w 0x186a603c87b144e 0x1ada604c3670b1a 0x2f9a4e2c6bd138a 0x2fc36c4be78582) (w 0xd945678702982f 0x307e0278c3e959f 0xdae36c86c706d5 0x30861b286230db1))) (q (q (w 0x12be61c89fb095d 0x30e63618a3312c5 0x22da621c96912ad 0x2de43274c4593ea) (w 0x8b414c82008c9f 0x193c49542998462 0x306c45f464f96f2 0x272c4734c4b9202)) (q (w 0x272c60d876298b7 0x1b1c625476395b6 0x1d8e36288ab0ec6 0x251e4738947124d) (w 0x18545a1847508b5 0xfcc6914adb9366 0x2b6c23b872e9897 0x190a397c6150c2e)))) (q (q (q (w 0x1a2c127815f0986 0x317e261841882bf 0x31961f983f50f05 0x2042ed8c5f0d4d) (w 0x31ee09f8dbf18f3 0x57e0af81410f55 0x24b23d5c3f518f5 0x11d430a4947928e)) (q (w 0x9565e982549903 0x19f25bdcb7b0e69 0x1be449347a18f42 0x1b3e36782fc8df3) (w 0x34942468d5710b9 0x389a246cae50986 0x33ec2d383830976 0x12ec3a643838282))) (q (q (w 0xb42ef8d15030a 0x1eb45728e250706 0x193c1af81dd091a 0x35ac1c443838d9a) (w 0x77c6f8827d04f6 0xe0e366864f0706 0x2b942d3802d1a29 0x12ec24687ad0282)) (q (w 0x1a2016c74d0772 0x1a4c068885d8152 0xffc246808300f6 0xe3c1c58249049e) (w 0xbf41818361015a 0x1d8c3638383005a 0x398a016c6cd0c9e 0xb40ec81db15ca)))))) (q (q (q (q (q (w 0x346366864f0ec6 0x2aba1c1c05919e1 0x1b1c0ff82a3054a 0x34468381c50706) (w 0x193c3b1802d04a2 0x347c63d402d8d9a 0xb2068c15f0026 0x194708402d8d8a)) (q (w 0x7a600a83ff03d2 0x1d342718a3f0fed 0x20c20c85bf030a 0xb4366864f03d2) (w 0x334a0c2c4c30ec6 0x6120f4c683049e 0x7a436387ad1b56 0x1b343278763005a))) (q (q (w 0x33407880b0830b 0x2c457a8bb483ff 0x1643df43838282 0x5041ff80110716) (w 0x123650889028833 0x20c0ff83830166 0x1b1c0c281410832 0x193c3b1802d03d2)) (q (w 0x26a43a641858d9a 0x1a04009813f071e 0xe0e12881e919a6 0xb41c186c50309) (w 0xb6366864f0ec6 0x6164728ded1249 0x1c5a016c02d1cb9 0x1b14016441985be)))) (q (q (q (w 0x1d8e36d892c805b 0x28d417f47bf9a3a 0xd6c366864f0766 0x28d66e188aa9353) (w 0x28fe36389030a86 0x2b9c6f84af58d8a 0x2bd44d4802c98f7 0x37c41c4402d9206)) (q (w 0xb6362802c9353 0x278a1e3c27f078d 0xcb443e4af5864a 0x2d142d34325864a) (w 0x236457a889c90fb 0x129c26e853e95eb 0x1e3c2934b458952 0x322632688a29907))) (q (q (w 0x2404479845719dd 0x291e1698a46991b 0x323e09c8e57071d 0x1cca649c1f9045d) (w 0x32763ed8813109e 0x317e040808318bd 0x4fc67d8dbf00f5 0x1641c74cad98be)) (q (w 0x356465ccd6b0492 0x16ac51b8c2f125a 0x11f265ec02d027e 0x11ac40387f7078a) (w 0x11ae3d684c30b56 0x130c51b80591579 0x1642d18640957b 0x201a665ce07185e))))) (q (q (q (q (w 0xffc6b58cb90c6a 0x28dc1248ccb0f62 0x32f43638a610b56 0xb4c04b4635805a) (w 0x314c564846a812f 0x19bc69c446b946e 0xf7c1ee8cb312da 0xb42d58c9708d6)) (q (w 0x492235ca610c6a 0x3942092c70506ce 0x11ac5bc43678576 0x30a45ea87a288d7) (w 0x1af231ac7a717da 0x2fc455496d8536 0x17ec530c6d9017f 0x187c51b82c71672))) (q (q (w 0xb423580830e02 0x22bc4e5889497ab 0xf1c1c74cbd917e 0xf1c1c44ccb84e6) (w 0x28dc1638acd04e6 0x2f541ff8cb30b5a 0x11ac380861f0d8e 0xb1c59c4bd5805a)) (q (w 0x334e0418a370bf6 0x2a8c66ac1dd146d 0x1b6466983ff19f6 0x2d8c3638bd506be) (w 0xb423587010c3e 0x8ac09c86ac9547 0xa8442083910712 0x375a5eac081010a)))) (q (q (q (w 0x30bc09c8069078e 0x187c5ea8be714fa 0x2d8c0258bd58582 0x2a8c01687010c3e) (w 0x9f451b4cd388d6 0x33445f3822b19af 0x12c3638cd30f62 0xb4380861f16c6)) (q (w 0x11ac55182c10102 0xd7c66a823099a3 0x12c55182c119a2 0x11ac380861f16c6) (w 0x28ec5f64aa3805a 0x9f40f14cd18f4e 0x2f563808bd483c7 0x235c5f289cb10c9))) (q (q (w 0x2272432ccbd1a7a 0x219446c8901128a 0xf243d88be70c8a 0x174c668804b17aa) (w 0x2d8c55185bf0b9e 0xb438086c70c3e 0xa9435e486588d6 0xd7c36c822f0be6)) (q (w 0x174c66882c110ca 0x12c55185bf0b9e 0xb4380861f16c6 0x4fc65942c188d6) (w 0x32c453e8533185e 0x20c65686948be7 0x235e5478e1690cb 0x2b3451b80591949))))))))) (q (q (q (q (q (q (q (q (w 0x17cc337886511ae 0x9b413b83888be7 0x17ce2f988d7859a 0xb4380858b14c1) (w 0x9dc1c74a6188d6 0x32c459c86950c72 0x4fc2d38a370bf6 0x1b1c2f983ff0106)) (q (w 0xb43808a6106d6 0x36d22f9c2c108d6 0x38443358bdb04fa 0x17ee53e86b70e9a) (w 0x2f6c51b80df15a9 0x219431a8acd0d02 0xb0467d88d70bf6 0x1c042f98b670d8e))) (q (q (w 0x28da06fc02d08d6 0x1d341c78c0f04e6 0x314a2fdccb10a72 0x1ec2d58a370e9a) (w 0x17ec34a8c5f0706 0x37c1ff8083027e 0xb438085f30d8e 0x334206fc2c108d6)) (q (w 0x17ce2df85cf0ba6 0x17ee09f85ab185d 0x224c1d28325148d 0x323447388c11156) (w 0x1ea31ac2c10d8e 0x38a41ff82cd18a6 0x38fc3a68e110d76 0x37aa166c3830b56)))) (q (q (q (w 0x1b5c535825903b6 0x16ac2d68a370b16 0x20c2fd817d0c0a 0x9f412c458b8e02) (w 0x16ac2d68a370c73 0xffc67d88d70d76 0xb3638082cd0b16 0x37c41248a6b1b69)) (q (w 0x4fc1c785ad146e 0x14e42998cb30e9a 0x1b1c2f980df059a 0xb423582c10c6a) (w 0x1ec6298a36859b 0xe0c2d587f70e9a 0x3dc041847d0d2a 0x26a412c447d8d42))) (q (q (w 0x33ec2d585ad0e9a 0x1b1c166847d07fe 0xb42f980df0c6a 0xf1a06fc2c108d6) (w 0x1641c442598272 0x28dc12082bd0d76 0x193467c42cd8e02 0x162e1278aae88fb)) (q (w 0x4e40a08df11b69 0xb322d6c38b0712 0xb42d6874d0a72 0x313c0318638859b) (w 0x29f435b874d18ee 0x313c66b8db48be7 0x32d45ed829f00b2 0xb0438082cd03d2))))) (q (q (q (q (w 0x11ac01680df0c6a 0x23d44ba890283d3 0x1d3463b8385038e 0x17cc0f485390d52) (w 0x37c166829b053e 0x11ac38082c10c6a 0x16ac3a641e9805a 0xa8415383890583)) (q (w 0xb406f863503d2 0xd94300870281bf 0x2d8c02541e98e02 0xb36380861f159e) (w 0xaa21b2c5ab1c39 0xb3451c42338466 0xb3623580df005a 0x252421981a70159))) (q (q (w 0x187c02843858766 0x7a2092cb2d024a 0x2b41c78df10c3e 0xe141ed81250096) (w 0x2a7c1d9835b05fe 0x11ac38080df059a 0x32b206fcb79005a 0x2af470241258ba6)) (q (w 0x96461a41e9805a 0x7a43d68ac91b7e 0x32cc2e784c119f6 0x2b72092c02d024a) (w 0x7a629784791276 0x3102092c1250f7d 0x2d8c1b48c3f0c06 0x9662c38623009a)))) (q (q (q (w 0x1b1c06f802d012a 0x2560928081010a 0x22ac43d83a5012d 0x240c46088e7125a) (w 0x96204ac6c7012a 0xda43f783ff010a 0x21ea04bc587009a 0x49646088ab156e)) (q (w 0x22a4448832519bd 0x49212cc8e5117e 0x1b1c04a81258792 0xc9633486da859b) (w 0xb3404b8d4904b1 0xb404a83c90d8e 0x16ac708409581be 0x24c4904097805a))) (q (q (w 0xd7c496809704b3 0x35ac51b4097812a 0x4fc65c8a36859b 0x12ec336438587fe) (w 0xa7c114864303ba 0xe14153829b0546 0x964496429f859a 0x1b1c1af8097053e)) (q (w 0x25401680df0c46 0xb416085ac812f 0x18e212cc097012a 0x1d34336806318a6) (w 0x1be401682cd0b56 0x25404b86c704b2 0x4642d58df4812b 0xb406f80950c3a)))))) (q (q (q (q (q (w 0x1ec44b683fe812f 0x14ec04b81190ba6 0x25430e87010d8e 0x370204ac02d01be) (w 0xd9404a40979a92 0x7a46594119805a 0x1a456b8da90f5a 0xe2409f813900a6)) (q (w 0x33ec2d58c97185e 0x37c08c86670d1a 0x1a208cc095005a 0x17dc64b8367191e) (w 0x2cb460f41e98a6a 0x96638285871842 0x1b445cc85ab192d 0x174c65981e904b2))) (q (q (w 0x1c1406f81190b9e 0x347208cc02d012a 0x28dc04b86451ad6 0x37c2c38c210232) (w 0x25e01680950e0a 0x37c40d380ad071d 0x2e5c654843905fe 0x25c54f83b306b6)) (q (w 0x1c1406f85871842 0x2545de802d012a 0x2565bc802d01be 0x2d8a04bc5070941) (w 0x25206fc7010c3e 0x6bc0c640958d8a 0x84453540f981f2 0x199431e41198282)))) (q (q (q (w 0x9541c841af8492 0x846685857083d3 0x1ae20f4c08103d1 0x137c29f425580b2) (w 0x4fc1fa81e884b3 0x169c0ab84bc83d3 0xa8e2618a44853f 0x26b2160c35f1c79)) (q (w 0x22a2166c05904fa 0x239448b88790676 0x7ac504433b91a6 0x15a21b2c2db01ce) (w 0x1a446424367819e 0xe460418c78870b 0xea235c15d0359 0x1aaa25ec011002a))) (q (q (w 0x57c5b585ad8d12 0x176c00a43918722 0x15e45a245cf8bb2 0x3744ac8cfa8af3) (w 0x11ae2358c408ba7 0x3e61fa813f01f1 0x3ec2f9c5630161 0x17de00c81410d4e)) (q (w 0x352c1dc826f071d 0x21f403289ec8c03 0x2c12032ca13098e 0x131e42c8b6b074a) (w 0xaf429e82550719 0x32442d785a10482 0x2474326892884ab 0x180e29e86b8871b))))) (q (q (q (q (w 0x29fa31acdfd10b1 0x273c39c4639833e 0x22a44d08a588cd3 0x1a366e489f9117e) (w 0x1802334c6691a41 0x2904472469181a6 0x292447946a191a6 0x1b6c353c925122e)) (q (w 0x62c69346a99a3a 0x66428e8b2e8da3 0x23942f385e50966 0x366c3f3881f122e) (w 0x22fa28ecde10316 0x6f436bc8e5163a 0x4f443e46498c92 0x17442df86a88df3))) (q (q (w 0x92c68f83888d53 0x3674445424b8026 0x9f435c473991da 0x1e9a3dfc2c70462) (w 0xb0c4e247ef94ea 0xaa432c6870dfa 0x1b24614402b8cf2 0x1a1c1f982549277)) (q (w 0x38212ac5d10bb2 0x2cd433c867b0966 0x1dcc018877f0c2a 0x21643c184730f52) (w 0x443d380130faa 0x176c2ec85bf0b9e 0x95428e49598ba2 0x96c2df89590506)))) (q (q (q (w 0x1b1400585d11922 0x1fbc4e242558d52 0x95437e82c910ca 0x17442ec8c910bb6) (w 0x95635486c50016 0x1e0a28ec2bd0c05 0x1a82263c013098e 0x22fc45488d30796)) (q (w 0x1b6c676460391ca 0x273c46f46a19a3a 0x12c6238a528d53 0x904137826d048a) (w 0x1d3456a838901b2 0x1b1400586c90a8e 0x8ac1ae804a8fdf 0x794163881503ba))) (q (q (w 0x27fc30c889112b3 0x25b647988bf08e6 0x11cc39c89590c31 0x25b44e788ed1172) (w 0x1fbc1f885470e9a 0x16bc64886a10016 0x9dc62743f18d8a 0x169c27f86b904da)) (q (w 0x151e0a08119130a 0x1a1429e8b290d7d 0x2c37e82c90dea 0x16bc1f886a107c2) (w 0xfc636282551922 0xfc40958cd919d9 0x186433d802a8257 0x22a446984731366))))))) (q (q (q (q (q (q (w 0x245c479891f11ca 0xae6b787e710b6 0x13a42a684410c31 0x11cc53a89c50d86) (w 0x1bf442d88f31152 0x110452f8b148883 0x1bf416486c9152a 0x16bc648812b0056)) (q (w 0xae1f8825500b6 0x186433c81130185 0x245c42d87e71366 0x23cc48f847311a6) (w 0x774118412b87e2 0x62c0954441858e 0x13fc522412b87e2 0x1bf435e89c51c12))) (q (q (w 0x19bc36d892e8cf3 0x191413e8d450cf2 0x1a8437e82c9162a 0xfc412a805b1922) (w 0xae01585af0256 0xae01586c50f29 0x280a095cd531251 0xf4c4a0425583de)) (q (w 0x19d430c896107e3 0x11bc4d986c10a9e 0x19e623980e713d2 0x72015c5a90055) (w 0x1f5400887a71492 0xac0af80d10b9e 0x17442ed85d90b7e 0x365c5248db28cf7)))) (q (q (q (w 0x16fc33d8de10d4e 0x1a2c2f0467b8ba2 0x1a8613686b88bc3 0x257429e87398c7e) (w 0x16c464885af0b3e 0x19ec33f86c50016 0x19ee01585d90ba2 0x233a3f7c6c9115d)) (q (w 0x18fa4acc8cb1492 0x167c36d82430c8a 0xac353868b1922 0x1f924b6c5bf0ba2) (w 0x19d4614854f01da 0x11cc55589d11726 0x26cc3b9801d0d92 0x173c00887a70026))) (q (q (w 0x17642df834d12da 0x27fc70b47e58bb6 0x30a43d382cb08e6 0x1bf43648865138a) (w 0x17643f2867f0016 0x19ec36285d10bb6 0x113c63f467b8056 0x245c53488bf0b8a)) (q (w 0x113e1a688e5103e 0xaec1218a8d0551 0x1a9a15dc4731922 0x22fc16d844f889e) (w 0x378436487e711a6 0x1c3434586f50792 0x1b14015867b02be 0x2e9433a89668d4f))))) (q (q (q (q (w 0x238445789b31556 0x256462c87c91006 0xcc433c8b7a8fcb 0x148c23985c71656) (w 0x1f143ff88c3115a 0x171c07048659196 0x1f2440188dd174a 0x23c462a886518b2)) (q (w 0x19141a686a70fca 0x1c346f086f51a32 0x19ec0af86c90506 0x1a9e362802b0d16) (w 0x191415d86db11e5 0x1a9c1f48c911b16 0x126215dc02b0d16 0x189425e81070456))) (q (q (w 0x9f41fa86ab0496 0x386437a83c704f2 0x19ec648870d00c6 0xf3a24cc6c50056) (w 0x126433786890f56 0x381a1e7c02b0576 0x19c1e783e1076a 0x113a1e7c02b1922)) (q (w 0xf244c08de11ade 0x1b2437a8a951262 0xf3c362870d0cf6 0x113e1e78de114ea) (w 0x16bc23d85411585 0x19ec01584c1053e 0x1714089861888f7 0x234c45f84731492)))) (q (q (q (w 0x1f9c48b88f3124a 0x115438a4499869a 0xeb41018a0d050e 0x96c36f8b3b141e) (w 0x11cc29184851922 0x232c3e288cf112e 0x229222ac34d0806 0x391422a8a5d134e)) (q (w 0xf3c22786c90932 0x3644288302879f 0x21641a686790f46 0x314c00a80d10ee6) (w 0x1e0c49d83310f4e 0x381c1fa83e10b5a 0xac64883b900ce 0x16b40688015003a))) (q (q (w 0xee47038c5307ea 0xaec0158c9100ce 0x65c02343cf879e 0x96c28f89ff0e4a) (w 0x22fc3918c910bda 0x19dc364873501c2 0x11cc49784890cea 0x23cc49281650a46)) (q (w 0x1f9c42d881f122e 0xf3c23d82bb10b2 0x2f6450187cc808f 0x7ac0f786c308e2) (w 0x22ec30c82db0226 0x1f7c48988cf19d6 0x44e1a689a7102e 0x39c19b8bc118e5)))))) (q (q (q (q (q (w 0x44c4d388ee832f 0x11e1e780470d92 0x44e33f81af1921 0x362c01542bb8056) (w 0xe1c37e86b4879f 0x25745a683cf0a7a 0x19fc2d88c910b5e 0xaec362800b0056)) (q (w 0xac0238799008e 0x14f4350863c8577 0x16c464885af12ba 0x1b1400582bb0106) (w 0x11e01580470cfe 0x18fc06987af0aa5 0x214260829f00fe 0x295403d429f969a))) (q (q (w 0x9b413b827512aa 0x25745a6853d0d72 0x20c2d88c910b5e 0x11e2d4804684ef) (w 0x16b415dc7ab17e5 0x11c01586c502be 0x1b1402389e0879f 0xfa434586f4889f)) (q (w 0x1e6428e8bf288ab 0x16c464885af12ba 0x113c33f83cf00b6 0x1b14023802b0cf6) (w 0x11c413b8d5288e3 0x24a433f83cf00b6 0x11c015867b089e 0x31d2015c5a90d8a)))) (q (q (q (w 0x19c44ab869b04c2 0x24943388bac808f 0x189c02784a484ef 0x207c40088a8879f) (w 0x179448b444f907e 0x11ee26785e488e3 0x92a242c4f300bd 0x1fa468044898e9a)) (q (w 0x34746098d1d1b82 0x1266492891f0ce2 0x1bd41c483b50e19 0x160c6ac849889e7) (w 0x2d45af44998056 0x1dd422780e10a9e 0x1484680843d08b6 0x1a644f781f10a36))) (q (q (w 0x22fc33883710c2e 0x207c48b88a910f2 0x247c49287e710b6 0x12042aa86db1a3a) (w 0x1b2424c8d1d0056 0x2f4a05acd1d14ca 0x1e521b8c3f5027e 0x17da05ac6c5016a)) (q (w 0x113e0158583002e 0x375a24cc01515a5 0x5431a451b87e6 0x146c1b8802b1286) (w 0x147605a8c910772 0x8842b182230a01 0x30cc6a583e105a2 0x76c00983890502))))) (q (q (q (q (w 0x8861dc851b048a 0x88428e81410d21 0x199c64885af06e2 0x88605a802b126e) (w 0x34742b3894d1a95 0x2d4015822108c6 0x88e1b18ae28443 0xa06283844910f9)) (q (w 0x1e1432481c71b5d 0x16bc36d88d3107e 0xac05a89371a3a 0x1e544af86c90442) (w 0x35ca05ac5a90d8a 0x2d40af80d10b9e 0x3742110c5db0bb2 0x1d42168c07d0486))) (q (q (w 0x4c42c84bd170e 0x1b141e782d1020e 0x176c2ec80b50056 0x176c2ec8d928a0f) (w 0x24d449888a68a3b 0x2d42f0851c8a3f 0x178405a45218442 0x4402085068a7b)) (q (w 0x24dc29e85cf0026 0x32442d7853f0a42 0xac2ec85db0442 0x141e23f84a08443) (w 0x128406782a308fd 0x16c01585830ad2 0x14f61b782288a43 0xf3c6e981f507d2)))) (q (q (q (w 0x119423f827d04f2 0xac36282a300fa 0x148402d82430d16 0x2d4042808102be) (w 0x168c2f984a08487 0x643fa80fb08fe 0x16c36485210486 0x2040af868b0a7e)) (q (w 0x16bc648802b010a 0x1eac24c4243816a 0x2d401585ad01a2 0x130c50d87f48933) (w 0x14fc250846d08fe 0x1304522452180b6 0x126429085418106 0x16bc648802b0b06))) (q (q (w 0x14861108243016a 0x1d9c34e8405056d 0x13cc0cb8b070cde 0x2f041e4806103d6) (w 0x39c568896118d2 0x1dcc018801d0efe 0x5449d834105a6 0xe445f988590faa)) (q (w 0x3443d582490f46 0x90c648825b0b5a 0x18636280b50442 0x4c42c801507a9) (w 0x22fc1a089f08723 0x36341eac8791152 0x7140f2812b080b 0x1ec1e7824703ae)))))))) (q (q (q (q (q (q (w 0xac3648e3908fe 0xe442d7853f1922 0x90c03080b50a82 0x3332279c6c50442) (w 0x22fc0cb8b430682 0x245c46988791152 0x2a5449287e710b6 0x1b2409581979b1a)) (q (w 0x19bc30a80390aa7 0x96c1c8816509e6 0x150436282431922 0x2d4110852100c2) (w 0xd9e2c1836680c3 0x13ce2d687ab0021 0x148605a80730021 0x216c45f86750915))) (q (q (w 0x363430989250fce 0xdc0cb80b101c6 0x1016364809b080a 0x14840b2813d0256) (w 0x90c2798c9104b6 0x884015806106ce 0x154a095c6c5016a 0x1854008803902ca)) (q (w 0x324412d866f0d12 0x1841b3824309e6 0x1b1405a82210056 0x130443085068917) (w 0x141e2b18b7d0b4e 0x16c283848b0255 0x641b3824309e6 0xac05a822100c2)))) (q (q (q (w 0x265c0e38d4a80c3 0x5442c8563003a 0x16b406887ab0932 0x4ae2d780b502be) (w 0xa8c23f82d1079d 0x256c4ef42438102 0x11fc0ed82470942 0x32442d88e3900f6)) (q (w 0xc0410981c48547 0xf3c03d81dd048e 0x12842b187f7094a 0xe44151866f1332) (w 0x16c2a0853f0486 0x16bc64886c50256 0x18449b80b50442 0x16b45da412b8056))) (q (q (w 0x164618424382be 0xb4636b88d28547 0x20941c986df037a 0x34c0ee839b14aa) (w 0x14fc23f83ce8723 0xf3c344829e879f 0x34c12182a30722 0x18449b812b0032)) (q (w 0x1b141108c910b5e 0x1192030c0b50056 0x35e2095c07d149a 0x8862ed85d902be) (w 0x176428e868b0255 0xac22f82210bb6 0x4ae05a8061089a 0x176c2ec85e10025))))) (q (q (q (q (w 0x1a2c526863c8443 0x2d462b8013049a 0xac030845f089a 0x9365268b4c8487) (w 0x7444d089a71119 0x19bc1e7cdb90c1a 0x15e4034804d049a 0x118c22685830b62)) (q (w 0xdc0cb448b80b6 0x93433780378c2e 0x324412d8165089a 0x1eac095848a832f) (w 0x117c121807b0d92 0x65c05a802b00c2 0x1eac03d86c90dd6 0x117c22680b50486))) (q (q (w 0x16b4362802b00c2 0x1784008412b816a 0x2d42ec812b0bb6 0x90e0af84f2832f) (w 0x2d45268d8b1921 0x1bda126c061089a 0x1cc40380110b46 0x1a40158463016a)) (q (w 0x122e01584630b62 0x324412d85670809 0x90c3758165027a 0x18422680b50256) (w 0x148464844058d8a 0x184095848b080a 0x13401b4405849a 0x96c2b08579079e)))) (q (q (q (w 0x1a2400881651922 0x1bac02d84050cde 0xac05a812b0486 0x1b140308197089a) (w 0x1f201bc6c9049a 0xac030845f0442 0x117c2268d79016a 0x176c2ec802b00c2)) (q (w 0x167c1518b0c8257 0x9f452a41979922 0x1a2c0cb422184fe 0x176c09580d30022) (w 0x4ae01b80b50bb2 0x1f423282cd0cd9 0x118c2d680810d16 0x65e05a802b08be))) (q (q (w 0x34342b282130af1 0x256c17e8303038a 0x16c031824703b6 0x2eec3d5807b1922) (w 0xac22f85ad089a 0xdc0958197016a 0x11345dd41c580c2 0xdc0cb80b50b5a)) (q (w 0x91c4ee419780c2 0x19bc0cb807b1922 0xdc22f80b5038a 0x19b20cbc02b00c2) (w 0xa7c64841c58442 0x13a109c0110d12 0x7fc2b085790722 0x84c041813d1922)))))) (q (q (q (q (w 0x90c02d81c5049a 0x118c01b812b032e 0x16a405a802b00c2 0x8a402982a8806f) (w 0x2d60c583d480c3 0x8ac02986f10551 0x129c236861903ca 0x14e2c186d1009a)) (q (w 0x4ae5cd836d0241 0x1840c583c90675 0x14c1b780b503ca 0xaf434386c90da2) (w 0x2c64886a30f2a 0x14e01580370d8a 0x2bf408d81150ad1 0x1adc02c8431086a))) (q (q (w 0x2c02986fd07d2 0x1b142d88c91057a 0x2752029c0370d0e 0x1e0c0c786fd0596) (w 0xe4c03b83a50bd6 0x188425285150dba 0x2dac3268a4f0f3a 0x1ea400984bd0082)) (q (w 0x173c3ea88590026 0x16fc01b802b00a6 0xdb2029c5db0bb2 0x20740908c19009a) (w 0x7ec15440618b06 0xfcc6f9407787ee 0x7d40eb8228816b 0x1b4408ac2bd0c42)))) (q (q (w 0x1865f1806106de 0x223a0cbc6db1b81 0x65a0e2c8a7149e 0x375400586b70c8a) (w 0x2d403086fd07d2 0x159c15e823f00ee 0x1f42d88c910b42 0x117c36280370d0e)) (w 0x1134698802b00a6 0x14e2ed85d900a6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,15089733908562725355524),(5,136355616989403),(6,101553901355202757373001760),(7,5704704019),(8,113261375897747),(9,113261375938718),(10,113262785314974),(14,1080970574069645424),(15,292766964886396967),(16,145140366901257),(20,1024077),(21,140202431127752),(22,136904231837908),(23,14228693186),(24,106663500726279),(25,213310087954441),(27,140203840463061),(29,106663500726409),(30,106663500767378),(31,106663836401810),(32,109414427410578),(33,954869236425367636),(35,88255754282476175431729189),(36,12396644407632502292552),(37,13423018121),(39,11275534473),(40,13423149193),(41,631420150461137164154875314322),(43,15089778950057228369924),(44,1941693),(45,128108004597946),(46,745522),(47,1486237360290619461),(50,70730351788226114873671831),(52,13691617436),(57,1071985918628978861),(58,2515206976177037316018260806860804),(59,77077802474867196211576995),(60,815244452293714068),(61,106663500832914),(62,106664373272722),(63,113812473921682),(67,869299743591006356),(68,959366237774971033),(72,598033),(73,101167217483883),(74,16711901396),(75,70125667467950870230540484),(76,1071986469458370723),(83,10404224894390134603803),(84,130857656082637),(85,106663500767381),(86,116558635663509),(87,8634076146023695310995),(92,1148547663123931343),(94,1182062011298397965737532628636395451933835268),(95,139654688350388),(97,17113776182),(98,46734747541533),(99,10182836931263069331474),(100,1703910586891928834940339568640004),(101,10182981059645553156114),(104,9408897943914652590243),(110,7969952814327376576658),(111,1121528813467279513),(112,14351918195407746891782),(119,1582161660512826952449269436645382),(123,129758010237125),(124,347125237146476418160300480383108611506322),(125,100066162573463),(126,100066162565266),(130,64079931448118263008444472),(131,113261375971486),(137,9408924974309382463675),(138,72845197051657589330616483),(140,8634076146023695605907),(143,140203436884022),(146,1144019320927846552),(147,75263491403740715653734536),(149,185596095333421797001357943167863442138048521085042836),(153,589330793994154389098380648603),(155,67706930267882241638465556),(168,927843789497966747),(170,9445602264933326889115),(172,4746633558828223189341617905713308),(173,101167217778845),(175,1148547112294113455),(183,1270064574820999191),(185,283757564930498568),(186,237713202851774099552496386054),(187,14462675240287337824262),(191,1117015860943912992),(192,12215083159),(194,8855301938876339044460),(197,128655746875517),(200,499930348655099951),(201,53332622712863),(206,139654621634779),(212,864779649745649816),(213,1008894837821505688),(214,1008911880453079196),(215,1085498367852109997),(222,105565599760408),(225,102266125508775),(226,1116991674909655148),(231,188186834760201105790816354310),(233,30789882757165),(234,10773132750418941878306),(239,94569275629730),(240,584364524697841972512619298978),(241,130304208838818),(243,120410818977957),(244,9408893440313749946527),(246,153820591362849639677209703610304486752260),(249,10846928735012546469922),(254,95668787273890),(256,100067236438178),(264,1080980466318426182),(266,131953878605882),(267,1080980471016194107),(270,65289669010055928265121957),(271,23576673167863157188853764),(273,65289410719595254227607702),(274,7600842271575453442169),(281,8781505959783715618859),(282,77380661375806427180310687),(285,1182062007975449688065839053446145451065827346),(286,15052921508301967499330),(293,9408767322481753350302),(298,14351940718354289967108),(299,1053946229137195179),(300,131956429430990),(303,562984042241605677),(305,562985691307679776),(309,579423645315825850893220642836),(312,8781708630563980001436),(315,131949717708880),(320,8634076146023494377626),(323,7584186415),(324,7859218298442515480729),(326,54836699256568818684291979652108746791),(327,6044420522708016954428408249745443),(328,5704826902),(332,70124486759215669169111176),(337,130304276013204),(342,21460462669716647208681476),(343,18776927656597554358921924727409786884),(344,66524413354025),(347,11215908654132681343016),(348,11216124826914795126824),(349,631424382107316163431516979320),(352,1121499123700572329),(358,1067470222897094829),(359,1080961229026328744),(360,864793395251347481),(377,1058448727910678691),(390,279253966913945635),(396,54710313583715826378498196),(398,13422788646),(402,130857655681149),(412,35738087759913),(417,450660954792405200960653508633),(422,1638417),(434,32439284342809),(435,959377234703098003),(437,633900564306647844700418277528),(440,1148538314053492895),(448,58337459986447837324140680),(449,8892389109849510027427),(450,62266764097647304892465215),(451,7600923351763050053790),(454,136355146301549),(461,918840439003750548),(462,5172611207364409583493829144961186),(463,7822347331042884829342),(464,631413500704911373657074745518),(465,2398355983549021437997),(471,1541621604640814286542195166150660),(472,113262516822174),(475,633902378027445689815859151030),(477,9408897943914518421691),(480,140201961144444),(481,14228742341),(482,1076474123549687954),(483,1067458677488124060),(486,12961311758888018636687398484442136580),(492,85232627959588627222331413),(499,9408708772936610529430),(504,1582191376817385069474604967395332),(508,824258248618221716),(509,13503521123393008615470),(510,71938096881094993976311974),(512,77077323035183657678020761),(519,35738289111057),(520,35738154893329),(521,382836208453361689),(524,119988322814695694584037380),(526,1148531167630712956),(528,1080977171944816765),(529,869294245764432020),(530,15905824828),(544,72846340749793457857699976),(545,6693457641813151649445852329050179),(546,139654083879021),(547,119860593516741),(551,631416523499183854632211759251),(552,115708965659177771275718529090860410257412),(554,9445881512851785916591),(557,11953868503918762827842),(563,58337681405931763935813792),(564,116561924366530),(565,554662426678488039832308359304),(567,4899495958),(568,123153624580176),(573,53332622811205),(574,1053941277240696897),(575,13826056386),(578,1486237360089260101),(579,18611139245451484388492640042694541318),(580,77076621977828118691602590),(582,17047388180),(586,9445602264933327020192),(589,614076294640320205283031974036),(590,14698586269),(599,817074582141520725567565578306),(601,6510092319),(606,927837191622869129),(611,579418205223469612750773403794),(633,77077691956552682310058131),(640,8560262141533687939208),(641,1053942375477059643),(646,8560293671679284551816),(652,7969822188495894118536),(653,1148521271623278765),(655,1116998272919437369),(658,1076469725167837367),(659,12396716465226540220488),(660,17047617661),(662,77380144857966262764544176),(670,41210773863784427099555458809431621784),(672,8670969634171181809810),(675,40047780601113116739883625595343839379),(680,14647124667723489001476),(694,30790016974889),(709,1071985916682657967),(711,1967628965249764999721982867144708),(712,74961665934849711573115017),(722,83419017873729301931819029),(731,51682549882911),(742,237713202851774099552966148102),(743,1148540515224412334),(745,542283027060451535774639620248),(756,1053958873520980074),(760,292766415130648598),(762,7527118359970660556956),(764,72846451614928575923609761),(765,1013430325433819295),(766,6107357237),(768,7527113854721228750996),(769,7084387493902797471770),(776,884741),(781,9187564034978299257016),(793,99740438883837766401540138),(796,58337681405927365620785305),(807,14228603000),(812,8389533773),(813,68727060529197),(816,1008908583192993888),(819,16108069098),(820,74962034757124700996173949),(838,74962034712087604405149756),(839,7181082669),(849,9408843900719593906351),(850,1630246),(852,128655746375744),(854,864795044384907420),(855,756672915239821367),(856,131957100544068),(871,1157562006049824932),(872,1053947878404685992),(873,21460130551753330342887428),(874,74960485185585412802838590),(884,45084674809879),(889,837753097467387927),(891,959354142140342419),(892,70730351788226114873450643),(897,1121528812863496361),(903,14351864145614343290884),(904,8855491096656617046064),(905,14499438098204019703812),(906,1541621601013594069809542570573828),(907,14647012050793696116740),(908,14794586003383372529668),(909,14794631044877875544068),(910,15089787958356128956422),(911,72846082535912671397879968),(914,14315015698961427202052),(915,14499483139698522718212),(916,14610163604140780027908),(917,14794640053176776130566),(918,14942204997467551956996),(919,1260141844077018762574876088019449626862157830),(920,1058450378654703789),(921,1582216129875072045039775274549252),(922,14610172612439680614406),(923,3186987),(924,596759038729742039197922443437),(925,72844901930781155104465056),(927,3219749),(928,3252501),(930,3187055),(931,3186971),(932,3219739),(934,112162871140533),(935,193137990638882247014594314246),(937,3219787),(938,3252517),(939,15089670863666976956450),(940,10441334570166161858626),(942,3252519),(943,12212032834112997130280),(945,2080876),(949,614090799462426003683670196242),(950,3350833),(951,53332421304345),(952,9408924974860211888323),(953,106663500726277),(955,3252549),(956,2662705),(958,3187019),(959,106663500726289),(961,927847088032825408),(968,873800593164091450),(969,5503377443),(970,16644915320),(971,128656686538949),(976,277332120402480537225142599686),(977,927837191354384408),(978,1148550411030372527),(979,927851486079336520),(980,1053948976305422442),(981,9408897943914652590239),(982,139650997174418),(983,102266259726501),(984,9372022455321329320094),(985,102266796671058),(987,292768064398008357),(989,279253966913945647),(991,596759038582046463027678879880),(993,292764765796057135),(995,1153061707239112742),(997,9445881505703953752254),(1000,8560194581487600410695),(1002,1008919577906888800),(1004,8389140509),(1006,106663500726396),(1008,7248125993),(1014,50033483571225),(1015,140200617967670),(1016,954869784503271508),(1017,1144019870952112296),(1018,130857655943341),(1021,828761848514101396),(1022,37386952531989),(1026,131407344656581),(1029,1071986469458288813),(1031,8265123248502197551300),(1032,981884784526180375),(1034,846777897163530409),(1036,1053965465691218016),(1037,70125113998057619821199513),(1038,122607761547410),(1040,15034122413),(1044,869295345141883030),(1046,2081008),(1048,815246101829664925),(1050,193138594917351635189179219972),(1052,210470662604424519479910858758),(1054,2292152473992378264038368631513092),(1055,131957099823140),(1056,131405465313438),(1058,72845197051658138817970329),(1060,981897980142665818),(1062,932356736383549611),(1064,11073986673),(1066,70125667485964718849933448),(1068,113261375897724),(1070,1071985918628692124),(1072,131956429430987),(1073,756688308402659385),(1086,8634076146023695663258),(1131,7084405511049885106344),(1140,1080992567658086484),(1176,864791196093849657),(1177,864791195288543289),(1178,1116998272918429749),(1179,959377234703327385),(1180,65288746528717261354745992),(1181,1148531166355374134),(1182,14462598659850004201478),(1183,75264524574546076341141640),(1184,193138595433860469253046665220),(1186,68726725025845),(1187,139654084427829),(1188,869299194237984922),(1189,2761035),(1190,1351788),(1191,123159531102364),(1192,1541626551262151142884897198227460),(1193,1144013269788098625),(1194,1062978719374139562),(1195,7584178214),(1197,1071985916615409820),(1198,132507057873052),(1200,279253966913945625),(1201,846777897162809395),(1202,1080980471285186672),(1204,23576488700422420093337604),(1205,1153058407294771353),(1207,1071985917487964323),(1208,70727768735069863544283186),(1209,4464404833902042333206),(1210,5704851492),(1211,6715425583130502144020),(1212,6510305350),(1213,6107602949),(1214,745551),(1215,671823),(1216,98959805005829),(1217,5),(1219,2454364700637655006734080951762948),(1220,1148524020402397338),(1221,8389140539),(1222,5704810516),(1223,77380144857966263972520112),(1224,70729244807894571682324516),(1225,696325),(1226,77380144655278989221634208),(1227,8389533732),(1229,1080992565509873716),(1230,9150449853955189407912),(1231,1736709),(1232,98967321804837),(1233,9445881516151193452734),(1234,100063678734341),(1235,1024113),(1237,869297544769216676),(1239,8389533756),(1240,68727060570171),(1241,901193),(1242,14027071585),(1243,851281496790900884),(1244,8670888555083097137327),(1245,128651249950725),(1246,6510305312),(1247,77380144799411770624311449),(1248,68010047216050380687458440),(1249,77380661380308926490812592),(1251,954873084245803060),(1252,8389533803),(1253,8389140533),(1254,113261375897751),(1255,1024107),(1256,6308905033),(1257,46734747541529),(1259,62129588314185),(1260,1941540),(1261,544971292999589924),(1265,279253966913970198),(1266,9408956483562110443640),(1267,4612122903329330618393),(1268,45084674809881),(1269,13355335702),(1271,7584178244),(1273,252231817850200072),(1274,5503410231),(1275,25692219556204164505796614),(1276,8389484604),(1277,7181344845),(1278,13626169123410381502348909648940236804),(1279,4698071081),(1280,2398342472750273544214),(1281,1751945887061426180),(1282,4899495944),(1283,33247157292995964796272644),(1285,77378373745326066475860128),(1288,696340),(1290,696370),(1291,5704736823),(1292,8389484580),(1294,7584178212),(1295,6510305360),(1296,696388),(1297,5704925257),(1298,508967238280683561),(1299,51682549882905),(1300,6308929558),(1301,53332622712857),(1302,3136198723250170437657),(1303,9150395774467387613225),(1304,8191340770858244718743),(1305,1548413),(1306,139650192015442),(1307,15101288620),(1308,139654688473256),(1309,6308929609),(1310,5503377461),(1311,139654688571572),(1312,292768064599400474),(1313,7382425635),(1314,8191340768108593004690),(1317,7382425641),(1318,1941572),(1319,7248191529),(1320,7969952737353038970921),(1321,614082641869839596455638401188),(1322,959370086870974611),(1323,1958087),(1325,1144030867007447153),(1326,8389091381),(1327,1941629),(1329,6107603017),(1331,53331481862169),(1334,1062978717293699247),(1335,6510305302),(1336,6510305353),(1337,45084070862875),(1338,1957961),(1339,5503524886),(1340,6308978761),(1341,53331683188761),(1342,9445818464106941358256),(1344,68727060734025),(1345,99517682000020),(1346,139652205445189),(1347,53332622680093),(1348,30789882634260),(1349,508966136890007593),(1350,1368134),(1352,5503410229),(1353,8855365003568129228912),(1354,102266796671027),(1355,1148524568480202806),(1356,77380661380308926557708457),(1357,2398342472750273544230),(1358,292766415130648614),(1360,8633941019887496151101),(1362,3468240117675648557078),(1363,68725987065885),(1364,51681744576537),(1366,65289410679062857581273236),(1368,72846562326919315621159088),(1369,119860995194963),(1370,1080980467190964308),(1371,34088551882777),(1372,7969898772228406386757),(1373,16107864148),(1375,123156108107928),(1376,7584178249),(1378,72846340934452039373889689),(1379,60755311598650549368701076),(1380,1058450378654703779),(1381,9408713264989821378611),(1382,9445818463007429746864),(1384,8389042205),(1386,855786745685713044),(1388,7248257069),(1389,11953999127001332088901),(1391,7822284278442500808763),(1392,131955623436372),(1394,16108069036),(1395,8633891473697612832933),(1396,1053941276435390516),(1397,131957099831405),(1398,8389484612),(1399,139653681225837),(1400,106115221594269),(1401,14966907074),(1402,64080152799993767303503894),(1403,100063880323131),(1404,1085498367852232860),(1405,8892402629444485013660),(1406,1008928922883293336),(1407,1053942376752324662),(1408,819747501359702073),(1409,959372835851509917),(1411,2292152470062705267505270049783812),(1412,1071985916682657955),(1413,4611978784842518552624),(1415,279255616248537126),(1416,139653010899039),(1417,819754099503210553),(1419,981901273509650516),(1420,1008926177526276180),(1421,116560715776053),(1422,35738087776281),(1423,5704925261),(1424,864791192402313269),(1425,1541621599501957116888347532460036),(1426,7181017129),(1427,2271870064389243246587865330974741),(1430,1121523865665151129),(1432,4464621008333893500969),(1433,9445602264933595480097),(1435,14026547294),(1438,6107455538),(1439,14351949740946371952644),(1440,46734814511125),(1441,62129789739085),(1442,594281344819634416248291901576),(1443,382838407678042141),(1444,92796677174373202453330539077414905488675096538169348),(1445,846777897163325477),(1446,1071986469458256035),(1447,5704687635),(1448,14124629597067598885097520321049706500),(1449,30789480030244),(1450,17047691318),(1451,1144019870952112191),(1452,16711630906),(1453,7449755727),(1454,130304745865397),(1456,6308454419),(1458,1008906383364194343),(1459,9445854489604955480217),(1460,118478309418460561077829638),(1461,927840490963058740),(1462,1144030865799708766),(1463,9187383865151929393300),(1464,123159329726664),(1465,8389042221),(1466,8388976681),(1467,794641),(1470,98966449619093),(1471,130857723322443),(1472,7382425647),(1473,7181099055),(1474,5704687645),(1476,1085496716369977517),(1477,6308929606),(1478,68727060521013),(1479,8080606256072827879579),(1480,53332622712861),(1482,6107603012),(1485,4543787174429467893747834472808596),(1486,7382310947),(1487,68727060521005),(1488,8389091357),(1489,2535580998481567704403576853938180),(1490,14315236413278399889412),(1491,193138595692191461224688517124),(1492,671751),(1493,7584202769),(1494,62129789821008),(1495,62129588052009),(1496,116559507513384),(1497,8389533713),(1499,51683154108442),(1500,382836758209249316),(1503,70125667436420724566597785),(1504,252231819058339862),(1505,3136257270044453634054),(1506,64080189725060445274079378),(1507,5503361059),(1508,50033483923482),(1509,1148521271623344298),(1510,7890050474113739166037813344993286),(1511,7583735853),(1512,139650057347131),(1513,104466155413658),(1515,7084405511050086285466),(1518,959370087072440473),(1519,118781131124149026633678852),(1520,8389140525),(1521,1008928924963709084),(1524,1724175665335251888982071854546948),(1525,14124447072712326717601454937149063172),(1526,954876382378442836),(1527,106180727484070452819372256062149490688004),(1528,554662426678488025538321612936),(1529,1117005968963780728),(1530,864788446912536744),(1531,68726724976693),(1532,5704753181),(1533,382841706615603229),(1534,5704917069),(1535,292768064398032925),(1536,5503574038),(1537,6107602964),(1538,869299194237984938),(1539,1144014371111551058),(1540,1121528811856863385),(1541,9187325324954648723613),(1542,123156108132504),(1544,900819987341131830),(1546,1053962722549948575),(1547,1153058409375531061),(1548,64382716206256697879199880),(1549,5704704053),(1550,696397),(1552,9445854480807251943593),(1553,65894316328748937045590171),(1554,119989023840512291612180484),(1555,58035302350020925999956006),(1556,927841590474686518),(1557,5503410211),(1558,136901614280841),(1559,112162938249370),(1563,954870333856481429),(1564,828761845627789394),(1565,6863008519275973943350),(1566,1071986469458526407),(1567,8560262142083779338376),(1568,65288783480752204265234568),(1569,279806790522159976769835368452),(1570,1008906378532241467),(1572,14462751801482010001480),(1573,9408794353975390855252),(1574,14646948997100780822546),(1576,490928097672495149),(1578,62129655504975),(1581,139650862653493),(1582,68727060570157),(1584,959372836119945369),(1585,16039469097),(1586,9408767324681045237824),(1587,7248076835),(1588,252231819259592726),(1589,77380144848943669944123561),(1590,119989023912575933232496644),(1591,6862999526923884249145),(1592,53331615997977),(1597,1053941830285353125),(1598,119860459299015),(1600,901187),(1601,15053047611840715653192),(1602,927843789497942074),(1603,8707921659766498492578),(1604,1053941277240696884),(1605,15101239468),(1608,14698586284),(1609,70124486763723117825433736),(1610,2210970833029067331860461986643972),(1611,112163139592379),(1612,846777897163497635),(1613,1085497818096607445),(1614,579387977797812130688010534940),(1615,864791194214801465),(1616,112163139592373),(1617,1053947878404235370),(1619,56826302738952798155849876),(1621,128656282812476),(1622,8670969634170040967327),(1623,1541591888941272553707278082113540),(1625,139651802579102),(1627,869298094726373530),(1629,10231593175417248251390275869612305034063055470596),(1631,14351828114618972332050),(1632,70125519893996081396629640),(1633,193137990638882247014325854214),(1634,14314961658515886014504),(1635,6936804533563641110676),(1636,8560212598639050645640),(1637,71635939204163181045055642),(1639,72846082666532455566549145),(1648,14228095059),(1649,131957100281908),(1652,17047388228),(1658,9150639008438342303912),(1659,116561118969940),(1661,999919526551707795),(1662,72846562344924367744917689),(1665,869298094457921700),(1666,918840439138066596),(1668,1080992565644558460),(1669,131955623329875),(1670,9408623197396797784227),(1671,16108044356),(1673,102265185853589),(1675,72846562344933714600403120),(1678,16108044397),(1679,1148531167496462499),(1684,131957099831356),(1687,131957100355709),(1688,1053955574180593732),(1690,77380661380311125581226160),(1691,846776247090618516),(1693,1144014372990820409),(1695,819754098429493310),(1697,918840439003709588),(1700,1144046258828411005),(1701,918837140468826260),(1702,105015843971218),(1703,954868682508107835),(1708,16108044413),(1709,13422788679),(1712,918840439406518426),(1713,1116998269093740603),(1715,1116992771199557683),(1716,8191340768108928786603),(1719,105565599989885),(1726,873798943896707223),(1727,7600896323567142273179),(1728,9408924974858399916207),(1729,1053942376751988790),(1731,869298094726373546),(1732,109959485046866),(1736,77380661348776582005170366),(1738,633893007081312119729128022171),(1739,1008911882130530400),(1740,9150449853955189309560),(1741,15033155601),(1743,1080992566852632630),(1745,9408902456310238666908),(1747,1144019870548959289),(1749,17047388243),(1750,103366241058837),(1752,128657088397380),(1753,1080969476168458352),(1755,1053947874310463552),(1757,959372836052836505),(1758,77380144799411770624581785),(1762,1143997873739341879),(1763,842268249215500451),(1767,8892344075503443386521),(1772,4563836963),(1773,8389304349),(1774,1053958874459881566),(1777,117571172201285231145172996),(1778,14124589081770527141531298341595430916),(1783,116560716284028),(1784,11476992165),(1788,139650863153277),(1789,140201960308790),(1791,684615319591567425),(1792,8634085138378200907870),(1793,7),(1795,8670956115124821655739),(1796,9445881514500852031647),(1798,1835025),(1799,101553901355193411524165664),(1801,986399931442356394),(1802,7382638671),(1803,927837192025522216),(1806,8670956115125022998715),(1807,136352328220792),(1808,16644939896),(1809,8892389092256921264297),(1820,1071985918628880557),(1821,77379554359467530467483801),(1822,842274297536159913),(1827,51681945903129),(1829,1024045),(1830,409619),(1834,116560447037494),(1838,2081002),(1839,1058449279075852442),(1840,1248973773637594820365643699342456467914539012)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2460678 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bf41f483bd0869 0x324415e86a31c02 0x24dc0d585bf006e 0x14c24e85db0056) (w 0x176c4e7885880c3 0x173c00987a90bb2 0x1862ed85d900c2 0x207424b8c191c01)) (q (w 0x1dc07b86b917c6 0x76c11f82a31a86 0x159c2d88c91057a 0xdc343807d0912) (w 0x14c2ed85d90b7e 0xac030846308be 0x1764030844d1a62 0xd9c70040538bb6))) (q (q (w 0x4435185bf0056 0x1862ec85db00a6 0x16421a836715f9 0x1bf41f4800b0d6e) (w 0x16c464882bd00c2 0x44343802b0d8a 0xdc2ec85db00a6 0x1de026822a80c3)) (q (w 0x2c3738a4d0d6d 0x18422686870d8a 0x176c0088c91057a 0x14e01b80530bb2) (w 0x712030c2730d71 0x1a9425340b5871a 0x238a07bc68d009a 0x229c494838d128a)))) (q (q (q (w 0x21da07bc58301ee 0x1a3448a88e314f6 0xdbc2e9849f0462 0x1ab435c851501ee) (w 0x79428d839300b2 0xfcc36482410552 0x1a1c362802b0016 0xaf42d880530f4a)) (q (w 0x2efa07bc0371922 0x62c16841978b06 0x1b440cb81bd837a 0x50c14086c90f4a) (w 0x14c07b8a450b62 0xac01b800b0102 0x160c09541438d8a 0x344c0de812b835a))) (q (q (w 0x50c00c80af10fa 0x1e942d880f70d92 0x14c01580850102 0x25a057c6c5006e) (w 0x5426340978a62 0x19a44bb88a881ef 0x2cc07e81208287 0x12ac026814306da)) (q (w 0x160c0d680f70a62 0x4fc1fa8c2e8243 0x1b242d881208287 0xac362800b015e) (w 0x25c2d34121806e 0x4820e2c1190282 0x160c2d781c50286 0x1b1401580370016))))) (q (q (q (q (w 0x384c289412180a6 0x1ae424983c704e6 0x7d629882c70f7e 0x19a41c483c90da9) (w 0x2d605a868d0726 0x129423c8041048a 0x7d406e41fb809e 0x2c07b853103f6)) (q (w 0x3761b78c910b62 0xdc015844f0389 0x2bc0a180dc838b 0x1b240e281210b5e) (w 0xac01b800b00a6 0x3e407b40dd8d8a 0x1b240e280dd0d0a 0xdc00581210b62))) (q (q (w 0x37605780530d8a 0x6ac020811b094d 0x92c2188015097a 0xb241da8371086a) (w 0x1bd434285b11922 0x1bf436483e1038a 0xac01b800b01ba 0x37605780530d8a)) (q (w 0x56404b83671489 0x25e0158583006e 0x169c094818b0c05 0x374029847f0892) (w 0x25c04186d1032e 0x14c36280370016 0x16bc2d880dd015e 0x6f204bc6c90056)))) (q (q (q (w 0x25c06e80f98d92 0x46e37c8158812f 0x16bc16489c302b1 0xac70485b11922) (w 0x281a090c0370dfa 0x7c40f786c30a9e 0x1f9c42d88bf0c2e 0x1afc4da8434832f)) (q (w 0x1b7c33086450726 0x65e54a81970db6 0x5641f581650016 0x16c464885af0592) (w 0x1b24090866f0d0a 0x2bc06e80970dfa 0x14c36280370016 0x9ac1768970812f))) (q (q (w 0x360c576860d1146 0x3f2057c9311a7e 0x151a06ec6c919f6 0xdc0c080fd1996) (w 0x8fc05a41218d92 0x4561b7807d022a 0x91424787bf0169 0x3dc298807f0a26)) (q (w 0x33ec5e985a3022a 0x324422f80370016 0xdbc01584630286 0x387a05ac6c90d8a) (w 0x4ac05a83c9015e 0x32442b381430242 0x14c00586c90b62 0x118c22686c5006e)))))) (q (q (q (q (q (w 0x131a057c02b012e 0x1a142d38119027e 0xdc05788050d0e 0xac04b845f00a6) (w 0x4ac0bc8c18815f 0x12a205ac87d00ca 0x20c298812b1462 0x1b24368804d016a)) (q (w 0x14c36280370016 0x2bc2b3802b08be 0x3e404b85610b62 0x4fc69840af815e) (w 0x1bd46c886850b4e 0x1bf43d2844d07c2 0xb2433540b5806e 0x1e5c29889c30d6a))) (q (q (w 0x65a07bc6fd100a 0x59460a8e090cde 0x324416489c31afe 0x2d407b85a70b62) (w 0x2bc3d286fd0d92 0xdc005809708c6 0x25e02986c50056 0x5442c89cf0f51)) (q (w 0x1b6c09b40af8912 0xb1c19186b90c8a 0x158c255804f102a 0x9d435c40f98166) (w 0x14c407c8d4b0546 0x1a143a6851b015e 0xdc428d81c5015e 0xdc005874d0d92)))) (q (q (q (w 0x16bc64880530d8a 0x2be0158097126e 0xac04b89370379 0x3062057c6c9015e) (w 0x6b41b9803b007a 0xbfc0ee81db0282 0x1b246a5860106e2 0x3e601586c50e9a)) (q (w 0xa8c15e84970d71 0x16c40d681591832 0x1942b385af1922 0x95c181406588be) (w 0x1ec14481db0632 0x194040813d02f2 0x1b1401b800b10fa 0x2bc22f856701f2))) (q (q (w 0x16c464885af0056 0x1ae2032c053012e 0x19429882a31506 0x159c36280370016) (w 0x25c648802b015e 0x5441448cf480cb 0x201434386850b4e 0x3e4362803700ca)) (q (w 0xac057845f0ace 0x25c2d88c910b5e 0x159c07c81bd00a6 0x16bc01580af08be) (w 0x1b2404b85b11922 0xdc4606843480cb 0x232a057c3bd07c2 0x17b445b88890562))))) (q (q (q (q (w 0xa04252851502fe 0x5e41ab85a7009e 0xfac21a8431031e 0xef44e180af02b2) (w 0x24dc64885af0592 0x1b14015800b093a 0x1bf436487a5012e 0x2be029803700ca)) (q (w 0x46c0a88d4d0869 0x16c464882c91386 0x2d465080f70b4e 0x1bf4057845f08c6) (w 0x14c04b80650f4a 0xdc01586c50016 0x1964ae8da280a7 0x19204bc2c90d6d))) (q (q (w 0xdc02985af0b62 0x2be089803680cb 0x1ce205ac6c90709 0xe1a07bc5310982) (w 0x16c44ae80f7169a 0x194057867f1922 0x1b1401580370016 0x8a44ce411380a6)) (q (w 0x1ebc13686f706de 0x4cc364863d0402 0x16bc057811300f6 0x38e403286c50016) (w 0x19fc2d8895d169a 0x2be648803700a6 0x1042b38563094d 0x1eac27980f9097a)))) (q (q (q (w 0x2d3471c80650b5e 0x32442d8895d01ee 0x14c33f86c50016 0xae057802b006e) (w 0x9c431e87af14a9 0x2bc015811300f6 0x25745a68e3900ca 0xdc029867f0b62)) (q (w 0x1bf404b402b9922 0x16c4648895d0056 0x14c33f86c50016 0x367a015c5a9006e) (w 0x1b2467188e91836 0x121430440378056 0x73439740538c62 0x293c50e89ef0ce2))) (q (q (w 0x202447c88d90c8e 0x2eb44a5804880cb 0x27ec40c897f095e 0x25e2a189ef08a6) (w 0x2d4411c867300a5 0x1c9407487370efa 0x28a44fb8b851072 0xdd42a18ba91716)) (q (w 0x18444fd868f13de 0x19450e81cd0c8e 0x2f1c38740af9b36 0x11d43928c9d01d2) (w 0x28a45e78477163e 0x204c5c285431716 0x366c05788fb0fb6 0x1c94074870e815f))))))) (q (q (q (q (q (q (w 0x28a415982af18ce 0x320430a8b9108ee 0x226438886171686 0x1ef4450899b15d2) (w 0x2bc44e88a30ff2 0x1a3c65d40af9b36 0x22941088b85163e 0x244c685891b11c2)) (q (w 0x2bc47e88170fbe 0x2f0a057cd9b0506 0x28744f785431752 0xbda032cd9b00ca) (w 0xcf41ca82d5017a 0x237c4668991170a 0x19447d87db1026 0x319c6f240659b36))) (q (q (w 0x2d0c6408b910566 0x226444b87110c2e 0x1ef4450899b15d2 0x19444e88a30ff2) (w 0xa0c05789651b36 0x2be155823280cb 0x19205ec69b0c5e 0x120401585bf0b2e)) (q (w 0x8e40294037806e 0x15c39687870eca 0x1dac34789fb0006 0x191c33888570fc6) (w 0xa0c2cb85711246 0x23fc2df8b910a86 0x238c32783750056 0xdc48e8915114e)))) (q (q (q (w 0xacc3ab40378056 0x289434d8c670ef6 0x27bc338895715b6 0x236447e8647143a) (w 0x310a029c8f911f6 0x114c4e780c312fe 0x264c2a18d9b13de 0xb9402980659452)) (q (w 0x3a601585bf006e 0x3a407bc9cf1249 0x3e60e5860a81d3 0x3ac0f686d30cae) (w 0x47c089c47501da 0x237c5c8897f163e 0x2ea4074891b1222 0x150c4c98b8b1452))) (q (q (w 0xdc172828300a6 0xde01585bf1b36 0x1b0419883f1174d 0x87c4ab40e98a9e) (w 0x1b1401b411592fe 0x23ec4fc8900806f 0x23ec4e789008233 0x362208fc02b0237)) (q (w 0x16fc2a18ddd139e 0x3e2090c11f0056 0x24f436987270ca2 0x30c23b80eb01da) (w 0x239448b8b9113f6 0x32ea07cc283123e 0x237c5c8802917c2 0x366c07c89cf1222))))) (q (q (q (q (w 0x264c5c58a291752 0x16fc08d85430506 0xdc09084810d2e 0xe9c39240378056) (w 0x3e65c884b301c2 0x46e0b481010e9d 0x9841028779056d 0x27bc34d895715b6)) (q (w 0x23f43388647143a 0x100c01588f911f6 0x4ae10b88ce8243 0x330a08ac115117d) (w 0x179c080847702d2 0x24445088a291716 0x19620180651026 0x25fc514811b0bcd))) (q (q (w 0x24942a18aa71422 0x48403288171226 0xdc20182830b7e 0x17ac1c98b3280cb) (w 0x23e448081018dba 0x22dc15686c28243 0x2e2c6cd84710202 0x4842a189931452)) (q (w 0x1adc35e86450a2a 0x1bf4161800b0d92 0xa0c2df80650d0e 0xde015803707d2) (w 0x1af432285150201 0x25401b40658d6e 0x15344c340378056 0x1b4c30a85710cea)))) (q (q (q (w 0xc3c0f780eb01da 0x2b7c19882db161e 0x202442187cf1166 0x11d44c3410191b2) (w 0x48601c88b708ee 0x40647e8101118d 0x11ec58380f90cb5 0x2e4451084b30bca)) (q (w 0x264c46588cf11a6 0x4ce4c588be81f3 0x366c07c8137930e 0x27d445740f99326) (w 0x11d407c813d9186 0x2e2c01c854308ee 0x3e614186c90202 0x2c3c0dc8b610475))) (q (q (w 0x1f6412f837d06fe 0xe6456f833105b6 0x236448088c71166 0x1c7423d8c828203) (w 0x11cc51084b30bca 0x1ffc41b8b8b08ee 0x366c09b41439196 0xe423b84751326)) (q (w 0x1a5c14181431716 0x18ac0808543027a 0x57c32786c90203 0x165c01585bf006e) (w 0x50e38b879a826f 0x57c327813701f1 0x3e601585bf006e 0x4de2bb8aa91079)))))) (q (q (q (q (q (w 0xf5c2b982550629 0x4dc23b80e101da 0xb6c5538b9f174a 0xb0c0058064826f) (w 0xfa434585bf0dfa 0xdc07c890111f2 0x4dc6fd40658056 0x2404463806511fa)) (q (w 0x1f3c421880911f2 0x3e420182830b7e 0x19601b815f0056 0x4de45b8a171195) (w 0x546032803702be 0x46a0accaf711a5 0x2ea42f285e709da 0x2a9c5088b8b1452))) (q (q (w 0x100c14181590a86 0x57c07c85bf02a2 0x1b143648065006e 0x19601a80ee806f) (w 0x44c077c6770c2d 0x3b44a08543163e 0x52c075847708ea 0x28445148b8b0bce)) (q (w 0x113459b84a481f3 0x150c51d85590f4e 0xec07c801d0016 0x1043bf87730062) (w 0xac5f680130022 0x173c3ea85bf1276 0x1b142ed85d9006e 0x102c12e837a806f)))) (q (q (q (w 0x1cbc3044113872e 0x28743238baf039a 0x23e4404884300a6 0x23ec47e86710806) (w 0x46e4308cc080a7 0x5d20a8cc81130d 0x4842b8829112fe 0x2ea44c9884b1196)) (q (w 0x114c22141218a86 0x24444eb809682b3 0x2e1439f81d4812f 0x98415b87150ed2) (w 0x27ec0d9869b040a 0x255c5d58a1d0c8e 0x25020bac9930ce2 0x15bc075861902b2))) (q (q (w 0x37ba0acc5c70a86 0x272447e41798316 0x171c2db417f91f6 0x15d418586188303) (w 0x6b60af811e832f 0x246a04bc0971225 0x1cd20dec91f135e 0xcc40c0841118da)) (q (w 0x150c4bf8ba91326 0x272445d41c59902 0xa0c0de81c50186 0x23844e488de838b) (w 0xe241c981c511ca 0x1bd4364866f0542 0x3da0e2c3f30e1a 0x269c48d40f782ea))))) (q (q (q (q (w 0x71420180f7123e 0x57c2cb8283012e 0x2b6207bc1ad006e 0x2fe4392817584d2) (w 0x2e1439341c59326 0x2b1a0e5c9fb0d1e 0x21e4592889106ba 0x63c0cc819b0e4a)) (q (w 0x2cc65585270bda 0x150c2ac8a1108ae 0x7b64fd885b1326 0x1e3c0e281cb1152) (w 0x27ec38e893d01c2 0x216c48b88bf0302 0x1b2434b815f0506 0xfcc01b808101ba))) (q (q (w 0x150c4bf8e031326 0x273c47241f5939e 0x7d601b87a503ea 0x32743c781991c1d) (w 0x11642598be10e3a 0x36c448f88df08ae 0x25fc0fa884f1222 0x150c141802b1c06)) (q (w 0x57c01b87a50d2e 0x2aea07bc1ad01ee 0x1e946a741ad8056 0xac48088c7035a) (w 0x232a0d6c03701ee 0x269c09541f5988a 0x3dc01586c91bde 0x171c3d0815083f7)))) (q (q (q (w 0x234c45f88e50b8a 0x216c3f3881f122e 0x30940ac89fc83ff 0xcc405d878702b3) (w 0x22b4730871d0e6a 0x264c4c58be1106e 0x150c5d485c70b8a 0x114c22c84571422)) (q (w 0x150c0fa813d1442 0x18ac08081ff03eb 0x1a5c3d286c902f2 0xa0c2cb81ad03f6) (w 0x3de01b80f70056 0x1e52080c16f0225 0xac07b864f02be 0x22dc1e588dc81ef))) (q (q (w 0x1644250416f9196 0x6b61e188610236 0x2eb207bc6c501ed 0xd414841fb8ce6) (w 0x17145c540358072 0x1c3c0758c008073 0x25c47c41ff81c2 0x14c3388b80812f)) (q (w 0x14e34b88d91166 0x846159864b0d35 0x191c50e8bdf008d 0x6040f8893d0e7e) (w 0x150c4bf89571326 0xe2023c6711756 0x2cc40f9403988ee 0x1e1c319823706ee)))))))) (q (q (q (q (q (q (q (w 0xb8438980090eb6 0xb8c17083cd05c6 0x14c47d42138d86 0x272402388be80a7) (w 0xa41438c9c808f 0x6f425983a9074e 0x25fc023891f11be 0x25c02980350a86)) (q (w 0x2402029c6971a3a 0x165c029409782fe 0x273c48b40538056 0x258407580c682ff) (w 0x1ca43a18c25061e 0x2c7c5f084530e36 0x87e5fd81bd8a86 0x7a409f801b10f9))) (q (q (w 0x7a607b803710b2 0x1e2448f80dd03d9 0x194430540dd8106 0x2fec2058b4904c2) (w 0x22a40f480dd0792 0x24f407081cb038a 0xe40c089fb1706 0xdc42d8917123e)) (q (w 0xd44c9854306ea 0x5fc48840dd8662 0x1d4c05d815882ff 0xf445b48c9d0e6a) (w 0x2c7c427855b0302 0x28842298be10a86 0x115c593821f0662 0x213c4e58b1f17c2)))) (q (q (q (w 0x5fc510855b139e 0xcc44c9854312fe 0x2ee2cb803501ba 0x22e206ec6a911c9) (w 0x37405d88bf139e 0xac0bc8053023e 0x2f02029c7950d92 0x1c9438b81ff01d6)) (q (w 0xcac45240bb8e52 0x318c37a40dd9176 0x10c04b88850dfa 0x169a0acc3e11166) (w 0x4fc617887d096e 0x1bf437a868510b2 0x245c48f8047124a 0xf8407b8037103e))) (q (q (w 0x11641328c9c808f 0x53c0c08287132e 0x272437180391172 0x150c68e86b11422) (w 0xbac45141798d2e 0x284436189cf0dbe 0x31ec5e2417f8a86 0xecc4a483890272)) (q (w 0x11c1f0802b02fe 0x5641f08cfb01ee 0x11e015803700a6 0x4ac6f78179026d) (w 0xb6c4664053812e 0x25e36189cf1172 0x206c09bc1bf0401 0x150c04b8dee82b3))))) (q (q (q (q (w 0x1b24023802b023e 0x744d38858808f 0x2a42de40978cfe 0x25c6568859044a) (w 0xac07b80150026 0xdc67d8047195a 0x1640548e06812f 0x11c04b86890172)) (q (w 0x1dcc4e581bc812f 0x4c00a877f0062 0x2fec2a1855b0022 0x319451083310792) (w 0x21640158c4b07c2 0xfd407b8c2907ea 0x35a432140a9812e 0x25c37780a90982))) (q (q (w 0x217204bc047006e 0x13042d388210272 0x1b2404b40a98d12 0x25c05482ba812f) (w 0x11c07b80370056 0x1d2c0978112812f 0xc3c07587190176 0xcc43dd40a985b6)) (q (w 0x23740b7812105b6 0x87c51040b99196 0x234c45683310ab6 0x150c3e287ff106e) (w 0x2e444d781f48227 0x24f40708727038a 0xe44e5811307a2 0x594510845917c2)))) (q (q (q (w 0x20dc46988ad190a 0x44e46587c50ffe 0x114205cc0b9116d 0x24f407587490202) (w 0x2fec18781f103de 0xb6c1e58a9b081e 0x4cc01a80390302 0x4ca01ac5431326)) (q (w 0x33dc08980350662 0x33dc2a180b9027a 0x2e637e89a2806b 0x2e02080c21511a5) (w 0x25c6f741138cee 0x269c10b411f8056 0x2e4080811f0243 0x3dc3158097006a))) (q (q (w 0xac01b80470b2e 0x3dc2cb80350742 0xac04b80470c56 0x5c12940358d92) (w 0x130403986430a82 0xd4080c68900e7 0x25c02380f7006e 0xd601580970c9e)) (q (w 0xd201bcaf51165 0x60439940358d8a 0x74c5c28b1f0072 0x2f2023c5430656) (w 0x247c49286711a3a 0x247c492895703ca 0x25e01a86fb07e6 0x28dc28d824107f9)))))) (q (q (q (q (q (w 0xe2205ec3f3006a 0xfcc05e829d1a5e 0x25e04b80350df6 0x1e243c68c251799) (w 0xcc44fd81150092 0x18544eb8c8112fe 0x247c472892504ee 0x2f64c9854310b6)) (q (w 0x4aa04bc6e5012d 0x25c6f78ca31392 0xac01a86ff0df6 0x262c46340978d92) (w 0xadc3b6878e81ef 0x100c4fd82610092 0x2f441f82770d36 0x2b0430a84771a3a))) (q (q (w 0x240433782830bc6 0x1a1c492881f0056 0x80c48f8035117e 0x1b243438d091252) (w 0xd42e883f30dea 0xac6f74049812e 0x34a2024c0490d92 0xa841c483930d0e)) (q (w 0xd42e883f30dea 0x12205ec0970092 0x2f401585e91392 0x47e21286b6822b) (w 0x47a099c9cf0091 0x1e9437a8aa10536 0x454099891b0d0e 0xd42e8809700b6)))) (q (q (q (w 0x1263648049017a 0x30943b087810519 0x11d423b85430d86 0x165c1ba80c30c2e) (w 0x240430a881f0fce 0x19c401588e50422 0x84a04bc925123e 0x185c04b88d302a2)) (q (w 0x150c30a847708ea 0xac48088e50b2e 0x19c440f87e710b6 0x1bfc04bc925123e) (w 0xf1205ec0350df6 0x325c2268389048a 0x21642d58a370ab2 0xf8411a86f519f6))) (q (q (w 0x150c01a85d1012e 0x17ea04bc02b1202 0x28da08ac03507ea 0x1a1435e86b504f2) (w 0x45442c811f8a66 0x2f401a80970016 0x25e01583c10092 0x2f601a86fb1ab2)) (q (w 0x65a099c9cf012d 0x1ca450a8c2508ea 0x21aa09ec7d90a86 0x1ea20a8c8830692) (w 0x5be00a80110026 0x2e01a800b023d 0x4f208fca370069 0x213c40987db0052))))) (q (q (q (q (w 0x4f20bcc02b11f6 0x31740bc413d8cb2 0x22e404b800b1236 0x12408a816f0d92) (w 0xf12005c133017a 0xe246d88245089a 0x1bd467d811f076a 0x5bc00588df07c2)) (q (w 0xd42e8802b0266 0x2e05e81150092 0x23ec46686c90a05 0x1e54005802b0266) (w 0x12662e813c8017 0x1dfc3b98031003a 0x5400887831852 0x3443d5885917da))) (q (q (w 0x22b204bc02b02be 0x288205ec8af1362 0x320405480d189a6 0x2e2c2e68b5b18aa) (w 0x7bc07680eb0da6 0x2fec613830f03e2 0x150c1e5833105b6 0x216c3f3881f11a6)) (q (w 0x2a645f88e51202 0x1f143ff88370091 0x8ea08ac0f70093 0xdf41bf81b90146) (w 0x2e7c54d8a010fb2 0xcc408a83990796 0x45416d8048822b 0x285c46c404981ee)))) (q (q (q (w 0x2a405e80491186 0x165c024c62b0bc6 0xd437d86ff012e 0x36cc49240a98056) (w 0x1bec00580970152 0x1a62054c0350dfe 0x2a4a05ecbfd01a2 0x1b2405440d1802a)) (q (w 0x169c71c8b8e8153 0xd42e8896f146e 0x40207bc4c10d12 0xd404280f70ba2) (w 0xeea054c00b0152 0xd436480970b56 0x1b2402441018d2e 0x100c01a802b0b2e))) (q (q (w 0x292c44840498202 0x22a46508435058a 0x216c05e80bb168e 0xb6c2a1881f0fce) (w 0x2ee12d8a431902 0x28dc05d83230929 0x16ac42c81650342 0x107437a866f0d16)) (q (w 0x1b2446988e5117e 0x124080802b1202 0x2a44d380350ba2 0x2b40c640498016) (w 0xd6468689550156 0x9d413682790846 0x328421a8433058a 0x28dc0d084550056))))))) (q (q (q (q (q (q (w 0x28da056c0350ba2 0x1b2404b867f035e 0x202c35b4097806a 0x19fc51b80bb8cca) (w 0x25c02d802b0256 0x12436480350ba2 0x233a04bc00b0152 0x22ec06887ab142e)) (q (w 0x1154364802b11fa 0xe7a05ec0350ba2 0x19fc05c8e0907c2 0xac04b8455017a) (w 0x12436480350ba2 0x1ca024c00b0152 0x1ce042868901ee 0x2c01a85d10092))) (q (q (w 0x2c0af82ba8093 0xcbc43b40978092 0x25c4d888d08153 0x1bfc49188e31252) (w 0x2f602480350df6 0x25c4688d631251 0x2b45f940d18092 0x229c2d589e508aa)) (q (w 0x2f401580971636 0x12401a85d10016 0x1744005807301a2 0xc3a005c6c5006a) (w 0x24b2015c16b02d2 0x2e8c46440358016 0x1b4a024c80d108e 0xb7c16e85750302)))) (q (q (q (w 0xd7c05f40738d82 0x2840a78950812f 0x14142888604815b 0x179422687d0817b) (w 0x2b1a068ca2112f2 0x1ac207bc0f1033e 0x6b422684e5190e 0x2ab42958589094a)) (q (w 0x109c008896b0512 0x13416582bf0852 0x3dc17f83bd0766 0x35646f740f786c6) (w 0xa942ee895b0f4a 0x1b2c100800b010a 0x474556831f0b12 0xefc0268b6f0512))) (q (q (w 0xbfc1de83b30386 0x6407e410186c6 0xa9453e8b4508fe 0x44418f8201010a) (w 0x1afc6874111809a 0x11341e184e5190e 0x29f46ac883e822b 0x454252850f12b6)) (q (w 0x4560e181070a56 0x1b2c00585dd0de9 0x45404281f9054a 0x10ac4b581111736) (w 0x1340d3819f082e 0xefc1de83b30736 0x83c0ec81c705fe 0x802088c3630602))))) (q (q (q (q (w 0xc040ec81010102 0x1341b1811d063e 0x295c66441018222 0x624365803d0dea) (w 0x1f2a078c0f501e2 0x3f400c80f715e6 0x25ac07889cd0d92 0xc040ec84150852)) (q (w 0x109c08e82bf0736 0xd8c17f8101045e 0x11e466440f7809a 0x3dc36580f3007a) (w 0x25ac08e80f1139a 0xafc20a8429084e 0xe6c0ec8101045e 0xd8c02682ff0602))) (q (q (w 0x7640fb822c807b 0x331c03440f181fa 0xec421740f39942 0x21404082bf045e) (w 0x10bc18d820081ef 0x249a080c0f7045e 0xf2088c92d132e 0x71c08781110c42)) (q (w 0xe4c36f892c8223 0xd8c0878111060a 0x245c537890c8223 0x2c2c480e30dbe) (w 0x342088c3930222 0x170407c40d18b82 0xd8c08882fe81f3 0x119c034410f821e)))) (q (q (q (w 0xb1408041119942 0x2ac22e8ca100d2 0x3f415f8c928203 0x4042538479139a) (w 0x35408680f10156 0x43c1b1804d019a 0x137c03440f1807a 0x20c61f829903ba)) (q (w 0x2ab406a80f5009a 0x43c1b180f1033e 0x3f400d885481fb 0x3c4041819f0512) (w 0x245a078c10f009a 0xba07ec913134e 0x29bc47b402f8036 0x45626f84a28203))) (q (q (w 0xbe0c38111005e 0xbc055845d0229 0x402017c1870222 0x284402188f900b6) (w 0x2ae148890280b7 0x11b4248805b0802 0x2ab405980d5005e 0xd8c026819f0312)) (q (w 0xbe078810f01c6 0x28a202dc00b0339 0x17b208ac9031622 0xa442368a211572) (w 0x40607e810101fa 0x310408fc18f034e 0x38c1b1804d005e 0x188c02d8621021e)))))) (q (q (q (q (q (w 0x138c1cd402f81e2 0xbc095c0d90ad2 0x43c095402f821e 0x13408f8aac8257) (w 0x188408780e306c6 0x4ac078862300b6 0x38c3648114823f 0x4ac078862300b6)) (q (w 0x1b2405540f1805e 0x4ac07184a308da 0x2ae026810f005e 0x14d44e683e30221) (w 0x2634481410f8a5e 0x43c055844d0d92 0x2cc06a810d01e2 0xbc07a812b023e))) (q (q (w 0x68c556402f86c6 0x3c61b180d50157 0x4362ee800b0bbd 0x43e0ec83810025) (w 0x284447b856f12f1 0x40608080fd0bce 0x11e401f41118c42 0x8bc40d84a9037e)) (q (w 0xd8c02682cb0a62 0x2cc4e081110202 0xd8c09180cd01b2 0xbc111818f009a) (w 0x11e46648068822b 0x206c0df803f03ba 0x16c06680f1045e 0xd8c09180d9005a)))) (q (q (q (w 0x47e017804d1382 0x1a429584e30955 0xb402d811f058a 0x36407889c1022a) (w 0x1341b1802f0246 0x16c4a78c3e822b 0x14dc080411f805a 0x30fc14c81dd00d2)) (q (w 0x54414818f0166 0x67c0878041023e 0x270407880d9022a 0x1341b18123019a) (w 0x47c088802f0446 0x36405980f11382 0x48c1118115031e 0x106017804d06c6))) (q (q (w 0x2d1426e844100d1 0x444080cc3f094e 0xb402d81008223 0x63c08a80410222) (w 0x3c411180b301b2 0xd8c02681231382 0x117401f402d805e 0xb2c29b8845094a)) (q (w 0x1eb201fc363009a 0x134005805b1992 0x284458b40418b1a 0xfa078c0fd0bce) (w 0x3cc02080f10c42 0xb42c18589022e 0x1060268363021e 0x134220803f00d1))))) (q (q (q (q (w 0x1624078803f86c6 0xd8c087802d0b06 0x18840784101809a 0xb42c185890202) (w 0x3dc17d881a8203 0x1341b1811d057e 0x16c65980f7805e 0x163402081010016)) (q (w 0x139c31f4041805a 0x3c408d8cfb00a6 0x1ae427284a480a7 0x210414e80530a6e) (w 0x44086822f0762 0x188402d80f080a7 0xafc41480530203 0x104066801101e6))) (q (q (w 0x16340178363009a 0x10601685830b12 0xd8c0268159045d 0x3c4005848c80a7) (w 0x18e2079c2cb01e3 0x206c02982fb07ca 0x16242c6810101e6 0x474040802d0b06)) (q (w 0xbc0268363033e 0x3540d18ac6821f 0xf2088c02f06c6 0x160c2c4858d0202) (w 0x1c245054115805a 0x6fc36482fb007e 0x3cc11780531036 0x16341b1804d0202)))) (q (q (q (w 0x10404285830b12 0x45c0668111021e 0x211201fc02d022a 0x11b407882cb151a) (w 0x160c2c48363007e 0x3dc029403f805a 0x10c09088c68083 0x284448040f19422)) (q (w 0x188402040f181e2 0x160c36480f10596 0x123401f818f005a 0x12201fc02d0b06) (w 0x24242e381131312 0x13bc36485c1116a 0x1062f385ed1622 0xbfa024c9bd1219))) (q (q (w 0x12402081470766 0xf4310805b01fa 0x2cc563818f033e 0xbc1b1803f0046) (w 0xb42c681110b12 0xbe25c863a805b 0x23ca01ec5431565 0x1934483403f88ae)) (q (w 0x2bbc4964041921a 0x2c3c37983128093 0x3c657f88be80b7 0xe3c1c481830f61) (w 0x22bc61d88be81e7 0x36ac005803c81ef 0x23041a1887a81fb 0x16e2080cb5711ce))))))))) (q (q (q (q (q (q (q (q (w 0xb6c080410f80c6 0x22d2080c8c111aa 0x1704088c8c10016 0x45e27a84b0822b) (w 0x1404f8bc9176e 0x46e05086c2800b 0x46c06382eb0d85 0x53c269871b0e86)) (q (w 0x1b7c36d855904d2 0x2c42f411b8a8a 0x1b2445a411f908e 0x38f2095c00b0243) (w 0x161c610413386ae 0x5740d4413d8e0a 0x20c28681478c0a 0x3042ad4159987e))) (q (q (w 0xfc5ca890c82bf 0x211409b8230807f 0x20c0408c3f0d66 0x1344b5836908d6) (w 0x1b1465941378b0a 0xb2c3108ab082d7 0x14ec0f186be82df 0x5e453b87a682f3)) (q (w 0xd5c1b187a301ce 0x4401d822f0456 0x30a437f8013002a 0x152c4e6810707ce) (w 0xb2c659800b1092 0x152c56586c282f3 0x44659800b1092 0x4720bfc0150026)))) (q (q (q (w 0xd5c0d38e3b05f6 0x61c4f487a2830f 0x5fc5b58357044e 0x5e431087a708e6) (w 0x4c008803b0596 0xf9c61486ff002a 0x21242a589cd020e 0x21620bcccb30016)) (q (w 0x1f520bcc1790842 0x2c424817914e2 0x1fc407c801c82ff 0x14c0d18b9b0596) (w 0x443bf87730062 0x5e43ea80150026 0xf9c614800b1092 0x1f5207cc9cd020e))) (q (q (w 0x30a400588490ede 0x11c089801c830f 0x2e6c07c87f10c42 0x2fcc3bf87730062) (w 0x30a40bc87d502d6 0x68c4e6810707ce 0x1e9c0168b6b1596 0x54009801102fe)) (q (w 0x11d44b487c6803b 0x29bc4be841f085a 0x71c086822712f2 0xcac00e80b305f2) (w 0xb41b18b6b1596 0xec3b981870f46 0x5400980110efe 0x5e43ea816b17e6))))) (q (q (q (q (w 0xf9c614800b1092 0x5fc3d389cd020e 0x2cc60187f0803b 0x88c1b1811d0b06) (w 0x5400980110076 0xee4e6800b1092 0x1f5401d876f0f45 0x30a4005884902f2)) (q (w 0x1e9c4e6810707ce 0x1e4200ec01d02fe 0x2b2c16d8b6b1312 0xee00a80130022) (w 0x1b6a00ec01d1965 0x1c94094859d099a 0xe4c1d383a90716 0xc44be80e10dbe))) (q (q (w 0x54008877f0ee6 0x2c424854b0026 0xf4c00e87831966 0x32cc1e4893b07a2) (w 0x7405a801d0f06 0x4c00887dd1966 0x13f433e4047802a 0x186430a859903e2)) (q (w 0xb7c387843d087e 0x7542a8860d0d86 0xc3205ac7450eaa 0x1c9449d80b505ba) (w 0x314432686530e52 0x1dfc3b980310cba 0x4c00a89cb0406 0x2c42487d90022)))) (q (q (q (w 0x1e0c02388591966 0x11e42c86db003a 0x440238331152d 0x5ac5f980150026) (w 0x76659801d0f06 0x114c30380ad0dc1 0x11e60180290ab2 0x2c01d83b31845)) (q (w 0xb6c3c88acb16d6 0xee00a80110026 0xc1c01d8a3314a5 0x72402387f11276) (w 0x1dfc3b98031038e 0x2dac00e8e1716ea 0x212442c86c31596 0x4c008816b0016))) (q (q (w 0x50c33e403b802a 0x2d4c30c84fb087a 0x7ac52582df05ba 0x18344cb8a97066a) (w 0x1dcc018803b1432 0x2164361801d1c2e 0x4c008816b17e6 0x2c424854b002a)) (q (w 0x121a009ccb30023 0x284447b4015808a 0xc60318c0a803b 0x1b6201dc08507fd) (w 0x2d61ad80478e0a 0x236a07cc3631329 0x322083c8e70016 0xc54482f5029e)))))) (q (q (q (q (q (w 0x292c44640c9839a 0x9b4167410d9176 0x1de03b853c823b 0x50e64b83df0869) (w 0x33a20b5c4d50c75 0x1f40094179950a 0x32842fa407d80fe 0x1f203fc3571606)) (q (w 0x152c4fa407b80f6 0x5fe1ef801280fb 0x77a0c3c3df0711 0xfa4009418984fa) (w 0x9441c7418d87d6 0x56e0ad81aa832f 0x6761fa83f30025 0x179409684eb0eb1))) (q (q (w 0x30fa0d1c4cb0966 0x60c1ff41a984b2 0x13120c1c38f0712 0x6ae31e864309b6) (w 0x6b631e850b0c81 0xea03bc62100ed 0x385434c403b8106 0x1a0c00941b98cea)) (q (w 0x27406541bd8d02 0x305a04ec1090216 0x4a065c57d0e02 0xa6c16741098bae) (w 0x422085c4330872 0x35428c41098baa 0x1b0c0dd86188387 0x71651988908377)))) (q (q (q (w 0x72e58986c91125 0x222a0e9c9cf1115 0xfa421b41d58c9a 0x1c1c21c41e38586) (w 0xf436141e9834e 0x7d636280be83db 0x1ea0ffc3eb0869 0x152c48740b18162)) (q (w 0x83e2a588b48403 0x84644385451109 0x84e344868b0025 0x25208ac115116d) (w 0x356401a42158b52 0x34dc0f38300806b 0x2fc20f3c35f01b2 0x46c508421781b2))) (q (q (w 0x249442987df0237 0x10ca10fc8fd1212 0xc9c528422187c2 0x28f4452422385a6) (w 0x89e06c83f8844b 0x245a028c051024d 0x28a2093c90d0b82 0x24e2114c5cb01da)) (q (w 0x5c0a2422b809a 0x6600c8144802f 0x1ea04dc09b00f5 0x33403d41418282) (w 0x33e067807a819b 0x1ea09dc13b00f5 0x34c03d4135826a 0x2b601180ac80f7))))) (q (q (q (q (w 0x4da069c54d01d1 0x1b045dc40e99812 0x4b403884b0826f 0x15142cd8599000a) (w 0x166421f864d000b 0x9a4392877d0e8e 0x156436d84d3106e 0x15142ad86df029e)) (q (w 0xa2c07040718f8a 0x188454c414589fa 0x2f1a119c53b0463 0x234a09bc1cd026e) (w 0x1cc188407180e2 0x11e1a9804680e7 0x28442ac8b4f17d5 0x69c38380f8846b))) (q (q (w 0x8e617486dc846f 0x31aa11fc6c3132e 0x36040844243858e 0x7fa123cccf048b) (w 0x42437a41ff8342 0x69416480688497 0x1c1c65084330862 0xe3436380f0849b)) (q (w 0x21e41a4833304a7 0x193443942559122 0x2bfc363838c84af 0x75412b83330692) (w 0xcb4129425584aa 0x193446f8259868a 0x964472425d83aa 0x25d212cc25d1122)))) (q (q (q (w 0x81e479831d040e 0x9761f183e50025 0x240212fc6c90091 0xe346048051040e) (w 0x347412f80f1066a 0x146448825904aa 0x81e193833f04a5 0x14644880511152)) (q (w 0x23ea129c64d11d9 0x81c64442598c9a 0x30e2103c05103aa 0x2f7212fc2590a86) (w 0x244212fc25f1466 0xc8c12f42618c9a 0x146103805104aa 0x81e65084150a59))) (q (q (w 0x956326865f1939 0x1a5212fc2c91915 0x16f2135c6b7159a 0x9b603f839b02c2) (w 0x14cc138c6fd1a69 0x14ec31486b684ef 0x10213ccd810d0e 0x12213ec25314c6)) (q (w 0x91c024427f8016 0x9fc13e853b0b12 0x9e213ecaeb0c8a 0x42416183e901f2) (w 0x1c1c366864515de 0x7fa07cc1a715d6 0x1e9413cc0131466 0x333c2998c8b0592))))))) (q (q (q (q (q (q (w 0x2bac38380f90afe 0x10d2140c27d04b2 0x1adc1358393054e 0x2bac32286290dbe) (w 0x28cc71d426b8d9a 0x322c164828104d6 0x9f412c80f91b7a 0x3e65758707034e)) (q (w 0x57a135c53b18d5 0x9f664582590a86 0xa0638382cb04d5 0x1e94383827704f1) (w 0x82c0458c9484f3 0x1b2407881eb05b6 0x151413e89d30d86 0xb2464582590dbe))) (q (q (w 0x75402882790556 0x26ec32e86450502 0x3e412b8aeb0806 0x9e6577800b0082) (w 0x82c0f586c901e1 0xb2c0ea8051008a 0x94c5758aef0556 0x3e613c80f904ae)) (q (w 0x9dc0c68a750de9 0x2bbc13c825301f2 0x3e657587070c8a 0x16fc0058a790081) (w 0x3e4129804904f3 0x14ec1228aee84fb 0x2bac32280f904fa 0x1c941bc8cbe81f3)))) (q (q (q (w 0x1b0c2cd8169014a 0x15cc54385e716ee 0x170436f82690a96 0x1974005804102d3) (w 0x3e413082459376 0x33c09140f98092 0x3e4362838c819f 0x1b1402440f98092)) (q (w 0x27a412b4123871a 0x3c42398aeb01be 0x29c4130854b0d8e 0x9f44ff81d484fb) (w 0x9f636380f108e6 0x9f413fc27f0081 0xa261a78bdc84fb 0x185213fc54b04fd))) (q (q (w 0x1032146c6190526 0xf241d48195068e 0x172c37a825500ca 0x9e433786e9014a) (w 0x25fc1468a7713a2 0x11cc36180911366 0x10412282610df6 0x36dc32e8aeb0016)) (q (w 0x9fc13e838d01f2 0x1f646db409195de 0xd7410b40a581f2 0xe245738302832b) (w 0x1b7c0c5839307ea 0x272c644855b0166 0x322c00982590a8a 0x2a6412186b50d0a))))) (q (q (q (q (w 0x36dc322853b0df6 0x124005804101f2 0x2bac04882530c42 0x85e32e81688317) (w 0x1040c582611376 0x1220c5c0490016 0xaac35d4243848a 0x292c0f5866f0412)) (q (w 0xc0c14481c701e2 0x75432286df0726 0x94c29d818b00a2 0x90c13086fb0122) (w 0x11f406c804915d6 0x952048c0f91b6e 0x1974035806d00de 0x46c048825880d7))) (q (q (w 0x2c02089bb04ae 0x1b6052806b0092 0x152c2e580e50ae5 0x71c3648a5280df) (w 0x25f4037825516a6 0x1b7c4e583931912 0x2c02086cd0cba 0x62c02881d5014a)) (q (w 0x1b402480f91b6e 0x2d4c27b867c80db 0x2b40db8b9d0c9a 0x1d1c3a283d9087e) (w 0x156c36182690e4a 0x151436f898b0ab2 0x380c035806d04b2 0x2940c581d500a2)))) (q (q (q (w 0x1a5c024800b0082 0x36dc4dd865d15d6 0x1ae091804181f2 0x7ac54e406d8db6) (w 0x2964fa88b08123 0x41a072ca5b1259 0x71c68140f18b82 0x41e027815881f3)) (q (w 0x14ec380861d0b0e 0x48c5b381f48247 0x1c042c3861d0db2 0x1b645b380be8247) (w 0x41c0acc6c50b0e 0x30dc18141078b0e 0x6c22f80310312 0xb34572418b80b2))) (q (q (w 0x62e29a818b08d2 0x199c3fa80f30fe5 0x1b14018806904e6 0x11fc224801b00b2) (w 0xdac363818b094e 0x14bc29a85870246 0x4a018c04f020e 0x3ce1c483ef07da)) (q (w 0x129a018c1590061 0x1a4c61e863b088e 0x2fc3a68c2d14da 0x48c3628e5d0fe6) (w 0x41c29785350db2 0x8542c386c70062 0x190428584c48063 0xb946a440bf8c7a)))))) (q (q (q (q (q (w 0x104c4814107925a 0x224c083861d0196 0x11c455887b1182 0x161c01880b5165a) (w 0xc430e882c8063 0x1b741c986ce8063 0x249c3298997038e 0x1c144a388ab125a)) (q (w 0xc601880478e02 0x28e205ac1a10285 0xecc5ac40318062 0x3f436189f512c6) (w 0x1ca065c35b1206 0x186c49380738226 0x39c0f580cb0b02 0x21ec36388c10666))) (q (q (w 0xc448c885f0fd6 0x32e1ad88931472 0x32c4968c090a51 0x80460340cb9472) (w 0x7ac03941079622 0x3242039c0e7065a 0x1d3446b818300c2 0x118c042803b0a1e)) (q (w 0x160449f8c3f0952 0x4a030c61d012a 0xe2c6488241027e 0xf2418941238712) (w 0x14dc298874d0246 0x404039892700c2 0x21ec0738107012a 0x246442f87eb009e)))) (q (q (q (w 0xcb40f58a390062 0x239c44986c71182 0x26dc5ee40318196 0xd8404a8c9101b2) (w 0x15a4231874c809f 0x240a030c0d917ba 0x2445ac80611872 0x1634473832d125a)) (q (w 0xc4027820106c2 0x224c36388c11472 0x13e51f80318196 0xc4455822316a9) (w 0x28e402785811126 0x13e00d80be8063 0xf62030cbd111a9 0x1ca43a58717087e))) (q (q (w 0x3f436140738e36 0x32e2e18192817f 0x171c0a2828b1989 0x25c01841018d3e) (w 0x79c0258440812f 0x29d40d7404b8c3e 0x12c4e780611242 0x324449688f5012e)) (q (w 0x31a2025c00b0062 0x5040eb8dc703ca 0x2f5c5be856908be 0xb0445589e30792) (w 0x39c19789e711aa 0x187c46080e910f6 0x1c0c4738919125a 0x16a400580310b02))))) (q (q (q (q (w 0x16c402586c71922 0xb044a9404b812a 0x194c01889e711aa 0x246449688c111ce) (w 0x1a6204bc92710f6 0x3872080c5e50202 0x25c1368061024a 0x16bc01880350d8e)) (q (w 0x25449685a91922 0x6a201ac00b0096 0x188c0268053010a 0x23d4291810080a7) (w 0xc4101882300a6 0xb144738919124e 0x165c08f894511ce 0x16a4648825b0d8e))) (q (q (w 0x22ac2c2892d0ca6 0xc404a803503ce 0xd6005804b124e 0x12e03380630b75) (w 0x1aa029c6c510bd 0x17bc6c040618c56 0x25e03586e080c7 0x2fda080c1e30211)) (q (w 0x31c42c7406180c2 0x31a44f4846f1c8e 0x48e23980e70652 0x23d2083c6c7020d) (w 0x2c4436380e914f2 0xd448780310c3e 0x46a01ac035020e 0x24b43f5885f01fe)))) (q (q (q (w 0xd404a890f1206 0x20b401a8095020e 0x322a04ac5a9006b 0x1b0c16d88d50582) (w 0x1b1c46080350062 0x80451a80950402 0x23d204ac0950d8e 0x39449340e99b8a)) (q (w 0xd401880e901be 0x25407e86c71182 0xd7c02386d8812b 0x25431185871156) (w 0x24b44e580350062 0xd404a813d11ce 0x197439640318062 0xd636f86db0752))) (q (q (w 0x7a2023c3571355 0x342f3409586b2 0x37e26c8640801b 0x39610581eb1065) (w 0x20ca074c4d90c75 0x1b2407241078d92 0x41a047c08f0116 0x14c42b808f066a)) (q (w 0x774645408f90be 0x1b2442f40e58112 0x214c5d9885a820f 0x4c2738270824b) (w 0x14e438381e307d6 0x254650885f027b 0x69c09282cb046e 0xcc441788271076)))))))) (q (q (q (q (q (q (w 0x41c419832b066e 0x3834191808f1056 0x50e5d98852824b 0x494045808d13e5) (w 0x2b12045c1071066 0x212c184862113d6 0x2ecc5bb86c310a6 0x41c419808f1056)) (q (w 0x209c42d834d0a96 0x1a2046c11f0116 0x4942074135826a 0x209c11b8142824b) (w 0x49441d885b0116 0x234706808f1056 0x23636686ca8117 0x49441d83e1020e))) (q (q (w 0x20ca045c08b0792 0x20dc2a5810713ea 0x7fa045c08b023e 0xb2c342801300b2) (w 0x14ec54c816f0502 0x14c42b408f8c42 0x3cc0c140538116 0x1a2045c0810106)) (q (w 0x92409d81310972 0x1b7c469410784a2 0x49616e8418823f 0x318465084630ad1) (w 0x71209dc58301b2 0x8442ad4143805a 0x14436d4145910a 0x6240a289551122)))) (q (q (q (w 0x4ec1ac82fd1be2 0x334059802d0286 0x1460a1835905fe 0x22143dc811b110d) (w 0x27d4440414380a6 0x223402083831762 0x3fc0a189a70db6 0x14409d802d10fe)) (q (w 0x42a028c02d1122 0x4046de410b8096 0x22fa080c6ff034e 0x28cc45f4143934e) (w 0x5660288335028b 0xbfc0598e550ab5 0x56463083351166 0x442028c05106b2))) (q (q (w 0x22cc3e080ff0236 0xe4c45f8c6100a6 0x3252088c8bf0dbe 0x566029899317f2) (w 0x1c64648071118d 0x42a0c4c3b30441 0x27d408f410b8016 0x4040c4810b0726)) (q (w 0xb41ac81a70dfe 0x406005813b007a 0x42e08f86df0d5d 0x56208fc2db03d9) (w 0x2c6436f86db0cb2 0x49c00582e50806 0xa5c08e41598016 0x23e45db8904823b))))) (q (q (q (q (w 0x474217818f0bce 0x26241f081290712 0x47c0ac80710766 0x329a08fc00b043e) (w 0xb2400c8017019a 0x6240aa8431033e 0xd641d9898907c2 0x46a0aac6fd0016)) (q (w 0x179c47c89050fae 0x1bd42df80710d5e 0x67c16180130d0a 0x1bf42198431031e) (w 0x3fc005810b0726 0x156c58c415980a6 0x1cf43a780c70bce 0x6260298e0301c2))) (q (q (w 0x62402a814d0019 0x3ac0f880e10f12 0x2c3c1878b650302 0x1a5c01e848105b6) (w 0x156701805309d2 0x232446585c100e1 0xfa41f5801300aa 0x55408581590792)) (q (w 0xb942018101023e 0x2c016835901fe 0x144088808d0276 0x190c28481aa80a3) (w 0x1c66b388d080ab 0x1ac0e080df009d 0x2372046c6db0c8a 0x14c4a040df81e2)))) (q (q (q (w 0x3c6029883481c3 0x1c9a080c0530e49 0x14c394410b80a6 0x15e02980568223) (w 0x1c6a08fc0530e59 0x14c395413b80a6 0x14c39a414d9c06 0x14c49e41599c06)) (q (w 0x380c38741899c06 0x63e70187168317 0x220c9ce030e25 0x380c59f40099c06) (w 0x6ae02986d28353 0x5da0e2c0531749 0x380c5f741779c06 0x14c0e741d580a6))) (q (q (w 0x380c2a841cf9c06 0x1d6029807483af 0xeba0eec0531929 0x380c6f141e380a6) (w 0x7c67018a0283cf 0x2e9a032c05300c9 0x14c06941f580a6 0x8060298cae81a7)) (q (w 0x5670180530029 0x826701805317d1 0x2b670180530159 0x46a064c0530191) (w 0x380c11a411b80a6 0x14c039420b80a6 0x14c59140739c06 0x48e02981228423)))))) (q (w 0x49201ac0530069 0xccc18940539c06 0x2744475412581ce 0x87e6f8863c842b) (w 0x15d2110c6c50061 0x2238dd2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,449219581772658368276835742474102397698069),(4,1842008533760098308),(5,2089179),(6,12396716474022498992160),(7,5704704019),(8,140201558392990),(9,13825851550),(10,2271867583673276902892168712273945),(11,981874339568910491),(12,981891931754954907),(14,119860995244052),(15,292766964886396967),(16,145140366901257),(20,1024077),(21,252231819058225183),(22,905329640121639065),(23,1071986469458518211),(24,2081017),(25,213310087954441),(26,1824026572924223492),(27,64080152809053744592830486),(28,6510256207),(29,1144028117692047542),(30,14631469139),(31,119860190216277),(32,128651250049133),(33,954869236425367636),(35,869297544567791780),(36,17047568493),(37,14631469229),(39,8707921668563799457955),(40,7416460412427028340857),(41,1787965339641208836),(42,8781708647608356454570),(43,1842014031989407748),(44,1941693),(45,6862873376651932524582),(46,745522),(47,1486237360290619461),(48,68726657867829),(49,77077913394049359975817391),(50,23576045938027306682605586),(52,13691617436),(53,15704498285),(54,1917053),(55,6107160601),(56,1116994974384062515),(57,123876407687812379222361806853850055983108),(58,307032101584111000490510352388),(59,41210956427756803060080150397653926052),(60,815244452293714068),(61,959373385405841557),(62,6107390007),(63,959378883769442473),(67,869299743591006356),(68,959366237774971033),(69,9371810783939551117471),(70,119857841725565),(71,77380661380305077797396649),(72,292766415130648617),(73,101167217483883),(74,72846082535912671397937305),(75,15704498236),(76,1071986469458370723),(77,13020446739),(78,683368291194011359987143745544),(82,900819986535743547),(83,10404224894390134603803),(84,9150269673678358126647),(85,534850852614991881575043637396),(86,22972025817643301749407765),(87,8781505959233354866731),(88,873787398487720084),(90,77379554409009875885883551),(92,9408924974309583626430),(93,9445818464107142906029),(94,9445809449759787311264),(95,1736754),(97,17113776182),(98,46734747541533),(99,10182836931263069331474),(100,1703910590519628748094148406607876),(101,53332421386271),(102,873797844385079445),(103,534854479429344209761427701896),(104,8560194548499634413653),(105,36573068554175277074538500),(110,8855256909476933795897),(111,123158187991104),(112,23576488700422420563116036),(114,1013427026294808729),(116,130857723322573),(119,7583686694),(120,23576488637372025779929092),(121,927844889882189994),(123,864793395250831414),(124,869298094457921573),(125,100066162573463),(126,1736787),(128,1747438439814627332),(130,64079931448118263008444472),(131,8670884048183659585691),(132,140202833862830),(133,1769956437951479812),(134,1080963977402253422),(135,123159933714605),(136,1783467236833591300),(137,7583752239),(138,123157516902454),(139,12175328522440708546626),(140,128657088217148),(141,562999986904825860),(142,131953275003048),(143,1823999633479925764),(144,140202363011126),(145,3578997143312577798148),(146,279253416218509337),(147,123159933059167),(149,17113497654),(153,869297544567824553),(154,7527145383217088184475),(155,46733002711075),(157,1805985234970443780),(158,5172611204039752899091906241626272),(160,986394983572717723),(161,12214738998),(162,12685066294),(163,633893310382795284248077254808),(166,220457316237342),(168,7084306412612870471737),(170,77077913200373682459181209),(172,217708537167902),(173,8264970106869923430552),(175,46734747344921),(180,4612176964119192764420),(181,1071986469458550989),(183,8892402623947866644649),(185,283757564930498568),(186,499757),(187,1765463286167887918),(188,17047388360),(191,927847638929727662),(192,53331817324575),(193,76773873942032803559751850),(194,8855301938876339044460),(195,869298094726267039),(196,215509513912350),(197,1751936541212688388),(198,140201558548671),(199,1787965338231652356),(200,499930348655099951),(201,1769950939722170372),(202,4543794605697329718690700487499912),(203,1058449279075770522),(206,140201558532283),(209,144295842370659015218985270439898530406418),(212,1751946989861617668),(213,2619644842743326457860),(214,129758144356522),(215,1085498367852109997),(220,7584186447),(221,5503500323),(222,132507192090782),(225,7969822201690302128264),(226,1747465382480273412),(229,810740300024061992),(231,2804202359321729925138),(233,128654135762984),(234,1582216135920143914511386395426820),(235,1787979085415464964),(238,269893900516243570783747801092),(239,94569275629730),(240,584364524697841972512619298978),(241,188186231035255650212670308356),(243,14351949731602201067524),(244,72846082535912671599263897),(246,14631469106),(248,213860581916676),(249,10846928735012546469922),(250,23576488731956965481529348),(253,62129588273231),(254,95668787273890),(255,77380661308229890700869791),(256,188182603630526434778720468996),(259,5192893617573557244447463067590837),(260,25692219515670119061798916),(261,3136315816840079360004),(263,119858981920822),(264,188186230407953749620159610884),(265,140203773485214),(266,981894676238516306),(267,563009883315331076),(270,65289669010055928265121957),(271,1071986469458215077),(272,249),(273,5503500343),(274,1080962874132283447),(275,959367338091905177),(276,50033483767839),(277,65289410674559257953902742),(280,77380661380295731948413097),(281,77380661380305077797249193),(283,8892344059559786389657),(284,563009330606399525),(285,1182062007975449688065839053446145451065827346),(286,15052921508301967499330),(287,563012083076710453),(291,631422266524052353074612150425),(293,9445881514501254660270),(294,72846082585455016682127541),(302,113262651236535),(303,1085491219550183601),(305,562985691307679776),(309,77380144848953015792959657),(312,77077913394040013053239472),(315,77077913394049358902075568),(320,8892393616748611903657),(323,7584186415),(324,959370087005331609),(326,573487),(327,6044420522708016954428408249745443),(337,130304276013204),(344,66524413354025),(348,11216124826914795126824),(359,1080961229026328744),(377,1058448727910678691),(402,130857655681149),(412,35738087759913),(434,32439284342809),(462,5172611207364409583493829144961186),(465,2398355983549021437997),(475,633902378027445689815859151030),(492,85232627959588627222331413),(509,13503521123393008615470),(546,139654083879021),(557,11953868503918762827842),(573,53332622811205),(589,614076294640320205283031974036),(601,6510092319),(640,8560262141533687939208),(653,1148521271623278765),(655,1116998272919437369),(658,1076469725167837367),(659,12396716465226540220488),(660,17047617661),(694,30790016974889),(709,1071985916682657967),(722,83419017873729301931819029),(760,292766415130648598),(764,72846451614928575923609761),(766,6107357237),(768,7527113854721228750996),(776,884741),(839,7181082669),(884,45084674809879),(911,72846082535912671397879968),(920,1058450378654703789),(925,72844901930781155104465056),(928,3252501),(930,3187055),(931,3186971),(934,112162871140533),(942,3252519),(943,12212032834112997130280),(945,2080876),(951,53332421304345),(952,9408924974860211888323),(955,3252549),(958,3187019),(969,5503377443),(985,102266796671058),(987,292768064398008357),(993,292764765796057135),(995,1153061707239112742),(1004,8389140509),(1008,7248125993),(1014,50033483571225),(1015,140200617967670),(1021,828761848514101396),(1022,37386952531989),(1031,8265123248502197551300),(1032,981884784526180375),(1046,2081008),(1048,815246101829664925),(1060,981897980142665818),(1062,932356736383549611),(1064,11073986673),(1073,756688308402659385),(1177,864791195288543289),(1178,1116998272918429749),(1188,869299194237984922),(1190,1351788),(1197,1071985916615409820),(1198,132507057873052),(1200,279253966913945625),(1209,4464404833902042333206),(1210,5704851492),(1212,6510305350),(1213,6107602949),(1214,745551),(1215,671823),(1216,98959805005829),(1217,5),(1220,1148524020402397338),(1221,8389140539),(1223,77380144857966263972520112),(1227,8389533732),(1231,1736709),(1232,98967321804837),(1234,100063678734341),(1235,1024113),(1241,901193),(1244,8670888555083097137327),(1246,6510305312),(1247,77380144799411770624311449),(1251,954873084245803060),(1253,8389140533),(1255,1024107),(1256,6308905033),(1257,46734747541529),(1260,1941540),(1261,544971292999589924),(1271,7584178244),(1274,5503410231),(1282,4899495944),(1288,696340),(1290,696370),(1295,6510305360),(1296,696388),(1297,5704925257),(1299,51682549882905),(1300,6308929558),(1301,53332622712857),(1302,3136198723250170437657),(1303,9150395774467387613225),(1305,1548413),(1307,15101288620),(1310,5503377461),(1312,292768064599400474),(1313,7382425635),(1317,7382425641),(1319,7248191529),(1321,614082641869839596455638401188),(1326,8389091381),(1327,1941629),(1329,6107603017),(1331,53331481862169),(1334,1062978717293699247),(1335,6510305302),(1336,6510305353),(1337,45084070862875),(1338,1957961),(1339,5503524886),(1341,53331683188761),(1344,68727060734025),(1345,99517682000020),(1346,139652205445189),(1349,508966136890007593),(1352,5503410229),(1354,102266796671027),(1358,292766415130648614),(1362,3468240117675648557078),(1363,68725987065885),(1370,1080980467190964308),(1371,34088551882777),(1373,16107864148),(1375,123156108107928),(1380,1058450378654703779),(1384,8389042205),(1386,855786745685713044),(1392,131955623436372),(1400,106115221594269),(1404,1085498367852232860),(1405,8892402629444485013660),(1408,819747501359702073),(1409,959372835851509917),(1412,1071985916682657955),(1413,4611978784842518552624),(1415,279255616248537126),(1417,819754099503210553),(1422,35738087776281),(1423,5704925261),(1424,864791192402313269),(1432,4464621008333893500969),(1438,6107455538),(1440,46734814511125),(1445,846777897163325477),(1449,30789480030244),(1452,16711630906),(1454,130304745865397),(1456,6308454419),(1462,1144030865799708766),(1464,123159329726664),(1465,8389042221),(1466,8388976681),(1471,130857723322443),(1473,7181099055),(1474,5704687645),(1476,1085496716369977517),(1477,6308929606),(1478,68727060521013),(1480,53332622712861),(1488,8389091357),(1495,62129588052009),(1499,51683154108442),(1507,5503361059),(1509,1148521271623344298),(1511,7583735853),(1518,959370087072440473),(1520,8389140525),(1530,864788446912536744),(1531,68726724976693),(1535,292768064398032925),(1537,6107602964),(1538,869299194237984938),(1544,900819987341131830),(1550,696397),(1557,5503410211),(1572,14462751801482010001480),(1574,14646948997100780822546),(1576,490928097672495149),(1581,139650862653493),(1584,959372836119945369),(1588,252231819259592726),(1591,6862999526923884249145),(1592,53331615997977),(1598,119860459299015),(1600,901187),(1605,15101239468),(1611,112163139592379),(1612,846777897163497635),(1613,1085497818096607445),(1615,864791194214801465),(1616,112163139592373),(1627,869298094726373530),(1635,6936804533563641110676),(1648,14228095059),(1652,17047388228),(1662,72846562344924367744917689),(1665,869298094457921700),(1666,918840439138066596),(1675,72846562344933714600403120),(1678,16108044397),(1679,1148531167496462499),(1691,846776247090618516),(1693,1144014372990820409),(1701,918837140468826260),(1709,13422788679),(1712,918840439406518426),(1719,105565599989885),(1726,873798943896707223),(1728,9408924974858399916207),(1731,869298094726373546),(1738,633893007081312119729128022171),(1739,1008911882130530400),(1740,9150449853955189309560),(1747,1144019870548959289),(1750,103366241058837),(1757,959372836052836505),(1767,8892344075503443386521),(1772,4563836963),(1773,8389304349),(1784,11476992165),(1788,139650863153277),(1791,684615319591567425),(1808,16644939896),(1809,8892389092256921264297),(1821,77379554359467530467483801),(1829,1024045),(1830,409619),(1838,2081002),(1839,1058449279075852442)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2460678 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb6c454898911a5 0x28bc45e423585a6 0x242a120cb13111e 0x245449585c10016) (w 0x91603886c28487 0x79407082f30135 0x228c19588b884a7 0x7640234255923a)) (q (w 0x95e1ae8cc6808f 0x88a087c067021d 0x1d740f942598d82 0x13c0f041f382b2) (w 0x13e03382c90492 0x14cc29c80b50025 0x269c48640b59a2e 0x96e2c5824a83c3))) (q (q (w 0x986231852b0955 0x8b61168275045d 0x8b40fb8d7d019d 0x984034850108be) (w 0x8aa067c04d06aa 0x137c25540f581ea 0x7e4116806908c6 0x1341aa80cf0026)) (q (w 0x7de29884a8819f 0x1341ae81c30329 0x2ae1b180aa832b 0x70e31085370955) (w 0xb6430680090479 0x35c055400985ae 0x35e59e81f48157 0x7f20facb830355)))) (q (q (q (w 0x8d436141bf837e 0x18f45fa86ba83f3 0x31443db860a83fb 0x8b61658e3a8457) (w 0x14e4299825d0499 0x9dc009422f8696 0x322c30282c90342 0x14ec2bd8d810212)) (q (w 0x105402c8270846b 0x8f61f483eb0026 0x542126c1eb12e5 0x83c608415190c6) (w 0xa3400a42618016 0x1bc13085c908e6 0x22d407f85950bc6 0x22c434b82210016))) (q (q (w 0x15fc08a8c10802b 0x2c107801510ce 0x9b610b86da802b 0x22dc3e08271917e) (w 0x22d400a857b04e7 0x50c45d40158016 0xa340f94015802a 0x11cc0dd81438c32)) (q (w 0x219c45a806f12fa 0x54458800b041e 0x9cc45a40158af6 0x98200ac0150016) (w 0x542bf8583022a 0x4560b486da802b 0x1b0a0b4c6c9121d 0x227a0f9c45300a6))))) (q (q (q (q (w 0x71c0f9855d1b5a 0xea408883a50726 0x155401e87d304ca 0x7c410a41f38052) (w 0x221c15c80770ece 0x6cc102801f0556 0xe8c20581c703ca 0x1a5c3e989db153a)) (q (w 0xf2c16d83310806 0x242c1ca82e5116a 0x1de46481690442 0x22d42f8856b1521) (w 0x884485833d0d92 0xdd403b890f1192 0x145c0fd40779212 0x4bc3a5813b029a))) (q (q (w 0x59c04f82850476 0x1f4c1be8a41036a 0x1dc20583a313b6 0x103416a82f70296) (w 0xe54110890b067a 0x27e090890e80ef 0x78a03bc0770796 0x3ac0d5412f829e)) (q (w 0x1b7c1788a1081d7 0x53616581e88297 0x59e30582ef0db9 0x2ac067819f01e9) (w 0xcac04f40ab8b06 0x33e110890b113e 0xb407ac5830329 0x21bc19b809e832b)))) (q (q (q (w 0x88448581950367 0xe4c69b41b5819e 0x1aea0f1c0d90dba 0x1bf433f863b16e2) (w 0x78c0208645121e 0x21bc4d389090596 0x22d4198833711b6 0x33c48581b502d2)) (q (w 0x2d2c5a040418442 0x6d62ac855f0166 0x115c475802d0365 0xc8c36f8393036a) (w 0x10447b890b019e 0x320d9c8db0442 0x6d402b84570f1e 0xc8c1c983a9080e))) (q (q (w 0x1b6c329865d0dbe 0x33c3e981b317c2 0x106482804111ee 0x242c4438335013d) (w 0x23aa020c0410442 0xcc446d80511502 0x22d419b886f019e 0x6ce110890b02d2)) (q (w 0x1c7c650813d121d 0x6cc48482370596 0x236c4378887034e 0x22d41988337066a) (w 0xc8c110890b02d2 0x221a09ec041019e 0xcdc19a886f01ca 0x88448586c9116a)))))) (q (q (q (q (q (w 0x10409e88f7121e 0x6fc1904041819e 0x10bc0ad817b0102 0x42a040c34b04ba) (w 0x191468b40cf8cba 0xe4c65086dd0a72 0xb2c1ab8430827b 0x345c09e8b5c82b7)) (q (w 0x243c1ab82cb0cfe 0x5ee48681e11212 0x4f4299818d02b5 0x2434036867f02f6) (w 0x2424383890f0596 0x2c3c464417b83c2 0x2a920d9c3c907c2 0x2540dac86f1022))) (q (q (w 0x42434382c3027a 0x7ac0d987c70b7e 0x1b2445a817b110e 0x1c1c4868041121e) (w 0x22d204ac1e11212 0x424487413d836a 0x227c52e890c82f7 0x6ce1f088c9012a)) (q (w 0x243a0bfc3dd02fd 0x13840b541b38366 0x12d4426813482d7 0x93c12481070026) (w 0x41e36f890c8027 0x4c31d41358726 0x6fe52f890c836b 0x2b2431d80130715)))) (q (q (q (w 0x232409a81bf0712 0x227c48681b314ba 0x4d6486806d012a 0x1b0451641b394ea) (w 0x221c19f886f13a6 0x6fe47b82211216 0x14ec2c48247121d 0x1aa0f1c1b311d6)) (q (w 0x322c1da86db009e 0x297446481e3037e 0x23ac1408095113e 0x243452f890d0366) (w 0xa1c3af805e809f 0x27bc316869b0372 0x17e5e78baf0c8e 0x11dc1698e4d01c1))) (q (q (w 0x84c45a81651902 0x185402f89070d92 0x227c20187d30c2e 0x243c09a866f012a) (w 0x243a027c04f1212 0x262c486405f8dda 0xfcc464804f11b6 0x2ba04ac90f02f6)) (q (w 0x2a74585837d03ca 0x2422057c2db0732 0xf2c057413583c2 0x285416e80ea815f) (w 0x1f4c5c58a2901da 0x22d408482830b7e 0x1d3428d40eb8d92 0x42446485b31916))))) (q (q (q (q (w 0x243405780eb11ee 0xcc4084809500be 0x13c46d86c9116a 0x243204ac2211216) (w 0x3ae02788db1396 0x2564878095113e 0x2432076c9cb11b5 0xa8c35d410980da)) (q (w 0xe9444f80d91506 0x1bd40be86df028e 0x1bec302804f11b6 0x19fc0364147812a) (w 0x14ec2bd8c8b028e 0x784484890f121a 0x262c464414791ee 0x5f6115810082f7))) (q (q (w 0x42022c0450139 0x34c1fa83f309d2 0x19bc30c82230dea 0x1b2445a89b308e6) (w 0x25402788db0fa6 0x51c475890f0df6 0x236c0bd82211216 0x4609a890d009e)) (q (w 0x14ec2ff821d03bd 0xdcc10c826a81a7 0xc0c04680d3137e 0x2cc1c9864505fe) (w 0x284436f86db089a 0x155404a804b1442 0x8840278011060e 0x12e487890d0df6)))) (q (q (q (w 0x13e53b84730dd1 0x12c47580110a86 0x27c48480eb113e 0x12e3fe855c8023) (w 0x243436d86530021 0x22d41b288868023 0xd641a5835710de 0xe6444f82fd11b6)) (q (w 0x243436e8bf70726 0x1312046c6451192 0x23431d850909b2 0x6c58480550382) (w 0x2e34484405580be 0x1dc46d80b9121a 0x2c7405c88da80bf 0x2240e2886f1212))) (q (q (w 0x1b0c44381f103b2 0x17c16d82b1113e 0x1540d887d31192 0x22d4110890b121a) (w 0x214412940558d92 0x32040b2890908ee 0x84c33f86170c2a 0x22d402a8b090cde)) (q (w 0x243400d87d30d92 0x1a24192401b921e 0x243c00d82511a3e 0x20440ec808880ab) (w 0xb6c158830f110e 0x297444f86c9116a 0x6c1e480551192 0x104110890b121e))))))) (q (q (q (q (q (q (w 0x18ac084401b921a 0x21240988af880ab 0x30144a4824f0026 0x154483817f1592) (w 0xd5c0ef405f8766 0x1de1d9830305fe 0x256c4ae816b0739 0x19fc1df8ca1077a)) (q (w 0x7ac0ad88868113 0x20444b083110792 0x6c0448c6110de 0x24340208055120e) (w 0x5a445a88c905b6 0x7b40f089090dfa 0x5a445a88c905b6 0x33f417f4089921e))) (q (q (w 0x12fc009807b1292 0xecc31d863d09fe 0x257406d80768027 0x22402f81af0026) (w 0x4e02a89070036 0x5542df8a2710dd 0x4c0ad80b9007a 0x243c33f86fd07c2)) (q (w 0x5a445a8055120e 0x4e09a80890766 0x227c36182d30241 0xcc0b940558026) (w 0x7ac0f780e103e2 0x4f455b8c710246 0x4448287d310de 0xce2a7854d060e)))) (q (q (q (w 0x171c2b580e118d1 0x17e2a7854d0b8a 0xeac01584d10421 0x1b6c36f85e70bca) (w 0x2b4402f803301fe 0x1f4c09582d300aa 0x4c44f8403120a 0x243448780110082)) (q (w 0xae16c818e8027 0x2be2019c01301d9 0xcc486405589b2 0x6e00d81088067) (w 0xfea02fc0d91a6d 0x342778483051a 0x66c515809d0bda 0x1d143c7805f10de))) (q (q (w 0x44408080570e82 0x2f8432e83930752 0x269c4e786db0dbe 0x241400988db0fa6) (w 0x1554019889f0022 0x149a044c90d0082 0x13bc3a0878f008a 0x299c2f6811100ae)) (q (w 0x66c13189a71456 0xcc2aa87d30752 0x24140208089110e 0x4c46d890d0022) (w 0x106486886f0dbe 0xe4c181810f03bd 0x22402080d9020e 0xcc44f80110036))))) (q (q (q (q (w 0x84204820c8037 0x156a010c975001a 0x19740d486c3015a 0x31c50840418db6) (w 0x40422980410006 0xea432e81110e82 0x236c36d83a70fa6 0x157a001c0ff0026)) (q (w 0x1d0400185590b4a 0xea436d865d0222 0x4c46d87d3074e 0x183a001c0ff11ee) (w 0x1d0c09d826504d2 0x15642af8549018e 0x155c61581e68083 0x5d403a8101003a))) (q (q (w 0x3fc3e9804108a6 0x6c47b80330006 0x760a7801c8007 0x74001803d163d) (w 0x482001c01b11ee 0x4c46d890f0662 0x156200ec2211216 0x31440cc80338412)) (q (w 0x197c4864041881a 0x114c0c98176808b 0x6645c885590bda 0x1041e880450066) (w 0x1b2445a800f05ba 0xc48787d30d86 0x241400988db11ee 0xf400e801b0022)))) (q (q (q (w 0x1974486401d8036 0x74371890c807b 0x7cc4ba40038006 0x1b243c788b5001a) (w 0x1b7c36d803d00ae 0x24343ec8263134e 0x66c1a3890f0fa6 0x4c46d800310de)) (q (w 0x8844858011120a 0x442001c01b11ee 0x42c624400d989a 0x4e6f88bca8023) (w 0x18f40c1850b01e5 0x24aa00dca6d0c82 0x2d64468401d8062 0xf607d80b08063))) (q (q (w 0x3a2020c54b0b31 0x68a022c80f09ce 0x2c0014089887e 0x2561c980f8811b) (w 0x276110805f14a5 0x96a04fc3070185 0x6d431e40ad8df6 0xc5db8900818f)) (q (w 0x90c2cc40d38016 0x88400580030a96 0x3ae2e08d9681d3 0xb0c21a805900c5) (w 0x19fc12580b90bf2 0x17f445340638df6 0x8b42c940ed8442 0x694302823d1916)))))) (q (q (q (q (q (w 0xb2c13b895d0cca 0x14cc37d86f1011e 0x23e1108063031a 0x2bc46458a95017d) (w 0x1af405d895d0836 0xf8436486290d6a 0x634299867f0df6 0x2ee110808f00c6)) (q (w 0xbfc0e389d919f9 0x156c05987b3010e 0x21e1e48b01020a 0x257205fc2210489) (w 0x1ecc0438207077e 0xf8436480fd017e 0x2ec6e7808f0a66 0x18c33f86f1031a))) (q (q (w 0x326c11a40638df6 0x18e37d80bb00c6 0x19fc00580550b75 0xdc08d803e80ab) (w 0x86c03c80ff1306 0x7f407180fb0c42 0x18dc05886bb0d6a 0x20c0058003097e)) (q (w 0xe3c0cb8161010a 0x322c02a815702c6 0x1b241db867f035e 0x14cc2ea86fb00c6) (w 0xfe16980d6806f 0x260c01f8b21117d 0xfe110851f138e 0x164c01f8d371061)))) (q (q (q (w 0xfe110816302c2 0xfc4df84790079 0xdc31d85130c8a 0x55c0b18605032e) (w 0x322c02a816102ba 0x13a4041800b0006 0x17541db81af0a66 0x19fc03186c90df6)) (q (w 0xf64e880a4806f 0xb6c1858a771189 0x3c201fc6c300b6 0x17241718143140a) (w 0x5b408186191856 0x11cc01e805d14ee 0x22b443388b1081a 0xfc3e088af01ee))) (q (q (w 0x2a4471403f8a96 0xfc1108c9f117a 0x156038805c807f 0x16e110800b0006) (w 0xcc4038c07d1185 0x16e005800300b6 0x24cc08d80e51165 0x16c45f88bd0f82)) (q (w 0xc01f80ff0a3e 0x19202dc2210016 0x5b417185c9003e 0x17401e8a770c32) (w 0x22b4458840d08e6 0x3fc45780f7041e 0x294462401f807e 0x7c2a5803d809e))))) (q (q (q (q (w 0x7e005800300b6 0x22bc01fc98b1159 0xc2a589f5117e 0xf2401b819d0016) (w 0x93202dc6c900c6 0x188423a88810dd2 0x197408086b50316 0xb7c36d8be10c8a)) (q (w 0x152c3ec86c305ba 0x1f1446988ad1186 0x14ec005800300b6 0xf2401b819d003e) (w 0x19fc36486fb00c6 0xc01b819d00aa 0x8841e486c90016 0x19f401a879e806f))) (q (q (w 0x292c5ba861909f6 0x14ec118888103d6 0x2bc3e2854b007a 0x2c00186970662) (w 0xf637d824b0506 0x19fc01b80ad007d 0x2b4315803d0d92 0xf633f86c9006e)) (q (w 0xf2c00f82331b31 0x2b412588bd11a2 0x1b2437d8063006e 0xf401fc2210cfe) (w 0x14ec1188890807b 0xf2c198801f0122 0xfc01e88d3117e 0x18c01b80ad0496)))) (q (q (q (w 0x7e33f86c90df6 0x7c461807d115d 0x1b240318037015a 0x7e33f800b0006) (w 0xde00580710005 0x1fba01ec28d0cf9 0x29cc36f4037806e 0x7e445f403f8b36)) (q (w 0xc2cd8129007e 0xc2e086c90016 0x2c001854b0016 0x1b7c32e81dc807f) (w 0x1b6c55382d300ab 0x22b42a585c10d86 0xc01f87c511a6 0xde01b86c90016))) (q (q (w 0xdc45b807d1195 0x7c00580030d92 0x31c0a9895c806f 0xf84584898900ee) (w 0x228201fc67f035e 0x22dc2a5803f147a 0x2c00188dd0d92 0x9c202dc037003e)) (q (w 0x152c4d286c305a6 0x152031c00b0006 0x1ef402ac6db154e 0x2e42df80631152) (w 0xdd436483e1007e 0x15201fc05b006e 0xdd447287c901be 0x16c01f801f006e)))))))) (q (q (q (q (q (q (q (w 0x13ec0c8867c806f 0x75c0f78a430c32 0x40408886c30e8a 0x1b6c1d683ab0cba) (w 0x22bc49a82d30dbe 0x8843e4800b0006 0xfc47280370d92 0x3a201bc62b0d2e)) (q (w 0x19fc00f803f96fe 0xdc4948a5f006e 0x88471040378442 0x16e4bc891680ab) (w 0x29bc23d830902f9 0x11d40db82df0316 0xcc4111860b0d86 0x49c45f86090a96))) (q (q (w 0x1b2436d87e7122e 0x191401b800b0006 0x15400f895d0292 0x224419c88a880ab) (w 0x18e2018d6f11a6 0x28ac43c898b10d1 0x186427d867c80cb 0x1f0c0eb81ef1486)) (q (w 0x87c04e40718d86 0x3ac03240798512 0xc0a032c4031b2e 0x26403d849b0026) (w 0x1b7c1c9807900ca 0x884201800b0006 0x28c26481d48027 0x6642cc859b08ea)))) (q (q (q (w 0x29bc25985e5068a 0x179c2a5897912fe 0x4c48b81271122 0x4e4c1800b0006) (w 0xf623a803d1901 0x1962a58b610b35 0x73c4e8845b0c19 0x1e608887770a96)) (q (w 0x2e4403c847512f1 0x1f8c032802917c2 0x24a4121888f0442 0xc2aa8013122a) (w 0x9b2009c2210016 0x1962e08a2b0f6a 0x4b401e84b10b39 0x1d1c3be87450136))) (q (q (w 0x4044bf806f0132 0xea41d388cb0cba 0x152c36f898b0db6 0x18ac03287d710e2) (w 0x245c0938dfe80cb 0x289c45f406580ca 0x152c093809f10f2 0xc4a03cc00b0006)) (q (w 0x20e0d580e107a2 0xdc02a869700c9 0x2c001867f003e 0x16e6ad805a810b) (w 0x65402f83930dbe 0x15433f8013010a 0x2c001801f006e 0x2284538889a8027))))) (q (q (q (q (w 0x7da02fc05b1396 0x70a042c4c518fa 0x18ec310808509ae 0x19fc02f804d0b06) (w 0xc00f803700aa 0x1a5c03280130016 0x7c01b80550cfe 0x228202fc00b0006)) (q (w 0x19636d89cb042e 0x166c30681990111 0x26842f3854b0b32 0x26c0328917024e) (w 0x18c4c183750132 0x17c00580030c56 0x7c01b867f0026 0x14c038401380aa))) (q (q (w 0x44402280150662 0xd432e86c90f3e 0xea41d389830db6 0x2c001862b0dbe) (w 0x540938040802b 0x12b401f800b0006 0x4c21d87710c76 0x7c01b867f0d2e)) (q (w 0x5c4053401380aa 0x2dfc00ac5990b3a 0x197408086c30e8e 0x260c4c586db01fa) (w 0x10636f83a70752 0x2d841a2847503a9 0x25e44be8c1d1722 0x240406988910196)))) (q (q (q (w 0x260c0208917024e 0xfe01f800b0006 0x52020c01114f5 0x25fc3a3877d0962) (w 0xe9c22984590202 0x288436183990752 0x9b447c40458dbe 0x1340684045808a)) (q (w 0x240402d80790c42 0xc4cf8045122e 0x4c01f80fd0016 0x19fc00f803700aa) (w 0x4e00e800b8c56 0x1b2a00fc2210c51 0x88449440378442 0x116110870a807f))) (q (q (w 0x22f2026c2211245 0x88444740558442 0x17e1108a5280b7 0x147a031c2210481) (w 0x88412a40658442 0x1e651b800280e3 0x21603286c91b4d 0x16a043c5a70005)) (q (w 0x34ec00e405b8396 0xc663780308113 0x1802047c6ff03fd 0x94100406780ce) (w 0x2460138208804b 0x322045c1870115 0x8c03940018002 0x1ce25d80028047)))))) (q (q (q (q (q (w 0xa04cc4c30005 0x16a4001409b8982 0x27e2d58002813b 0xa051c13f0005) (w 0x16c400140a58272 0x2a62d78002814f 0x1312001c1410005 0x165c00c40ad8b2e)) (q (w 0x5e2cb80168033 0x52057c0e50329 0xb5c00040158d82 0xc452e88788003) (w 0x22a2018c2e50682 0x269c45440b180da 0x2c400580b9914a 0x6400b80cc8163))) (q (q (w 0x2ee0bf838a802f 0x16e172833f00b5 0x22fa05fc9a701b9 0x10c41f088ad00c2) (w 0x230400586fd00e2 0x18c03283230596 0x15405f8145112a 0x2c44554055917e)) (q (w 0x18e02a832b00c3 0x23403180ed00a9 0x26431d40558112 0x18c57d800280c7) (w 0x1cc3204063814a 0x1c664c807a80cb 0x1ce47383451125 0x6f2012c1b70049)))) (q (q (q (w 0x26f2031c0630146 0xb5c01540898332 0x26602981588057 0x31200dc2490035) (w 0x24402540a38a8a 0x1e4c0fa404b85b2 0x2fe3618259001e 0x6a4062c04b0d85)) (q (w 0x3265e7820a818f 0x22ea05fc229017d 0x1dbc48940cb844a 0x202066c8bb10ea) (w 0x2061378275035a 0x3460d083e5086d 0xe94463804311b1 0x293c442811917ee))) (q (q (w 0x92069c90100d6 0x96306860904ce 0x2b4401480c70201 0x18a063c13716e6) (w 0x30a031c0a512ba 0x46a052c6c305a6 0x116c6ec40c3933e 0x15c080877b0316)) (q (w 0x34a06bc54d0a9e 0x34e44e89030016 0x1b0c5b98ad10095 0x183206ec1370097) (w 0x1b0406e40df85ce 0x3744c080c681bb 0x28c06240c7925a 0x151448f8bc70d1e))))) (q (q (q (q (w 0x31c046800b00da 0x182051c0d300c2 0x1b2449680a30296 0x231a030c0a300aa) (w 0x240402d804314ba 0x28c0428061113a 0x28c02a86c9003a 0x4dc2a280c880c3)) (q (w 0x316046882c8147 0x28e49287e70146 0x1b0c16c809101bd 0x28c6708b85178e) (w 0x18405c8925179e 0x15145e3804a8123 0x2e4048882d011a 0x12e0308abb00c2))) (q (q (w 0x1b0a030cb710c75 0x1ad2048c2e903e2 0x152c052406180c2 0x26cc64080088147) (w 0x1ac52781d28013 0x19f2052c92d1156 0x404004874512fa 0x2dcc2a58ad10d86)) (q (w 0x7444cb8b530052 0x260c3158555013a 0x294496804b1126 0x16cc64b40099156) (w 0x26e2052c707045a 0x2d668b80b50a72 0x34447a81bd02dd 0x23040a1835108e6)))) (q (q (q (w 0x2f1c4bf806f05a6 0x1c1c101854b0d86 0x2354052887b0596 0x24496804b14ba) (w 0x12c04e88ab1cba 0x27662d88aa8013 0x24b4294892d0012 0x2c4051808c8013)) (q (w 0x17205cc009014b 0x2c4046860b0472 0x2400580b900d6 0x32c329823e80bb) (w 0x2342a586c9018f 0x2e4004805d0162 0x25fc01e802a8013 0x48c460402b8d86))) (q (q (w 0x18c05480011ac2 0xac2a580d703e2 0x44434b85550c56 0x608f879f0202) (w 0x182c36e81cd0121 0xa408080010092 0x297448c88d515a2 0x24b44c18e4b1156)) (q (w 0x24b2000c0090096 0x64168001013a 0x2c4005806d0145 0xae0008009811a) (w 0x1b040eb81cd051d 0x1d9436480c71176 0xa44d38111023e 0x2345688e4b14ba))))))) (q (q (q (q (q (q (w 0x244a02ec62b0162 0x1740364091934e 0xae01589830002 0x601580a50001) (w 0xae05480631ac1 0x33a02ec7070169 0x29c034409d8cbe 0x21c04d80ba8147)) (q (w 0x1884055408780c6 0x235401580488137 0x23d452e8a7102ce 0x21ea015c92d1232) (w 0x154025802b0136 0x402d8341010a 0x345a015c01d1156 0x12c2bf80bd00b2))) (q (q (w 0x8b40d3825d0a66 0xb2c0008055046e 0x6f402e40498e0e 0x59c1ed88730c8a) (w 0xb2c0688031139e 0x21e4191870700b6 0x21402480550682 0x22ac015800100b6)) (q (w 0x1b244168009003a 0x2402a80008013 0x26364892c8003 0x1cc200ec1170009) (w 0xb94000402b876a 0x12604e81888063 0x1ac025c1bd0d75 0x1c1c1a580d10c8a)))) (q (q (q (w 0x300a02ac001045e 0x16601886df025e 0x341403482890101 0x4540548ca100fe) (w 0x20b448c895d0052 0xd2c04989211606 0x344025405b8002 0x1c1c117895d04be)) (q (w 0x12e000834b1606 0x194c4cb80950db9 0x248402d804b124e 0x44c1834b0126) (w 0x2e8417180328097 0x3f44818c2b0d86 0x23544c18e4b0096 0x24b46fc892d006e))) (q (q (w 0x12e005806c8067 0x9ec645405b8066 0x17600082270512 0x21b2040c97b0235) (w 0x1f445f40858236 0xcc469808d0d92 0x23f202dc05b0127 0x22ea04ac7df0236)) (q (w 0x269c04688cf00fa 0x24c019805b0d92 0x6ac07880ee8067 0x194c308405b88ea) (w 0x1fe03f800080fb 0x3c2af80290019 0x230454289031c96 0x2462006c0311306))))) (q (q (q (q (w 0x21ea007c98304da 0xa22049c8930692 0xcc445f409b9466 0x39400040a591ca) (w 0xf8437e8d948157 0x416583b31312 0xecc016814d02f2 0x40198dbb06b2)) (q (w 0x2b240ef82fc8163 0x1441ed806d0056 0xcc05883590766 0x46c48140518002) (w 0x2d44bd87ce816b 0x36ec0288178816b 0x401980b102aa 0xcc0588155125a))) (q (q (w 0x2c641680518002 0x2c404689a70129 0xcc6dd805101fe 0x298c04640958002) (w 0x10c04a88f30162 0x40198dbb005a 0x1f603e87de805b 0x10bc06a819f002d)) (q (w 0x30146f8811d060a 0xecc046898907c2 0xb4058800106b2 0x313200bc03300a2) (w 0x284458f81110142 0x1d8c6ed865f0d86 0xc407f898301fa 0x400b80f51206)))) (q (q (q (w 0x1d343318064805b 0x1d32028c251032e 0x414480658152 0x256016803302f2) (w 0xd74019806517b9 0x18c02840658002 0xea400640518002 0x25403288e70dbe)) (q (w 0x3600b80ff005a 0xb60008e2300f1 0x24b4019800d00da 0x19604d8000801b) (w 0x2041c98bdd1205 0x341ae80ff0dbe 0x19a006c92d0002 0x1a46a581db0006))) (q (q (w 0x15a405380a908be 0xe00080d90b06 0x181c0e481a90ab1 0x404390878b0042) (w 0x2f8436f87d9013a 0xa43f589030ec6 0x13ac00840219232 0x287c2a580890b32)) (q (w 0x8400185c117c2 0x239c03989190052 0xcc24087eb1126 0x3400b869701fe) (w 0xe4c02880968007 0xcc1a782890ff6 0x3401b800101b2 0x239c03980208023)))))) (q (q (q (q (q (w 0x4400b80ff1126 0x182008c00d0d2e 0x292c03686450cde 0x7c44988c10db6) (w 0xc0328017008a 0x3fc00880b5001a 0x1e43a68e5e8007 0xcc0368063013e)) (q (w 0x2d2006c0010006 0x3400180ff00ba 0x2e2400c80ac8023 0x60c045838f0076) (w 0x1b41dc82490712 0xcc64585b50b66 0x4400680030002 0x3fc00680b5002e))) (q (q (w 0x360258003925a 0xb7c4bc818103e9 0x245c2a586c30f26 0x343f3891f117e) (w 0xc00586c9011a 0x674377898e8023 0x322c1518ad51506 0x7e00086fb01b2)) (q (w 0x1f9c48f80bf117d 0x7c07e800d1202 0x2c364808d0022 0x2001c0330006) (w 0xecc000400d86ae 0x7e1dc80008023 0x2010c2fd0001 0x36c00040299292)))) (q (q (q (w 0x11639d80008077 0x1d2028c74d0001 0x17c000405d8062 0x186711800080bf) (w 0x2032c1330001 0x2624000406780f6 0x1ce681800080d3 0x203ac0af0001)) (q (w 0x95c000407b980a 0x11e02380008103 0x203bc0770001 0xc4012400180e2) (w 0x1f41368090804b 0x202018c003018a 0x1e450880510166 0x1c60188033013e))) (q (q (w 0xc55a80ff0185 0xc40558ab500e2 0xc22240318006 0xa545ff811080e3) (w 0x11d433e80530516 0x7ac3cf861909f6 0x197c32e80350ada 0x238444688bb021a)) (q (w 0x14e03e8d1d0c56 0x5c00189330ca6 0x1b6c03886c90062 0x24b2004c0090063) (w 0x1f60188071811a 0x8a4040c1ab04b1 0xb7416f80751202 0x44c02786c311e6))))) (q (q (q (q (w 0x2445f89250fce 0x1f4018854b0006 0x2cc45ff805c809f 0xad43f3803306ea) (w 0xc44728003124a 0x2642b6405d802e 0x292c30c867508ea 0x1741e883d303d6)) (q (w 0x23943f386550cae 0x2405288bf124a 0x13c44880170006 0x133c02e40758062) (w 0x16a02ec7e10c12 0x18640e483d305be 0x7ac305805d0ada 0x61427888bf0fce))) (q (q (w 0x1d449288e51516 0xc052804f1122 0xe0188009002e 0xcc03080a90145) (w 0x112004c06b088a 0x149465b8055157e 0x12e4017844b006e 0x1fc03b800108c2)) (q (w 0x4400682cb008e 0xcc03086450006 0x11cc146400180d6 0x940c4877708b6) (w 0xf43ec809d0222 0x25f403786c30f3e 0x152c32f865d006a 0x1554101800310f6)))) (q (q (q (w 0x239c4c1806b0c56 0x622280090002 0x2601980651915 0xb7416f808304b1) (w 0xf436488bb01ce 0x23841a380350f3e 0x244c4be806f0012 0x19742a581150d86)) (q (w 0x2c43a87df0cbe 0x18ac0018001011a 0x636d865300d6 0x9a401384d300b1) (w 0xcc1ba86df0ab2 0x93c03d40098a8a 0x16fc5b6400d87ba 0x440318087196e))) (q (q (w 0x1b6a00bc0330006 0x5c41640098012 0x402184030012 0x5200bc06d0066) (w 0x25fc02040158962 0x57c5f08b1f1446 0x3f443d88e71232 0x1a5c4818033005a)) (q (w 0x400b80031306 0x1427c8014804b 0x6ec36187870e96 0x8c02b813b000e) (w 0x156436d80b709a6 0x1b7c04287d9074e 0xdd4473854b1806 0x9400189830066))))))))) (q (q (q (q (q (w 0x5c000862b1206 0x2b82002c06d0a52 0x600080050016 0x1d2c1ec843f0039) (w 0x134c02b813b0f0e 0xe9c0138c030db6 0x2436f85590752 0x1e2a2803306ea)) (q (w 0x14046862b0002 0x37c4039400180da 0xdc002c0111b0e 0x82004c0010066) (w 0xe2c6f8805f062e 0x2a40318051071e 0xe4c00d8c8a802b 0x3c36d86df0c8a))) (q (q (w 0xcc0048001002a 0x3e00f8e5e8013 0x224c43d81eb0249 0x32dc01483c91182) (w 0x18c00180010022 0x2840ea40158066 0x12cc5338a1508a6 0x33a450887d90072)) (q (w 0x224c43d891911ce 0x5444c180091206 0x5600a80010006 0x18c00a800f00f1) (w 0x25f4024400f8066 0x73c3058b530fda 0x116422980c1016e 0x21ec0498a211422)))) (q (q (q (w 0x448188930fd6 0x14a4004800f0006 0x3e025800980da 0x6404789a70199) (w 0x1dc167803b00ce 0x340028ac90056 0x234008806907c2 0xc00780330012)) (q (w 0x1b2402940058002 0xc0a8800f0ca6 0x360008009000a 0xe4c4a686c900bd) (w 0x4002800d0dba 0x1c55a40018012 0x23431580010db6 0x6036800f0012))) (q (q (w 0x16000800b1259 0x24b2003c00100e1 0x1bc0fa40098002 0x1b0c16e825905be) (w 0xc43c87e70a96 0x2436488bf0002 0x4002891f000e 0xb7416f8080800b)) (q (w 0x1bc45f86c30226 0x21e43f386c90a96 0x24b404689250006 0xfc000c001000a) (w 0x4a002c06d0007 0x132002c0050002 0xa000c0050002 0x1134e))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z315 := (m.sepC 7 (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h43 h44 h50 h51 h52 h58 h59 h61 h63 h64 h110 h114 h123 h125 h126 h188
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u107 := (R u43 Z2170 43)
  have u46 := (R u110 Z2329 110)
  have u115 := (R u51 Z2594 51)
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
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2460678 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3952,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z950 u115 115),Z1586,Z2479⟩,⟨⟨(R u71 Z311 71),Z4034,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1105,Z1799,Z2835⟩,⟨⟨Z528,(R Z4121 u126 126),Z528,Z528⟩,(R (R Z1319 u89 89) u122 122),(R u71 Z1991 71),Z3307⟩,⟨(R u71 Z723 71),(R (R Z1453 u61 61) u157 157),Z2263,Z3665⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3976 u126 126),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z994,Z1622,Z2692⟩,⟨⟨(R u1 Z376 1),Z4055,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1152 71),Z1846,Z2886⟩,⟨⟨Z576,(R Z4161 u63 63),Z576,Z576⟩,(R Z1369 u89 89),Z2025,Z3352⟩,⟨Z775,Z1491,(R u110 Z2306 110),Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3992,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1032,(R u1 Z1649 1),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z434,(R Z4076 u63 63),Z434,Z434⟩,Z1196,Z1892,(R u57 Z2928 57)⟩,⟨Z625,Z1391,Z2063,Z3415⟩,⟨(R u65 Z824 65),(R Z1529 u126 126),(R u43 Z2383 43),Z3909⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z4014 u63 63),(R u70 Z276 70),(R u70 Z276 70)⟩,(R u6 Z1069 6),Z1724,Z2777⟩,⟨⟨Z472,Z4098,Z472,Z472⟩,(R u57 Z1234 57),(R u70 Z1947 70),(R (R (R (R Z3183 u46 46) u58 58) u61 61) u190 190)⟩,⟨(R u110 (R u70 Z677 70) 110),Z1417,(R u110 Z2154 110),Z3521⟩,⟨(R Z895 u114 114),Z1564,(R Z2434 u107 107),Z3932⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3957,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z973 u52 52) u148 148),Z1601,(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178)⟩,⟨⟨Z315,Z4040,Z315,Z315⟩,(R u7 Z1118 7),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2846⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4136,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1334,(R u71 Z1999 71),(R Z3311 u126 126)⟩,⟨(R u71 Z730 71),(R (R Z1476 u89 89) u125 125),Z2267,Z3689⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3980,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z999,Z1628,(R (R Z2697 u114 114) u115 115)⟩,⟨⟨(R Z391 u137 137),(R Z4061 u126 126),(R Z391 u137 137),(R Z391 u137 137)⟩,Z1158,Z1850,Z2897⟩,⟨⟨Z580,(R Z4165 u126 126),Z580,Z580⟩,Z1378,Z2035,Z3375⟩,⟨Z786,Z1497,(R u110 Z2356 110),Z3896⟩⟩,⟨⟨⟨Z163,Z3998,Z163,Z163⟩,Z1039,(R u65 Z1679 65),Z2755⟩,⟨⟨Z443,Z4081,Z443,Z443⟩,Z1204,(R u6 Z1909 6),(R u123 (R u121 Z3038 121) 123)⟩,⟨Z633,Z1395,(R u57 Z2074 57),Z3443⟩,⟨(R u50 Z849 50),Z1534,(R u43 Z2393 43),Z3913⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4018,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1077 6),(R Z1744 u114 114),(R (R Z2801 u114 114) u126 126)⟩,⟨⟨(R u43 Z487 43),Z4102,(R u43 Z487 43),(R u43 Z487 43)⟩,Z1274,Z1958,(R u123 Z3244 123)⟩,⟨(R u7 Z691 7),Z1421,(R (R Z2167 u105 105) u122 122),Z3546⟩,⟨(R u51 Z905 51),Z1569,(R (R (R Z2459 u46 46) u64 64) u176 176),(R Z3936 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3964,(R u65 Z25 65),(R u65 Z25 65)⟩,Z981,(R (R Z1613 u64 64) u160 160),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4046 u126 126),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1127 7),Z1831,(R Z2855 u115 115)⟩,⟨⟨Z560,Z4142,Z560,Z560⟩,(R (R Z1346 u59 59) u155 155),(R u71 Z2004 71),Z3318⟩,⟨Z746,(R (R Z1480 u89 89) u125 125),(R Z2272 u107 107),Z3756⟩⟩,⟨⟨⟨Z88,Z3984,Z88,Z88⟩,Z1003,Z1635,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4065,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1174,(R Z1875 u5 5),Z2904⟩,⟨Z609,Z1382,Z2043,Z3382⟩,⟨Z792,Z1506,(R u110 Z2362 110),Z3901⟩⟩,⟨⟨⟨Z189,Z4006,Z189,Z189⟩,Z1048,Z1698,(R u50 Z2760 50)⟩,⟨⟨Z453,Z4087,Z453,Z453⟩,Z1214,(R u6 Z1921 6),(R u123 Z3087 123)⟩,⟨(R u70 Z661 70),Z1406,(R u57 Z2081 57),Z3488⟩,⟨(R u50 Z860 50),Z1539,Z2411,Z3918⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4024,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1091 70),(R u43 Z1751 43),(R u51 Z2807 51)⟩,⟨⟨Z501,Z4110,Z501,Z501⟩,Z1281,(R u7 Z1968 7),(R u123 Z3256 123)⟩,⟨(R u7 Z701 7),Z1425,(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z3610⟩,⟨(R u51 Z916 51),Z1573,(R u110 Z2464 110),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3972,(R u65 Z32 65),(R u65 Z32 65)⟩,Z988,Z1617,(R (R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4050,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1142 71),Z1839,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z570,(R Z4146 u63 63),Z570,Z570⟩,(R u123 Z1357 123),Z2016,Z3323⟩,⟨Z755,Z1485,(R (R (R Z2297 u46 46) u61 61) u173 173),Z3820⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3988,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1025 u5 5),Z1639,Z2742⟩,⟨⟨Z427,Z4072,Z427,Z427⟩,Z1186,Z1884,Z2908⟩,⟨Z616,Z1386,Z2051,Z3388⟩,⟨(R u1 Z804 1),Z1512,(R (R u110 Z2379 110) u126 126),Z3905⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4010,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1056 u69 69),(R u50 Z1710 50),Z2767⟩,⟨⟨Z463,Z4091,Z463,Z463⟩,(R u57 Z1226 57),(R u110 (R u70 Z1940 70) 110),(R Z3104 u122 122)⟩,⟨(R u70 Z670 70),Z1413,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3498⟩,⟨Z873,(R Z1558 u63 63),Z2422,Z3924⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z4030 u126 126),(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1099 70),Z1773,(R u51 Z2818 51)⟩,⟨⟨(R Z524 u107 107),Z4115,(R Z524 u107 107),(R Z524 u107 107)⟩,(R (R Z1293 u58 58) u154 154),(R u7 Z1976 7),Z3297⟩,⟨(R u71 Z714 71),Z1434,(R (R (R u43 Z2196 43) u59 59) u171 171),Z3639⟩,⟨Z929,Z1579,Z2471,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3953,(R u1 Z15 1),(R u1 Z15 1)⟩,Z951,Z1587,Z2481⟩,⟨⟨(R u71 Z312 71),Z4035,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1110,Z1806,Z2836⟩,⟨⟨Z532,(R Z4122 u63 63),Z532,Z532⟩,(R (R Z1320 u89 89) u122 122),(R u71 Z1993 71),Z3308⟩,⟨(R u71 Z726 71),Z1456,Z2264,Z3666⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3977 u63 63),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z995,Z1624,Z2693⟩,⟨⟨(R u1 Z379 1),Z4058,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1153 71),Z1847,Z2890⟩,⟨⟨Z577,Z4162,Z577,Z577⟩,Z1375,Z2028,Z3353⟩,⟨Z777,Z1492,(R u110 Z2311 110),Z3854⟩⟩,⟨⟨⟨Z141,Z3993,Z141,Z141⟩,Z1034,(R (R Z1661 u49 49) u161 161),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z437,Z4077,Z437,Z437⟩,Z1198,Z1895,(R (R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R Z627 u69 69),Z1392,(R u57 (R u43 Z2067 43) 57),Z3417⟩,⟨(R u65 Z830 65),(R Z1530 u126 126),Z2386,Z3910⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4015,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1073 6),Z1730,Z2782⟩,⟨⟨Z474,Z4099,Z474,Z474⟩,(R u57 Z1235 57),(R u110 (R u70 Z1949 70) 110),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u110 (R u70 Z679 70) 110),Z1418,(R u110 Z2156 110),Z3522⟩,⟨(R Z896 u114 114),Z1565,Z2435,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3958,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z976 u52 52) u148 148),(R (R Z1609 u64 64) u160 160),(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4043,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1120 7),(R (R (R Z1825 u44 44) u52 52) u164 164),Z2847⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4137,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1336,(R u71 Z2000 71),(R Z3313 u126 126)⟩,⟨(R u71 Z732 71),(R (R Z1477 u89 89) u125 125),Z2268,Z3690⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3981,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1000,Z1629,Z2700⟩,⟨⟨(R u65 Z396 65),(R Z4062 u63 63),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1163,Z1851,Z2898⟩,⟨⟨Z586,(R Z4166 u63 63),Z586,Z586⟩,Z1379,Z2038,Z3376⟩,⟨Z787,Z1499,(R u110 Z2357 110),Z3897⟩⟩,⟨⟨⟨Z164,Z3999,Z164,Z164⟩,Z1041,(R (R Z1687 u105 105) u113 113),Z2757⟩,⟨⟨Z446,Z4082,Z446,Z446⟩,Z1207,(R u6 Z1912 6),(R u123 (R (R Z3050 u107 107) u115 115) 123)⟩,⟨(R u6 Z644 6),Z1402,(R u57 (R u43 Z2076 43) 57),Z3446⟩,⟨(R u50 Z852 50),Z1535,(R u43 Z2395 43),Z3914⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4019,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1079 u150 150),(R Z1745 u114 114),(R (R Z2804 u114 114) u126 126)⟩,⟨⟨(R u43 Z490 43),Z4104,(R u43 Z490 43),(R u43 Z490 43)⟩,Z1275,(R u7 Z1962 7),Z3247⟩,⟨(R u7 Z694 7),Z1422,(R u43 Z2183 43),Z3550⟩,⟨(R u51 Z907 51),Z1570,(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3937 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3969,(R u65 Z26 65),(R u65 Z26 65)⟩,Z985,Z1614,(R u51 Z2613 51)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4047 u63 63),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1129 7),Z1834,(R Z2857 u115 115)⟩,⟨⟨Z564,Z4143,Z564,Z564⟩,(R (R Z1347 u59 59) u155 155),Z2005,Z3319⟩,⟨Z749,Z1481,(R Z2273 u107 107),Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3985,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1004,Z1636,(R (R (R Z2726 u49 49) u61 61) u181 181)⟩,⟨⟨Z421,Z4066,Z421,Z421⟩,Z1178,(R Z1876 u5 5),Z2905⟩,⟨Z610,Z1383,Z2045,Z3384⟩,⟨(R u1 Z795 1),Z1508,(R u110 Z2366 110),Z3902⟩⟩,⟨⟨⟨Z190,Z4007,Z190,Z190⟩,(R Z1051 u69 69),(R u50 Z1701 50),(R u50 Z2764 50)⟩,⟨⟨Z457,(R Z4088 u126 126),Z457,Z457⟩,(R u57 Z1220 57),(R u6 Z1924 6),(R u123 Z3088 123)⟩,⟨(R u70 Z664 70),Z1408,(R u57 Z2083 57),Z3489⟩,⟨(R u50 Z863 50),Z1540,Z2412,Z3921⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4027,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1093 70),(R u51 (R u43 Z1754 43) 51),Z2809⟩,⟨⟨Z503,(R Z4111 u126 126),Z503,Z503⟩,Z1286,(R u7 Z1971 7),Z3257⟩,⟨(R u7 Z703 7),Z1426,(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),Z3613⟩,⟨Z919,Z1575,Z2466,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3973,(R u65 Z33 65),(R u65 Z33 65)⟩,Z990,Z1618,(R (R (R (R u51 Z2619 51) u52 52) u59 59) u179 179)⟩,⟨⟨Z368,Z4051,Z368,Z368⟩,(R u71 Z1144 71),Z1841,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z572,Z4158,Z572,Z572⟩,Z1365,Z2019,Z3327⟩,⟨Z758,Z1487,(R (R (R Z2299 u46 46) u61 61) u173 173),Z3821⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3989,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1027 u5 5),Z1640,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z428,Z4073,Z428,Z428⟩,Z1191,Z1886,Z2909⟩,⟨Z618,Z1387,Z2054,Z3390⟩,⟨(R u1 Z806 1),Z1513,(R (R u110 Z2380 110) u126 126),Z3906⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z4011 u126 126),(R u70 Z272 70),(R u70 Z272 70)⟩,Z1057,Z1715,Z2768⟩,⟨⟨Z466,Z4093,Z466,Z466⟩,(R u57 Z1229 57),(R u70 Z1941 70),(R (R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u70 Z673 70),Z1414,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z3500⟩,⟨Z876,Z1561,Z2424,Z3929⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4031 u63 63),(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1100 70),(R (R Z1796 u107 107) u115 115),(R u51 Z2819 51)⟩,⟨⟨(R Z525 u107 107),Z4118,(R Z525 u107 107),(R Z525 u107 107)⟩,Z1312,(R u7 Z1977 7),Z3298⟩,⟨(R u71 Z717 71),(R Z1449 u157 157),Z2260,Z3641⟩,⟨Z935,Z1581,(R u110 Z2472 110),Z3948⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3954,(R u1 Z16 1),(R u1 Z16 1)⟩,Z952,Z1595,Z2486⟩,⟨⟨(R u71 Z313 71),Z4037,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1113 7),(R (R (R Z1820 u44 44) u52 52) u164 164),Z2840⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4132,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R Z1321 u122 122),(R u71 Z1994 71),Z3309⟩,⟨(R u71 Z727 71),Z1457,Z2265,Z3668⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3978 u63 63),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z997,Z1626,(R (R Z2694 u114 114) u115 115)⟩,⟨⟨(R u1 Z382 1),Z4059,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1155 71),Z1848,Z2892⟩,⟨⟨Z578,(R Z4163 u126 126),Z578,Z578⟩,Z1376,Z2033,Z3372⟩,⟨Z781,Z1494,Z2317,Z3866⟩⟩,⟨⟨⟨Z161,Z3994,Z161,Z161⟩,Z1035,(R u65 Z1670 65),Z2753⟩,⟨⟨Z440,Z4078,Z440,Z440⟩,Z1200,(R Z1900 u69 69),(R u123 (R u121 Z3026 121) 123)⟩,⟨(R Z628 u69 69),Z1393,(R u57 Z2070 57),Z3427⟩,⟨(R (R Z840 u89 89) u113 113),(R Z1531 u126 126),(R u43 Z2387 43),Z3911⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4016,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1074 6),(R Z1742 u114 114),Z2783⟩,⟨⟨(R u43 Z481 43),(R Z4100 u126 126),(R u43 Z481 43),(R u43 Z481 43)⟩,Z1269,(R u70 Z1950 70),(R u123 Z3242 123)⟩,⟨Z686,Z1419,Z2158,Z3524⟩,⟨Z898,Z1566,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3961,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z977 u52 52) u148 148),(R (R Z1610 u64 64) u160 160),(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4044,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1122 7),Z1828,(R Z2853 u115 115)⟩,⟨⟨Z554,(R Z4138 u126 126),Z554,Z554⟩,(R (R Z1344 u59 59) u155 155),(R u71 Z2002 71),(R Z3316 u126 126)⟩,⟨Z735,(R Z1478 u125 125),Z2269,Z3691⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3982,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1001,Z1633,(R (R (R Z2721 u49 49) u61 61) u181 181)⟩,⟨⟨(R u65 Z399 65),Z4063,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1168,Z1852,Z2902⟩,⟨⟨(R Z601 u5 5),(R (R Z4167 u63 63) u126 126),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1380,Z2040,Z3378⟩,⟨Z789,Z1500,(R u110 Z2359 110),Z3898⟩⟩,⟨⟨⟨Z187,Z4000,Z187,Z187⟩,Z1043,Z1693,(R u50 Z2758 50)⟩,⟨⟨Z450,Z4085,Z450,Z450⟩,Z1210,(R u6 Z1915 6),Z3052⟩,⟨(R u6 Z647 6),Z1403,(R u57 (R u43 Z2078 43) 57),Z3470⟩,⟨(R u50 Z854 50),Z1536,(R Z2406 u63 63),Z3916⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4021,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1086 70),Z1746,(R (R Z2805 u114 114) u126 126)⟩,⟨⟨(R u43 Z493 43),Z4108,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1277,(R u7 Z1965 7),(R u123 Z3254 123)⟩,⟨(R u7 Z695 7),Z1423,(R u43 Z2185 43),Z3551⟩,⟨(R u51 Z911 51),Z1571,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),(R Z3938 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3970,(R u65 Z27 65),(R u65 Z27 65)⟩,Z986,Z1615,(R (R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4048,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1130 7),Z1837,(R Z2858 u115 115)⟩,⟨⟨Z565,Z4144,Z565,Z565⟩,(R (R Z1348 u59 59) u155 155),Z2011,Z3320⟩,⟨Z751,Z1482,(R Z2274 u107 107),Z3813⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3986,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1013,Z1637,Z2729⟩,⟨⟨Z424,Z4068,Z424,Z424⟩,Z1181,Z1881,Z2906⟩,⟨Z612,Z1384,Z2048,Z3385⟩,⟨(R u1 Z798 1),Z1509,(R u110 Z2368 110),Z3903⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4008,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1053 u69 69),(R u50 Z1705 50),(R u50 Z2765 50)⟩,⟨⟨Z459,(R Z4089 u63 63),Z459,Z459⟩,(R u57 Z1223 57),(R u70 Z1935 70),Z3096⟩,⟨(R u70 Z667 70),Z1409,Z2117,Z3491⟩,⟨Z866,Z1545,Z2416,Z3922⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4028,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1095 70),(R u51 (R u43 Z1760 43) 51),(R u51 Z2812 51)⟩,⟨⟨Z506,(R Z4112 u63 63),Z506,Z506⟩,(R (R Z1291 u58 58) u154 154),(R u7 Z1973 7),(R Z3261 u125 125)⟩,⟨(R u7 Z704 7),Z1428,(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z3632⟩,⟨Z925,Z1576,Z2468,Z3944⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3974,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z991,Z1620,Z2690⟩,⟨⟨(R u1 Z370 1),Z4052,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1148 71),Z1842,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z574,Z4159,Z574,Z574⟩,(R u123 Z1366 123),Z2022,Z3328⟩,⟨Z760,Z1488,(R (R (R Z2301 u46 46) u61 61) u173 173),Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3990,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1028 u5 5),(R u1 Z1644 1),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z431,Z4074,Z431,Z431⟩,Z1193,Z1889,Z2910⟩,⟨Z619,Z1388,Z2059,Z3412⟩,⟨(R (R Z814 u49 49) u145 145),Z1518,(R (R u110 Z2381 110) u126 126),Z3907⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4012 u126 126),(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1060 6),Z1720,(R u50 Z2770 50)⟩,⟨⟨Z468,Z4094,Z468,Z468⟩,(R u57 Z1231 57),(R u70 Z1944 70),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u110 (R u70 Z674 70) 110),Z1415,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3501⟩,⟨Z882,Z1562,(R Z2430 u107 107),Z3930⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4032,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1102 70),(R (R Z1797 u107 107) u115 115),(R Z2830 u63 63)⟩,⟨⟨(R Z526 u107 107),Z4119,(R Z526 u107 107),(R Z526 u107 107)⟩,(R (R Z1317 u89 89) u122 122),(R u7 Z1978 7),Z3299⟩,⟨(R u71 Z720 71),(R (R Z1450 u61 61) u157 157),Z2261,Z3661⟩,⟨(R Z947 u115 115),Z1584,(R u110 Z2473 110),Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3956,(R u1 Z17 1),(R u1 Z17 1)⟩,Z953,Z1599,(R u50 Z2560 50)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4039,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1116 7),(R (R (R Z1823 u44 44) u52 52) u164 164),Z2841⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z4135,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1322,(R u71 Z1997 71),Z3310⟩,⟨(R u71 Z729 71),Z1468,Z2266,Z3670⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3979,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z998,Z1627,(R (R Z2695 u114 114) u115 115)⟩,⟨⟨(R u1 Z385 1),Z4060,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1156 71),Z1849,Z2896⟩,⟨⟨Z579,(R Z4164 u63 63),Z579,Z579⟩,Z1377,Z2034,Z3373⟩,⟨Z784,Z1496,(R (R Z2328 u105 105) u125 125),Z3868⟩⟩,⟨⟨⟨Z162,Z3997,Z162,Z162⟩,Z1037,(R u65 Z1673 65),(R u50 Z2754 50)⟩,⟨⟨Z442,Z4079,Z442,Z442⟩,Z1202,(R Z1901 u69 69),(R u123 (R u121 Z3029 121) 123)⟩,⟨(R Z630 u69 69),Z1394,(R u57 Z2072 57),Z3441⟩,⟨Z845,(R Z1533 u126 126),(R u43 Z2389 43),Z3912⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4017,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1076 6),(R Z1743 u114 114),(R (R Z2800 u114 114) u126 126)⟩,⟨⟨(R u43 Z484 43),(R Z4101 u63 63),(R u43 Z484 43),(R u43 Z484 43)⟩,Z1271,(R u110 (R u70 Z1951 70) 110),(R u123 Z3243 123)⟩,⟨(R u7 Z688 7),Z1420,(R u110 Z2161 110),Z3545⟩,⟨(R u51 Z902 51),Z1567,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),(R Z3935 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3962,(R u65 Z23 65),(R u65 Z23 65)⟩,Z978,(R (R Z1612 u64 64) u160 160),(R (R (R u50 (R Z2566 u49 49) 50) u58 58) u178 178)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4045,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1124 7),Z1829,(R Z2854 u115 115)⟩,⟨⟨Z557,(R Z4139 u63 63),Z557,Z557⟩,(R (R Z1345 u59 59) u155 155),(R u71 Z2003 71),Z3317⟩,⟨Z739,(R (R Z1479 u89 89) u125 125),(R Z2270 u107 107),Z3696⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3983,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1002,Z1634,(R (R (R Z2722 u49 49) u61 61) u181 181)⟩,⟨⟨(R u65 Z405 65),Z4064,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1172,(R Z1874 u5 5),Z2903⟩,⟨(R Z602 u5 5),Z1381,Z2042,Z3380⟩,⟨Z791,Z1502,(R u110 Z2360 110),Z3900⟩⟩,⟨⟨⟨Z188,Z4005,Z188,Z188⟩,Z1045,(R u50 Z1696 50),(R u50 Z2759 50)⟩,⟨⟨Z451,Z4086,Z451,Z451⟩,Z1212,(R u6 Z1918 6),(R u123 Z3085 123)⟩,⟨(R u6 Z650 6),Z1404,(R u57 (R u43 Z2080 43) 57),Z3472⟩,⟨(R u50 Z858 50),Z1537,Z2410,Z3917⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4023,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1089 70),(R u43 Z1748 43),Z2806⟩,⟨⟨Z495,Z4109,Z495,Z495⟩,Z1280,(R u7 Z1967 7),(R u123 Z3255 123)⟩,⟨(R u7 Z697 7),Z1424,(R u43 Z2188 43),Z3602⟩,⟨(R u51 Z913 51),Z1572,(R u110 Z2463 110),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3971,(R u65 Z31 65),(R u65 Z31 65)⟩,Z987,Z1616,(R (R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4049,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1139 71),Z1838,Z2859⟩,⟨⟨Z566,(R Z4145 u126 126),Z566,Z566⟩,(R u123 Z1355 123),Z2014,Z3321⟩,⟨Z752,Z1483,Z2276,Z3818⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3987,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1019,Z1638,Z2736⟩,⟨⟨Z425,Z4069,Z425,Z425⟩,Z1184,Z1883,Z2907⟩,⟨Z613,Z1385,Z2049,Z3386⟩,⟨(R u1 Z800 1),Z1510,(R u110 Z2377 110),Z3904⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4009,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1054 u69 69),(R u50 Z1707 50),(R u50 Z2766 50)⟩,⟨⟨Z460,Z4090,Z460,Z460⟩,(R u57 Z1225 57),(R u70 Z1938 70),Z3098⟩,⟨(R u110 (R u70 Z668 70) 110),Z1412,Z2126,Z3496⟩,⟨Z872,Z1546,Z2418,Z3923⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4029,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1097 70),(R u51 (R u43 Z1763 43) 51),(R u51 Z2813 51)⟩,⟨⟨Z512,Z4114,Z512,Z512⟩,(R (R Z1292 u58 58) u154 154),(R u7 Z1974 7),Z3295⟩,⟨(R u7 Z706 7),Z1433,(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z3635⟩,⟨Z926,Z1578,Z2470,Z3946⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3975 u126 126),Z35,Z35⟩,Z992,Z1621,Z2691⟩,⟨⟨(R u1 Z373 1),Z4054,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1150 71),Z1843,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z575,(R Z4160 u126 126),Z575,Z575⟩,(R u123 Z1368 123),Z2023,Z3351⟩,⟨Z771,Z1490,(R u110 Z2304 110),Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3991,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1031,(R u1 Z1647 1),(R Z2750 u125 125)⟩,⟨⟨Z433,(R Z4075 u126 126),Z433,Z433⟩,Z1194,Z1890,Z2911⟩,⟨Z622,Z1390,Z2061,Z3413⟩,⟨(R u65 Z821 65),Z1519,Z2382,Z3908⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z4013 u63 63),(R u70 Z274 70),(R u70 Z274 70)⟩,(R u6 Z1067 6),Z1721,(R u50 Z2771 50)⟩,⟨⟨Z469,Z4097,Z469,Z469⟩,(R u57 Z1232 57),(R u110 (R u70 Z1946 70) 110),(R (R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u70 Z676 70),Z1416,(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z3517⟩,⟨(R Z894 u114 114),Z1563,(R Z2433 u107 107),Z3931⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4033,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1103 70),(R (R Z1798 u107 107) u115 115),Z2834⟩,⟨⟨Z527,Z4120,Z527,Z527⟩,(R (R Z1318 u89 89) u122 122),(R u71 Z1988 71),Z3300⟩,⟨(R u71 Z721 71),(R (R Z1451 u61 61) u157 157),Z2262,Z3663⟩,⟨(R Z949 u115 115),Z1585,(R u110 Z2474 110),Z3951⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
