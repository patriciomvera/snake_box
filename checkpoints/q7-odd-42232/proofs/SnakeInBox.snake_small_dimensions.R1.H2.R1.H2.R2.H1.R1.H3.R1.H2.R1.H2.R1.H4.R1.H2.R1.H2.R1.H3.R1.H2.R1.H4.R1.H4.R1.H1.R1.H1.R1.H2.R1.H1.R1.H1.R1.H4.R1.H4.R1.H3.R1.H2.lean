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
private def s2174530 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 92369177608216) (lf 286739) (lf 286739)) (lf 26940786663433) (lf 4765294659) (lf 15906726093)) (node (node (lf 927837191354318982) (lf 119860189937736) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702699) (lf 129207314784459) (lf 17114587327)) (node (lf 101715631349909) (lf 12819292311) (lf 680003) (lf 3162407)) (node (lf 12819095703) (lf 11658630518499585654812) (lf 6376087631) (lf 14630821978))) (node (node (node (lf 303109) (lf 105564391079976) (lf 303109) (lf 303109)) (lf 8560118009301034107016) (lf 5167980613) (lf 132507192090799)) (node (node (lf 3422740499) (lf 17047437402) (lf 3422740499) (lf 3422740499)) (lf 91882494649641645491191824) (lf 15906480331) (lf 9482770504547611443392)) (node (lf 50031738740763) (lf 66524816023605) (lf 5570617367) (lf 3309887)) (node (lf 123705863954585) (lf 12685058221) (lf 53332622835744) (lf 11275395112))) (node (node (node (lf 40134926082057) (lf 128654940913716) (lf 40134926082057) (lf 40134926082057)) (lf 1053944579064422562) (lf 647239) (lf 62129789599792)) (node (lf 83417800140907063963435012) (lf 3959873587) (lf 7449862223) (lf 3293449)) (node (lf 2214830107) (lf 136902151184565) (lf 1117015867454554264) (lf 3342673)) (node (lf 29139809902627) (lf 140200686117051) (lf 7382548518) (lf 16107233392))) (node (node (node (lf 1417373) (lf 116560715481146) (lf 1417373) (lf 1417373)) (lf 12685025453) (lf 8560262142083443769540) (lf 17249018089)) (node (lf 3691241495) (lf 270246767524872212) (lf 101553901350691461298487312) (lf 3277077)) (node (lf 2214846487) (lf 279256166205571098) (lf 1794261) (lf 1187845)) (node (lf 30239321546787) (lf 9371806279240076607646) (lf 130857723322570) (lf 12886089792)))) (node (node (node (node (lf 1335429) (lf 105563317338136) (lf 1335429) (lf 1335429)) (lf 252227970163589128) (lf 369335856072785987) (lf 1080994218401956012)) (node (node (lf 401425) (lf 136352864600136) (lf 401425) (lf 401425)) (lf 16040452267) (lf 981897982156300482) (lf 17249067249)) (node (lf 119309428007061) (lf 35737953558581) (lf 1744981) (lf 3162411)) (node (lf 1318945) (lf 106115557187757) (lf 140202833862815) (lf 15704563818))) (node (node (node (lf 1351813) (lf 123156577386536) (lf 1351813) (lf 1351813)) (lf 58827831861283) (lf 112713432342723) (lf 140203773485231)) (node (node (lf 10134659219) (lf 17047486560) (lf 10134659219) (lf 10134659219)) (lf 132503030849705) (lf 1679557) (lf 3219847)) (node (lf 10404369013426501156891) (lf 66524816023593) (lf 5503500310) (lf 3227973)) (node (lf 8264866511433774596240) (lf 35738356244535) (lf 123710025113761) (lf 12482723847))) (node (node (node (lf 7379382255801213173892) (lf 102266795671606) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3288703013) (lf 1646665) (lf 141303419314353)) (node (lf 99516339658901) (lf 3959840787) (lf 16040714443) (lf 3260685)) (node (lf 4093878293) (lf 106115288604825) (lf 51683154083914) (lf 3195245)) (node (lf 3557072931) (lf 140200686117039) (lf 132506789159081) (lf 2080903))) (node (node (node (lf 385055) (lf 131953878499386) (lf 385055) (lf 385055)) (lf 15906349229) (lf 8560262142083443769480) (lf 136904835801273)) (node (lf 819738705199775878) (lf 103366241058964) (lf 123709085556937) (lf 3195163)) (node (lf 4228112411) (lf 104466222637226) (lf 1843413) (lf 11275378728)) (node (lf 3691323431) (lf 292768064666533920) (lf 130857655943338) (lf 14630469649)))) (node (node (node (node (lf 1597575) (lf 123155503644696) (lf 1597575) (lf 1597575)) (lf 128104984289445) (lf 111063963566275) (lf 62129856929839)) (node (node (lf 1450129) (lf 128657088397396) (lf 1450129) (lf 1450129)) (lf 8781505959783715651750) (lf 5167996997) (lf 141304358772929)) (node (lf 7969714099905612644488) (lf 35737953558569) (lf 46734747664404) (lf 3178801)) (node (lf 53330676293663) (lf 12685107381) (lf 1008928926708908190) (lf 16644087928))) (node (node (node (lf 188423) (lf 17047027752) (lf 188423) (lf 188423)) (lf 129204361732267) (lf 954873085387358340) (lf 1144046262788145326)) (node (node (lf 29138736029715) (lf 136355548954736) (lf 29138736029715) (lf 29138736029715)) (lf 132504104607917) (lf 5436465223) (lf 3293443)) (node (lf 102815008776339) (lf 101717107974313) (lf 123709622493337) (lf 3195211)) (node (lf 2617548835) (lf 35738356211743) (lf 884804) (lf 13422878792))) (node (node (node (lf 630813) (lf 119858981978166) (lf 630813) (lf 630813)) (lf 7315234853) (lf 43985364631560) (lf 9445818463007429755056)) (node (lf 1237015) (lf 33538661834789) (lf 62127843434573) (lf 3211535)) (node (lf 1286299) (lf 9150449853405433495704) (lf 423388398255423514) (lf 3342703)) (node (lf 88253503491431971867082756) (lf 140200551866551) (lf 136355079848104) (lf 11275477032))) (node (node (node (lf 1433745) (lf 116561118134336) (lf 1433745) (lf 1433745)) (lf 3288719399) (lf 58829979639883) (lf 1941693)) (node (lf 18143619768329) (lf 30239992635415) (lf 8265082710607389065360) (lf 3211553)) (node (lf 6375858207) (lf 104466155389082) (lf 1745053) (lf 12214902838)) (node (lf 3691372583) (lf 141300197744801) (lf 7315742797) (lf 15704342545)))) (node (node (node (node (lf 873787397950718084) (lf 17046896664) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560118009301034123428) (lf 46734412128323) (lf 7449960495)) (node (node (lf 1812111379) (lf 123159932829786) (lf 1812111379) (lf 1812111379)) (lf 62126769446957) (lf 7315497029) (lf 17248952545)) (node (lf 1269787) (lf 66524279136297) (lf 14295802005) (lf 3277107)) (node (lf 53330676293657) (lf 106115557138589) (lf 53332689952801) (lf 1187847))) (node (node (node (lf 1237127) (lf 109963242962996) (lf 1237127) (lf 1237127)) (lf 129205167055019) (lf 4899528771) (lf 62129856716849)) (node (lf 29139004497941) (lf 3691421747) (lf 6375989323) (lf 3178761)) (node (lf 837756402579759250) (lf 106115288719513) (lf 136904298930377) (lf 3178833)) (node (lf 3422871587) (lf 11732412989545260630046) (lf 7248314404) (lf 15033491552))) (node (node (node (lf 1417361) (lf 136351656640566) (lf 1417361) (lf 1417361)) (lf 11611234469) (lf 128107668906183) (lf 2039991)) (node (lf 3691192343) (lf 33538661720085) (lf 62128917192781) (lf 3326223)) (node (lf 1286293) (lf 32439015923739) (lf 122060489179290) (lf 1105925)) (node (lf 99517413531813) (lf 9371810785588751548590) (lf 495455339819909162) (lf 12215001142))) (node (node (node (lf 1695879) (lf 131954281152576) (lf 1695879) (lf 1695879)) (lf 4228243495) (lf 12175328519692063703115) (lf 17249067199)) (node (lf 252219172996694024) (lf 252231819058266134) (lf 6107603027) (lf 3195173)) (node (lf 12819112095) (lf 35738222026781) (lf 53332690034767) (lf 13422862408)) (node (lf 783718705347707014) (lf 9445602264933595480224) (lf 13429734148749316948012) (lf 16643981329))))) (node (node (node (node (node (lf 548883) (lf 98966247473176) (lf 548883) (lf 548883)) (lf 26940786647049) (lf 5033730115) (lf 15906726061)) (node (node (lf 1187857) (lf 123158724870216) (lf 1187857) (lf 1187857)) (lf 11879702695) (lf 129206509461699) (lf 140203773386943)) (node (lf 119307817394325) (lf 12282290327) (lf 679955) (lf 3211559)) (node (lf 14966579351) (lf 11658617006051033448476) (lf 6376087583) (lf 15033171973))) (node (node (node (lf 565253) (lf 109962437656616) (lf 565253) (lf 565253)) (lf 1400875) (lf 5704851525) (lf 140203907735759)) (node (node (lf 5570224147) (lf 128657893703776) (lf 5570224147) (lf 5570224147)) (lf 97318524526761) (lf 14027432133) (lf 3162371)) (node (lf 50031738707987) (lf 66524279119913) (lf 6375923735) (lf 3350935)) (node (lf 106113677893785) (lf 12685058205) (lf 6510215200) (lf 12080021511))) (node (node (node (lf 79790579942186610048679940) (lf 131953475846196) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1417261) (lf 113812943986883) (lf 62129655382064)) (node (lf 83418980732527781374738436) (lf 3691405347) (lf 14027448523) (lf 3178765)) (node (lf 1946378261) (lf 101716973658265) (lf 1117015867454455960) (lf 3318163)) (node (lf 2751766563) (lf 106115691372719) (lf 573478) (lf 16643981319))) (node (node (node (lf 1679517) (lf 119859250413626) (lf 1679517) (lf 1679517)) (lf 15906250925) (lf 7969930299079227113608) (lf 17249018041)) (node (lf 84022336846697872777953286) (lf 103366442524836) (lf 114912858317001) (lf 3326229)) (node (lf 4228128799) (lf 270248416591036442) (lf 14698586269) (lf 1089553)) (node (lf 2751782947) (lf 1581121) (lf 130857723322538) (lf 13422960712)))) (node (node (node (node (lf 1597573) (lf 109961363914776) (lf 1597573) (lf 1597573)) (lf 252227970163572744) (lf 13356277955) (lf 1957999)) (node (node (lf 663569) (lf 17047289928) (lf 663569) (lf 663569)) (lf 12819226791) (lf 1053955576194228418) (lf 17249067233)) (node (lf 101715631349897) (lf 31339772813353) (lf 46734814781461) (lf 3195179)) (node (lf 35736342749213) (lf 12953559227) (lf 140202699612367) (lf 16107044869))) (node (node (node (lf 1613957) (lf 128654135607336) (lf 1613957) (lf 1613957)) (lf 10994520702001000833058) (lf 117111478853827) (lf 1144046262788374734)) (node (node (lf 10403094675) (lf 131957099724906) (lf 10403094675) (lf 10403094675)) (lf 132504104607919) (lf 1941709) (lf 3227907)) (node (lf 102815008792731) (lf 66524816023577) (lf 6308806678) (lf 3293509)) (node (lf 8265006124671624773776) (lf 35738356244527) (lf 17248821465) (lf 12483354682))) (node (node (node (lf 368657) (lf 105565330604086) (lf 368657) (lf 368657)) (lf 4094042157) (lf 44535120453701) (lf 9445818464107210014896)) (node (lf 117110136316053) (lf 92484965266054652776169490) (lf 16040845519) (lf 3293453)) (node (lf 270233571774644244) (lf 136901614182553) (lf 51683154083866) (lf 3309933)) (node (lf 3020234789) (lf 140200686117023) (lf 136904835670185) (lf 10200743953))) (node (node (node (lf 647215) (lf 136351925076026) (lf 647215) (lf 647215)) (lf 8707709976289488486564) (lf 8560262142083443753096) (lf 1153058409375531192)) (node (lf 819742003734659206) (lf 846777897163456660) (lf 132505178579145) (lf 3244315)) (node (lf 6375596059) (lf 104466222637210) (lf 1843405) (lf 12080021509)) (node (lf 30239724199971) (lf 292768064666468384) (lf 1941613) (lf 14630920282)))) (node (node (node (node (lf 1335443) (lf 128653061865496) (lf 1335443) (lf 1335443)) (lf 128105521160357) (lf 1613893) (lf 7584211023)) (node (node (lf 1712273) (lf 131955623329876) (lf 1712273) (lf 1712273)) (lf 1450033) (lf 7315497035) (lf 17249018097)) (node (lf 7969822186296669536392) (lf 35737953558553) (lf 46734747664404) (lf 3211569)) (node (lf 35736342732825) (lf 12685107373) (lf 1144037465621479582) (lf 2080773))) (node (node (node (lf 319495) (lf 100067638165556) (lf 319495) (lf 319495)) (lf 102815948431523) (lf 954875284410613892) (lf 1974385)) (node (node (lf 46730922074131) (lf 17047617648) (lf 46730922074131) (lf 46730922074131)) (lf 132504104607913) (lf 6376005711) (lf 3318163)) (node (lf 120407194820755) (lf 101717107974297) (lf 136903762026697) (lf 3244363)) (node (lf 2885984291) (lf 34638576148527) (lf 884772) (lf 14227767303))) (node (node (node (lf 630829) (lf 123157516910646) (lf 630829) (lf 630829)) (lf 7315365933) (lf 43985364615176) (lf 679987)) (node (lf 30238247673875) (lf 29140480991253) (lf 53331750412361) (lf 3244303)) (node (lf 10805813397) (lf 1531963) (lf 14967070923) (lf 3252619)) (node (lf 95119098552483) (lf 140200551866543) (lf 1925227) (lf 12080021521))) (node (node (node (lf 1695889) (lf 119859653066816) (lf 1695889) (lf 1695889)) (lf 4228259887) (lf 58829979607107) (lf 17181802684)) (node (lf 18143619751945) (lf 34638307581975) (lf 8855446076609906966672) (lf 3244321)) (node (lf 3468267126628559306774) (lf 1548349) (lf 1008926177527169180) (lf 12482723845)) (node (lf 88858040197222780681601030) (lf 7121298999747529801888) (lf 7315742765) (lf 15704662122)))) (node (node (node (node (lf 1089541) (lf 98967321215016) (lf 1089541) (lf 1089541)) (lf 8560081976655523119240) (lf 5167947843) (lf 13503521126143666798638)) (node (node (lf 3422724115) (lf 128657491050586) (lf 3422724115) (lf 3422724115)) (lf 62126769446953) (lf 14027432139) (lf 17248952513)) (node (lf 17044376608787) (lf 66524279136281) (lf 118761551593620) (lf 3277117)) (node (lf 87045020344130017658339344) (lf 12953559221) (lf 6510329936) (lf 1105937))) (node (node (node (lf 1368199) (lf 116560312827956) (lf 1368199) (lf 1368199)) (lf 129205167022243) (lf 5302198343) (lf 62129722499121)) (node (lf 46731190542357) (lf 3959857203) (lf 7449731147) (lf 3211529)) (node (lf 981871590655615122) (lf 101717107875993) (lf 123709622395033) (lf 3211601)) (node (lf 11208532131) (lf 106115691405495) (lf 7449665575) (lf 15704342535))) (node (node (node (lf 1679505) (lf 17047142454) (lf 1679505) (lf 1679505)) (lf 12684992683) (lf 128107132035269) (lf 2089143)) (node (lf 30238650327059) (lf 270246767524986916) (lf 62128917192777) (lf 3178773)) (node (lf 1548445) (lf 2287666513556575436826) (lf 15101288661) (lf 1089543)) (node (lf 774711505958748292) (lf 9371810785588751548574) (lf 495455339819909162) (lf 12482723857))) (node (node (node (lf 1433759) (lf 136352327729216) (lf 1433759) (lf 1433759)) (lf 7449468967) (lf 113813212455107) (lf 141304358887647)) (node (lf 252219172996677640) (lf 279253966913847318) (lf 5704933443) (lf 3227941)) (node (lf 14966595743) (lf 33539064504349) (lf 53332690034719) (lf 14227767301)) (node (lf 819750800901554310) (lf 9445602264933327044768) (lf 16175177963) (lf 16644186232))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 100065759117336) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 252227970163589156) (lf 5570601027) (lf 16175177933)) (node (node (lf 139273) (lf 128656283091016) (lf 139273) (lf 139273)) (lf 12819243183) (lf 129207314800843) (lf 1153061708313116862)) (node (lf 101715094446217) (lf 855785096552431766) (lf 6107586627) (lf 3227943)) (node (lf 14966841503) (lf 11658630518499183001628) (lf 12913153249393756454942) (lf 15033475168))) (node (node (node (lf 1122437) (lf 116559507521576) (lf 1122437) (lf 1122437)) (lf 58827831877675) (lf 5704884293) (lf 140203907735727)) (node (node (lf 3422773267) (lf 131956428636256) (lf 3422773267) (lf 3422773267)) (lf 132503030849709) (lf 1712333) (lf 3187075)) (node (lf 10404224882845128286226) (lf 66524279119897) (lf 6308905030) (lf 3178821)) (node (lf 123708011454621) (lf 7084401006900703232156) (lf 15101321433) (lf 12080701492))) (node (node (node (lf 79791760605864921497911300) (lf 136351522422836) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3288703019) (lf 113263121064070) (lf 141303419363561)) (node (lf 99516071190675) (lf 3691405331) (lf 16040730831) (lf 3195149)) (node (lf 2214830101) (lf 136901614280873) (lf 1794139) (lf 3342687)) (node (lf 29140078338083) (lf 106115691372703) (lf 7382548518) (lf 16644104312))) (node (node (node (lf 1679533) (lf 123157785346106) (lf 1679533) (lf 1679533)) (lf 12684992677) (lf 8560226109437932765320) (lf 16711884985)) (node (lf 87421443301523) (lf 103366442524820) (lf 123709085573321) (lf 3277079)) (node (lf 6375612447) (lf 279255615845777434) (lf 1794253) (lf 1187973)) (node (lf 30239724216359) (lf 35738356260897) (lf 1071986469458493610) (lf 14227767313)))) (node (node (node (node (lf 1204359) (lf 116558433779736) (lf 1204359) (lf 1204359)) (lf 97318121824421) (lf 13624713411) (lf 7584211051)) (node (node (lf 1187977) (lf 119860995244116) (lf 1187977) (lf 1187977)) (lf 16040452263) (lf 1053962173263995074) (lf 17249067201)) (node (lf 119309428007049) (lf 31339772813337) (lf 5704925252) (lf 3260715)) (node (lf 53328528793629) (lf 103916399665325) (lf 140202699612319) (lf 16107217008))) (node (node (node (lf 1105927) (lf 131952670539816) (lf 1105927) (lf 1105927)) (lf 10994736874783114616866) (lf 117111747322053) (lf 1144046262788374702)) (node (node (lf 84672462880915) (lf 136355146301546) (lf 84672462880915) (lf 84672462880915)) (lf 106114751766697) (lf 1695823) (lf 3252619)) (node (lf 102814874558611) (lf 66524279021593) (lf 123709622493385) (lf 3342661)) (node (lf 8265006124671490523280) (lf 35738356244511) (lf 9445746397715736690848) (lf 12885426183))) (node (node (node (lf 368645) (lf 109963377180726) (lf 368645) (lf 368645)) (lf 7315267629) (lf 43985364631620) (lf 9445818464107209818288)) (node (lf 117110136348821) (lf 1482805) (lf 8781650092566125297862) (lf 3326221)) (node (lf 10537361557) (lf 9150449853405433594024) (lf 51683154018330) (lf 3342701)) (node (lf 3557105701) (lf 105015911309487) (lf 136355549880520) (lf 10201735192))) (node (node (node (lf 9961593105864873607174) (lf 17047175226) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1433647) (lf 1663051) (lf 2105581)) (node (lf 1253401) (lf 1499191) (lf 132506252353741) (lf 3277083)) (node (lf 4228112407) (lf 855787295844155546) (lf 1843357) (lf 12080685108)) (node (lf 3154436131) (lf 292768064398032928) (lf 7584194667) (lf 15033171985)))) (node (node (node (node (lf 1597587) (lf 131951596797976) (lf 1597587) (lf 1597587)) (lf 128105521160329) (lf 46734143692867) (lf 7584210991)) (node (node (lf 1204243) (lf 136353669906516) (lf 1204243) (lf 1204243)) (lf 62126769446959) (lf 5436448837) (lf 17249018081)) (node (lf 7969822190145161576584) (lf 66524816023607) (lf 5704810516) (lf 3244337)) (node (lf 53328528777241) (lf 12685107357) (lf 1144037465621381278) (lf 2080901))) (node (node (node (lf 581639) (lf 102266661453876) (lf 581639) (lf 581639)) (lf 129204227498147) (lf 954875284611965060) (lf 62129856946257)) (node (node (lf 46731190509587) (lf 17047683192) (lf 46731190509587) (lf 46731190509587)) (lf 8855234388183685070992) (lf 7449747535) (lf 3326211)) (node (lf 120409073901723) (lf 136901614297269) (lf 119311307448473) (lf 3293515)) (node (lf 3422855203) (lf 34638576148511) (lf 557092) (lf 14228185172))) (node (node (node (lf 9887797121271134814212) (lf 128655075131446) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3984766962290204688420) (lf 128106595147973) (lf 671794)) (node (lf 30238650343447) (lf 33538930286629) (lf 62128917192783) (lf 3260687)) (node (lf 12684894365) (lf 34638710399027) (lf 14967070875) (lf 3187075)) (node (lf 99517145063587) (lf 140200551866527) (lf 60480388161610) (lf 12080783412))) (node (node (node (lf 1302663) (lf 123158187999296) (lf 1302663) (lf 1302663)) (lf 7449485359) (lf 12175256455500821782594) (lf 17249067247)) (node (lf 252219172996694036) (lf 279253966913945638) (lf 8855446076609772716176) (lf 3277089)) (node (lf 10805829787) (lf 35738222026805) (lf 1826911) (lf 12483338298)) (node (lf 100616656707747) (lf 9445602264933595545776) (lf 7584194637) (lf 16107044881)))) (node (node (node (node (lf 73733) (lf 100066832859176) (lf 73733) (lf 73733)) (lf 8560118005452542083208) (lf 5704818755) (lf 140203907735787)) (node (node (lf 5570207763) (lf 131956025983066) (lf 5570207763) (lf 5570207763)) (lf 91880723694654925561987088) (lf 13758980293) (lf 17248821441)) (node (lf 32437539397651) (lf 35737953542185) (lf 6376022087) (lf 3309885)) (node (lf 87046200935750735069642768) (lf 12953559213) (lf 6510329888) (lf 1187975))) (node (node (node (lf 1630343) (lf 119858847760436) (lf 1630343) (lf 1630343)) (lf 837765199746654370) (lf 598087) (lf 62129789829200)) (node (lf 46732801155093) (lf 3557187619) (lf 6375989319) (lf 3227913)) (node (lf 981886983818403986) (lf 106115288703145) (lf 136903761928345) (lf 3244369)) (node (lf 11476967587) (lf 106115691405487) (lf 901190) (lf 15704580202))) (node (node (node (lf 1286277) (lf 105565599039546) (lf 1286277) (lf 1286277)) (lf 15906218155) (lf 128107668906181) (lf 17047683254)) (node (lf 2080563219) (lf 270246767524986900) (lf 101553310987325458780586000) (lf 3195157)) (node (lf 1302559) (lf 279256166205636650) (lf 1843419) (lf 1106053)) (node (lf 810742502000967812) (lf 9371810785588751483038) (lf 59380809154602) (lf 12483436602))) (node (node (node (lf 1695903) (lf 17047224384) (lf 1695903) (lf 1695903)) (lf 7449600047) (lf 129206509478091) (lf 141304358887615)) (node (lf 88520954929301) (lf 12819308727) (lf 5704933395) (lf 3309861)) (node (lf 10671579287) (lf 35738221977645) (lf 6510338127) (lf 14228168788)) (node (lf 1384489) (lf 9445602263833815416992) (lf 132507057873101) (lf 2080785))))) (node (node (node (node (node (lf 1204357) (lf 102264782405656) (lf 1204357) (lf 1204357)) (lf 252224121671548936) (lf 5033746499) (lf 16175177901)) (node (node (lf 270353) (lf 131954818023496) (lf 270353) (lf 270353)) (lf 12819226795) (lf 129207314768067) (lf 17249067257)) (node (lf 119307280490633) (lf 1515577) (lf 6107586579) (lf 3309863)) (node (lf 8191210140627843104918) (lf 106115557187765) (lf 140202833862863) (lf 15704342533))) (node (node (node (lf 1220741) (lf 119858042454056) (lf 1220741) (lf 1220741)) (lf 58827831894059) (lf 97926090784102505085681668) (lf 140203773485263)) (node (node (lf 3025491222364862709779) (lf 136354475212896) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 106114751783081) (lf 15906513101) (lf 3195139)) (node (lf 10404368998033204142098) (lf 35737953443865) (lf 6308904982) (lf 3195205)) (node (lf 123708011454617) (lf 1564735) (lf 15101321377) (lf 12214919222))) (node (node (node (lf 110512261243017) (lf 17047126068) (lf 110512261243017) (lf 110512261243017)) (lf 3020251173) (lf 113263053914246) (lf 141303419347177)) (node (lf 117110136283283) (lf 3959840803) (lf 14966972619) (lf 3244301)) (node (lf 4093911069) (lf 136901614280857) (lf 52232909905947) (lf 3178861)) (node (lf 3020202019) (lf 140200686117047) (lf 136905372803241) (lf 2080775))) (node (node (node (lf 918828892453732484) (lf 128655343566906) (lf 918828892453732484) (lf 918828892453732484)) (lf 15906218149) (lf 8560262138234951729288) (lf 141303956054201)) (node (lf 100615985504407) (lf 101167217803412) (lf 132506252353743) (lf 3162395)) (node (lf 2080595991) (lf 105015911211163) (lf 1794205) (lf 10201636888)) (node (lf 3154452519) (lf 292768064666533936) (lf 129758144315562) (lf 14228267092)))) (node (node (node (node (lf 1335431) (lf 119856968712216) (lf 1335431) (lf 1335431)) (lf 128104447402149) (lf 13624729795) (lf 62129856929871)) (node (node (lf 1319057) (lf 123159530176596) (lf 1319057) (lf 1319057)) (lf 16040583343) (lf 1679437) (lf 141304358904001)) (node (lf 6789122479188201341064) (lf 66524279136309) (lf 5704925204) (lf 3309867)) (node (lf 35736342749209) (lf 103916399665309) (lf 1144037465621479630) (lf 16643981317))) (node (node (node (lf 73735) (lf 136350717116456) (lf 73735) (lf 73735)) (lf 102816082665643) (lf 918844288368394372) (lf 1080995317913600174)) (node (node (lf 1220629) (lf 17047568490) (lf 1220629) (lf 1220629)) (lf 132503030833321) (lf 5436465227) (lf 3260675)) (node (lf 120409073885339) (lf 106115288719541) (lf 136904298930389) (lf 3162443)) (node (lf 1335331) (lf 35738356211759) (lf 7315431461) (lf 12886007872))) (node (node (node (lf 368669) (lf 116560447045686) (lf 368669) (lf 368669)) (lf 4094009381) (lf 40136872591368) (lf 9445818464106941382832)) (node (lf 7822122132367603810436) (lf 31339638579237) (lf 1712209) (lf 3162383)) (node (lf 12684861595) (lf 9150449853405433594008) (lf 50033282596890) (lf 3285391)) (node (lf 3557138469) (lf 105015911309471) (lf 136355549880488) (lf 11274616849))) (node (node (node (lf 1302673) (lf 109964048269376) (lf 1302673) (lf 1302673)) (lf 3288719403) (lf 58829979623499) (lf 2105533)) (node (lf 18143619768341) (lf 34638307680279) (lf 132506252353737) (lf 3178785)) (node (lf 6375596055) (lf 103366643761306) (lf 1745101) (lf 12214255621)) (node (lf 3691307043) (lf 292766964886405152) (lf 62129722712109) (lf 15033573472)))) (node (node (node (node (lf 1597603) (lf 136349643374616) (lf 1597603) (lf 1597603)) (lf 6789194545579406164104) (lf 4899512387) (lf 7449960527)) (node (node (lf 1543675923) (lf 17047388244) (lf 1543675923) (lf 1543675923)) (lf 35737416605737) (lf 7315529805) (lf 17249018049)) (node (lf 7969822190145161560200) (lf 31339772715033) (lf 14564368533) (lf 3309873)) (node (lf 53330676293661) (lf 106115557138605) (lf 1843297) (lf 139271))) (node (node (node (lf 1122439) (lf 105565196386356) (lf 1122439) (lf 1122439)) (lf 129205167038635) (lf 1630279) (lf 62129856946225)) (node (lf 46732801122323) (lf 8855301943827497320592) (lf 5302214727) (lf 3350935)) (node (lf 120409073868947) (lf 106115288719529) (lf 136903762026649) (lf 3342667)) (node (lf 2886000675) (lf 11732417495893935505438) (lf 7248314404) (lf 14630838362))) (node (node (node (lf 1286289) (lf 131953610063926) (lf 1286289) (lf 1286289)) (lf 11879686315) (lf 128107132035271) (lf 2089209)) (node (lf 2080579607) (lf 31339638464533) (lf 53331750395977) (lf 3293455)) (node (lf 1319069) (lf 33539064487963) (lf 14698504347) (lf 3219847)) (node (lf 99517413499043) (lf 7084410014100092207262) (lf 60480388161578) (lf 12214255633))) (node (node (node (lf 1433735) (lf 128655746220096) (lf 1433735) (lf 1433735)) (lf 3154468903) (lf 12175328513094859710530) (lf 17249067231)) (node (lf 252215324504653832) (lf 279253966913945622) (lf 696403) (lf 3178789)) (node (lf 10805829783) (lf 35738222026797) (lf 6510338139) (lf 12885991488)) (node (lf 100617059377319) (lf 9445602264933595545760) (lf 7584194605) (lf 16107315312)))) (node (node (node (node (lf 172037) (lf 102265856147496) (lf 172037) (lf 172037)) (lf 8560118009301034123400) (lf 46734412161093) (lf 132507192090831)) (node (node (lf 1812127763) (lf 136354072559706) (lf 1812127763) (lf 1812127763)) (lf 91882494582086001678942224) (lf 1679563) (lf 141303419248833)) (node (lf 50031738724379) (lf 35737953542169) (lf 6376022039) (lf 3277119)) (node (lf 106113677910169) (lf 12953559197) (lf 53332622835744) (lf 10201653272))) (node (node (node (lf 1122313) (lf 123157382692916) (lf 1122313) (lf 1122313)) (lf 1053937981860438178) (lf 581699) (lf 62129789829168)) (node (lf 46732801187861) (lf 3557187603) (lf 7449731143) (lf 3260681)) (node (lf 1286173) (lf 106115288703129) (lf 1117015867454554312) (lf 3260753)) (node (lf 1351717) (lf 106115691405471) (lf 901158) (lf 16107044871))) (node (node (node (lf 1417349) (lf 109963645616186) (lf 1417349) (lf 1417349)) (lf 11879686309) (lf 128106595131529) (lf 2039929)) (node (lf 3691175955) (lf 252230719546621972) (lf 101553901283135817486237712) (lf 3227925)) (node (lf 2214846491) (lf 279256166205636634) (lf 14698586317) (lf 139269)) (node (lf 1368103) (lf 9371810785588483047582) (lf 60480320782378) (lf 12885426193))) (node (node (node (lf 1695919) (lf 116561655005256) (lf 1695919) (lf 1695919)) (lf 4058562945784431853606) (lf 129206375243971) (lf 141304358756543)) (node (lf 119307280507029) (lf 105015642742935) (lf 745555) (lf 3326245)) (node (lf 12819095707) (lf 35738221977629) (lf 6510338079) (lf 14630469637)) (node (lf 26940786663461) (lf 1597507) (lf 132507057873069) (lf 2080913))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22de1878315106d 0x22dc42583211065 0x22ee18382e31173 0x212c45ec3291039) (w 0x2306190884a917f 0x1b2461c40d0bc1 0x1d5c36848c58da2 0x231e002806d0d4e)) (q (w 0xdaa464c1ef03e2 0x180403348cb870e 0x1d5439c48cd8c06 0x1c22468c72f119f) (w 0x233c36748d3919e 0x23560df85b2919f 0x1a8c46bc7550d85 0x236e00288d980aa))) (q (q (w 0x121c2f348dd817e 0x2386351800491bf 0x1b12471c60d0b7d 0x239e02a88e58d52) (w 0x128403348e98da2 0x23ae2f185e904d2 0x19a476c3951199 0x73c46c48ef8aca)) (q (w 0x162c04048f1800a 0x19d433948f38b1a 0x23de0f482f491eb 0x1b247cc0d905ed) (w 0x2bc28748fb875e 0x38406f88c891fb 0x10dc209841091ff 0x104c2da49018a1a)))) (q (q (q (w 0xdb6117836c9207 0x8aa482c5ed0bad 0x13e432a490784de 0x242e21185b49213) (w 0x1c32486c4a900cd 0x19ca386c6ed0e9e 0x2446346890f8736 0x1442489c39b07f9)) (q (w 0x1104292491589f2 0x246627f8581122f 0x110429284c10b79 0x8400f82de9237) (w 0x1c163a98704923b 0x247e01180210b69 0xff2490c39d00cd 0xf0446549238566))) (q (q (w 0x8c00f89149197 0x249627b8510922b 0xdaa493c023003e 0xacc1fd49298722) (w 0x24b61c5836a9257 0x1ba223dc47b0821 0x1d5437346e98eae 0x24be30380668dcf)) (q (w 0x1dea498c28b0101 0x10f42e14933924e 0x24be302892e926b 0xdaa49bc6050ca1) (w 0x15dc2a5493986e6 0x18e42d0493b89fe 0x1adc36c493d87da 0xe1c17146b780da))))) (q (q (q (q (w 0x248e19e89228db3 0x1c7a49fc43d0b79 0x167238fc6d50e9e 0xacc1fa49418aee) (w 0x25160ab892e9287 0x4524a3c39b05c9 0x23ba4a4c349034e 0x19cc1ce88ef8ace)) (q (w 0x252c30388ee9297 0x253e2548432929b 0x12ac4a8c56d00cd 0xe7e1cf892092a7) (w 0x24863398571125d 0x1a6c490856f073d 0x103424e843292ab 0x1cbe3aa872e92af))) (q (q (w 0x48c239846f11b5 0x8a42a58549023e 0x108c2d84959844a 0x257605e82dc92b7) (w 0x1fda4afc3c707f5 0x257c3ec49618ca2 0x259621e852492c7 0xafc470c6a511c1)) (q (w 0x25a605e850e92cf 0x1b0c02a496b89ee 0x25be2f6895a92db 0xc8415d837505b5) (w 0x77c21b85c092e3 0x193c10d84650c16 0x24c048808d0b92 0x182c0ef85c092e7)))) (q (q (q (w 0x171c327821b087a 0x17060498091011a 0x20c06980d51191 0xbda2e3c7990ec2) (w 0x1d8404182b911fe 0xba24bac7d90f32 0x25d43ea83910a2e 0x1c403783a707ae)) (q (w 0x15d447f852a92eb 0x1e643b080830d0a 0x16ec3ff86170c16 0xae42e382f692ef) (w 0xcf41a487d50f9a 0x1f644bb83a712ea 0x1ffc30b81bf0cb6 0x25de1ba83e892eb))) (q (q (w 0x105c49f89751269 0x25cc3f184230fce 0x25d63f981bf0826 0x25d410b81df1269) (w 0x25cc3f18091011a 0x1f5249ac1bf0826 0xc5418787e11226 0x23c3ff865b0fb2)) (q (w 0x1fec49a83070122 0x104c4b987e30b82 0x1f8a2e0c1bf0b62 0x2e416e4935887a) (w 0x24d649a85bc8173 0xc8418789630fc1 0x24d24b1c091011e 0x1934328860b0b92)))))) (q (q (q (q (q (w 0x24c04885c10bd6 0x6441d883ec8b83 0x25ce34487fe926b 0x177c2eb849308e9) (w 0x17064b985c08927 0x3842efc2b905ed 0x1b40f9829d0762 0x20c36887030e26)) (q (w 0x143a381c2710f32 0x15421380b509fa 0x1a9c3628727000a 0x85c18387030d52) (w 0x100424a844b0962 0x16f431e863f03be 0x24404680830b7e 0x1c0e0fe87990ec2))) (q (q (w 0x3da4b9c4db0c79 0x1402284270166 0x171c35186bb0e56 0x1f6435286a90d66) (w 0x1bdc37c86fd0f9a 0x1f540e883430662 0x92410b8703060e 0x100424a844b0962)) (q (w 0x18f431f81df0362 0x20c2d885bf0b7a 0x1e643b08091011a 0x17b430681fd037e) (w 0x17063f985c10fee 0x171e127824907dd 0x1ace02a88d70e01 0x5ca381c8e900d9)))) (q (q (q (w 0x37c08d857f0762 0x1d5c353411b832e 0x235e2f685b082e7 0x1f64474c0d901f1) (w 0x23a219ac307066a 0x19643ec4317862e 0x1540ca87cd062e 0x1435186a50d86)) (q (w 0x1e643b080830a06 0x14dc3e6852f0fde 0xcd40cc87e0862f 0xb0432a43358682) (w 0x25d61c887dd11d3 0x19643ec833505c6 0x70c0e581bf062e 0x105c21081cd0faa))) (q (q (w 0x1f34020852f0fde 0x1f4421187e70a6e 0x2ec46d43178b82 0x1e643b080830166) (w 0x107427b850f066b 0x14f43f387cd084a 0x72c18b87e30a66 0xc5e2e087d10386)) (q (w 0x2442f585ed12c1 0x199c33485b10126 0x2bc17345338fe6 0x199e27b85110a6f) (w 0x199c3f3851705cd 0x19a627d83348ccf 0x6fc18b85330ccd 0x17043e881cd0faa))))) (q (q (q (q (w 0x14342f88668862f 0x3ea299c5b10a2a 0xcb40cc83ef0406 0x199e21285b08407) (w 0x80c3f046698be2 0x14dc101c3730736 0x13ec27e88da92c3 0xba44ba87d892f3)) (q (w 0x19524bac1090666 0x107419a497b8592 0x1f3433485330a1e 0x1f9c27b81bf12ea) (w 0x72c0e181cd0faa 0xcd63f985c10fa2 0x13dc19a88fd05cd 0x7343ea81bf0fce))) (q (q (w 0x236219ac5c10fa2 0x105c07d80050326 0x1fbc29687e30082 0x20c1cd82030fc2) (w 0x70c0e587990ec2 0x80e19681cd0faa 0xb9a299c50312f5 0x6fc4b048d98196)) (q (w 0x25ee1d482f692c3 0x113c22884950405 0xb9c057843d0082 0x25843f7852d0fc6) (w 0x1f341c887dd0a66 0x6fc0e687d511b2 0xc5c3fd85c10fa2 0x1f540df82e3066a)))) (q (q (q (w 0x80e2e087d1039a 0x2382296c65b0ffd 0x145c19a45338a02 0x105c21c844e866b) (w 0x258621085b091b3 0x1f540df833505d1 0xcd62e087d1039a 0xf9a4bec0cb05d1)) (q (w 0x1f741d482f503fe 0x6fc4ba83910ca6 0xccc3ec8373060e 0x7343ea833f0fc2) (w 0xf8c296835092eb 0xc5c101833512ea 0x1f82101c5c10fa2 0x1f5419a82030736))) (q (q (w 0x80e2e087d1039a 0x190a18bc32f07f9 0xb0417b433589b6 0x170627b850e8a5b) (w 0x15624bac6890ce5 0x13dc32a497f8916 0x16ca4c1c2c11303 0x15dc2cd49858bda)) (q (w 0x14324c4c4db130f 0x108c286498b89ee 0x263e14d863e931b 0x24430e85fb0c99) (w 0x36429349918126 0x265617287d49327 0x3444cbc4f70a4d 0x266e21187e29333))))))) (q (q (q (q (q (q (w 0x26663f385751331 0xb7a4cec1990b39 0x26343f1499f839a 0x268e0e685b49343) (w 0x4444d2c0af0b81 0x1f624d3c08f011a 0x26ae4c989a98cb6 0x16544d389ad8f9a)) (q (w 0x13dc2ba807300de 0x266a4ccc7e71332 0x143421b841308c6 0x24c04685a50a4a) (w 0x16963f384f70aea 0x19524d3c4f712c9 0xdd41af49af8572 0x1f543f083a91363))) (q (q (w 0x66c2ce49b38fb2 0x1bac09389b307c6 0x1aac35286ad0dde 0x100405f80050d46) (w 0x14342e0809701c2 0x1d8404185270a4a 0x1f643ea84f70f32 0x1bbe0f785be8d5b)) (q (w 0x240627b89010a49 0xe2c36888fb0fc1 0x1f74353836b0d52 0x640d786ad000a) (w 0x2bc46480ad05ea 0x25c07084010882 0x149428685c101a2 0xc3c15c89010a4e)))) (q (q (q (w 0x20c3ce87650faa 0x13dc2ba87990ec2 0x1a9e07687fb0fb2 0x304354c1450b39) (w 0x1435186a50db6 0x14342e080970802 0x1e643b085270a4a 0x1a8e16680ed09ee)) (q (w 0x1a8c05681af0031 0x149c2e080d1015e 0x1a042a086a71202 0x154c2aa86570cb6) (w 0x1fbc2c889990a8a 0x1bc3ce87650b4a 0x1f9c27b857500e6 0x244c3f045a58ffe))) (q (q (w 0x2440478307062a 0x1a960e682da8d47 0x16fa353c4db0b35 0x2f416f46ad83d2) (w 0x24060e685b291f7 0x244e1a680cb06a1 0x19ca4ccc0c705d1 0xae416d49b38bd6)) (q (w 0x26de30685bc936b 0x244047868d12bd 0x15842b4859092bf 0x16462d2807300de) (w 0xb043ea88cb0fb9 0x152c32a81190572 0x26e633685e08b4b 0x4c00a823f0912))))) (q (q (q (q (w 0x16c02c80570276 0x1be039807100de 0xda403785571371 0x26ee337836b0cea) (w 0x104c23182031309 0x13dc49f850d0fc6 0x5c22385610fce 0x26ec3f9823f0c1a)) (q (w 0x19d41b4836b00de 0x1c43ce80590fee 0x19bc049808d00e6 0x118c3f140598d12) (w 0x1c60df85b480df 0x1ce27f85770a4d 0x26aa3f9c4ff0a4d 0x1f343f784ff0aee))) (q (q (w 0x15dc4b249ab8ffe 0x14d43f189bb89fe 0x16c3f785731356 0x266a4d5c7eb00ae) (w 0x1f9c28689ad0a76 0x26ac3f584ff0ad2 0x182c49f499b8ffe 0x26f621e8528935b)) (q (w 0x1b24dfc5691355 0x1a8c3ea46d38da6 0xbd2351c30712c6 0x170a4b1c2f711fe) (w 0x14ec3f1841511fe 0x1d8429180d90f9a 0x23224e0c7990106 0xbec17b843f058a)))) (q (q (q (w 0x20c3b089c10a52 0x23242df42fb8f32 0x1f8c29d87cd0166 0x1d84294843d087e) (w 0x17123f1c7990106 0x182c3f1852305e6 0x1a8c17d83a70d0a 0x160427f85c10a1a)) (q (w 0x26a43f587ff0b06 0x266c3ff89bf0fce 0xbee4d585ab0b22 0x14bc29c89a10fcd) (w 0x1fac27f82fb0ff6 0x13e44c642fb9356 0x14e634585ac8a5f 0xae42d5c4ff0ca9))) (q (q (w 0x1f8e32b87fe8b8b 0x169627f85770b49 0x3443ea80cb0221 0x1f3432a85270572) (w 0x1f642d287e1133a 0x13fc2bb87ff0cb6 0xbec3f5808f011a 0x1ffa2d2c5690fde)) (q (w 0xbec2d285730a72 0x24c047805700b6 0x6642d140578b22 0x1643ee405b89b6) (w 0xbee211844c80b3 0x1ba2d2c34907e5 0x24c0468437087a 0x266e14d864280df)))))) (q (q (q (q (q (w 0xbea4d0c5f70b65 0x14324d5c4db087a 0x23fc4d449bf8826 0x1bc48d85c30a52) (w 0x1d842868413083a 0x1ffc27b87990106 0x257c3ec406f8fce 0x1a8e34683070d46)) (q (w 0x1f744e0c2bb05b5 0xdcc1cd838b0faa 0x80c2d985eb12ea 0x1f523eec68d1322) (w 0xe9c06887d90bbe 0xfec087895f0736 0x11942e7834907fa 0x1f7428680af0826))) (q (q (w 0x23434686a30a1e 0x1fec0498091011e 0x15043f384f70ffe 0x1f8c2ae806f0a7e) (w 0x1a12351c0570ac2 0x182c1d383a900b2 0xae446485bf05ea 0xd0c0c887d90faa)) (q (w 0x43c2ce83070676 0x1d840688523012e 0x1e64047808d0106 0x1fbc21f84410b22) (w 0x16605780570aba 0x1542fb82990c85 0x20c3b08599032e 0x85c18187d88fbb)))) (q (q (q (w 0x171c1838315021e 0x6fc048808f011a 0x1f5418382e68607 0x1540a480bf07de) (w 0x18e42d981bf0606 0x1b143ee85a30c6a 0x185403686d10eae 0x2bc3cc80830ec2)) (q (w 0x2d446489a88607 0x18e63cc80830ec2 0xfac19083731329 0x1b3c036827907da) (w 0x18ec02a86c30eaa 0x85c0df85b30bee 0x24404680830ec2 0x23221f5c1df0f32))) (q (q (w 0xd0c3ec87d5016e 0x1e6404187610676 0x19042cc83ea8d8b 0x1d54367806d052a) (w 0x16cc2fb80550d86 0x18e43628217037e 0x15fc18185bf03be 0x1fdc2e780590a4e)) (q (w 0x1e6404880830ec2 0x1ffc057843f0882 0x24c20984650a1e 0x1f842868425011a) (w 0x150429f84370d46 0x1f9c27b87fb00de 0x15c2ae87ef0ac2 0x7a44d440598fc6))))) (q (q (q (q (w 0x17ac326860b0b7e 0x172410187d10b66 0x1ffc02c86891322 0x234286841308ca) (w 0x1f9c27b80930122 0x1f8c2ae806f0a7e 0x16621b80570ac2 0x38c36a874f0dc9)) (q (w 0x25c2bf808d80da 0x14a4292827b11fe 0x143c2de891b0b86 0x3b402c850d083a) (w 0x20c3b0806f0a82 0x1f8c2ae87ef0f32 0x15c2b087e709ee 0x166206848a80af))) (q (q (w 0x1952037c7550d9d 0xae442440838576 0xac28d40e38576 0xec4984203804e) (w 0xfae225859a8607 0xb04225c3a905e9 0x129e25384f08a7f 0x19a31cc56b12a1)) (q (w 0xf62351c5710ade 0x18221ecc3db00f6 0x1c42031c06300c2 0x23aa1edc06d00de) (w 0x53e1b88369029e 0x225a361c4ff1119 0x24fc43f46c58cb6 0x1b460ef82168d9f)))) (q (q (q (w 0x18fc2df81bf0526 0x8ec1b446e58b66 0x137c467806c8ec3 0x1b438f83b68f33) (w 0x1c7e3098615076f 0x225a3e8c1df05f1 0x9641b447dd8d1a 0x36418d80f88fc3)) (q (w 0x1f8e01f8047101a 0x43a3fbc657112d 0x6f40ee47ff808e 0x38438f85be919f) (w 0x77c44982f905ea 0x6fc11082170b92 0x2242475c30f05b6 0x6fc36849318bda))) (q (q (w 0x172c29e866a8da3 0x20ec15c88ea8cd7 0x1ecc1fa8373070e 0x213c1f183530fca) (w 0x19ac44a80470d8a 0xe2c33948eb8fba 0x1c7c17a49518bd6 0x149c29280e10b76)) (q (w 0x15d4479888d09fe 0x1ecc3f3860b0d0a 0x18fc38fc7b50fca 0x1b6441d82b9061e) (w 0xf8c1a982110cba 0xa4c44a86c5109e 0xacc4498951054e 0x23ce3ee866b11d6)))))))) (q (q (q (q (q (q (q (w 0x8ec0df81fb0439 0x1834448814f0b66 0x1f9c3be86e50c16 0x254447986e58f6a) (w 0x23ac15982a71126 0x23ae3ee86c5008e 0xae416d86d105f1 0xe1c0c4883b0fc6)) (q (w 0x213c1fa83fb06e6 0x1d5c39346d18d8a 0x1c7c32989928e4f 0x197430586850aea) (w 0xa4c1f183530c7e 0xacc4498951054e 0x1fdc44a831b0da2 0x213c475880d01b2))) (q (q (w 0xbd2368c7dd0d8a 0x1ca238fc27304e2 0x239438947298ea6 0x14aa3f1c29d00aa) (w 0x15d406c82f90b76 0x1caa472c60b0d0a 0x5cc002472b8e86 0x11405886bb02e7)) (q (w 0xeda058c0f901ea 0x110421f80b102c6 0xbdc13c86ef0b7a 0x1ecc47280d905f2) (w 0xae41a987e50ef6 0xf8c2248307112e 0x1b1442787dd03fa 0xd24406833d1076)))) (q (q (q (w 0x13fc29240b18da2 0x1543a186ca876f 0x9f413d82f48d97 0x23ae12785b28da3) (w 0x168430585750d09 0x1b92479c4db0c82 0x69c02489510b9a 0x62444988f3111e)) (q (w 0xfdc14982b3054e 0x1f9c3be838707ea 0x1b14058887f0f6a 0x224a372c7f70fba) (w 0xa4c159818911e6 0x21fc1c583f507ee 0x85a479c7dd0162 0x1240df80d90fa2))) (q (q (w 0xdcc0d382db101a 0x1f9c3be83f507f6 0x18e23e8c2b90f6a 0x1f4415687e70efa) (w 0x20ec18788f3111e 0x1fdc44a80b10dca 0x1b963ee86c5109e 0x20ec15c88e5127d)) (q (w 0xc1c1a4833d101a 0x213c058887f0dca 0x2c644b87dd0d8a 0x1b2362c25d047d) (w 0x8dc1b4406f80de 0x1f4646686728dcb 0x17f62fe85ff00cd 0x45a3eec9450ce5))))) (q (q (q (q (w 0xc3447c47e7808e 0x239611b85e6861b 0x23ce32584c50ca1 0xff24a2c5fb0ce5) (w 0x179a4a8c38b0fba 0x11c08a495f890a 0x254634d89509323 0x2c605883c1112d)) (q (w 0x26560cc831f07d1 0x16ca4d4c257056d 0x255a4e1c2c303a2 0x127402c49578056) (w 0x76e01481da80b3 0x10d20eec02903b9 0xac21744358056 0x10ce0158432885f))) (q (q (w 0x7ea0fcc03b03f1 0x23c0d541fb8076 0xade04882b68357 0x3a2075c03901d5) (w 0x23c0d440e98072 0x241e12289068353 0x6b2024c0370091 0x24415a41ad811e)) (q (w 0x33e01380ce856b 0x13c2279c09309e5 0x24c27a44f18126 0x10c6015843089eb) (w 0x111a222c03d0889 0xac4a74447807a 0x24e04984a6929f 0x233a048c0911351)))) (q (q (q (w 0x7c06044a784b2 0x11600e80448183 0x138226fc08b09bd 0x7402144e18116) (w 0x10e04584dc803b 0x7ca213c023084d 0x840e841f38066 0xa76044829c83a3)) (q (w 0x672061c01f0185 0x21c0cd419d810e 0xa7e044829e8337 0x19aa150c0890541) (w 0x183449f44dd8696 0x233e34d894c8cd7 0x2322047c08f0fb9 0xc447f47dd8066))) (q (q (w 0x1aae35580049193 0x12357c6af0009 0x1ad400246b18d62 0x1ad63648054800b) (w 0x152363c6c700a9 0x1b5403640558d9a 0x1b636b806c8d93 0x1c02165c7190595)) (q (w 0x1d5438446cd8eaa 0x1b5e3ab86dc8dab 0x1c2a36ec7570df1 0x1d5c39846f98eae) (w 0x1c263ab87488e03 0x1b7a35ec7530d79 0x1d4c37d46df8ea6 0x1aae3a986aa8df7)))))) (q (q (q (q (q (w 0x1cfa35fc74f0d7d 0x1d3c357470b8e9e 0x1ad63a786b48d5f 0x1b02364c74f0d91) (w 0x1d0c39a46c18e86 0x1ac63a186b08e33 0x1b8a036c74300d9 0x1c8c37f46e38e46)) (q (w 0x1639180048dff 0x6202ac72300a9 0x1e400c40398072 0x1c8e3ac801880f3) (w 0x62016c02d0031 0xec00c4037806e 0xf601e80188077 0x6203ac0750031))) (q (q (w 0x1e6c00c407780ee 0x1cd63ce80188e63 0x6239fc7b70031 0x1e8400c47438f56) (w 0x1d3e3cf80188e93 0x623a9c7a50031 0x1ef400c47558f62 0x1d663e480188eaf)) (q (w 0x623cdc7c50031 0x1e9c00c479d8f72 0x1e863d780188f3f 0x623d2c7b50031) (w 0x3404040198f82 0x3e0078080801b 0x202008c0110101 0xbc02240818eba)))) (q (q (q (w 0x76017801c808b 0x72017c0850089 0x94024401d810a 0x1261408090808b) (w 0x1c8a048c029094d 0x1d6c01642818036 0xde0128036805b 0x1cd2253c7630e61)) (q (w 0x1d9404047238eca 0x1cc61dd892c8103 0x1d0a39ac7810e7d 0x1da43a4473f8eea) (w 0x1d263b3874e8e87 0x1d523a7c76d0ea5 0x1e243ab47538ef2 0x1d5e3ca87588eab))) (q (q (w 0x1e723acc7910f35 0x1dc43cf475d8f0a 0x1e063bb87a08ecb 0x623c4c77d0f49) (w 0xae44e140198f1a 0x1e760e585b28f37 0xb041d4831111ed 0x178412e85e88f3f)) (q (w 0x1e9624384108f43 0x1a9615d831d0d49 0xb9c172826503b5 0x158c3d080668f4f) (w 0x148417c47ab8aa6 0x14860f486550b86 0x16462c8855f0f55 0x1eae40780d910a1))))) (q (q (q (q (w 0x118a3d7c60d1145 0x191c2f047b18856 0x1d42ca47b58c8a 0x1f42c747b780f2) (w 0x9c173458f8b26 0x18342ea45938052 0x1ef645788b30f73 0x131c2f487a10479)) (q (w 0x17f42f044c780fe 0x8ec2fe85e28f83 0xcb4020820a8bfb 0x136426a87028f8b) (w 0x53e11d814e8f93 0x228247fc2c105e9 0x1a92496c8a90aee 0xc3c40e46a586ea))) (q (q (w 0xc8c419494d9036 0x16aa4a6c94d0632 0x16ac44649a98576 0x271615d89809387) (w 0x14824e3c5771079 0x109428645218582 0x272e35a86f49393 0x270e15d89c51385)) (q (w 0x9524e6c5f30f39 0x1aac37549cf8be6 0x195409282bd13a3 0x175a4e9c52702ce) (w 0x20c41f495992b2 0x34007873493ab 0x152a3f5c7eb0022 0xe7c33949d393a6)))) (q (q (q (w 0x15c42b789d7919a 0x22c04385a093b3 0x277609188da93b7 0x273a4efc9a9108d) (w 0x72c1bb8297044a 0x273e4ef88a0852f 0x1e443fd89d91159 0x1fee14d83348f23)) (q (w 0x277e14d831d07cd 0x166a4f0c29b07cd 0x1bc39249e389ae 0x279e267859a93cb) (w 0x78e0f381e3118d 0x1d324f4c5050ca9 0x1aaa3a6c5f900aa 0x13f447049eb8a0e))) (q (q (w 0x13e44b449ed89f6 0x27c628585b493df 0x275e2b2856713ad 0x273c4f9c561112d) (w 0x27d60e689c0939f 0x30a4fbc1cd0b71 0x136431e49f98dae 0x3401d49fb8bea)) (q (w 0x5ec1fc49fd8022 0x27fe05f82dc82f7 0xfa2500c2bb06f6 0x28161ba8a038322) (w 0x8b2503c2350bc5 0x1432116c1270e1a 0x143a20cc4fb0832 0x1aac386c4fd016e))))))) (q (q (q (q (q (q (w 0x1bc369896d0832 0x25b421285149413 0x4641af4a0b80de 0x9ec1024a0d86e6) (w 0x196442d4a0f84ea 0x21f41d4885a9423 0x273e4e289ce9427 0x1b4c355841912d9)) (q (w 0x13f40b94a1580de 0x28664b48a1789f6 0x10744b680b502e5 0x285c287850d084a) (w 0x3ea50dc06f118a 0x273c4234a1d8176 0x12fe25f8524939f 0x149a4fac32313e9))) (q (q (w 0x168250fc503013e 0x140c2934a2189a6 0x3c3ac4a23812e 0x289600787428eb3) (w 0x289e0b8857d1189 0x1146269843b08a1 0x34008800f0e9d 0x107c22944d38faa)) (q (w 0x22c04385a28fab 0x2f415d899e9453 0xaec1bd80b8933f 0xdee0e082de8173) (w 0x81a515c5010ca9 0x1b2437a4a2d839a 0x47c2a546f58336 0x28c62b0892c945f)))) (q (q (q (w 0x5840cd84d91395 0x166a0cdc59d0b36 0x2fc2e049cb89b2 0x102c22a842e9467) (w 0x277e1ba89de88ab 0x1f2251ac4f70a49 0x140429247c98116 0x28e63948426946f)) (q (w 0x143251dc1970b39 0x126431e4a3d89f2 0x5942d14a3f89b2 0x12742174a418b36) (w 0x1a94438442f881a 0x10942fa89f6893b 0x290e02a874093ef 0x82c10382710541))) (q (q (w 0xd40188528948b 0x1f441ce8638948f 0x292e2b4877c9493 0x1902526c9810ef9) (w 0x18f2527c08b0112 0x15b45244a518bda 0x294e0e689849493 0x152a52ac31f12b9)) (q (w 0x27c432a4a5789f2 0x296e0e68a5985be 0x297600780110071 0x297e17b827905f1) (w 0x12f4530c1711189 0x299615e865494c7 0x1d72478c1c911e1 0x1fbe3f7800f001a))))) (q (q (q (q (w 0x1b12533c491084d 0x29a61b5836f050e 0x29ae13b81b70455 0x29b61b5825b06e1) (w 0x2062537c15106dd 0x268c4184a7181b2 0x29ce20584469347 0x19cc1d083a31219)) (q (w 0xe841d18066921b 0x10fc22088c694eb 0x29de1b982e8918f 0x16ca53cc0cb05c9) (w 0x5fc1eb4a7b839e 0x29fe27b899294fb 0x2a06212841d11b5 0x73c0e48a83817e))) (q (q (w 0x7a43a14a858e1a 0x2a260f48204950f 0x27b4545c6f703a1 0x3440c4810e951b) (w 0x2a460d383fa951f 0x2a4e16f85af0a29 0x13dc39a85610f11 0x8e42f14a9589fe)) (q (w 0x73c1be82da952f 0x7dc1e183049533 0x2a7626d85a29537 0x2a7e14a86d10c7d) (w 0x1702550c1490b81 0x2a841f48aa3828a 0x2a9e24a898a954b 0x51e1f6814707cd)))) (q (q (q (w 0x2572554c4f90a1d 0xeb4502495d864a 0xa41cd82e8940b 0x3842934aab804e) (w 0x2abe22085bc955b 0x1d3c3b88a95135d 0x24003800b1556 0x2aae2018474952b)) (q (w 0x1c6a4a1c69b1285 0xe061c0871b8d6a 0x3d2558c0990249 0x1ddc0cc8309017a) (w 0x2ace3b880d9152a 0x2ad627f85771325 0x1cd2510c57d1441 0x1e2455bc5610aee))) (q (q (w 0x2a543bb899d1566 0x2ace00380090016 0x2ace55985690f09 0x25ae559896b0ef9) (w 0x1cfa525c5091495 0x6041d48ab386d6 0x344075817d05ee 0xc240058009000e)) (q (w 0x1dc415c8a950eee 0x2ae62ae813a82fb 0x1c1d38abb86d6 0x7bc50a4abd80ba) (w 0xdac1e98081095a 0x6c003855d0276 0x2afe3b1875b00ba 0xf7c1438ab906dd)))))) (q (q (q (q (q (w 0x2aec54a805d000e 0x37c070871f157e 0xbd455283ed06fa 0x1c55e83e905ee) (w 0x2a543bb830900ba 0x292c3be87710572 0x25ac3b381a10312 0x118c21e87789573)) (q (w 0x15d42d48525086e 0x8fa2d4c02b004a 0x1a1414480810c4e 0x157409d83710b52) (w 0xfa41d387950d16 0x240038ab906e6 0x1ddc184805f00ba 0x1df427b8771152a))) (q (q (w 0x1d9c0d081891496 0xea44bb408192d6 0x20439f41a18612 0x2400381890342) (w 0x2a543bb87710016 0x2dc0d888c68103 0x5741b982dd05b6 0x5f452f82f90a52)) (q (w 0x20408880d101d6 0x9c012801b000e 0x1ddc18487630eb6 0x25ac3b382b9152a) (w 0x292c3be84f70ee2 0x16a60c481108103 0x1f564738aa70fa9 0x1f524bbc4151315)))) (q (q (q (w 0x5cc0e081c5003a 0x1d8c3ad801b12ee 0x70616e82db016e 0x107c28882d90b69) (w 0x6c0e0837d11ce 0x27fa0e0c4f70ec6 0x71416d42d986fe 0x1054363817306fa)) (q (w 0x12cc06f844d083e 0x1bc21d85250a52 0x6c0e086b90d7a 0x1de427b87630eb6) (w 0x1d9c040853b05b2 0xae4525877d12d6 0x2a543bb87710612 0x149425982fa838b))) (q (q (w 0x1d6c0e288c50876 0x14ec3bc84f70ec6 0x1df44b587670102 0x38417b41c59496) (w 0xae418483b105f7 0x1bcc35e81c0882b 0x1c7c1f6819d0de2 0xb6420a81c5075e)) (q (w 0xc24040853b0ef2 0x1d9c15c8a950eee 0x1df43b8859712d6 0xf4c1b840819496) (w 0xa3c1ef41c18472 0x6841b98ab2838b 0x2c004800707d2 0x2a543bb87710612))))) (q (q (q (q (w 0x28242be8916883f 0x6c1f382490e3e 0x1e1427b87630eb6 0x105415c82d90102) (w 0x27041d488ff0362 0x1ddc3b8830906ea 0x5f408846f3952a 0x9c01283e90312)) (q (w 0xea44b587670612 0xe943bb83750ee2 0xb3402f805d06a6 0x74228405f952a) (w 0x1b8403786bf02fb 0x1afe38f80c30db6 0xbdc1f3809703fe 0x6444e082dd11fe))) (q (q (w 0x14d43bc83e9032e 0xdd4379878900be 0x2c00480070752 0x1ddc18487630eb6) (w 0x25ac3b382b9152a 0x17e3b880810f0a 0x1d6c16e86bf07cd 0x37c20a896b0ec6)) (q (w 0xc24040878505ee 0x1dc415c8a950eee 0x23140f586aa8d7f 0x239c363843b0872) (w 0x13fc2bb89e30a4a 0x1afc1be85610e6a 0x2c004801b000e 0x142420a87630eb6)))) (q (q (q (w 0x1e1417b80df05ea 0x2a543bb83090102 0xfa221cc7710572 0x107a35fc37f032e) (w 0x6240d5817902ea 0x7f41a6810f083f 0xbdc06886bf0872 0xb3402e8027004a)) (q (w 0xc244b587670572 0x2043c28a950eee 0x24e416e44398ee2 0x43c06181ab02ea) (w 0x9c01280d101be 0x25ac3b382b900ba 0x2c004805f0e7e 0x2a543bb8309000e))) (q (q (w 0xbe2087c7710102 0x1ddc18482b903d2 0x28ea0bac771152a 0x1b5c0ba810f156e) (w 0x142404087850eee 0x2c0048439074e 0x2a540fe834d000e 0x2a3c295410f859a)) (q (w 0x289c462843b1442 0x940fe834d021e 0xb343b1875b004e 0x1e1420a896b0ece) (w 0x1dc421c83af0102 0xa7a087ca950eee 0x13c1bf83ef153a 0x1cd42bb85a082eb))))))))) (q (q (q (q (q (q (q (q (w 0xdf4473856109ae 0x1c0ba80c305ba 0x1d8c00580090036 0xb721a6c6d70a12) (w 0xf960cb83e50186 0xf9451083db0699 0x14243b1875b0dae 0x1aec0be88c4869b)) (q (w 0x5f63b1875b069a 0x5f428180df1379 0x1de421c83af021e 0x25ac3b382b90a6a) (w 0x2043c28309082a 0x43e3b88a950eee 0x1f720bec0b7014d 0x4a40be898b0802))) (q (q (w 0x15dc513857d0dd2 0x6c17c89970a52 0x13dc20a87630eb6 0xae4040878505b2) (w 0x2a543bb87710612 0xd3629185c282fb 0x43c3b882b91499 0xf6e12483e6821f)) (q (w 0xbd21f2c37d05b6 0x10ee1d7843983e2 0x297c1f680d10b51 0x9c01283af0e3e) (w 0xae454a87770612 0x135e3b8896b0ece 0xbdc068841f0221 0xc2402e8027004a)))) (q (q (q (w 0x1d9c15c8a950eee 0x1763b8808112d6 0x4441a681890b39 0x9c01280d105e6) (w 0x43c02e896b0ece 0x5f404087850ee2 0x17c087805d09ae 0x174101878880bb)) (q (w 0x43c003800b0012 0xa6c26d864080bb 0x1e5432b805c80bf 0x20606c874880bb) (w 0x1743b683070b25 0x9c28d8a4c821f 0x1074286402b8056 0x80e1c882e882fb))) (q (q (w 0x1cfc179c0270052 0x2c01582c1069b 0x1db43b880070012 0x1994173402b80ba) (w 0x1743b680270052 0xbcc3b6441f8056 0x1ddc1d4873f00ba 0x2c0048771152a)) (q (w 0xd0c04044d7800e 0xbdc1f3829b0ed2 0xba43ba83730582 0x9c01482f305ce) (w 0x1dc4087805d0eda 0x1c54a877709ae 0x137a040c00b0012 0x29da295c5a30966))))) (q (q (q (q (w 0x1743b680270052 0xbd40d886aa8b27 0x13f427d89f10d8e 0x145428681450ca6) (w 0x1d8c3ad801b0846 0x135c3b8859307d2 0x16a654a8777021e 0xd4407684510339)) (q (w 0x1c4c14f81fd0402 0x25b4473806f0de2 0x2a543b1875b0036 0x1db41738081083e) (w 0x1146013802900ba 0x64c3c285310ecd 0xac54a8777032e 0x11440c887848ccb))) (q (q (w 0xa7c0fe83510a62 0xac54a877704e2 0x1db41738081083e 0x1c4c013802900ba) (w 0x1d8c00d866511ce 0x1db447f834c8037 0x1c08784d700ba 0xae3b8800b0012)) (q (w 0xf9c2d4801b0f11 0x1ddc08784d707d2 0x1c2c9802b152a 0xbda00dc00b0012) (w 0xd0c160874901e2 0xbcc3b482e70eea 0x108424b84530402 0x9c014802b0036)))) (q (q (q (w 0x9341f4805d0eda 0x24003859307ce 0x1ddc26b87710016 0x1382013c10f152a) (w 0x9242d9405d8962 0x2a543bb84d707ce 0x3c62c98027021e 0x9c07889610035)) (q (w 0xa42e4821a8037 0xac0ef8a87004a 0xf9c14980810f1a 0x1ddc26b87710b26) (w 0x6c3a9810f152a 0x1e00580070012 0x2616284fd0ca9 0x7ca005c27107cd))) (q (q (w 0x6c416d401b8d66 0x9e400540258372 0x9e15f86548017 0x14a2014c4cb0bc1) (w 0x196c3ca402b89ee 0x187c2f04007800e 0x15dc4ce4081890a 0x43e14a87c881e3)) (q (w 0x1492100c19901e9 0x3d2179c4ff0aee 0xaf416f434d81b2 0x196c3b2441f8392) (w 0x236a26bc2b908a3 0x14c60e584e18386 0x16fa2c9c69d1491 0x239a2d4c1e7141e)))))) (q (q (q (q (q (w 0x78c4628205049a 0x16cc3ce84e083c7 0x14a425e852689c3 0x13842d481e28ccb) (w 0x11e420441e38a62 0x23c22d4c91b087e 0x164a359c425083a 0x5641744593800e)) (q (w 0x56417246d783b6 0xba41a281da8de7 0x1d8e0ac875b85ca 0x143423284230ea5) (w 0xba427c81db0426 0x10cc279873505ca 0x18e447781590f12 0xf401b80790ae2))) (q (q (w 0xe8c30086030bf6 0x84e0038723119a 0x24ba300c4b314c1 0xe6c33980070de6) (w 0x4ea3b3c7230d36 0x55c0d4476982a2 0x19cc36b892e8edb 0xcf4391869b0736)) (q (w 0x19ca36bc0070ece 0x1a6c36b87678c0e 0x18bc34246d78736 0x1f440d487570b4e) (w 0x1d403b80790e46 0x55c00386d70736 0xe6c1fa83f9067e 0x168c25986d28b4f)))) (q (q (q (w 0x35407786ab0b3a 0xbdc4f481e503c2 0x1cfc05982c111fe 0x1d5c27c83c10a1e) (w 0x18e4351875d0f12 0xcbc3a187490eca 0xff4183833d067e 0x1842b3873502ae)) (q (w 0x1c8c01684a70502 0x1c2d383a70736 0x1aac30786d281df 0x79406a80a30c7e) (w 0x23fc17b81ff0386 0x19542d985b1080a 0x1d5c1e0873f0582 0x1d243b286730bd6))) (q (q (w 0xcf419f832f0e86 0xb42538281060e 0x169c1d386d70032 0x1c8c07787d10eaa) (w 0xb8a2d3c0070736 0x12ac304873584ce 0x1f4436b87438ce6 0xe6c2d3872301de)) (q (w 0x12ac30440ef800e 0xe6c339821304c6 0x8f2077c0ef0dae 0x1a343ab423d84b2) (w 0x98415b40ef81de 0x44629a81108b4f 0xba36bca850b81 0x107c07d8a190d76))))) (q (q (q (q (w 0x260235dc0bd0332 0x1c47647238572 0x1dc600388cc8ebb 0x23ba033c00700cd) (w 0x1c4674775800e 0xe7e003839e8eef 0x24ba3bcc00712a9 0x1c4a9477d800e)) (q (w 0x1e3600389208f0b 0x1a8a31cc0070c71 0x1c4a846a3800e 0x23e003808e8f2b) (w 0xea01ec0070079 0x1c03c403b800e 0xe6003803880f3 0x164203ac00700e9))) (q (q (w 0x1c3e04591800e 0x1ede00387b68f83 0x53a03bc00700ed 0x1c2fe414f800e) (w 0x1f5600389fc8bfb 0x275a466c0071295 0x1c4ec48cf800e 0x1f4600387d091b7)) (q (w 0x29d2476c00714b9 0x1c48648ef800e 0x23c62008a36800f 0x2102486c2990e05) (w 0xc2417a49218c1a 0x343a4492f8572 0x1f363e6800f0022 0x24e600482c30d55)))) (q (q (q (w 0x16e601180210b71 0x252e34d82b30ca1 0x3c00680110ec9 0x1bb409247658fb2) (w 0x25461c986728fb3 0x254e2b686390efa 0x27aa4aac2c70ca9 0x56c03349618a0a)) (q (w 0x96c033496b8956 0x25de1b5837102b6 0xe3e1c6838f00cd 0x5406749c185c6) (w 0x1752218c1590862 0xe441b449d78bda 0x278e159864a93b3 0x17824f5c32f05c9))) (q (q (w 0x11aa4f8c447081e 0x3aa4fec46914e6 0x45e08b81150152 0xdea165c6af0595) (w 0x1cec26f437b857a 0x51452184de93ff 0x286609b836e941f 0xb8a510c24d07cd)) (q (w 0x130431e4a3791aa 0x130425f4a438966 0x1adc3a28584897f 0x1d1616186548b0b) (w 0x3040ce81651445 0x243614a890c833b 0x85a524c16d0a4d 0x17dc4b64a4b83f6))))))) (q (q (q (q (q (q (w 0x297624b85a2949b 0x936126825307dd 0xc3252fc4f71391 0x1cac38b430d8572) (w 0x29ce19f8a7894c3 0x16fa53ac5eb11a9 0x17b431f427984f2 0x2a160d885b294ef)) (q (w 0xa7a543c54108c5 0x9ce1f483ef04e6 0xd0c29a80cb0fcd 0x14b61d4852c951f) (w 0x6fc28a80af05d5 0xe0a54ac90b0846 0x6f40ed471b8e36 0x32c1a182e69567))) (q (q (w 0x2ae60578514956f 0x1f524dac3091369 0x15c18147d5801e 0x3400887808607) (w 0x8f23c0c057001e 0x100c533423d837a 0x2a6e19b8a9a94cf 0x1802531c03514c5)) (q (w 0x132c26346018116 0x1bd604386f4898f 0x1aca463c035118d 0x8429846b38042) (w 0x66e4ed819a8a63 0x18b24e9c4ff13a5 0x29ea315c62b00fe 0x15c3ea462d8be6)))) (q (q (q (w 0x2aee023821e8fab 0x87a55ec0470441 0x128c2194abf850a 0x11a6223846708d2) (w 0x802560c8c90a4d 0x13ca18fc0bd063e 0x237224dc4c30936 0x210a261c4fb0392)) (q (w 0x3447648dd9242 0x54409c48ed80ae 0x73440f49218ab2 0x25ee184897a9587) (w 0x2b1641a82c11065 0xff2563c1910f91 0xa943264ac98562 0x2b2e111826a854b))) (q (q (w 0x2ac2328c5c90ca1 0x2ac62a7854902d6 0x1194566c0470a81 0x69c2d64acf88c2) (w 0x7a40f781d08b5b 0x7cc36686f695a3 0xc6c4194ad383a2 0x2aee2e48aba95ab)) (q (w 0xdba1abc3570a95 0x4740534ad7825e 0x2d64738173016a 0x47600b8483047d) (w 0x2b6602b8697119d 0x15942b388ef0fa1 0xc544b14adb80ae 0x1cfa56fc3a915bb))))) (q (q (q (q (w 0x15c007800d0022 0x34008821295c3 0x44512421380ae 0x15c3ba4a2580ae) (w 0x15c3b885e28eeb 0x32419f82e495c7 0x9a413382ea95cb 0xe3e02b838e95cf)) (q (w 0x1d6602b80110eb1 0x19cc574c26705d1 0x772575c05711de 0x157c03341dd84ca) (w 0x17922afc0570ac6 0x94c16d45638bf6 0x1da2576c1cf0b66 0x2bbe1b7836902fe))) (q (q (w 0x1dc23aec0570eb9 0x15c033477180ae 0x11602b804480cf 0xe7a3bbc0570eed) (w 0x15c3bc439f80ae 0x1df602b877c8ef3 0x1e323c2c0570f09 0x15c31c478d80ae)) (q (w 0x1a8e02b86a28c73 0x423cac0570f29 0x15c006401180ae 0x3e02b800e801b) (w 0x53a3e0c0570f81 0x15c2fe414f80ae 0x233602b88cc8bfb 0x236a467c057119d)))) (q (q (q (w 0x15c3e848db80ae 0x23be02b88ee8fa3 0x164a003c057000d 0x15c4a9459380ae) (w 0x270602b89c092a7 0x25aa4bbc05712ed 0x8cc1b4405780ae 0x4ec033817f0726)) (q (w 0xf6e12783da92d7 0x254a510c2531441 0x244c17449538d32 0xe4c351491385c6) (w 0xe541c9806695e3 0xdbc1ea813a95e7 0x5fc09d4af586d2 0x18144774af786de))) (q (q (w 0x2be60ea82e28c0b 0x23ba3a1c39b0e85 0x2bf63398afb8ade 0x212a302c78d0c0a) (w 0x201257fc32b0636 0x2bfe57f8809062a 0x19a372c3930dc9 0x9aa1cbc399072e)) (q (w 0x1df2323c6490c8e 0x192633882e50192 0xad2580c25d06d1 0x1041034b0384be) (w 0x10407b4207865a 0x97c15b40f7865a 0x114a15bc21f043a 0x1f2202ec44f00ba)))))) (q (q (q (q (q (w 0x1bec363444f86f2 0x64e0c98a1c88a7 0x287600680110ead 0x1812582c2850c99) (w 0x255c2324b078d12 0x2c2e19489e09613 0xfb208fc11f13b9 0x1c841dc49dd958e)) (q (w 0x2c360ec82ea958f 0x14323b3c3a10ecd 0x242c38685150986 0x2872261c4230cd2) (w 0x18642df4a1d801e 0x2312588c1e7161f 0x2b5a1d9c3b3076a 0x1f7417a43b5871e))) (q (q (w 0x224446b889295af 0xba41a180ce9627 0x262c44b4b1585c6 0x221e21e8886962f) (w 0x2be258cc34505c5 0x268c4234345868a 0x2be627b88609347 0xe5c58dc32f05c5)) (q (w 0x2c7e30686ac963b 0x21b2590c4f71125 0x23dc42d4b23939e 0xa1c2f14b259062) (w 0xc1c1714b27851e 0x22bc46b88b29653 0x116c25184349657 0x2cbe34d864c965b)))) (q (q (q (w 0x2cc643388d710d1 0x21ea460c8b71181 0x230646088590612 0x13c2599c00d0031) (w 0xb9222dc45b0946 0x1fc2ca44a38686 0x216c1878846966b 0x2b0e5618834966f)) (q (w 0x211a59cc07f07ad 0x26c259dc86d138a 0x19ac43c49b18576 0x19ac4494b3d90de) (w 0x2c7c4144b3f90fe 0x2d0645288a310a6 0x26625a1caf90ca9 0xa3c2f04999872e))) (q (q (w 0x2d1e1c782e8968b 0x2d260a8817f0271 0x253c00a8b4b8ab2 0x61459a4b4d92ae) (w 0xac45974b358aba 0xf742658b2b165f 0x6143ba8b350022 0x545a485590d02)) (q (w 0x104c4ab8b2d129e 0x5fc02c85588d03 0x1584340405980fa 0x2cd603f83e08d03) (w 0xb92323c0710c8d 0xa3c5824b49872e 0x8d44af800e960b 0x2d362b08b4c92bf))))) (q (q (q (q (w 0x253c00b84c70021 0x16463418590898f 0x179411e89991645 0x16541ee87b70996) (w 0x257c2ad84a90b22 0x2d140c284c70abe 0xf763408b4d0aa6 0x230c263c4cb0021)) (q (w 0x6142a98b4507ba 0xb9a1eec681169a 0x1a442d644cb8666 0x218457c850c8ab7) (w 0x1f459a455f939e 0x5640ad82e88b23 0xb8c19980ce8b2b 0x121c5a545ad85d2))) (q (q (w 0xc6447b4681802a 0x179c24286308d07 0x1ede59382370bc6 0x1624afc561129d) (w 0x188c2664059830a 0xf4c1ea80110b16 0x273e26680109333 0xa1c142807104d5)) (q (w 0x33c17289a280e3 0x6ac17e8301022a 0x1c41ef8015079e 0x1643bb83931332) (w 0x257c205840d0826 0x172422f845d165a 0x159c2ae84a9086a 0x1dd447283dd0eea)))) (q (q (q (w 0x15844af840d07ba 0x1c64c58b1280b3 0x16602c81158826 0xd9c2ac8185098d) (w 0x10342f38b271186 0xbf42b0805885fb 0x19ca02cc3dd12be 0xbf63ba83930cc2)) (q (w 0x20ca180c00d0271 0x2b121b3c8b71182 0x8d42f340e381c6 0x102e12d8ae287bb) (w 0x76417143a5874a 0x18a411885e2881b 0x44c1a481aa88bf 0xc9440241118222))) (q (q (w 0xa242f341ab861e 0xcf417344c78bc2 0xd461a887a6916f 0xe24ccc3a910e1) (w 0xb0442c40398152 0x26664cc884e8153 0x2b1643c83a910ad 0x1fb2229c45303a1)) (q (w 0x259442649db93b6 0x247648e876a9627 0xb8a4eac9d510c9 0xc8443e4b278662) (w 0x12140144b35908e 0x2d1627b88968053 0xb8a5a5ca1310d9 0x262c4384b4d867a)))))))) (q (q (q (q (q (q (q (w 0xb8c1a380ce969f 0x1e7c42d4b5185d2 0x2d4e436883110fa 0x215c40e89df1095) (w 0x1784263863093bf 0x2d5e306898e96ab 0x2d66174810905c5 0x1f861c787e1168d)) (q (w 0x216a107c20f0521 0x65c1394291935e 0x2d76117836896b7 0x22fc18a83191041) (w 0x8bc107826a917f 0x22144d38890841f 0x2d7e550871a910b 0x2d8641d81cd1049))) (q (q (w 0x2d8e47082c91301 0x2cf443b4b6592da 0x1ed63da8672967b 0x2d9e2b08413162d) (w 0xa426380110b1a 0xa92014c95f0aa6 0x1a2422d80110c4a 0x1dd44af858b0b1a)) (q (w 0xdb2152cb670aba 0x644462436d8726 0xa94014811488b7 0x1e7c43740298ac2) (w 0x45642f8823109a 0xa965918661000d 0x213a117c22f139d 0x2d42330c82503d2)))) (q (q (q (w 0x8bc1b4438f871e 0x2d842da422f8c8a 0x8bc33946459316 0xe4c596845500b2) (w 0xa42ac81350eea 0x15844ab84a90866 0x44151820e845f 0x8bc2e7862b099a)) (q (w 0x1641c988e5026a 0x15643ba8b2d08aa 0x255c25484330052 0x23bc32340598ac2) (w 0x104c120855f000e 0x1ed2107c433002e 0x1dd410788df04b6 0x159c02c813900f6))) (q (q (w 0x10cc0148559002a 0x83e2b089570952 0x1f41078b5500e1 0x5420980590272) (w 0x10cc01485590ace 0xa62b089570952 0x1a242e480070c89 0x23d2003c4350826)) (q (w 0x1c446188df04b6 0x1dd42098029000e 0x1e2b084a90866 0x195c00382a505fa) (w 0x4d42ac4007800e 0xa1c11f40298022 0x16b202cc36b06de 0x188454b420f8b2a))))) (q (q (q (q (w 0x9060068758845f 0x2c02152c6230c99 0xcb440142fd8712 0xc3c42743898646) (w 0xc3c42644339076 0xcac40044359072 0xdfc17044558652 0x259c16f42e1817e)) (q (w 0x1d2c36580bf06f6 0xdee19185f90e8e 0x168a25cc4b91555 0x28843ce455f832e) (w 0x191612c8ab28c57 0x239c38d8a031189 0x1d660cb859e8c8f 0xce01a80330b85))) (q (q (w 0x1fb23dac23700cd 0x208e04580870b46 0x1dd2461c4df0b45 0x12542d8495f8dca) (w 0x273e0cc8a5d0b46 0x283a501c4b10b35 0x143c2ce859b0486 0x12c42de4a0f8eea)) (q (w 0x28960068a2494bb 0x2a5e043808907d9 0x167a559c2c9118d 0x2c0646284df0322) (w 0x2c02596c4df0b35 0x166c47384b10e76 0x1dd25aaca3b0963 0x7641354b618c0e)))) (q (q (q (w 0x2d9e1c682af046e 0x179a1dac3b500cd 0xa21dac3b50902 0xa62438081045e) (w 0x2061a481a707f9 0x74e0e9823504d5 0x2d9a117c1d91629 0x2fc4bc45ff8bfe)) (q (w 0x19524bcc5150a1a 0xc841f34b678a06 0x6640604b6986ea 0xcf40ec821696d7) (w 0x2dbe00980ce96db 0x213a3f7c0110fdd 0xc8c52c4b7189ee 0xa1c1b54b73839a))) (q (q (w 0x5ee0c2817a96eb 0x49a0c2c23706dd 0xd8e1ae8363075a 0x155c09b83dd0ead) (w 0x17ec0148775030a 0x1e4c3fe8b5e8053 0x16f425e8b54830b 0x5c458043dd8c2e)) (q (w 0x239c323806f0e76 0xe9c3f0455792da 0x65c0a583e9015e 0xca458883dd0aae) (w 0x18cc22485c91062 0xd4c3e387930ffa 0x17422abc2cd0486 0x46409b8557045e)))))) (q (q (q (q (q (w 0x22d433482cd030a 0x155e1a988970486 0x20642e483331649 0x194c21181991116) (w 0xc1c287851507d2 0x9645a389c1015e 0x155c1b5836f074e 0x90c1a982cd030a)) (q (w 0x2c020c2c8970cd2 0x239c0f1873b0afe 0x2c4420e83dd05c2 0x172441889a3039a) (w 0xb8638684c31116 0x19a40c28847166a 0x157444b82431152 0x15842b287750ace))) (q (q (w 0x1f1c3c987fd0c66 0x616457887d116a 0x1e4c3fe863305c1 0x19a4423862d0f8e) (w 0xa40c242e1915e 0x14c404a820e8053 0x16c42d9841d037e 0x83e365874b0bf2)) (q (w 0xeac261c3ad0f31 0xde42d183e90966 0x83e1078a3b032e 0x20640df80af0995) (w 0x10944e785b50a2a 0xca43cf885b041e 0x18cc22485c91062 0x225c3e387930ffa)))) (q (q (q (w 0x6c447f420f9152 0x216c5a58a8d062a 0x108c4858b270a1a 0x174444581fd03b2) (w 0x1e4c166820f0967 0x90c436887d0f8e 0x230a107c8b5112e 0x239c037873b0322)) (q (w 0x130c1f4455792da 0x155c0cb83790b46 0x20c41948b1107ba 0x1ff431984490b92) (w 0x19a425987c70f26 0x90c59182cd041e 0x1e4c2b08775112e 0x22a443e88b50f8e))) (q (q (w 0x1574014820f90da 0xa41c987748053 0x15944778b2287bb 0x130e1d688c48967) (w 0xa601483dd0965 0xed60ed81bd0769 0x302014c7770051 0x181c47243dd89fa)) (q (w 0xe443ba8553030a 0xca417041858052 0x18aa170c8b51062 0x174c4af837b074e) (w 0x240424c841d05c2 0x61442389a3039a 0x1f1c3c987fd0c66 0x22a44188329112e))))) (q (q (q (q (w 0x61643e88b50aba 0x15740c284b3041d 0x269a0c2c7770ac2 0x222c01488970aea) (w 0xa62b081850b92 0x54e0a9815505c9 0x16d20aac40d00cd 0x764033418585a6)) (q (w 0xe6c2068774841f 0x132431842e1867a 0x1241518ae30bce 0x159c3b842a38c06) (w 0x12ce329850e86f7 0x1dd433682ad07e9 0x159457986728aa7 0x18ae11b8a188aaf))) (q (q (w 0xc944b4865311f5 0x9ac3a4874f037e 0x74c11b80b10c56 0x13142f0426b855a) (w 0x9aa262c49b09e6 0x1aca135c23711be 0x16cc2d887498e1a 0x16cc35985b08e97)) (q (w 0x1e6632982d88e9f 0x2aac38cc7190e2d 0x23ee27484629187 0x1b34037841503e5) (w 0x7242fa89789217 0x25c44afc6b30e9e 0x1c34121886d1402 0x1e4c3fe87750aae)))) (q (q (q (w 0x22cc56d88470f8e 0x2dc359497993e6 0x2cd41bd89789347 0x7ca4bcc87d15b6) (w 0x238403786cb0236 0x74437b86fd0d9a 0xa5414c84d50362 0x18fc31e88e3083a)) (q (w 0x225c4c28b2b0cd2 0x1e4c3fe82cd0ac2 0x22bc30685ed0f8e 0x105442d411b9166) (w 0x206402382170676 0x11240fe8a1b0d76 0xcee3e387930ffa 0x109c35dc90b0e49))) (q (q (w 0xa4c14a84010676 0x136426a863f136e 0x6fc0e481cf03be 0x235c2d985bf0c7a) (w 0x183408d8847166a 0x1a844bc88af0bda 0x11242e781fd10fa 0x22d43e387fd0b9a)) (q (w 0x157445480291166 0xa417085ce8237 0x237c3ab433b8236 0x2312315c2370c56) (w 0x1d5e30a86351482 0x16fa46fc19b132d 0x2384462890b83da 0x239c4b6857f0eae))))))) (q (q (q (q (q (q (w 0x246c46f89c90e9e 0x1434287841d017e 0x1f1c3c987fd168a 0x211c38680ed07c6) (w 0x1dd412188a9112e 0x16a447049799166 0x157401489788b53 0x25b24bcc33b0236)) (q (w 0x27b4212886d0172 0x14541cf824304d6 0x1ff42b2877512d2 0x2f420f87c70f26) (w 0x211c40c8325112e 0xa445a85cf12f2 0x9ae2b0833b0236 0x18542df82710c7d))) (q (q (w 0x9ae1bd826a8677 0x238436e870d03a1 0xa740d887110e26 0x18fc471841d0492) (w 0x1e4c4c2833b1656 0x22bc30685ed0f8e 0xf8c13589f31166 0xa42e781fd0236)) (q (w 0xf2c2c686848053 0x2b8c12d89748237 0x96e3ba80610c3a 0x159415784f10c99) (w 0x1a24014426b8eea 0xf4c0a78076855f 0x19360cc834c883f 0xc06180801112fd)))) (q (q (q (w 0x1fc31183d70d09 0x2604367462380fa 0x38c311826b0c16 0x1dd430387670cb6) (w 0xa415785d10ac2 0x4449f87528c47 0x182c312800f001a 0x1dd4303826a8d9f)) (q (w 0x21fc4e2883884d7 0x1634367826a92f3 0xabc2e886230b16 0x2dcc41a426b8052) (w 0x17460718861103e 0x260441d849d1049 0x1d9c32d80e30ba2 0xa415785610eea))) (q (q (w 0x9ae2ae826b0b92 0xabe2e182f10ca9 0x1dd4303839312e9 0x9ae014826b093b) (w 0x21522e8c7670ee9 0xe9c34246238cb6 0x148618c85208d9f 0x9aa4bfc2c716c9)) (q (w 0x260c42a426b8eee 0x2162520c89110ce 0x260444a4b1191d2 0x96e2fd825a964b) (w 0x225427b88e910d5 0x196c42c856116ab 0x9ae1358b5f8052 0x2542588c65b1621))))) (q (q (q (q (w 0x29b24a8c7750c0e 0x2dce1e987750aaa 0x9ae014849d04d5 0x218433088ff109d) (w 0x16160b785848cc3 0x215a5bbc2ad07e5 0x2dee5908b7991d2 0x18fa5a4c33d1691)) (q (w 0x2df62fb85b30492 0xa725bfc0e30ca9 0xb0456f47198e32 0x1e8624287a095bf) (w 0x2a2640f8a891091 0x21a442f866b10cd 0x1f403d862e9703 0x2e0e0ec8b268c5f))) (q (q (w 0x117c3d0800d1629 0x854543445f83b2 0x1d417482e3018a 0x1f427989f10f4a) (w 0x7640038a0708be 0x15942b3866d0cde 0x1e56d80290eea 0x6fc1ae82931595)) (q (w 0xaec4b8837516d2 0x272420e897e842b 0x13dc4c58aa51302 0x8543d1883b0ed6) (w 0x20da22fc243152e 0x117e22f8871138a 0x1d923d0c65b0051 0x26624bfc7810752)))) (q (q (q (w 0x117a4f8cb431302 0x1dd42b386030816 0x281e4c0883a8817 0xd9c5a189f10815) (w 0x1c2b087a101c6 0x1e2b0826b0b9a 0x1c205c68d119d 0x25a440240078052)) (q (w 0x117a467c84f1066 0x19d4003445f93e2 0x57c1164a878052 0x8b61f383e904de) (w 0x1f7c43886b3169d 0x2640a1822d0f5a 0x281c16d82dd0366 0x2d0c4f8835f06ba))) (q (q (w 0xdcc32d80e306ce 0x174c2a28a870fa2 0x90c2b385610052 0x23f44274a878eea) (w 0x2b2e32982c105d2 0x1c543867515b5 0x1574014840b0052 0x217414d8a88800f)) (q (w 0x173a543c869103e 0x210a003c26b000e 0x261253bc8dd14ee 0x219c41a8a898dae) (w 0x1ea443487db10c2 0x268c4484b4f8046 0x38c22f4b858f76 0x2a2441b445f969e)))))) (q (q (q (q (q (w 0x1eb43ef887110ee 0x117c0384b8790f2 0xd9c1eb86850cde 0x1c014807d0f42) (w 0x2e263ba856104d6 0x17b438682d90e9d 0x2184433883510ba 0x2e2e3d488690fb6)) (q (w 0x27425c6c441136d 0x27411481270f66 0x20c1ae835f0a16 0x247416e81451482) (w 0x27461d383e901c6 0x210446e89d71085 0x11b424583ff13a2 0x19bc342817f0ab2))) (q (q (w 0x1dd42a2845f06e6 0x15942b3830102ba 0x2e1c2b080e31716 0x38c1b3891d00e2) (w 0x1c0148b890cb6 0x26da245c56104d6 0x274114815f118e 0x20c5bd835d06be)) (q (w 0x25c416e8145170a 0x1b3c4e8c3e9152e 0x247422f83750cde 0x117e0718b8b140e) (w 0x1f7c4388a8910ed 0x117c367c8790f5a 0xd9c48e8071140e 0x122c136865b01c6)))) (q (q (q (w 0x158413580070052 0x1a34466445f8eea 0x2ce222fc02908be 0xdd44e8448b80fa) (w 0x8c36747ad8046 0xa5438f88568d9f 0x281c3678b690f5a 0x213a1b3c07106ce)) (q (w 0x1b3e3d987e512c6 0x281c04184051302 0xb5c2e047ad8046 0x21043dc884285af) (w 0x4e42ac846d05ae 0x11c10b81fb0026 0x10cc1fe85b30eda 0xc0425687ad060e))) (q (q (w 0x2d3c1b3811b0792 0x1c41d3865b01c6 0x19b413382630d0a 0x159c22f85eb0ce2) (w 0xa42b087750aca 0x1c13585cd0b9e 0x38c4f883668273 0x23242bf852685af)) (q (w 0xcec471891b1436 0x17b420e860d0dde 0x2184433884915f2 0x1ea443487db10ca) (w 0x2e3436743018046 0x27c432a840509ee 0x29045bd8acb0046 0x1c4180cb290602))))) (q (q (w 0x2c9c1218561000e 0x173c3ba83a103b2 0x1d0a1b3c13904d6 0x201a22fc68d067a) (w 0x219442e88490c9a 0x21dc18a88548c9b 0x4e422f83668ce3 0x9ac2e780070052)) (q (w 0xd9e4c288688273 0x117e59080831085 0xb5e03882d7169d 0xb5c1d081d90601) (w 0x15843ba824300e2 0x1e8413580070b9e 0x5af 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089733908562725355524),(3,9150643534580172669049),(4,5704704019),(5,292766964886396967),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,1080970574069645424),(13,12628761323979081256974991411682344964),(14,145138219417609),(18,270246767524896803),(19,5503361043),(20,139654621634779),(21,5704826902),(22,106663500726279),(23,145140367032329),(25,7),(27,106663500726409),(28,106663500767381),(29,106663836401810),(30,109414427410578),(33,12396644407632502292552),(34,13423018121),(36,131954281685163),(42,15089778950057228369924),(43,15906349228),(44,8633923006041897058458),(45,508960089106292761),(46,101553901350688712183808008),(47,4169459609948582846505),(49,131957302050973),(51,13691617436),(54,14942214005766452543494),(55,14351918195407746891782),(56,131957100544068),(57,6510305302),(58,106663500832914),(59,106664373272722),(60,113812473921682),(64,77379554359467530467483801),(65,5503410229),(70,1582161660512826952449269436645382),(71,140753663131809),(72,12080996517),(73,1067476271016558792),(84,1116992771199557683),(88,954869236425367636),(90,35899081860236485834674422567241881279146322083844),(92,265743167897444377),(96,10182836931263069331474),(97,10182981046451145187346),(103,954848893111279762),(113,102266796671027),(116,100065759912082),(117,100066162565266),(119,873804442729988242),(120,53332421386265),(123,4464440851152175808532),(135,18777313034759424133576833969275584516),(136,304928894237698004548296326711805285138568),(138,7379562422879072354376),(139,65288783480752204265234568),(141,9445881514500852031647),(142,7637866384454172639403),(143,15121510078609214046209153087049875460),(156,614090199169007353511531724921),(163,292768064398032925),(167,1071985916682657955),(169,101167217778845),(170,7527118359970660556956),(185,14499438098204019703812),(186,50512631414317250228884101360561422365),(189,9445737374571684036767),(190,5704925251),(194,37386952531989),(201,3136239257294674796552),(205,2292152473992378264038368631513092),(206,713136882051941515231628558357),(208,292766415063523360),(212,1008894837821505688),(213,819738703185780789),(214,1008911880453062808),(224,1148547110146531482),(226,9372022455321329320094),(232,10773132750418941878306),(233,71335294173751263377039523),(237,94569275629730),(238,103915929772194),(241,106180727484070452819372256062149490688004),(249,10846928735012546469922),(252,95668787273890),(253,100067236438178),(256,3578961115063435575316),(257,102816485245076),(259,4464440851153048338457),(263,918833841128644764),(265,71637525709722462809505950),(266,584364524439339798120303648821),(278,1182062007975449688065839053446145451065827346),(279,64080005230593712703373458),(286,102266259726501),(288,1117005968963780728),(294,490928097269751840),(301,140203907703003),(309,136355616989403),(313,752701396206807393104721936416),(316,7382491183),(320,106663500726277),(328,139650191212597),(331,481920898216337449),(334,11215908654132681343016),(335,11216124826914795126824),(336,11216124835161333678124),(337,628946084176984560489572147356),(338,77380661380311125581226160),(343,45084674809879),(346,1080961229026328744),(347,594281343638898662748470952072),(357,1338782651207984607975840436764676),(363,74961998007772083423494265),(364,3136239257296285614109),(368,120409476735145),(377,6510305350),(381,279253966913945631),(382,1067459227311104173),(385,113262516822174),(390,34088551882777),(395,77378373745326066475860128),(399,3579051192005664382998),(410,508966138030923824),(413,7584186415),(418,1121499673456353443),(422,252231817850200084),(424,614076294640320205283031974036),(427,3468397758507557281843),(433,5719862357084100871769044564541458),(435,1080966172331425828),(438,855786745283059866),(445,15906726107),(448,188186231035255645813549957124),(452,810731503931039785),(455,616558220159672806966648078482),(459,112163139592373),(463,13691789501),(466,71939757101580124171960476),(473,118477608298068373619736582),(474,584378731015118026148848926885),(475,6308978758),(492,1144019871287689398),(493,292768064398008357),(494,83419017873729301931819029),(498,2398355983549021437997),(501,436900845800972357),(517,140203504918721),(518,846777897163530409),(522,35737819324447),(524,5704884291),(527,77077802709064273244840082),(531,11953868503918762827842),(535,13624737989),(536,954873085387014293),(537,7822239241349198676025),(538,7379517383580169338937),(540,279253966913945647),(541,292764765796057135),(546,13826064583),(547,13826056386),(549,2398342472750273544230),(551,153823748380749206129592357108796140601348),(552,1148524568480202806),(553,1541591888941272553707278082113540),(554,756688308402659385),(557,970574310128848625043851313158),(559,1080980470881976379),(564,70125667485964718849933448),(573,932357836096700611),(581,932350688801276086),(585,99740438883837766401540138),(589,131956429430987),(590,140203907571899),(593,846776247090618516),(595,106663500726289),(600,10231593175417248251390275869612305034063055470596),(601,5704671252),(604,12175278980096028401733),(607,7449755727),(609,970568567251581109587266371590),(610,8855500134100294574284),(611,129758144315567),(613,824258248618221716),(617,927840490963058740),(619,9408713264989821378611),(622,1153058407294771353),(623,12396716465226540220488),(624,2190688424029140566354199616471044),(632,1008921229322191048),(633,1080987069898670284),(634,1080987069898653896),(656,66524413354025),(661,101553901355202757373001760),(662,292766415130648598),(663,6107603017),(664,188186834760201105790816354310),(665,14351940706808008589316),(667,101167217803285),(668,9408852909568317587616),(671,292766415130648614),(681,71636935355370257690067113),(683,140753327841467),(685,77077323035183657678020761),(687,53331683188765),(689,1085498367852232874),(706,237713202851774099552496386054),(711,139653010940122),(712,1144028117624897718),(713,15772426433),(714,12148048029),(722,58337681405927365620793497),(723,1080969476370210990),(724,529534195733964648908700118055527880114180),(725,745522),(726,64080005239605309669081234),(732,884741),(736,696340),(738,6107357237),(739,292764765124861984),(744,140753663385781),(751,279253966913970198),(766,8892402629444485013660),(767,8892389092256921264297),(768,14462675240287337824262),(770,140753663336629),(785,140203436884022),(789,628944875251286549098589954210),(790,7181082669),(791,131957436268703),(796,1843372),(802,11476992165),(803,72591142984400751943650655629550688331786238287724548),(804,1085497814673694873),(806,554655172902200399474104664084),(808,77380144848943669944123561),(816,64079931448118263008444472),(818,5503574038),(819,7248453709),(820,7181344845),(821,7584178249),(824,8633941017688204460089),(832,8670969634170376544442),(833,544969643463688233),(849,1745068),(850,35738087759913),(851,62128917299273),(852,53332622417941),(853,14647012050793696116740),(854,7382425641),(855,14794586003383372529668),(856,14942159955973048942596),(857,210470662604424519479910858758),(858,14794631044877875544068),(859,15089787958356128956422),(861,54001469517659517238500179492072456198),(862,3252489),(863,3578961118364051087389),(864,3318025),(865,119860995194963),(866,1067481766225600674),(867,14610163604140780027908),(868,14794640053176776130566),(869,14942204997467551956996),(870,3186983),(871,4300321471538774209551255938154500),(872,499930348655099951),(873,14610172612439680614406),(874,3186987),(875,25692219556204164170170372),(876,869297544769216676),(878,3219749),(879,3252501),(881,3350805),(882,129205368479917),(883,3186971),(884,3219739),(887,7382425635),(889,103366442524829),(890,193137990638882247014594314246),(892,3219755),(893,3252517),(895,3350821),(896,3219787),(897,1582216129875072045039775274549252),(898,3252519),(900,3219821),(901,3285329),(902,5704687635),(908,12212032834112997130280),(909,188185324230183448801647394820),(911,252231819058356271),(913,5704704053),(915,3219781),(916,3252549),(917,3318085),(919,3187019),(920,106115422937242),(922,1067456478129332397),(927,873800593164091450),(929,9445813958305673314485),(930,5503377443),(932,25692219556204164975558662),(933,3984879555028526956550),(934,277331515939561721611654660100),(935,32644133314793692962357254),(937,900826588974825544),(938,1053948976305422442),(939,970579147049810378849551253510),(940,436900846270685213),(941,9187325324954648723604),(942,130307900022971),(944,1058450378654703779),(945,9187325324954648723613),(946,927841590474686518),(947,140753663074477),(948,119857371898002),(950,123156108132504),(952,15906726044),(954,1794220),(955,16175030465),(956,16174981313),(958,16175177884),(960,927847088032825408),(962,15906644140),(964,954869784503271508),(966,140753663336636),(968,9445849975557819662442),(970,1085473625619234992),(972,3136320327037581959197),(973,88255569576313871021703172),(974,7248125993),(975,35738087776297),(978,1058466322244468931),(979,828761848514101396),(981,981884784526180375),(983,1053965465691218016),(984,65289853509024612403929224),(986,1058458075168858268),(987,628946084214071726511920472237),(988,62129655603274),(990,1144046262451798090),(992,1085498367852232860),(994,4464440855001540362265),(996,2292152470062705267505270049783812),(998,927837191354384408),(1000,140753260478620),(1002,113261375971486),(1004,14757656484240582467602),(1006,193138595433860469253046665220),(1008,7527127368819182772372),(1009,1541621601013594069809542570573828),(1011,65289410679062857581273236),(1013,981897980142665818),(1015,1008919577906888800),(1017,6308978710),(1019,16711843924),(1021,4169450602749328105513),(1023,60755311598650549368701076),(1041,1835025),(1090,1053958874459881566),(1091,131954818023495),(1115,869294245227561108),(1116,864791196093849657),(1117,7084396501100978446393),(1118,6715371514092491055158),(1119,864791195288543289),(1120,9150449851756030926901),(1121,11252919251815344201797),(1122,14462598659850004201478),(1123,21460130551753330342887428),(1124,23576488700422420093337604),(1125,1148524020402397338),(1126,140753327841473),(1127,7822239241351279034422),(1128,2761035),(1129,2761003),(1130,1351788),(1131,7584178244),(1132,4899495944),(1133,140753260683457),(1134,1080992565509873716),(1135,2292152473993153117370253341556740),(1136,14351864145614343290884),(1137,7584178214),(1138,1062978718233223341),(1139,14499483139698522718212),(1140,5503410231),(1141,7248257069),(1142,113261375897751),(1143,13691756725),(1144,6308798531),(1145,9445818463007429746864),(1146,140203773493436),(1147,279253966913945641),(1148,279253966913945625),(1149,68010047270111171422224520),(1150,9999917138),(1151,279255616248537126),(1152,7248191529),(1153,1613860),(1154,62129789820970),(1155,1342104578082299938),(1156,6107602994),(1157,7382360099),(1158,18776927656597554358921924727409786884),(1159,140753327628469),(1160,140203571814581),(1161,614082641869839596455638401188),(1162,6107602949),(1163,6308905039),(1164,745551),(1165,671823),(1167,5),(1168,8191340768108593004690),(1169,77380144655277889508679840),(1170,5704810516),(1171,696325),(1172,104466155479194),(1173,77380144655278989221634208),(1174,139653010899039),(1175,292768064330965030),(1176,1053958868621434964),(1177,1736709),(1178,3578961115065449054239),(1179,9445818460806795862192),(1180,119989023840512291612180484),(1181,6510305306),(1182,279808000149081972489715122208),(1183,901193),(1184,6510305312),(1185,8892199942722308997289),(1186,140753663516860),(1187,106115221594260),(1188,68010047216050380687458440),(1189,8892393620597372362921),(1190,819754099503210553),(1191,14228693186),(1192,140753663385787),(1193,16175079611),(1194,5503410211),(1195,14228742341),(1196,18279075707227369154342205017261391876),(1197,7248453705),(1198,4464494904794943995929),(1199,18777069576513190810203552443799748612),(1200,14647124667723489001476),(1202,6308905033),(1203,117570471166459236979884036),(1204,46734747541529),(1205,65893984282842114504745106),(1206,14315015698961427202052),(1207,62129588314185),(1208,544971292999589924),(1209,508967238280945737),(1210,140203907711164),(1211,112162938249370),(1212,954873084245508155),(1213,2398342472200383512598),(1214,959370086870974617),(1215,62266764079628507261952059),(1216,696370),(1217,5704736823),(1218,7584178212),(1219,6510305360),(1220,62128917274697),(1221,696388),(1222,5704925257),(1223,508967238280683561),(1224,65289410679062857581273238),(1225,51682549882905),(1226,3578961118364319522841),(1227,6308929558),(1228,7822284278442500808763),(1229,508966136890007593),(1230,53332622712857),(1231,3136212235698521317401),(1232,7583670308),(1233,210470662604424519480112185350),(1234,1220693),(1235,6308929609),(1236,6107390005),(1237,62128917225545),(1238,1957961),(1239,5503377461),(1240,292768064599400474),(1241,17181409389),(1242,292766964819337252),(1243,7584178246),(1244,141303218004170),(1245,6510305353),(1246,5503524886),(1247,13221142610),(1248,918837140670292132),(1249,119860994990133),(1250,5704736821),(1251,981883681323606068),(1252,5704925261),(1253,62128917299277),(1254,7181017129),(1255,53331481862169),(1257,1906771827779823043721179573567492),(1258,1008908583192756306),(1259,62129789821002),(1260,104466155479210),(1261,15033155601),(1262,1260124146735097499088594047437298753874214916),(1263,594269254011695515808460881973),(1264,4169256928723025199145),(1265,77380144857966264442167465),(1266,11990734953972924284934),(1267,14026547294),(1268,6107455538),(1269,869298094457921684),(1270,14351949740946371952644),(1271,50033483751449),(1273,17047445588),(1274,544968544220520489),(1275,508953492304863273),(1276,14499519159699180265490),(1277,62129789739085),(1278,8560262142083779338376),(1279,14462751801482010001480),(1280,382838407678042141),(1281,53332622827591),(1282,3578961116714783645727),(1284,115708965801159593283899495581450191814660),(1285,14124629597067598885097520321049706500),(1286,851265545885409330),(1287,298105964582309572790433776185152825851908),(1288,17047691318),(1289,1144019870682701883),(1290,115708965659177771275718529090860410257412),(1291,14499523693536048365572),(1292,986391685037899923),(1293,1724197948860790897544003651158020),(1294,139651802579102),(1295,6308454419),(1296,490928097672495149),(1297,6308405267),(1298,927837192025522216),(1299,118478309418460561077829638),(1300,794641),(1301,548914),(1302,252230718942658568),(1303,423388398255300637),(1304,139653010858079),(1305,5704687645),(1306,6308929606),(1307,103366442524780),(1308,14647093138680357363778),(1309,53332622712861),(1310,6107603012),(1311,508967237542584389),(1313,62129655504975),(1314,752701396169895883961522225160),(1315,671751),(1316,51682549948447),(1317,455616947075850039990991208584),(1318,117269973957713831009583108),(1319,7584202769),(1320,62129789821008),(1321,62129588052009),(1322,3136239259495308869657),(1323,51683154108442),(1324,382836758209249316),(1325,382836758209249321),(1326,7382638671),(1327,696397),(1328,2662705),(1329,14462675234789779685392),(1330,5503361059),(1331,1459212463790161989),(1332,8744810636617775857818),(1333,1342104577746755623),(1334,104466155413658),(1335,103366643761309),(1336,139648177725463),(1337,959372836119945369),(1338,1941669),(1339,8855491096656617046064),(1340,959370087072440473),(1341,7248191533),(1342,7084410014100092207259),(1343,51682751209497),(1344,1724175665335251888982071854546948),(1345,14124447072712326717601454937149063172),(1346,7248076835),(1347,594269254159332577066969661476),(1349,14314907612571175788578),(1350,1724210330074572507794143667339268),(1351,7859218298442515480729),(1352,77379554359468630516039833),(1353,4021773044826891501588),(1354,846777897162809417),(1355,35738289111057),(1356,292764765661839405),(1357,869295345141883030),(1358,62128917127200),(1359,34156139193597961244655663),(1360,5704753181),(1361,5704523805),(1362,382841706615603229),(1363,5704917069),(1364,6107602964),(1365,12175256455500821782597),(1366,51682549882911),(1367,901199),(1368,85232627959588627222331413),(1369,175805319116138394610946932740),(1370,53332421304345),(1371,959366237774971033),(1372,9999917124),(1373,72845197051658138817970329),(1374,70125113957525223174865049),(1375,70124745022643199228035208),(1376,232757513242942934892400476164),(1377,837768498012176421),(1378,8855301946572114747451),(1379,14905252970223303507998),(1380,77380144655277889710039200),(1382,74961665934849711573115017),(1383,5030612053591510936352194846818473),(1384,10773146265616138952741),(1385,133713241975774695026109751330),(1386,6715425557287482589209),(1387,12961311751458262633288902835557236740),(1388,136904970035393),(1389,140753260732597),(1390,20106155627623669925846074291468156932),(1391,2454364700637655006734080951762948),(1392,927843789497942074),(1393,130857655681180),(1394,869298094323507353),(1395,1067454278904684692),(1396,1067456477927940244),(1397,1153033666941001876),(1398,30789882757165),(1399,981888085410529426),(1400,14295736507),(1401,13691756731),(1402,77077064627628292944658578),(1403,65893504672012992762839186),(1404,116560715472954),(1405,14295736501),(1406,140753327792309),(1407,864791194214801465),(1408,4371403417024303444512576232959259943127613446),(1409,1080961229026295973),(1410,9445818463005819003055),(1411,140203907522741),(1412,70125519893996081396629640),(1413,4464621008333893500969),(1414,6936804533563641110676),(1415,7181033510),(1416,1148554252475056187),(1417,900819987341131830),(1418,64080005230591513344573586),(1419,17047388228),(1420,1121499673456353444),(1421,869298094457921700),(1422,918840439138066596),(1423,62129588068393),(1424,131955623329875),(1425,17047175348),(1426,136353669906482),(1427,846777347407683748),(1429,139654084771908),(1430,101553901355202207751438408),(1431,8892402629995650359469),(1432,1080992565912174650),(1433,72543150109230114912059504),(1434,1144019870548959289),(1435,1144014372990820409),(1437,139650460450901),(1438,1080992566852714560),(1439,1080980472224112724),(1440,8855491120850906972256),(1441,116560715268146),(1442,17047388243),(1443,918837140468826260),(1444,918840439003750548),(1445,1144019870952112191),(1446,869298094323605668),(1447,72544183207969634216615994),(1448,75263454537274165730443410),(1449,1144019870952112296),(1450,1117009268303659063),(1451,508966138701946921),(1452,977384485380456601),(1453,6166129847397757206692648444035101),(1454,855787295844196525),(1455,1117020815390883960),(1456,16175177947),(1457,117571172201285231145172996),(1458,14124589081770527141531298341595430916),(1459,409619),(1460,4464404833902310891568),(1461,683372220534966501408489250834),(1462,58337349310489194053025928),(1463,954852741670437013),(1464,116560447037494),(1465,1148540515224346799),(1466,846779546028302490),(1467,58337681405931763935813792),(1468,1080963973643911227),(1469,1080980471016194107),(1470,7584202797),(1471,102266796671058),(1472,1080992566852665402),(1473,846777347407716521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2174530,get4 s2174530 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2174530 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eec44886d70b65 0xa72180c0230fe2 0x124425782271186 0x17542eb863f0c7a) (w 0xc0442047a188be 0x15145a789b30f42 0xe7417082430c16 0xf8c0fe877500e2)) (q (w 0x4e416b868d0ac2 0x9ac2e780070052 0x228c0cc8812800f 0x215c3cf882c8273) (w 0x25c443b42d790f2 0x157400342e19082 0x196c5aa8858800f 0x1bfe37f81d08603))) (q (q (w 0x2d7a3d0c0bf1345 0xc2c4224007800e 0x46e317811a8617 0xea3d4c19901f5) (w 0x6fc29b403b8376 0x1eb60b0859c8a6f 0x1a461c65916a5 0x108c445491d8cb2)) (q (w 0x3c5994963912e 0x274630688ae9367 0x24411880491495 0x27c614581fa8123) (w 0x230a503c6930ba1 0x1d0a461c00715b2 0x2d4c50386970682 0x230e00388c3123a)))) (q (q (q (w 0x22a2520ca0716f5 0x292e44588971356 0x1c5038a4110d1 0x172c525491d923a) (w 0x1c2ae891d1186 0x117c43448c39646 0x1c32b88c2923b 0x230e2f68840800f)) (q (w 0x28b216bc2d710d1 0x28b6425882103d2 0x1bca003c561000d 0x38c4c046f38732) (w 0x194c47e82e49483 0x2ac0a680ce9497 0xb0418988f8819f 0x20344cc884f11f3))) (q (q (w 0xea447c4a8990e2 0x2b2e32b886c91f3 0x131e263823d0bcd 0x49a299c5030a65) (w 0x26ac4454b298dce 0x2d144748a109667 0x179a59cc65710da 0x1314048846b12ae)) (q (w 0x19bc33682a303a6 0x2b642b285670eea 0x14f432c804709ba 0x196c07140918696) (w 0x1c445ad80c283a7 0x2bb40e485330db6 0xdd415d832113ea 0x16fa151c50312e2))))) (q (q (q (q (w 0x11ae30c834b83e2 0x2bb448d896d00de 0x1cdc2d444dd9392 0x7244d1805512da) (w 0x2dc27b89c915da 0x1f0c2f6874e8b53 0x11e24d1c8b10ff2 0x11e620485250afa)) (q (w 0x16fa4fac6131189 0x242a56cc6150016 0x6442ce490b8c2a 0x190a5a9c57f169f) (w 0x92412885c70b32 0x19042cc83ec96ab 0x1d5c50d83ab052a 0x17dc0008a230afe))) (q (q (w 0x286e1a48abc8eaf 0x25b4462890b11c1 0x9a402b490b91ce 0x10c628c843080af) (w 0x47228cc4911555 0xcbc4a3411d80fe 0x230616688c09557 0x2cba25cc4910971)) (q (w 0xab45b64abd8c0e 0x107e314841e965f 0x25ea5adc3210d7d 0x3c109497b8572) (w 0x1f8603287e08427 0x2a32575c06515d5 0x15c2a94a8d8042 0x1e6e2dc879a8aa7)))) (q (q (q (w 0x4424b5c96b0279 0x1dec36741118a6a 0x1b5e01186d68d9f 0x2d2270c5b909c1) (w 0x65c0ba40b5942e 0x191e54b864682eb 0xbdc07080df15ad 0x1a643b3863895af)) (q (w 0xe661cc8ae48d33 0x4424b5c01312d5 0x17dc53d4111808e 0x2b9605f850e94f7) (w 0x2d7e4e48a7b11ce 0x1e2249bc4eb126d 0x3c3a94b6d801e 0x2db23a9c00d0022))) (q (q (w 0x192a5b6c00d0022 0x231a049c64f0126 0x1054497852503de 0x275c3348474882b) (w 0x24be46488e28c9f 0x3025c2c8e910a5 0x17425c3c199032e 0x2dac2ce45d18d12)) (q (w 0x2ce41804b6b9476 0x87414181fa8603 0xc0445a42218442 0x1e8416d42839672) (w 0xa0c34989508603 0x10fc21346938cbe 0x254649f85bd13f6 0x16fc4a884410d75)))))) (q (q (q (q (q (w 0x121c2f446bb8b7a 0x107e3148239083e 0x70620f81370381 0x107e27b8ae50f91) (w 0x11d42ec8a6b0b7d 0x15421f870f0e6e 0x15fc51d85250d96 0xa6414a84d5083e)) (q (w 0x18fa20fc63f0c7a 0x172c04845d9852a 0x195c34988b28123 0x22bc2f6841e94d7) (w 0x27ec27b8a470f26 0x284220fc9d1149e 0x24440c831f01b2 0xa0c1a98545083e))) (q (q (w 0x29ac34986570cbe 0x29ac32b8b330fee 0x29944b340918fee 0x17dc21f896d0caa) (w 0x291c48089fb0a4a 0x168218fca3b09ee 0x29ec31a88e708b6 0x1854309890113ee)) (q (w 0x13dc5238a3b063e 0x1d843158774863f 0xfbc1f68373074e 0x240432085eb0b32) (w 0x239a18ec29b063a 0x17d42fb86350abe 0xc7430a88c51202 0x107c18f857d0afe)))) (q (q (q (w 0x15143c987fd1062 0x24427b8a4706a6 0x1fdc32b865f0506 0x24632b88a914d6) (w 0x211c048865710f9 0x10fc2de40918cae 0x4a63768128863b 0xc7e1d7829507d9)) (q (w 0x1dd220fc4eb08c9 0x1edc372445b83b2 0x13ae22d81db04ce 0x13ac2afc66305c5) (w 0xa0c048839115b6 0x1edc1da44eb8cbe 0xdbc097877116a2 0x4c1c889d9068a))) (q (q (w 0xa0c04884eb0476 0x20621a2c6570cbe 0x170444b43b58332 0x244503834489d7) (w 0xe4422d8b18868b 0xe3a22dc65f0506 0xdbc03280610c8a 0x26943d3438f80b2)) (q (w 0x76c13386730cc6 0x225c1c7812f16a2 0x2441c8834508b6 0x19ca1c7c65f0506) (w 0x16453482590abe 0xd141c781371432 0x197c14180910722 0x1dd40eb8b50868b))))) (q (q (q (q (w 0x2441c880130ace 0x2461a2865f0506 0x2421a2c2c50d55 0x12e448b40918cae) (w 0x2694172438f88ea 0x197c141838708b7 0xa4442343418682 0x196444b84f70523)) (q (w 0xd0404843878cae 0x24632b8897070e 0x215a1a0c37b0aad 0x177a1bdc8550bda) (w 0x230c42143098612 0x220c4b788a2870f 0xdd452a44b9914a 0x223c43a8811107e))) (q (q (w 0x2dd41b7455790ca 0x214c3cf88288abf 0x87a2efc86510ea 0x1fc438141f783ee) (w 0x242315c7870f76 0xa1c2f440918aba 0x21f44f088308cc7 0x1e9e119836e8d27)) (q (w 0x1ede459898f1061 0x2afa3fbcb210a49 0x245e24583d70606 0x14ca4b3c97f15c1) (w 0x1634008497f8392 0x9641b749e18b16 0x16921c6cb47071a 0x196c3b245a5833e)))) (q (q (q (w 0x281e06582ea93ef 0x236a1d8c3b10fb9 0x4cc2ac4a118d1a 0x18fc1248ad09433) (w 0x212a52ac60d11c6 0x1ea642988050f52 0x20a535c4950b35 0x12dc28c497f92fe)) (q (w 0x664189834c896f 0xcec11585da869b 0xf4c5ae4abf8c1a 0x26461a489909633) (w 0x6ae0d58ad51005 0x230646088b91089 0x2ba21a7c34f0431 0x19dc56d4ad580ae))) (q (q (w 0x2ba6480882e8cef 0xfd2599c0470435 0x259a59cc3f90202 0x12e44474b5d8cb6) (w 0x223c4d388828973 0x1dd42aa836c96eb 0x176c25b85b086db 0x2dd43538978896f)) (q (w 0x15d45b98b8108be 0x72435d445f8ac2 0x24044c288d70c1a 0x1ecc44788710bda) (w 0x294446880428aab 0x19a43d7891b0c9e 0x176e27b88d7083a 0x282c115860f096d))))))) (q (q (q (q (q (q (w 0x25b406e86d50e5e 0x265c3d08a330d66 0xd4c27b8a47146a 0x16e4334862d11ae) (w 0x23464c281c90bda 0x23824bcc9db0aaa 0x25b431580dd14ca 0x29ec22089c9087e)) (q (w 0x28cc27b8a35132e 0x25e444887870f76 0x374470462b93b6 0xa644868a8512da) (w 0x16f451d8441132e 0x29dc2df89fb063a 0x20fc46e88c3106e 0x20ec42087a30ed6))) (q (q (w 0x12c24bcc9db0c56 0x1fdc51989c90c5a 0x2c8445588791086 0x224c3df878b114a) (w 0x12c64ed826d12f2 0x235c27b8a470dad 0x15564ed8555130a 0xdd415d85a905b9)) (q (w 0x219c1708a330642 0x22443c387bb10ee 0x2d92170c9db0aaa 0xc7451d8299150a) (w 0x20d453b85bf13f6 0x20fc46e88c3106e 0x20ec42087a30ed6 0x12c448e89db05c2)))) (q (q (q (w 0x196c42942e184da 0x15d42a282e08aab 0x117e22f84490ac2 0x1cdc387822b096d) (w 0x19a400080550d96 0x1fe43c789a30c5a 0x645885ed0c1a 0x13dc13685450a4a)) (q (w 0x158444a85751476 0x211443d828306a6 0x158422f88ad114e 0x232414c801a88bf) (w 0x238c4c7863f150a 0x221c21f85ed0c1a 0x265c51d86691236 0x247c59f84f7146a))) (q (q (w 0x276c25c8b3d110a 0x1cb414c86fe8037 0x25444c7863f150a 0x261446b860d11c6) (w 0x224443888930bda 0x246c49744b7911e 0xe3c3dc44b99092 0xb2416380050e6e)) (q (w 0xe3e52384b90caa 0x235c20e8b730cb6 0x276c2a286690bda 0x12dc4cb892709ee) (w 0x15842ba845f059a 0x1b5e32d8b7a8b53 0x19a450746ff90d2 0x276c2d488a51236))))) (q (q (q (q (w 0x13dc136801b0892 0x117c16684b7124e 0x16ca2d4c5610aea 0x242c46385f7038e) (w 0x71e21f80e101be 0x28ec48d89c90c46 0x16a445588a310ee 0x249c51a8997148e)) (q (w 0xb3413684b709ee 0x15842ba89db08be 0xc541d88ad688bf 0x117a1d8c5030ca6) (w 0x1a94412445f8cae 0x290443888611076 0x24c154865b0ac2 0x9ac312858b0d12))) (q (q (w 0x117a049cb7308be 0x9ca049c0930ba2 0x1d0458042a98332 0x19a4316805511ce) (w 0xa8c38882a88b53 0x25c4352862d12fe 0xaec190837505ba 0x218441d82bb0caa)) (q (w 0x1ecc447889110e2 0x16a2151c6330ef6 0x196c41942a99476 0x9b4154883515be) (w 0x110427b8a47124e 0x20da154ca35087e 0x2754154885d0106 0x24c224863313b6)))) (q (q (q (w 0xa0c2e882a309ee 0x15842ba845f16e6 0xea406f84148127 0x219c4208855132e) (w 0x24c3c387f110ee 0x174415184f70cb6 0xa0c22f826d0aea 0xd8a049c56116e6)) (q (w 0x194c28185330452 0x195c04942a98dce 0x7fc530829c8127 0x18fc47189510492) (w 0x18342f6898511ae 0x1056448889306c7 0x117e1f18561111e 0x12e21b6c3c906d9))) (q (q (w 0x154c33944b9887e 0x1954071833d0736 0x34434683c91536 0xb1c3d688c68aa7) (w 0x2d0425c86550592 0xdb413685750aa6 0x170225cc0930cb6 0x246c4e481c70d52)) (q (w 0x249c25c88a310aa 0x276c51a84f7148e 0x9b422f89970cb6 0x21a225cc0930aea) (w 0x196c25c855396f6 0x1ddc049856106da 0x140456f40938126 0x231c2de85250c26)))))) (q (q (q (q (q (w 0xbdc0f780df01c2 0x266418a82c111fe 0x1ecc3f2877b109e 0x218432d836d90e2) (w 0x9b42ba84b99126 0x24c0e085610506 0x231c16189808b53 0x149429380df01c2)) (q (w 0x1a9657c87731092 0x2b7a354c5751469 0xd44298441087e 0x2814511808c8f47) (w 0x20cc1ba895d05ba 0x1eb64cb80e31172 0x110421f8adf0cee 0x276c35289270f46))) (q (q (w 0x9b404981c10506 0x1aa401a85610aea 0x19dc4c1884a8cef 0x7044ed826d0d4a) (w 0x196c2b085750126 0x2b7c3d645a98b52 0x16a233bc441087e 0x21822d4c09304b6)) (q (w 0x212a354c89306da 0x1efe42e87ad91d2 0x24e049840b0b51 0x16a6429898310c9) (w 0x13dc48d81c7132d 0xc404647f7946a 0x71c30a85be811b 0x3843ee84f71392)))) (q (q (q (w 0x71e06f8441087e 0x265c51a859d028a 0x279c23248858b82 0x269c28687530826) (w 0x221400c826b09ee 0x129c140802d006e 0x2db4007800d007a 0x1fbc2ba89f70ac2)) (q (w 0x16342c5809313c2 0x2d544d040938cae 0x162e43489c911ce 0x2434473837707cd) (w 0x6c44b8458d952e 0x14c2878a150182 0xd6a443c6c90dc2 0xd6e1bb83e7048a))) (q (q (w 0xd6c47c888712d9 0x49c2c582c111fe 0x1b24462806f0dda 0x249c5238aa5152e) (w 0x15f42bf84f7062a 0x162e552858c86b7 0x12da2c6c4f71392 0x1a12315c8930c56)) (q (w 0x2b0248ec6250d12 0x24be21f84410762 0x9b42a283e30c55 0x24c1e9891d0382) (w 0x117c438462b8ac2 0x7041e9891d0c56 0x18ae2b0826d0126 0x12e61f1826d0971))))) (q (q (q (q (w 0x15842e8825b0545 0x158444a83e30972 0x1ddc22f42a38c56 0x9b415188710816) (w 0x1aec2d842a38ac2 0x26142f68a530392 0x223c3d987e5096e 0x2244449860d07c6)) (q (w 0x12e658c877488bf 0x7041e9891d08bd 0x18ae13685610126 0x1a1235dc49b1611) (w 0x1aec33189519372 0x2364223887f008e 0x2b7c330801d07fe 0x266418a879f11f2))) (q (q (w 0x18a432d884f1512 0x1af43bd807f08be 0x9b43d9857f0da6 0x223c151857d0fca) (w 0x2184049800707c6 0x762b088950c56 0x124c32a82291565 0x18344db831d0a3a)) (q (w 0x147618e8ade8547 0x24741428b610c95 0x74312864b8d12 0x76049862b000e) (w 0x21c420587770829 0x1584136888f003a 0x6c22484b0803b 0x1c8c41f401b84da)))) (q (q (q (w 0x28cc26e441590a6 0x1a1433784b88963 0x229226ec3d30126 0x2d540e8462b8bb6) (w 0x1bbc331c98516be 0x293c27b8927163e 0x1c8c5af88328e47 0x293c03688c50dfa)) (q (w 0x22e427b8a47124e 0x12c2391c57f07c6 0x215c42186d31272 0x18ac2bf87230fea) (w 0x291c18e893f1236 0xf8c45c892709ee 0x18ae5af88c48963 0x228c45588410afe))) (q (q (w 0x12c2391c4f70fe2 0x6c48d87230cb6 0x1374305828913b2 0x9b42a28927148e) (w 0x7041f184f70ac2 0x200dc01d07a6 0xe4425c400195ca 0x13dc00085248513)) (q (w 0x15f4315400186a6 0x1e3c27b80010afe 0x211445887f90f86 0x6c45388ad0512) (w 0x7413685450382 0x219432d87a28003 0x20d200dc5610506 0x231439b82a316be)))))))) (q (q (q (q (q (q (q (w 0x9b4170857f0d6e 0x13dc48d8a47124e 0xb863068a4f0cd6 0xdec2d88669071d) (w 0x13dc293865b125e 0x26dc21f88e3124e 0x7ca1c7c60d149e 0x17b4542898f14aa)) (q (w 0x1c1c39b82a306ce 0x15fc03686b70dfa 0x6c17082cd071e 0x26dc30688e3149e) (w 0x246c523892704da 0x4141854507c6 0x6e00e84f70ac2 0x9b451d87f70c45))) (q (q (w 0x1fc427b8a47124e 0xb861d4858c8547 0x249c1f1867110aa 0xa8c2bf88c50cb6) (w 0x1fc445188671392 0x291c136891b0036 0x7427b80010506 0x158400086ff0ac2)) (q (w 0x1d2c31b8b688037 0x1e8c50083a90b7a 0x1fb4432883f10a6 0x22e427b8a47124e) (w 0x19dc35242a387c6 0x291c1f189db0a4a 0xb84419436789ee 0x249c4628b430c56)))) (q (q (q (w 0x22e407184f7148e 0xb862be857f07c6 0x1f4c3eb81a10fb5 0xa8c1b382e1010e) (w 0x246c2c24087924e 0x21943d185250056 0x13dc52389270fda 0x249c2c588c48343)) (q (w 0x20742678ace8547 0x16c43ce86430826 0x231448688e70bee 0x2b7c58989c916a6) (w 0x1a9421b843f0882 0x249c00385251476 0x196c0d084f7148e 0x158400e82830126))) (q (q (w 0x11e2170c54504da 0x24e44638367883a 0x2d0c004838f8586 0x249c27b88491392) (w 0x2b7c001835a88f3 0xb921adc57d0752 0x11842a08107021a 0x120422388ef0d76)) (q (w 0x254424d8957090e 0x11c48b41078ac2 0xca457f881d021b 0x41c1d382a3060e) (w 0xd6c4e489ab109a 0x1adc369873708f2 0x1fc170857f0afa 0x291c49383e300f6))))) (q (q (q (q (w 0x6842e9808709ee 0xa0c00d86290cb6 0x740008093000e 0x28a42a2826d0ac2) (w 0x4141865b0342 0x15141368561003a 0xd6c49785248037 0x215c18a82c10896)) (q (w 0x68400d87f510d2 0x15144938a470cb6 0x414184f704da 0x1b5a000c01d0ac2) (w 0x9ac325401b8ac2 0x25bc2ed426b8c4a 0x1b740e842e19146 0xa743f187131466))) (q (q (w 0x6c431f81ff0492 0x293c4c285ed0cd2 0x137630688e30903 0x71c42a4541924e) (w 0x196c51985270a4a 0x15043f888410e46 0x13dc4938a471236 0x12e61c584b8838f)) (q (w 0xa2425c81c710f1 0x400e826d0382 0x2dfa0e0c09304d6 0x12e627b82898cb6) (w 0x1376493826d09b9 0x182c356833d1055 0x196c34288550e86 0x137443b83c90d1a)))) (q (q (q (w 0xbea25cc0930972 0x22e45af88c50766 0x1f7c49384f7106e 0x221217dc84b0582) (w 0x137627b8a47124e 0x37c2e183670fb9 0xd9e2bf84f70a46 0xbdc183810d15fd)) (q (w 0x15fc35b873706ce 0xe9c341882109ba 0x246c43782fb020e 0x212c4d589c90582) (w 0x196c42e88750fbe 0x12e42e986290816 0x9b403d807f0a8a 0x291c49380070002))) (q (q (w 0x704141809304d6 0x62b0801d09ee 0x9ac000801b10d1 0x22f2000c1c10126) (w 0x15fc556401b862a 0x14a417885c2803b 0x70617088a4821b 0x25b4135c25311d5)) (q (w 0x2192136c9271542 0xea443a42e1970a 0x1182178c86510a6 0x255c24d86bb159a) (w 0x632b800085f7 0x29421b3c1991015 0xc401544618c1e 0xea442a4031806a)))))) (q (q (q (q (q (w 0x43c31f403590ce 0x2312087c5ed14a2 0x43c4738611097e 0x19a454b84f7154a) (w 0x26141ed85ed0b72 0x1b4425f82a2821f 0x12e616083a909ee 0x223a26ec57d1469)) (q (w 0x18341a541c18382 0x21c4427845f0a47 0x15944bb445f8c66 0x191a2a0c13507aa) (w 0xf6c034857f11a2 0xd4c4c28669021e 0x25e2034ca97154a 0x17b431f82950962))) (q (q (w 0x15842a2860d0c66 0x71c291884a821f 0x1584319845f021e 0x18f4553890c821f) (w 0x71e52789270c7e 0x289c22fc6dd0cc5 0x1ab437781f100d2 0x1d94527892f062a)) (q (w 0x18344db88e31236 0x18cc0e080010a82 0x158449384f70a8a 0x24bc22f88c480d3) (w 0x7458f86ef03e2 0x293c47189b709ee 0xa64569445f8c1a 0xcec4c7863f150a)))) (q (q (q (w 0x238c22f837b0b66 0x18cc0e082cd0c1a 0x23520e0c9270a8a 0x70418a88bb06f6) (w 0x12dc1c88069095a 0x1a62b082cd0c66 0x183447181f10901 0xc449380691096)) (q (w 0xb343198561096e 0x17bc31f4069821e 0x15f41b6410f8532 0x213c306851d00d6) (w 0x1ecc447886110e2 0x2952035c77b0fca 0x1b742f6898516be 0x249c00e81f1118a))) (q (q (w 0x293c27b891b11c6 0x1ccc32741c18c1a 0x195416482c70d56 0xc7448d81c11092) (w 0xc449385a90c1a 0x1514034806b09ee 0x27241c740698ac2 0x1eec3c386550012)) (q (w 0x1b4c38084f70fe2 0x151430a806b918a 0x13dc00e87f10f76 0xdb645185611122) (w 0x743f887bb00d5 0x15141b6834b09ee 0x1ae2b088911146 0x1ac1b6c44109b9))))) (q (q (q (q (w 0x1a444888a310aa 0xaa438840698ac2 0xf945b481f1053e 0x1e7c041837516b6) (w 0x127443083a911fe 0xc542e8883b0572 0x223c4388893109e 0x15842a2877b0f66)) (q (w 0x22942e8841480d7 0xb0c463810c8553 0x249c3fa8981058a 0x11ac24e84f7003a) (w 0x436034806b0552 0x1a4086849d10ad 0x154c2e88a40821b 0x1a4086806b0ac2))) (q (q (w 0x15844c0889080d7 0x22ac2e888410572 0x1a6034806b10aa 0x2dc35a8129014d) (w 0x268c53d866901be 0x18cc27b87f90f1e 0xd4c2a2801d0572 0x13dc4538ae50506)) (q (w 0x80a035c561112a 0x17b42d981bf134a 0x1ac4228561112a 0x216445685610506) (w 0x1274458406b80d2 0x1584034828300d6 0x1ae12c823e80d3 0x2772086c047056d)))) (q (q (q (w 0x196c0344129828e 0xcc0e0875480d3 0x1fbc007800d0022 0x1dd211fc76516da) (w 0xf041c5867305fa 0x16a444742a98d1a 0x213c2358362856f 0xdec19d848086c7)) (q (w 0xadc1b189270382 0xcc319860d11c6 0x16fc04a87dc8383 0x182c2648921063a) (w 0x22da15bc4ad0d0a 0x17041338723015e 0x17ac3ba833b110a 0xe9c341882b119a))) (q (q (w 0x13dc160801d056e 0x1fc4451885510ce 0xcc0e088910f0e 0xa0c11f84ad07c6) (w 0x1a34319811b0552 0x404980690cb6 0x1ddc2a9411b8ac2 0x1a432d82a90236)) (q (w 0xc3c42140698ac2 0x6ec0fd411b90ae 0x19e437241c19436 0x8fe03483410eea) (w 0x37c28e88870971 0xbdc1b6801d03e2 0xc5455288f90896 0x64140802d094e))))))) (q (q (q (q (q (q (w 0x1fbc3c082c109ee 0x2b845b6800d001e 0x61a154c9670eca 0x39410c821b0216) (w 0x213c1d48a890cc2 0x1f72085c87110c2 0x155c20082f91452 0x38c0158665119e)) (q (w 0x2b417480d101ca 0x13dc2e0898b015e 0x12445d89330216 0x159c3378ae3047a) (w 0x7ec03a80950266 0x21fa024c15d000e 0x25620482fb082e 0x231c2be851f0d9e))) (q (q (w 0xbdc0f880df0d52 0xea416088ff0cc2 0x21c4430884f062a 0x11b43bd87e5111e) (w 0xb0418a843881cb 0x219443a82f10342 0x1b4c38084788217 0x4ce1d483af118a)) (q (w 0x41c17d8ac3150d 0x158443489ab10be 0x121c22380070816 0x28d20d0c25b12a2) (w 0x14740f885bb06b6 0xdb4493813311fe 0xea454b4219862a 0xc540d0823d8432)))) (q (q (q (w 0x394018810b0ba6 0x5743428049035e 0x121c22380010552 0x102c12d8951000e) (w 0x158411f80690126 0x28b441b41a18a8a 0x41c17d803f1172 0x21e44d5886f08ca)) (q (w 0x255c24d810b0342 0x6bc003844701ca 0xaa40ae86850092 0x102c4a88001090e) (w 0x8fc034809304b6 0x277a0d0c5450ac2 0xbec04388330756 0x21244d5884d020e))) (q (q (w 0x684425885310ae 0x57402481af01ca 0x1c24384470552 0x1584000868512a2) (w 0x24c205825b047e 0x254464404980d2 0x1aa4463857d0a3e 0x19840f881ef01be)) (q (w 0x1c223844b05ee 0x218442783150582 0x1dec3f2888f10e2 0x1a041d3825b0ac2) (w 0x29f42ac846d02ba 0x102c000823f07ae 0x21e04980690092 0x207c01f81e90411))))) (q (q (q (q (w 0x243442f82fb0d76 0x21a41b689ab1392 0x2a5c10c84f710ca 0xe9c2e98315154a) (w 0xc4003855902ba 0x41eb8a7d124e 0x24c205825b0216 0x15142b0823f00d2)) (q (w 0x1a0c17d8820812b 0x21744d582c110de 0x1514085809510f2 0x453e8559074e) (w 0x96c11f80070816 0x2562b080690126 0xa8c14d81e70411 0x1aec00d881d007e))) (q (q (w 0x26ac4e4884d05f6 0x1f5c42b884906da 0xc404a884b10a6 0x5741d3825b0ac2) (w 0x41eb8a7d0ab2 0x1c27b80690816 0x21c223823f0126 0x1a404980490d02)) (q (w 0x102c4384049847e 0x213c2de84410a3a 0x1dec3f287b310c2 0x2b72043c5610c16) (w 0x16fc09987dd058a 0x1f6c42e836d063a 0x8f204ac4f7003a 0x25427b801d062a)))) (q (q (q (w 0x2d2072c9270216 0x23244e488c516fa 0x1bbc18e85bf03e2 0x3943ef887906da) (w 0x42c00e80950582 0x1e9204ac92709ee 0x65c47340b5937e 0xa6c4c783ef0bee)) (q (w 0x6bc50c807481cb 0x158440e81f305f6 0x41c19480e4820f 0x1b4c037870504da) (w 0x1f5c4938031118a 0x214c4e4815d10ae 0x24c03484f7016a 0x242c3ab85c0816b))) (q (q (w 0xdb4493858d154a 0x17dc27b89c9063a 0xc1c0868afe81cb 0xcec0f3881d01ca) (w 0x16f421b80b50756 0x16fc0ae884d03be 0x21243b2836d127e 0x212c42987d710ae)) (q (w 0x182c2e98545012a 0x8fc0438031000e 0x96c02480010ac2 0x1a420580690126) (w 0x196c24540018cb6 0x189c205848512a2 0x24c034823f0002 0xc630a834a8003)))))) (q (q (q (q (q (w 0xa0a024c3010a19 0x62b0823f0002 0x2034c59516a1 0x8a41ae40018cae) (w 0xdb400e8702810f 0xc3c5768a331392 0x1574000409389ee 0x208419688088003)) (q (w 0x340078754812b 0x1c3c11540b58022 0x41e24c898a81cb 0xfe2085c0111365) (w 0x205a086c26304d2 0x23a443641338626 0x19ec33e81868343 0x7c62b588ee835f))) (q (q (w 0x13e445042198ce6 0x8fe1a48946847b 0x3ac0ea81f50439 0x8764c2855283eb) (w 0x96e1cb8b0d00cd 0xa9c10f830307e5 0x7ea136c07f00f6 0x9b410f83f305fe)) (q (w 0xa8e34789228507 0x119207fc0ff047d 0x2ddc03342a989c6 0xab414142b7872e) (w 0xe4214839700ce 0x3ac15381f68507 0xa0c233844311da 0x32407e81f50072)))) (q (q (q (w 0x3fc1a48047018a 0x129403340eb847e 0x1f44fe822103b2 0x1f9c06480e7008e) (w 0x3fc1a480eb033e 0x7d400b846883eb 0x3ac03e819f151e 0x2c52075c0ff008e)) (q (w 0x253a0fac1d50736 0x1cc44641f7802e 0xa0e25284628443 0x7de0c082b703ee) (w 0xe4141c4290505 0xe60c082b703ee 0x2c444780070441 0xac44b40078b82))) (q (q (w 0x115c003855b03ef 0x2bc0648039086e 0x11c0cf81830fce 0x3ac07f80d10692) (w 0xa60008028800f 0xe644b892d132d 0x1c08b80fd128d 0x1e07f8349008e)) (q (w 0x32c28d84a91691 0x1e07f80070307 0x1a0c1c0ff0305 0x196c01c42219556) (w 0x3ac2e5802901a2 0x7da014c0070306 0x34423184370cb6 0x11c07f80070306))))) (q (q (q (q (w 0x23b41e182b68073 0x225a075c4e509d2 0x104c32d80ff924a 0x3f401480eb0072) (w 0x60c11080af0192 0x1e1a4800701ce 0xd2406481a30fcd 0xe625585728053)) (q (w 0xe6c141822f00cd 0x32c01481f501de 0xd240038113018a 0x1a5c32e40e7808e) (w 0xa9c1cd8b390d1a 0x67c22180111536 0x32c01481f501de 0x11c1a48113018a))) (q (q (w 0x22ba075c0071322 0x1f440df80fd843a 0xc0c1f883bd042e 0xa9c1cd80eb0792) (w 0x67c22180111536 0xa40fa80ef1322 0xd2408980c50196 0x250a075c007008e)) (q (w 0xa9c0758abb0516 0x67c07384430022 0x7d4077839b1322 0x44c06280cb0052) (w 0xa60238349000e 0xd2402381c1043d 0x3ae1e285a481cf 0xd2406481a30ffd)))) (q (q (q (w 0x3ac0fd4113800e 0x110c15440eb841a 0x15ca0c1c4290022 0x1ddc3be894b094a) (w 0xa429a853b0b92 0x3ac0c1419f8226 0x314081803b04da 0x11c10f839b0052)) (q (w 0x76403381d50692 0xd244a381131436 0x1a341e583f68077 0x19741e2830481d7) (w 0x60c5ac820d01d6 0x31408181f501de 0xab41538067047e 0x1c1a480470076))) (q (q (w 0x44c01485350a7a 0x11ec008403b8736 0x16b410883f3078a 0xf842e080b08307) (w 0xd2410883fd0d1a 0x8441f980af0736 0x40c1cd834916b2 0x1dc423f85e08163)) (q (w 0x8441f983bf01fa 0x3ac03e8631037e 0xd240c180b105c6 0x7d407781030736) (w 0x2b8c07e40b1818a 0xef41e48217037e 0xfcc145828f050e 0x40c05882a71536))))))))) (q (q (q (q (q (q (q (q (w 0xd244a3839b0692 0xadc59389f08163 0x40c0ec8b2f03ea 0x2c412d8067018a) (w 0x67c01d845d08b2 0x1c1a480470736 0x1e08980290a6a 0x2bf2014c5370a21)) (q (w 0xe4c31c403b80ae 0xae448440b18ce6 0x9240ff845281d7 0x3f62d9863f150a) (w 0x2932081c6030c71 0x284c47f41138bea 0x67e27b86c28307 0xdbc1b4817f0389))) (q (q (w 0x2d14000819e8383 0x204447c8864838b 0x21da0fac87510a6 0x442841398272) (w 0x19520fbc57710b6 0x43fe420d8136 0x196c42842118fd2 0x11c430b85d4842f)) (q (w 0x32c2878896843b 0x1a6c4a2421f815e 0x18411b8ae28443 0x195426b84d2845f) (w 0x96e32b8a1c847f 0x13fc136c4d70ca9 0x2874141c0010fd6 0xa1e008800f001a)))) (q (q (q (w 0x3c006801101dd 0xa2c14184d28517 0x2874008800f001a 0x40e08180b08507) (w 0x134c00687691251 0x4141828716ba 0x1c6a143c3a7143a 0x524253828104da)) (q (w 0x7ac17a426d8a1e 0x1ba435588c51272 0x2ac404c816b0dd6 0x143420c84910a9e) (w 0x18e43f7416b89f2 0xfb425187cd0332 0x90c1be824b09a6 0xdcc14382830f02))) (q (q (w 0x9b42c0816a83d7 0x342538281005a 0x5241438011001e 0xa0c3c083150a1e) (w 0x1fac27c825b0482 0x2bc0f58a1d0002 0x43f584f90a1e 0xa0c3c08315143a)) (q (w 0x7ae1a9825b0482 0x287400085810fd5 0x1c7c201893884db 0x1b1c373806f1562) (w 0xb4136816b12da 0x3c00684a70502 0x1e0418a82870022 0x96c120850d0506))))) (q (q (q (q (w 0x287400087eb09f2 0x1fbc0cc87cc82d7 0x134c1c886990946 0xf6c14c89b50216) (w 0xf9c0a2816502d6 0xa1c1a981eb07d2 0x1fac27c850f015e 0x1e0418a8a1d0002)) (q (w 0x5ae12d82410506 0x13e40b588e90e7d 0x3450e80010fd6 0x34228800f0022) (w 0x5ae50e8011001e 0x287400089090fd5 0x63c0b380f883d7 0x1ae409280c1005e))) (q (q (w 0x1abc47086eb0dc2 0x50c20184231272 0x143c286854b0a92 0x7ac26b82c50586) (w 0x34140802d06a6 0x13e40fe8011001e 0x5ac50e80010fd6 0x1e0412d8241062a)) (q (w 0xb040f540f98506 0x3400780f90e7e 0x3c00684510022 0x1d4a07cca1d0022) (w 0x1fbc10d85c91376 0x774351856904c2 0x1f5434486050f1a 0x287400087eb006e)))) (q (q (q (w 0x4400680f90f12 0x4442e6416b801e 0x265410d80af0f9a 0xdcc0ee85a705ba) (w 0xa1c01b88ed0faa 0x15a42b887ef02d6 0xc8416680f90f12 0xa0c3c0825b0482)) (q (w 0x44007800d09ae 0x151c5354111943a 0x7241ba835f023e 0x27a44c286550e7e) (w 0x97405a85b115ea 0xb433987d10bd6 0x43f584a70502 0x1e040b58019050e))) (q (q (w 0x1a8c12185710506 0x3e43c485690fde 0x44007800d09ae 0x29b2016c111143a) (w 0x15c409d86a30cf2 0x3400080f90f12 0xb450e8011001e 0x5ac10a873e82d7)) (q (w 0xa1c088802d0cda 0x96c12082830f02 0x3407c87890d46 0x1d92016c00f0022) (w 0x2adc59387cd156a 0xb426981d90742 0x1fac35185690fde 0x287407c87890002)))))) (q (q (q (q (q (w 0xb6007800d0022 0x17a07cc79b0ca9 0x11942f287530c16 0x17b43f784f3016a) (w 0x19cc00c85cf0d16 0xe84209848912ea 0x76c2da85b300ca 0xf401b81bf0c8a)) (q (w 0x96c07787810002 0x3c006802d144a 0x143c3c440198022 0xe441018913015e) (w 0x1e043b2879f0e7e 0x34008800f01de 0xde12d802d144a 0xda01ec68b0431))) (q (q (w 0x1df200cc0190cb6 0x6fc5ab810b0b2a 0x17ac10985b3016a 0x289407787810032) (w 0x44007800d005a 0x44007800d047e 0x287400087eb09fe 0x5241298380801b)) (q (w 0x21f2007c2df05b6 0x2762008c6970d0e 0x1704446401995ee 0x29e422d8896805b) (w 0xde34383470722 0x19ca00cc3910031 0x19c01b805f8956 0x324062801904b2)))) (q (q (q (w 0x29e417182e50122 0x1d6a01bc391068e 0x19c0348159037a 0x12ac577825d0d46) (w 0x1d8a034c3910ce6 0x2ac57540b580c2 0x2d43e8806714d2 0xe4433984ab0026)) (q (w 0x2462b08090816b 0x2062034c0b500d2 0xdc00888a9133a 0x1a543438091125a) (w 0x1942b9401180d2 0xde1c8805900c2 0x24aa030c07f07bd 0x443940698692))) (q (q (w 0x6dc482407f90fa 0xd3a05ac8e30c1a 0xe7c1fb40ef9666 0x2adc40c410b8d3a) (w 0x5ae53885288223 0x1d403c80770019 0x226c4c2889c80eb 0x1e627f88e880ef)) (q (w 0x2020eec85b10da 0x2060338573055a 0x76a0f5c3bf06d1 0x8ec1b741db84ce) (w 0x54e0a981a88427 0xdac17e815100cd 0x21f402d88b2842b 0xf4c006405b9152))))) (q (q (q (q (w 0x18c339421987aa 0xda40bf83de847f 0x17dc07e417f86de 0x71447440fd94f6) (w 0x96e4dd88a08483 0x178c2f484a10911 0x178c26485e684c3 0x3be2e480ee84db)) (q (w 0xa060b9841b11cd 0x266a030c07d00c1 0x18cc3db8831096a 0x184c52e863c8507) (w 0x187c310800c850f 0xa3e2c4800c8517 0xfdc1fe82850569 0xa3e2c3828e8553))) (q (q (w 0xad6000868b0ae5 0xade064833305c9 0x209a16fc36710dd 0x442342f191ee) (w 0xe8c11f42fb938e 0xe601c8672847f 0xeac1d68377089d 0x18e41ce8ac885fb)) (q (w 0x253432d883085ff 0x12ac02b82148603 0xaac1e483fa842b 0x69c34f83fc8557) (w 0x2ac0a680188607 0x5361c8820306de 0x225a1a3c19f0ca9 0xaec423423d847a)))) (q (q (q (w 0x2b403a434b90da 0xd3e578878c815b 0x21421adc4ff1141 0x254c5bf436389fe) (w 0x228c2f688a486cf 0x189c314800c8703 0x20c43fd888a871f 0x1db21dec87d1152)) (q (w 0xefe1fe83f502f2 0x28ba0fbc1f710a5 0x154483857b0a0e 0x1cb436a806f11c2) (w 0xe8c17243d78e4a 0xf7e2b887d08747 0x32c26543f195e2 0xfee000889c87f3))) (q (q (w 0xcfc57e8ae70d45 0xa1458144098196 0x15dc1fd88b2850b 0x55c131806687f7) (w 0x102e25583f707ea 0x10561dd838b0ce6 0x158406382590031 0xfda00cc1590d46)) (q (w 0x202a142c3fd050a 0x2c4c293896501b2 0x160c070899687ef 0x4e009813a8833) (w 0x4ea074c01501d1 0x5409e413b802a 0x2ae0558074802b 0x1d209bc13700e9))))))) (q (q (q (q (q (q (w 0x4c403a40c5818a 0x4b609680748263 0x60a03ac0c700e9 0x14041d840c785da) (w 0x3f602980fc827b 0x266a0c1c0331215 0x51c094806f0226 0xa02094c29b126a)) (q (w 0x51e2d985b10392 0x1e12140c65314b1 0x1a645c043b18c0e 0x443184ff0512) (w 0x13fc34c82888853 0x241a21cc00110c6 0x241431f804311a6 0x18f405a8495043a))) (q (q (w 0x21a430685ed1662 0x165c000886310ce 0x2d621484390892 0x10a60e4828114c9) (w 0x2a0a01dc03b07bd 0x10e62e0850d0e1a 0x1a60d3869f00d1 0x32221c3390605)) (q (w 0x13c21e1c3c3078a 0x1a3c15243c5894a 0xacc2778650854b 0xccc53c44478d3e) (w 0x170c13d85bc8897 0x113431a85b084f7 0x1136211843d127e 0x1b4a227c61513e9)))) (q (q (q (w 0x1fa228c5810b06 0x9d43f1407f8aee 0x92631e86430492 0xa161cd828505c5) (w 0x1f1c1bf87490b65 0x115e00085ed0ffa 0x1dd435089a515d5 0x18cc1f1865f0aba)) (q (w 0x115c42344598002 0x222a22bc00108b2 0x98c1df405b80b6 0x16d222cc6a300ae) (w 0x4456540298052 0x196442d829111d2 0x32008c09106b6 0x2461b483cf079a))) (q (q (w 0x1222008c6570021 0xf362f185e70992 0x205443c88f910ad 0x117611f8038879f) (w 0x2ac21e6c0170799 0x1b1c37686ab0806 0x1844115445f8d6a 0x100c55f44658bba)) (q (w 0x1b2c363870f0d56 0x175c25d806c88cf 0xee411187210bba 0xa5408c816906e2) (w 0xfa41f7814b074e 0x52e2f68353032e 0x184435880e50bb9 0x119c51f841b0922))))) (q (q (q (q (w 0xafc16982d10296 0x73c2f683530572 0x124423240e58392 0xa540ba414b947e) (w 0xb640cb842707de 0x1cb40a5846706fe 0x1ac4002870f0e2e 0x16cc0e481cf1202)) (q (w 0x235c32a84050bda 0x27cc45040058642 0x1954002850709fa 0xd4c3fe87930f8e) (w 0x52e22b89f2800b 0x235c2d980e50009 0x1ff43c987c70642 0xd0c34940058bda))) (q (q (w 0xe9c46b80cf0296 0x27641b783070ac2 0x2b5412e89c1029a 0x19cc255806704ce) (w 0x144238391047e 0x22d42e9887d1166 0x1432002c8a90d42 0x12432982bd1502)) (q (w 0x29d433940e594f6 0x39442383910406 0x2bc3fe87930f8e 0x39611e88970a1e) (w 0xe9c1f684a30769 0x80c494824b03b6 0x1ff43c988470e36 0x117a0a5c37306a6)))) (q (q (q (w 0x84c0a58a7b0852 0xdcc339803902a2 0x272428780af01ca 0xd4c3fe87930f8e) (w 0x225c454850d1142 0x3961a083f1047a 0xb9440c80c90071 0xc1c59a832b0722)) (q (w 0xe44423414b90fa 0x225c09f80bf0fa2 0x834072416987e2 0x143c0b4814b10fa) (w 0x8f444b88b51166 0x14457834107e2 0x29ec4af40058d42 0x22cc3fe87930f8e))) (q (q (w 0x21b445a8a0112e2 0x89c13f40e590fa 0xa5400583ab0c22 0xb7405b80e48297) (w 0x396436887d06ea 0x225c32a856106b5 0x22d459a834b01ca 0x130a072c005108e)) (q (w 0xcc4349814b0506 0x216c0b98373060e 0xb1c16482e905ce 0x2bc28586550582) (w 0x21f43fe87930f8e 0x10742f685b3037e 0x5a626a84608297 0x12cc0bac1c50ca9)))))) (q (q (q (q (q (w 0x225c595814b03b7 0x22cc56d8561115e 0x394002886d0d42 0x52c48488a08297) (w 0x84e2bd8b4e841b 0x2d8c36d857716d5 0x143c4aa820d0592 0x1f1c27c850d083a)) (q (w 0xb3443e88a90f26 0x21b40a588a101ca 0x2a141eb4005800a 0x43c31f840314ce) (w 0x16fc19d89fb120a 0x1e4c3e389d10f7a 0x22bc45985ed0ffa 0x228422488a902d2))) (q (q (w 0xec59588af1166 0x21f43508005112e 0x442002c14b01ca 0x26141de81bf00b6) (w 0x39401d88af0bda 0x16e00288b30d42 0x2cac51e8adb1141 0x1402d889712c6)) (q (w 0x11da002c6a101ca 0xcbc42d405b8806 0x1e4c3e3893905c6 0x21b41d9835c81cb) (w 0x2c9c26a86d910b6 0x6cc4188249067a 0x195427e89ed0a62 0x239c38e838501ca)))) (q (q (q (w 0x1f1c4b686c70d96 0xf8c45487fd0f26 0x211c1cd85b3037e 0x3962d88897083a) (w 0x3940e58b4d1061 0xe6c45985b3037e 0x1a8a072c847000a 0x34c07b41118486)) (q (w 0x109c26d82490a62 0x44440c86c70e52 0x1f1c17580af0196 0x14241f187fd0f26) (w 0x6fc1cd8b1b10b6 0x109c0ff833481ef 0xb14069872905f2 0x20640e585310d8e))) (q (q (w 0xc1c19e833f1062 0x1ff43c987c701ee 0xe6c58d885b0a12 0x29cc0b540f7837e) (w 0x216c07b84050802 0x211c1cd80e51636 0x6fc2d880051152 0x39645988b50b66)) (q (w 0x10042b082f31141 0x1b1c3948509084e 0x3de26d87930ffa 0x225c35989ed004d) (w 0x73c124896d01ee 0x1f1c07281cd0392 0xf8c45487fd0f26 0x22cc2d885b3000a))))) (q (q (q (q (w 0xb1406982f8804f 0x211c3558b1d10b6 0x24040e1832d03fe 0x1b4c0368717053a) (w 0x290c0b282750dea 0x27ec53585a30c86 0x14c247841b092a 0x1ff43c987c7004e)) (q (w 0x16c400283e31152 0x22cc45a85b3037e 0x87c50b8896804f 0xe6c19f82eb0196) (w 0xa7448081c3108e 0x206403688c50e2e 0x166c0ca818d1486 0x1ff43c987c70b46))) (q (q (w 0x13c2d981bf07c6 0x22cc31e864304ea 0x34e2b088a080a7 0x109c0c6833b13c9) (w 0x1f1c49688f10b3a 0x151402888a90ffa 0x34e519889701a6 0x76a072c33f05c5)) (q (w 0x39440c88970176 0x167451880050736 0xe6c0728819032a 0x136c26a80d3108e) (w 0x16c40df802700a6 0x22cc00288a90b66 0x13542bc859a804f 0x23bc55c82e880a7)))) (q (q (q (w 0x20c419188b481a7 0x1a7446d40e58022 0x446202865481ef 0x227a0a5c6570ff9) (w 0x19a0b5c0011352 0xcfc181418d855a 0x76e295859c832b 0x82610481e90fad)) (q (w 0x1f5a106c49f0bc1 0x196c104421f8cb6 0x87a042c089010a 0x52c3fc80850632) (w 0xe6c58d40858ffa 0x87e32d87fc8413 0x1fc211ec1d90c71 0x22c32185ed0b26))) (q (q (w 0xa92044c7f50112 0xaac1e5800d0956 0xe5c3fe84ed0d3e 0x2241598069032a) (w 0x1f4c3e587df034e 0x1f5c187831b062a 0xc1c04287cf043e 0x23c15140699046)) (q (w 0x2c2044c68f0736 0x3e2045c69d042a 0x87c3eb80850096 0x14a421f86b10dfa) (w 0x195416182ef058a 0x1f5c3cb875f0bd6 0x276a025c4ff043e 0x2c2042c7ed0aee)))))))) (q (q (q (q (q (q (w 0x84402580850d16 0x4b4033404b8ffa 0x1a60348a96810b 0x23e034808b0fbd) (w 0x2c61c582150ce5 0x12e025808f1045 0x1972047c3491575 0xf0410f80f98cbe)) (q (w 0x12c1d380690fbe 0x87c47487d68097 0x12c10887db09fe 0x1a6159808e8097) (w 0x202047c60d0c79 0x1fe2040c0010ada 0x278a025c04b0296 0x2440bf412d8b92))) (q (q (w 0x19a048c07b00fa 0x8dc098812b08fe 0xbec41f41318476 0x1dc447a85e08297) (w 0xda41b5812b0262 0xb0c1a2412b87aa 0xe5c216851a82ff 0x65629a80cb14e6)) (q (w 0xcfc34e82ff0509 0xaa2108c1a7000e 0x251a10ac3fd04c6 0xe6401c421f815e) (w 0x1cec0ed42498d36 0x9fe16083468497 0xe433981a30429 0xe6c108868d0492)))) (q (q (q (w 0xcfc07c8001032a 0xb044844007800e 0xe6c346845c81f3 0x2a443541958002) (w 0xe4453780388153 0x84601982ca8347 0x1f7203fc07f10e9 0xcc4e942158096)) (q (w 0xa0e025896c8493 0x1b1a14ec04b11cd 0x12c02a42a38096 0xa9602586ca80ab) (w 0x1b2154c04b0d69 0x1b22036c0330096 0x1ada155c0330096 0x1ba156c0330096))) (q (q (w 0x1b4a037c04b0066 0x2312165c0330096 0x2382169c0330096 0xcc35542e78066) (w 0x5ce019817285f3 0x1f2217dc0330d5d 0xcc37a43038066 0x12c0198a0a865b)) (q (w 0xcc0258a088683 0xd6e01989ec868b 0x298a1b8c04b118d 0xcc27043858096) (w 0xcc30043978096 0x12c01981e2876b 0xcc02586b283c7 0xcc02585308773))))) (q (q (q (q (w 0xff60198960877b 0x100e019804b12b1 0x47a202c04b0e35 0xeca08fc0330096) (w 0x2a321d9c04b0066 0xcc3a7441b8066 0xcc3d0442d8096 0xcc5b144578096)) (q (w 0xcc025890c88bb 0x1196025874c88bf 0x14ca0c1c04b0305 0x12c04644678066) (w 0x71e01981c6811b 0x24e019804b0125 0x12602580330091 0x4f2234c04b125d))) (q (q (w 0x12c229413d8096 0x3e025800e88a7 0x11e6019804b1501 0x11ee019804b0e95) (w 0xbf2089c04b0225 0x12c07e42fd8066 0x12c019812881fb 0x12c01981468253)) (q (w 0xcc02583d6828f 0xcc025844e87af 0x12c0198438889f 0xcc02584508873) (w 0xce019817e8097 0xa0a0bfcad10b69 0xbec376445185ce 0x12064b2888088ff)))) (q (q (q (w 0x14a2242c2f90595 0xdc42de448b855e 0x2c224cc6ef0923 0xa0a24dc68d0782) (w 0x12760cb81911652 0x2534417830b10b1 0x15dc000889e8617 0x1952250c8a7116a)) (q (w 0x31417244a78152 0x12a613281d70666 0x2152258c6150bb1 0x12de4568841061e) (w 0x12e641e89d910c5 0x37603780dd05cd 0xe7a25dc19108bd 0xefa261c6730ade))) (q (q (w 0xd7a264c6a30562 0xd0c58644cb823e 0x135e397828289a7 0x7ca245c6530915) (w 0x1f4226ec2cb0e0a 0x5641d144e183e2 0x2a446d8b248747 0x5644f581511196)) (q (w 0x2162271c68d0fa2 0x227c27c865b135e 0x138c42288950002 0x1a12271c68d11b6) (w 0x2ba20bdc62f02f6 0x4340bd81a90692 0x17ac031860904c6 0x436346840b0956)))))) (q (q (q (q (q (w 0xcf442c86ad105d 0x18340868845065e 0x1a3420588ad1162 0x126c58880b4821b) (w 0x40868569033e 0x5ee4848894821b 0x2a4000889f0ad2 0x100a054c3c1078e)) (q (w 0x1834000889f09fe 0x22b41e0886b1162 0x138c08680a90942 0x1e3c34686730bd6) (w 0x218c1d482168153 0x18fc1eb8a66821b 0x18343dc85d713f6 0x158411a83cc8353))) (q (q (w 0x1e9a11ac56f0d46 0x1a8c2b08af312d6 0x96c44542638ade 0x158450880f71152) (w 0x96e19f8a0681ef 0xd2643c831510ad 0x29ac21380dd0e49 0xdc206ec5b10676)) (q (w 0xb9c37b43cd88d6 0xfee1fd88a487af 0x1d020ddc1bb03f1 0x7e6021805580aa) (w 0x11cc237822508a1 0x19542ea85d7058e 0x2640a181248807 0x84608f8210824b)))) (q (q (q (w 0x138e011801f0a25 0x139606082fb0dc1 0x1cca276c09705ed 0xf6c2d944ef85f2) (w 0x18e2279ca2109e3 0x1a6c4874513957a 0xf9c0b183ee8a3b 0x25622a809482c7)) (q (w 0x68c2ca83430c89 0xe444ba80390c92 0x6f401b44558002 0xe40d1859502a2) (w 0x5ac42240378722 0x5ae578886b0c0a 0x1ee410e84730351 0x170c13d84dc8347))) (q (q (w 0x1a241a780e28353 0xb242014523960e 0x148c32a44038caa 0x372291c00106c6) (w 0x5a40da88d70802 0x1dbc32a837b130a 0x1cc22488550a12 0x215c000885105e6)) (q (w 0x1b60368ac681bb 0x376000836301b9 0xd8e0fb88530a46 0xbdc291c171132d) (w 0x196c450452781c2 0x107401986548a53 0x1c4423384808a57 0xa4c413829f01de))))) (q (q (q (w 0x77c0d881ff0016 0x14fc1f283e7037e 0xf8c319877f12e2 0x21441d482c1062a) (w 0x4444f8375059a 0x20a077c8630a52 0x196c428852d0a3e 0x218c008889f0642)) (q (w 0x2232077c0ef1142 0xd4c07741df9302 0x134423040ef913a 0x49c37682a90556) (w 0x57c04c826f045a 0x1dfc1ae89b10366 0x3bc1f383e512e2 0xfa415d82dd028a))) (q (q (w 0xdd4008889f0642 0x57e10b88a081df 0xbd2077c0ef0752 0xc120d9ca850586) (w 0x54c0bb807b0376 0x54e19783c307e6 0x1a7448782670f09 0x218c13f885082ef)) (w 0x243c31c825d029a 0x1a740bb82090ad2 0x377 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2089179),(2,1144050660901912768),(3,7416460412427028340857),(4,5704704019),(5,292766964886396967),(6,13825851550),(7,2210970833028956642389371706966020),(8,249),(9,981874339568910491),(10,981891933634003099),(12,959369537115168917),(13,819747499278868537),(14,53331817324575),(18,270246767524896803),(19,1144050660901912684),(20,828761842943410244),(21,5704826902),(22,119860995244052),(23,145140367032329),(24,7583752239),(25,1787965339641208836),(26,8633913996089433268287),(27,77379886540488940778381493),(28,9445741891916817465500),(29,140753260683445),(30,140203572076725),(33,12396644407632502292552),(34,13423018121),(36,25692699203085725853958165),(37,217709678387246),(41,62128917274703),(42,1517754858818732036),(43,1941693),(44,8633923006041897058458),(45,12175328513094859710533),(46,101553901350688712183808008),(47,17181548732),(48,1144028117692047542),(49,131957302050973),(51,13691617436),(52,8892235973167320187033),(53,1053937981793280162),(54,2877975834164675854366),(55,213860246470686),(56,131957100544068),(57,6510305302),(58,959373385405841557),(59,1080992568059838500),(60,6107390007),(63,123158187991104),(64,5192928275964762864121278283194521),(65,5503410229),(66,7527145383217088184475),(67,3947882487940049682467),(68,1148550409084117161),(69,123708011692219),(70,23576045938027306682605586),(71,62129655603280),(72,9371810783939551117471),(73,299610809094381900933617795076),(74,864783497633407033),(84,9408956502253808091256),(85,106663500800149),(86,873787398487720084),(88,140750441922747),(90,1148546562940944442),(92,265743167897444377),(96,10182836931263069331474),(97,10182981046451145187346),(98,873797844385079445),(99,9371810713012258922534),(103,116558635663509),(105,918833840792444996),(110,5172608730880052606393294816788534),(113,102266796671027),(114,139649251483701),(115,574464933872115047021992550553),(116,107214598766743),(117,50033483767861),(119,981834201152577589),(120,53332421386265),(123,129206912090305),(124,50033483800631),(126,4169459581358998519812),(127,139652204363796),(129,140753260781755),(131,7315562573),(133,8301953673608906080416),(134,9408821364571259805759),(135,508967238213574701),(136,4631060530),(137,1747458785141817348),(138,7379562422879072354376),(139,65288783480752204265234568),(141,8855256909476933795897),(142,932356736383549611),(143,225328059175747842285173432324),(146,1270046982769172501),(148,153823748319901977620758160809666520883204),(149,1148547110213738655),(150,77380144857966262361792681),(152,8670884048183659585691),(153,9150269673678358126647),(155,986394983572717723),(156,8634085138375918829601),(157,981891931754954907),(158,36573068554175277074538500),(163,118780946512572209063673860),(165,123157382684724),(166,981887535252062372),(167,1071985916682657955),(169,37222562536257678115416183782436544664),(170,7527118359970660556956),(175,14630469686),(177,292766964886405151),(180,62129588412495),(181,77380661411839072087285880),(185,1769950939722170372),(186,1736754),(187,123708011618469),(189,1117009263874236466),(190,5704925251),(191,10773204814061099122727),(193,2292105426830793018299485796843524),(194,37386952531989),(198,918840438735315100),(201,3136239257294674796552),(202,77077876491553462807961781),(205,2292152473992378264038368631513092),(206,713136882051941515231628558357),(207,14631469139),(208,139650459648055),(209,1260139123479882115598265521147622788073537540),(212,2878007357162104569886),(213,819754098429468729),(214,1008911880453062808),(215,77682892826165798889537686),(217,486422848375021603),(221,1013429775879282778),(224,76775607953990680858509482),(226,1736787),(227,279807698323414913204411940892),(232,10773132750418941878306),(233,140200216264755),(237,12396716474022498992160),(238,139650460467291),(239,119860995244082),(241,1582216135920143914511386395426820),(245,869298094726267039),(248,15101042869),(249,10846928735012546469922),(250,8265006138417130700896),(251,123157516902454),(252,237708971168674597677161480196),(253,100067236438178),(256,3578961115063435575316),(257,102816485245076),(259,4464440851153048338457),(260,106115154485412),(262,130857723322573),(263,918833841128644764),(264,123875410563954304484631433385218742042628),(265,53332421386271),(266,23576488700422420563116036),(267,140202363011126),(268,140201558532283),(270,59380809293903),(271,106115221594133),(272,132506923311292),(278,1182062007975449688065839053446145451065827346),(279,130857655820461),(282,129758144405667),(286,123707206213797),(287,1153053461707137181),(288,14227562551),(292,232760232883279180141745553412),(293,14462751810277968773152),(294,490928097269751840),(301,7859182273494592553113),(304,8781708644858772078762),(305,117110539051164),(309,499757),(310,129758144356522),(313,752701396206807393104721936416),(316,7382491183),(317,573487),(320,382851601817575460),(321,1747438439814627332),(322,77380107761787543066312864),(323,7584186447),(324,140200216264786),(325,132507192090782),(327,140202833862830),(328,139650192015442),(331,481920898216337449),(334,1769956437951479812),(335,11216124826914795126824),(336,11216124835161333678124),(337,1783467236833591300),(338,1823999633479925764),(340,1805985234970443780),(342,224855362748446),(343,45084674809879),(346,1157565306195509404),(347,846777347407585433),(357,217708537167902),(361,215509513912350),(363,8855301948775836483696),(364,3136239257296285614109),(367,7379562404181669642273),(368,1008908583326974034),(371,1751936541212688388),(376,65892655680364111513182258),(377,6510305350),(380,1787965338231652356),(381,1805979736741134340),(382,279803768318286905440125542404),(383,9445818456957498359968),(384,810740300024061992),(385,279803768318201326599764410372),(388,292768064330965014),(389,1116992775226982457),(390,34088551882777),(395,77378373745326066475860128),(398,901187),(399,4169256925424154697760),(406,23576414872910430543773720),(410,508966138030923824),(413,7584186415),(416,210473382429295761661194567684),(418,1724197950976484913884095781765124),(419,14631469106),(420,8855301946572719128633),(421,139650460450867),(422,436884901674033172),(423,140753663336635),(424,614076294640320205283031974036),(427,3468397758507557281843),(429,1751946989861617668),(433,77077655085582533967396918),(435,1085491217469702226),(438,6510256207),(440,2619644842743326457860),(445,1080992565644075062),(448,1080992568462647392),(450,1765463285496799278),(451,1080992565509857332),(452,810731503931039785),(454,7527113854721228750996),(455,140203773485214),(459,3984839029779578716178),(460,106115020071065),(463,13691789501),(465,12349513885),(466,71939757101580124171960476),(472,16175177953),(473,1765453939111059511),(474,1765463286167887918),(475,6308978758),(476,3136257270044453732370),(478,2804202359321729925138),(479,77379517465979383585308824),(481,113262651236535),(482,123159329751240),(486,32341385360066470396182532),(487,8855301946574799503419),(491,1319590976985120772),(492,1144019871287689398),(493,292768064398008357),(494,83419017873729301931819029),(495,140753260683452),(498,2398355983549021437997),(501,436900845800972357),(504,140753260683451),(507,900819991233544274),(508,959367338091905177),(509,131956428636255),(510,1787979085415464964),(513,272379453587926359889395548164),(514,22971841336692315527544836),(516,1153038615548698777),(517,9445800424966601539768),(518,846777897163530409),(522,1153027620029792439),(524,50033483767839),(525,25692736060538478311809058),(527,72846340844380046826700936),(531,11953868503918762827842),(532,46733002711075),(534,486435492557193234),(535,13624737989),(536,109964384469141),(537,7822239241349198676025),(538,7379517383580169338937),(540,3136315816840079360004),(541,292764765796057135),(545,72846082535912671532155033),(546,13826064583),(547,8892393616748611903657),(549,959370087005331609),(550,7583998025),(551,215511863255070),(552,22972025741072761161400324),(553,188182603630526434778720468996),(554,633902378027454699763557376153),(555,382843905034723349),(556,77379997220950632981528728),(557,103366442524757),(558,14351949731602201067524),(559,279798025736176287515788148740),(562,33853944816841030470172676),(563,213860581916676),(564,36573474351019701293080580),(565,7181099055),(572,25692219515670119061798916),(573,59379332587548),(575,1274554980711415812),(578,23576488659887275137712132),(581,4698071091),(584,4058490880492671483908),(585,99740438883837766401540138),(588,4058531419486387585028),(589,17114341563),(590,1967616583733272247156429136478212),(592,136354475212895),(593,846776247090618516),(595,1116994974384062546),(596,7158160958848528326809),(600,62129655259183),(601,5704671252),(603,9150639002940380889145),(604,8043636193531093532724),(605,2292152469157117802024758612819972),(607,7449755727),(609,140753327792321),(610,8855500134100294574284),(611,1062978718233215141),(612,633898146159847200014126743704),(613,15121510078610121330982277054583816196),(617,6936791018366443921556),(619,1490733261054509060),(622,23576045938032805247467550),(623,12396716465226540220488),(624,1153050712324087964),(625,5704925189),(626,163423802475829897463320428548),(629,17047388180),(630,2287648496959042527251),(631,1490727762825199620),(632,486424498045124653),(633,35738289111085),(634,1080987069898653896),(649,1085498367181193409),(652,1486237360290619461),(654,132506990420149),(656,66524413354025),(657,46733472292886),(659,382836758343467039),(661,14647097645578318176260),(662,292766415130648598),(663,6107603017),(668,9408852909568317587616),(671,292766415130648614),(682,140202765713462),(685,77077323035183657678020761),(687,103366643802266),(689,1085498367852232874),(711,139653010940122),(712,1144028117624897718),(713,15772426433),(714,12148048029),(725,745522),(732,884741),(736,696340),(738,6107357237),(739,292764765124861984),(748,508967238280683567),(751,8265006138417130831968),(766,8892402629444485013660),(767,8892389092256921264297),(790,7181082669),(796,1843372),(802,11476992165),(806,554655172902200399474104664084),(819,7248453709),(820,7181344845),(821,7584178249),(824,8633941017688204460089),(844,16175079605),(849,1745068),(851,62128917299273),(854,7382425641),(862,3252489),(863,3578961118364051087389),(864,3318025),(866,1067481766225600674),(870,3186983),(872,499930348655099951),(874,3186987),(879,3252501),(881,3350805),(882,129205368479917),(887,7382425635),(889,106115221594269),(892,3219755),(893,3252517),(896,3219787),(900,3219821),(901,3285329),(902,5704687635),(908,12212032834112997130280),(915,3219781),(917,3318085),(920,106115422937242),(922,1067456478129332397),(930,5503377443),(940,436900846270685213),(942,130307900022971),(944,1058450378654703779),(947,140753663074477),(952,15906726044),(954,1794220),(956,16174981313),(958,16175177884),(966,140753663336636),(968,9445849975557819662442),(970,1085473625619234992),(972,3136320327037581959197),(975,35738087776297),(979,846779545894019226),(980,554655172754491286118780272648),(981,981884784526180375),(982,864791189516714043),(983,1053965465691218016),(984,65289853509024612403929224),(986,1058458075168858268),(988,62129655603274),(991,864793395251003456),(992,1085498367852232860),(994,4464440855001540362265),(1000,140753260478620),(1004,14757656484240582467602),(1008,855786745685713044),(1011,65289410679062857581273236),(1013,981897980142665818),(1017,6308978710),(1021,4169450602749328105513),(1023,60755311598650549368701076),(1117,7084396501100978446393),(1119,864791195288543289),(1120,1116998272919437369),(1121,1053941276435390516),(1130,1351788),(1131,7584178244),(1133,140753260683457),(1134,1080992565509873716),(1135,2292152473993153117370253341556740),(1137,7584178214),(1138,1062978718233223341),(1140,5503410231),(1143,13691756725),(1144,6308798531),(1145,9445818463007429746864),(1146,140203773493436),(1147,279253966913945641),(1148,35738087776281),(1149,68010047270111171422224520),(1150,9999917138),(1153,1613860),(1154,62129789820970),(1156,6107602994),(1159,140753327628469),(1160,140203571814581),(1161,614082641869839596455638401188),(1162,6107602949),(1164,745551),(1165,671823),(1167,5),(1169,77380144655277889508679840),(1176,1053958868621434964),(1178,3578961115065449054239),(1179,9445818460806594502832),(1181,6510305306),(1182,279808000149081972489715122208),(1184,6510305312),(1185,8892199942722308997289),(1188,68010047216050380687458440),(1193,16175079611),(1194,5503410211),(1197,7248453705),(1201,139652205445189),(1204,46734747541529),(1208,544971292999589924),(1209,508967238280945737),(1210,140203907711164),(1211,112162938249370),(1213,292766415063523350),(1214,959370086870974617),(1216,696370),(1218,7584178212),(1219,6510305360),(1220,62128917274697),(1221,696388),(1222,5704925257),(1223,508967238280683561),(1224,65289410719595254227607702),(1225,51682549882905),(1226,3578961118364319522841),(1227,6308929558),(1228,7822284278442500808763),(1229,508966136890007593),(1230,53332622712857),(1231,3136212235698521317401),(1232,7583670308),(1238,1957961),(1239,5503377461),(1243,7584178246),(1245,6510305353),(1246,5503524886),(1249,119860994990133),(1250,5704736821),(1252,5704925261),(1253,62128917299277),(1254,7181017129),(1255,53331481862169),(1259,62129789821002),(1260,104466155479210),(1268,6107455538),(1271,50033483751449),(1276,14499519159699180265490),(1279,14462751801482010001480),(1280,382838407678042141),(1281,53332622827591),(1286,851265545885409330),(1288,140203504869569),(1295,6308454419),(1296,490928097672495149),(1297,6308405267),(1301,548914),(1303,423388398255300637),(1305,5704687645),(1306,6308929606),(1307,103366442524780),(1308,14647093138680357363778),(1309,53332622712861),(1313,62129655504975),(1314,752701396169895883961522225160),(1316,51682549948447),(1317,846777897162809395),(1321,62129588052009),(1323,51683154108442),(1324,382836758209249316),(1325,382836758209249321),(1327,696397),(1330,5503361059),(1331,1459212463790161989),(1332,8744810636617775857818),(1333,53332622811205),(1337,959372836119945369),(1341,7583735853),(1343,51682751209497),(1349,14314907612571175788578),(1352,77379554359468630516039833),(1353,4021773044826891501588),(1354,846777897162809417),(1356,292764765661839405),(1358,62128917127200),(1359,34156139193597961244655663),(1360,5704753181),(1361,5704523805),(1362,382841706615603229),(1364,6107602964),(1365,106115154485396),(1367,901199),(1370,53332421304345),(1371,959366237774971033),(1378,8855301946572114747451),(1381,16711630906),(1384,10773146265616138952741),(1386,130304276013204),(1388,508942496047759407),(1393,130857655681180),(1394,46734747541533),(1397,140749636477076),(1401,13691756731),(1405,14295736501),(1407,864791194214801465),(1410,9445818463005819003055),(1411,140203907522741),(1413,4464621008333893500969),(1415,7181033510),(1417,900819987341131830),(1419,17047388228),(1420,1148521271623278765),(1423,62129588068393),(1425,17047175348),(1427,846777347407683748),(1430,101553901355202207751438408),(1434,1144019870548959289),(1435,1144014372990820409),(1437,139650460450901),(1440,8855491120850906972256),(1443,918837140468826260),(1445,1144019870952112191),(1452,977384485380456601),(1459,409619),(1463,954852741670437013),(1464,116560447037494),(1468,1080963973643911227),(1471,102266796671058),(1473,846777347407716521),(1475,83419460514522278003908626)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2174530 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7fe159833d07e9 0x203a133c4e70a25 0x15ac186839d0102 0x6ec41e85690c72) (w 0x1a441e38851074e 0x99c44e8b1f104e 0x214400685931136 0x22841e383cb0792)) (q (w 0xfd40d2818c8103 0x42e34e839f0216 0x2120c6c4d708e9 0x4c4006847d023a) (w 0x2232042c239046e 0xaec4c0811d8ad2 0x22c0dd883d10c6 0x4c64d680818102))) (q (q (w 0x1ab4407844310a1 0x204305828112d2 0x734008889f0646 0xe7415881bb107a) (w 0x209c2b48639111a 0xec40988881088e 0xcec38c85188263 0x235c2ea863f050e)) (q (w 0x69653d8a530bda 0x110415c8b670429 0xe3c428815d063a 0x16f40d2889b0cb6) (w 0x20f41f1877f0b7e 0x2284040860b0376 0x218a040c131113a 0x218a098c83d01de)))) (q (q (q (w 0x21cc44e80ef12a6 0x13ec17c41bb8102 0x59c09386550dd6 0xb74012835f016e) (w 0xae416c897b0a7e 0xaba012c3a906ea 0x20f2093c9bd087a 0x59e44e81bb0d32)) (q (w 0x38a0ddc1850a21 0x196c1b4865515d6 0x2284057867304ba 0xe9c27b86390b82) (w 0xe840984239823a 0x21cc11c86390726 0x1a2c45041318102 0x5b429141318262))) (q (q (w 0x59c2fa866682db 0x299421c4239823a 0x59c27b877f14f6 0x2bc2694267823a) (w 0x9be31c85c10742 0xca41958827101e 0x2044398267107a 0x9fe008889f023a)) (q (w 0x21443d5852d10c5 0x9bc0ec8b27168e 0xe842b5808110e6 0x2bc133883d0c72) (w 0x82a137c11d0b82 0x67405980f3077a 0x9bc413829b07da 0xa7415186f10dbe))))) (q (q (q (q (w 0x262c2e08243083a 0x165c3bf8aa50c72 0x21cc0b382670262 0x8e413f811d0102) (w 0x63c06a80f48103 0xe6c0ea825a8167 0x21cc4078827107a 0xc5418d8319061e)) (q (w 0x209a06ac011113e 0x21ca079c80f156e 0x218c41e80ef1422 0x53a07ac3f10076) (w 0x21cc07788630cea 0x276208ec0f51422 0x4f432a41318476 0x214425682c10a7e))) (q (q (w 0x1dfc33a865b04c2 0x21cc008889f002e 0x4c443180f51422 0x85a07ac11d107a) (w 0x23e407940d581aa 0x6f432d88510f3e 0x4c443180d501ea 0x2844439811d107a)) (q (w 0x19e41f840d59142 0x20f433c803a81e7 0x354079886301de 0x3564508a1110e6) (w 0x218a079c57104c5 0xe6c11040f591d2 0x1a6c3bc8036823b 0x4c60b983b2806f)))) (q (q (q (w 0x228432a8b07033d 0x174c01b88630582 0x4c417b40378102 0x70c16085010a06) (w 0x534413886301ea 0x9743d58307067a 0x19cc351840908b2 0x6fc450868d032a)) (q (w 0xdc44e807702d2 0x174c44c877f10a2 0x228201bc39b0102 0x1dc2d985eb12ea) (w 0xe6c01b8209037e 0xcf441340378ba6 0x6fc00482eb072e 0x2144212841d0b66))) (q (q (w 0x5642f58aab0b62 0x223401c890f027e 0xdc44d8a110d1a 0xde45080810736) (w 0x218a01cc2b9042d 0x1de01b883d1386 0x1de444e860d0349 0x1dc01b883d07c6)) (q (w 0x226c50888a080ef 0x218c15d834700ee 0x24a01bc037107a 0x126c45040778062) (w 0xafc17c4037806e 0x24d431d859e81eb 0xa74169816f0322 0xdc439877f0bea)))))) (q (q (q (q (q (w 0xf4442880811132 0xf4c1ea87eb095a 0x4f61ad86548263 0xae4184843b0261) (w 0x218c1d383d110a2 0x4444f832101de 0xdc439837f06fa 0x127c04289768263)) (q (w 0x21cc07788630ec2 0x218c1b485e1006e 0x21601b887301de 0x4ac1c7413f86e6) (w 0x218c1b98131027e 0x21cc2f5889b01de 0x17ac47a4131806e 0xbe2042c5eb010a))) (q (q (w 0x288c51d82a30392 0x123c3bf85751456 0xb74077886315e6 0x21cc19082db04a2) (w 0x227c0408899006e 0x1a1209fc1310022 0x21401c813f0cde 0x72409e413f9136)) (q (w 0x4f612882d90506 0xb6c09e86a31119 0x123c1c983210efe 0x227c077886315e6) (w 0x4f601b88730022 0xaf415f8ad90921 0x182c1c7815d027a 0x226c3bf8085027e)))) (q (q (q (w 0x227c01b88730642 0x27e2042c1310022 0xb4c1a282dd012e 0x12b415c86ef0612) (w 0x214414a86370322 0xf9c1f48a210fd6 0xf541e889950d7e 0x4c404283a707a6)) (q (w 0x3bc43183210efe 0x4444f80811132 0x1f02042c03710e6 0x25d45798395093e) (w 0x21444e861d012f 0x3bc43188a10bd6 0x21644d803710e6 0x25e30e85fb012d))) (q (q (w 0x218c579875d0419 0x4c601b887301de 0xb642d88111084d 0x1afc393806d0572) (w 0x57426a845f05a6 0xe3c4b9863d0c7e 0x2bcc24781310c16 0x21419084b10efe)) (q (w 0x218c44d8097113a 0x4444f889901de 0x204450803710e6 0xda411b86a28263) (w 0xc8416c888d027b 0x4444f80ef10c6 0x218a09fc03710e6 0xdc43980ef027a))))) (q (q (q (q (w 0x223405b842c827b 0xc8416e813f027a 0x4444f803710e6 0x15fc535413d8072) (w 0x51c17382d30506 0x4fe2d981c90b62 0xb4432a81110a06 0xdfc2d885b3050e)) (q (w 0x1dfc098813d06fa 0x25c44e80850962 0x226407788631136 0x204450803710e6) (w 0x4f605186548263 0x4f42d88111027d 0x12b415c830907ca 0xf4435f87eb10a2))) (q (q (w 0x4c41d383d307aa 0x21404b889d0962 0xc84450877f1136 0x20444c80ef10c6) (w 0xdc4398011113e 0x11d40db84ee810b 0x175c4db88e3080e 0x23c26c84d50f72)) (q (w 0x1a241a741318c1a 0x63209fc1df027b 0xb743dc810f06fe 0x136426a8003013a) (w 0x1954306808f0262 0xc843bf813f113a 0x20444c80ef10c6 0xdc4398011113e)))) (q (q (q (w 0xe409f40038072 0xdc43980ef10c6 0xe42f6889c8073 0xe45080850006) (w 0x2bc065834d101d 0x21cc04088990406 0x29ac2134039806e 0x74428f87fb010b)) (q (w 0x28c17386f70e4a 0xea429683db0366 0x6fc088803910c6 0x22643bf85b30b62) (w 0x21cc32a85090102 0x20f4583889d006e 0x1d6201cc8a10006 0x5cc08982d309aa))) (q (q (w 0x140423380e10a3e 0x2834056408f8146 0xc7a04ec07505d2 0xb9c089808f032e) (w 0x6fc0d8809d07fe 0x28c068853f0752 0x6dc173408f8a5a 0x65c24e811306ca)) (q (w 0x168a04ec5f50bee 0x44404e83ed0c76 0x14b4051808f0b6a 0x23e32a83a90a7e) (w 0x5341d381d905e1 0x218c35182370dca 0x17b444d80d5011e 0x20444c877f0072))))))) (q (q (q (q (q (q (w 0x2c1c44e803710e6 0xe64508003107a 0x7642568129104d 0x8dc58c814d0fd6) (w 0x226c351812b0062 0x22643bf85f70bda 0x227401b88730102 0xba047c391160e)) (q (w 0x1bf417386c1082e 0x7440cc80fb0dee 0x2bc06581fd101e 0x6fc1ed82031226) (w 0x1dfc04785b30b62 0xdc43980811132 0x20f41c882ed0022 0x32c100880e811f))) (q (q (w 0x21cc0408899015e 0x1f84351409d806e 0x23c1d382ef013a 0xb0c16082c510c6) (w 0x2284001883d0072 0xfe40ec86a28073 0x228401c8216811f 0x209c047880e8073)) (q (w 0xc54194832b10a2 0x20f401b88730072 0xe6008889f0006 0x16da047c0cb0945) (w 0x1b84154824f04a6 0x143428a84fd0182 0x28e4aa845c813b 0x1014141802d0a16)))) (q (q (q (w 0x1dfc04e841d04d6 0xe4446800301da 0xb60a4802c813b 0xb404e819f1391) (w 0x85a04ec039111a 0xdc43988a1062a 0xfa206ac011113e 0x1432070c19102da)) (q (w 0x28840cb80ef88f2 0xe444ba40fb87d2 0x43e2f585f7113a 0x168c20e81730769) (w 0x3bc0cb8a3b0a1a 0x218c07d83af021e 0x214416080090586 0x22843bf86550cb6))) (q (q (w 0x223404e8003107a 0x20444c803710e6 0xe40cf80d50072 0x2274477897481ab) (w 0x3ee2f5848f0bea 0x91411686690939 0xd740d98197013e 0x14b41f483e706be)) (q (w 0x57c18a82c10752 0xe4446809d01aa 0x20444c803710e6 0x27e3bf8011113e) (w 0x952087c307146d 0x12e418182230396 0x58c13e83a7032e 0x263c4cd8b0b07de))))) (q (q (q (q (w 0xdc439877f0536 0x4444f80811132 0x4a634484548223 0xd0c4138111113a) (w 0x218c1c8810f146e 0x228404e80d5013e 0x20401c8003107a 0x2bc0cf850e813b)) (q (w 0x20f42d981bf05d2 0x27e01c888d0006 0xfb417e802d0809 0x22742d1863b07de) (w 0x17ac07d824d12ea 0x20f4450877f013e 0x203c0cc832b0006 0x226401b8873013a))) (q (q (w 0xe4008889f0102 0xe4408683e8805b 0x20f4450802d06e6 0x203c0cc832b0006) (w 0x226401b8873013a 0xe008889f0102 0xb647782b702a9 0x27fa01bc09b09d9)) (q (w 0x18442ec4039853a 0x2761908a988103 0xb740cc81970185 0x21b443e837504e6) (w 0x141c38a82fb0dc2 0x195427c83fd0a0a 0x18cc0e781c9039a 0x11bc228409f8042)))) (q (q (q (w 0x4445a40c388e6 0x3ee565886a81ab 0x43623684ff0a91 0x43e255849f0bc9) (w 0x166c2ce84db05bd 0x4c655a88088223 0x1aa09fc6ef0345 0x65c25d406b837a)) (q (w 0x5360d7838e828f 0x842000c0010005 0x296052847308de 0x143428780bb08f1) (w 0x186c1568750829f 0x566018849882ab 0x57600885c51089 0x129a0afc0e302e9))) (q (q (w 0x4cc43d41638022 0x4ce0088aff10b2 0x1874339820d11dd 0xe920b3c5fb0d12) (w 0x59c04b861d02b6 0x25c106839e812f 0x25e30e85fb12ea 0x23dc28382e71515)) (q (w 0x152a0adc65513d2 0x17320b3c4ff143e 0x4440b41758022 0x63e0088844831b) (w 0x150a0cac0111129 0x44444419d8022 0x69600888b0833f 0x22b20d7c01110b1)))))) (q (q (q (q (q (w 0x4435041b78022 0x70e008887a837b 0x20ba0eac011114d 0x443c841df8022) (w 0x82e00889128403 0x12013c011004d 0x441a840058022 0x2a600880a8841b)) (q (w 0xc2a108c0110941 0x4446042178022 0x8b600884b68443 0x5aa0bdc01102f5) (w 0x196c11040118022 0x88432d8b3482d7 0x8ee3ba80028473 0x352126c30103bd))) (q (q (w 0x2cdc06a424f966a 0x94e219819484a3 0x6da0cfc435033d 0xd240d242558ce2) (w 0x986346840884b7 0x17a02bc0570815 0xccc016405f8736 0x98e032838c805b)) (q (w 0x11e2010c02108a5 0x1a7417f40238046 0x2460f5809084cf 0x1cd2059c3130165) (w 0x19b422c41eb84d2 0x9ae09987a884d3 0x3f2024c04905b9 0x121c001404d809a)))) (q (q (q (w 0x9be2ae800281fb 0xa139c5650005 0x4d4001427f8ac2 0x4be0978002826b) (w 0xa140c5670005 0x15142c74003826e 0xa1e2a28488826f 0x4ea149c5450919)) (q (w 0x1514009413b8a8a 0x562a280148027 0x17a155c5450ae5 0x1a34261405f8d1a) (w 0x9a62b48268855b 0x24a158c1330c99 0x13c02640938572 0x18fc24b8640809b))) (q (q (w 0x6bc18881de809f 0x2a440d5401b8036 0x22c5bf42b7860e 0x2b42045c00109fe) (w 0x1bbc283822507ae 0x19542eb88e30b66 0x210446188dd13d2 0xf042c9883501c6)) (q (w 0x20cc3b580010116 0x242441d42d18c66 0xb6e346800111b6 0x25cc377804d0345) (w 0x13e446e846b11c6 0x210446185b10caa 0x20cc168883f05b6 0x196c319876b0002))))) (q (q (q (q (w 0x196c24d80e285a3 0xa9c15b42d185a2 0xa9e10b86910792 0xf0415bc0e30b55) (w 0x16ac00042db8002 0x196c16d808a85bf 0x28bc4f484e48117 0x20ec41a80e30b82)) (q (w 0x1dac3a287790936 0x37c55a84ff0296 0x22c41f800100e6 0x210a045c65b1066) (w 0x168a045c08b05a2 0x22c0b542d1828e 0xb6e0058b0e82d7 0x62c0b280c30aa1))) (q (q (w 0x91411486530592 0xd841af83e707d2 0x15320c5c3ad0242 0x15a4061883f0af6) (w 0x141c1b2883b0452 0xde4144865309f2 0x21043b5818b06ee 0x20d41d680010242)) (q (w 0x49a061c08b106e 0x432d883309fe 0xdc06d80a6824f 0x4841d68507058a) (w 0x1bc17381f30456 0x11cc37b86cd0daa 0x241410e898f03a2 0x6c419d804d13ae)))) (q (q (q (w 0x23741c385bf0b66 0x29e420876b1086 0x30c4a98213107d 0x40458837014e) (w 0xb2411540c382d6 0x91c16986f902e6 0x8742eb840104ee 0x36e0dc85b10b66)) (q (w 0xe20c5c35303a5 0x52c51d89870882 0x62c41a8953107e 0x16f406d85f10be6) (w 0x18cc093876b0b7e 0x30c0458837014e 0x5ac42080010caa 0x20fc0cb81da8073))) (q (q (w 0x18cc045883712a6 0x17cc0e9876b053a 0x14ac41940db8be2 0x20d409e865b1076) (w 0x1ce406d85b10316 0x1864169806f0596 0x1dac32a80390c2e 0x20dc05381271082)) (q (w 0x30c0b580010116 0x89438a829e8073 0x7bc1ae83e707fa 0xb6c1d4879f0a7e) (w 0x196c41a83731066 0x13e441d813d0f1a 0x21043b580390ca6 0x5ac05386890c66)))))))) (q (q (q (q (q (q (q (w 0xe6000808b106e 0xb7a053c68b0206 0x196c05380c381c6 0x7bc1ed815a814f) (w 0x65c54e40db85ea 0x16d42fa8113084e 0xb9c39280db0b66 0x13e44f482f503de)) (q (w 0x166a093c6550a0e 0x1c9c04285b10c6a 0x84c037415b889e 0x16cc0da81d10dee) (w 0xa6c14a8299107e 0x42bd85a08317 0x5fa0d8c0a7107e 0x1bec16282150802))) (q (q (w 0x6e40d882cb09ba 0x18ec0a385bf0b7a 0xa6c0c585f50c6e 0x1dac0008299052a) (w 0x25c421808b106e 0xb7c053883f0072 0x12cc351883a828f 0x20d420286e50292)) (q (w 0xfbc0a4c3a706aa 0x20dc0b5876b07da 0x17dc2fa82df0116 0x5fe01c80971086) (w 0x19041c1859906ad 0x194c169844f15b2 0xa9438e8191032e 0x17dc0bf8197053a)))) (q (q (q (w 0x5ac3b580010bea 0x25c421808b106e 0xb7c053883f0072 0x1c0402d417f828e) (w 0x6442cc82d30a92 0x171c0a4405b892a 0x125402d83ed07de 0x16cc19d85b10c86)) (q (w 0x1dac000814702fe 0x22c41b816b0ba6 0x20fc01c80971086 0x16e16f8653014e) (w 0x210c02d8613155d 0x153a01cc039012e 0x16e32985dd06b2 0x22e26d82d10669))) (q (q (w 0x29e0db85ed0349 0xe020a3c66f1495 0x52640a83fb133a 0x195452b82c7023d) (w 0x5fe21f8a3482d7 0x5ae0b584730a91 0x19cc0ca839101f6 0x84448f85eb160e)) (q (w 0x13fc34485f30be2 0x26bc0c7418b8002 0x196c0d7818b0363 0x6dc053800109f2) (w 0x654008878c8317 0x35405386890316 0x19cc139839e8023 0xdbc2af806a8317))))) (q (q (q (q (w 0x6d6139806680d7 0x29a0dcc5690021 0x63a0e9c0110d32 0x13e407d81d30106) (w 0x4413781b9032a 0x6e44a980108373 0x2dbc02c4011814e 0x4ec0554059819e)) (q (w 0x2ae08c836e814f 0x94a0dcc95301f5 0x1ffc0cf41d39316 0x2bc06883eb0312) (w 0x143c4cb8a350b3a 0x85c18384f703a6 0x74e0d781ab04a6 0x69c4a48181022d))) (q (q (w 0xc1c10b80470442 0xa3c2ad41178a76 0x9440d58221054e 0x42a0c0c1ab0a76) (w 0xc1c0c0811709d2 0x42e10b81af0442 0x1f9c29a81f703a5 0x42c4298217060e)) (q (w 0x3440fb87f2822f 0x85c11085351322 0x94a0c0c10b0002 0x45c05781811552) (w 0x250400041178002 0x73c19d81a28303 0x68e4c285b10392 0x624085818110a5)))) (q (q (q (w 0x42e0d781ab022e 0x1724159828d01cd 0x42c128406980d2 0x3dc335822c81cf) (w 0x39c0cf822116e2 0x8841c580e30caa 0x1de4297825281c7 0x67c110885b0002)) (q (w 0x38c42b80f781ce 0xb3c265884881c7 0x108420b82d50392 0x261431683a70782) (w 0xab4116805711ae 0x1a34297884f07be 0x1dbc11083070002 0x38c073819f1066))) (q (q (w 0x9440d780f70236 0xc3c01c884680af 0x57402b40e380ae 0x15e128800101c6) (w 0x2c12034c0690259 0x1a6c2c883e1078a 0x39e07e85e081c7 0x4bc07385fd0005)) (q (w 0x3de24f82928007 0x11a207ec39b14e5 0x5c4524410b8aee 0x6c45f81c2822f) (w 0x46e1d084d28037 0x4cc00d80cb0d46 0x4ce1d08b82825b 0x994351415d8d46)))))) (q (q (q (q (q (w 0x77a0b8c3f90896 0x70c0c6832702ba 0x5760968171025a 0x33403381d90129) (w 0x23bc22582e505c6 0x15bc0ae812d060e 0x21f41948830812b 0x5761458562825b)) (q (w 0x17fc10580190419 0x8d401d866f0d46 0x196c06a41718bf6 0x6261e788688303) (w 0x4ec03d86c50121 0x36a00bc01714d2 0x1ee4348ac50582 0x22a42bb84ff07ed))) (q (q (w 0x8320cfc56904fe 0xba40eb82e903b2 0xaa44aa87d88357 0x152c23780a50282) (w 0x58432a81670a92 0x167427f80730272 0xbb416688a90aee 0x67c121827f123e)) (q (w 0x22a2052c5690d46 0x77413181191276 0x15a405280cb0896 0x4ea052c6a304fe) (w 0x95c1b789d907aa 0x82c0ba81fb0436 0x3cc58c801900ea 0x2c1c2b886a304fe)))) (q (q (q (w 0x7d42bb81108033 0x11413f80190312 0x6632d8b070ad2 0x6ac3514045814a) (w 0x29432d80450223 0x16cc0df897c808b 0x10dc17941398702 0x4ec07b84cd0283)) (q (w 0x8641ea867d0cfe 0x3de13187e115d6 0x3dc16b89890229 0x13d42b8827f0272) (w 0x46c225856f0ad2 0x2c1c02280cb0d46 0x8c40064045814a 0xa2c3e08ae30906))) (q (q (w 0xf6400a8186801b 0x340d6817101d2 0x1a8c2b8803b037a 0x2962b4827f026e) (w 0x15dc222810d0821 0x1f4218827f1152 0x180c11a8075001a 0x15c401d8569037a)) (q (w 0xba2006c0450d46 0x146c21788e5098e 0x1a8c3018569033a 0x572006c045001a) (w 0x244030813b050e 0x774372823704c6 0x6f400680cb0896 0x15bc2b8827f0ad2))))) (q (q (q (q (w 0x3635180450076 0x3432d81110032 0x4ac1c7822e8033 0x1a8c006804500c3) (w 0xb5c4c485de808b 0x112c13f8045022a 0x1a8c00c80cb0236 0x360068b070ad2)) (q (w 0x22a443e80f11031 0x1162b4827f0033 0x8cc3d380910025 0x6fc481851a80fb) (w 0x246065853512fa 0x204a078c00d008a 0xb140ac40f7869a 0x22942d580b30f5e))) (q (q (w 0x24ea059c8751022 0x4561b5810d8232 0x88c3958a670bb9 0x4ec0e8836f0dfa) (w 0x4541d383d50366 0x416685b30b62 0x46e2f68148822b 0x1424079811500e9)) (q (w 0x3ce3518243019a 0x624258860d027d 0x3cc0fe820a822b 0x16cc2d88115037e) (w 0x2cc09880f70236 0x2542848363123e 0x2c1c000800d0892 0x15a43518243015e)))) (q (q (q (w 0x444078865b01e2 0x3404880f10cb6 0x8d405280748123 0x296048803b0cda) (w 0x2ce16083a9024d 0x1ec401f826b0262 0xac40a685e1081e 0x3a448f81f50312)) (q (w 0x2c1c2628061002a 0x2bc28b8075014a 0x9fc0068095059a 0x15c40d6856f0d46) (w 0xec33682350ad2 0x2ad440340158122 0x1a8c00a81aa8077 0x5432d8044802b))) (q (q (w 0x34408680ac802b 0x403085df00e6 0x1a8c0eb851b0856 0xba404780f10ad2) (w 0x54065844b0a6a 0x21d2006c00d0122 0x3200ac84b0262 0x171442d400d95f6)) (q (w 0xd2c2d5403f908e 0xc09a828a808b 0x22a44dd888a8007 0x2aa030c56904fe) (w 0x1a8c337854b046e 0x17c42d8407587e2 0x1c942cd808509be 0x10fc0b982e70e76))))))) (q (q (q (q (q (q (w 0x299432a82bf1232 0xbcc27f86330f26 0x21403a88ae810b 0x142413f84ff0aee) (w 0x22a442380610892 0x1860068569000a 0x14454809f04fd 0x21f42b480d512e2)) (q (w 0xd2c127884710da 0x7da030c061001a 0x10f44de865b055e 0x184000888309fe) (w 0x18400085770ad2 0x23e0cb8940810b 0x427f89af1625 0x18404280390cb6))) (q (q (w 0x196c0fb4085801a 0xe400085ab0572 0x2462b4800d00c2 0x42d582b90aa9) (w 0x195415f8248812b 0x13fc2928353087e 0x23c09e878b0002 0xe404a813d10f2)) (q (w 0x3403080010122 0xdec0d1409f8ad2 0x195415c865b10aa 0xe409e891f0a12) (w 0x18400084ff001a 0x13fc03a8000814b 0x25422480a50002 0x27c01c80850122)))) (q (q (q (w 0x1d60308569001a 0x56c08b81911279 0x30a042c525087e 0x196c006806100ea) (w 0xaf407a400d80c2 0x207c58f884880c3 0x33c534407590ce 0x5844cb409196de)) (q (w 0xb204fc583012b 0x117c32140a58ad6 0x2b608980ab8086 0x17dc065c1f90c81) (w 0x222a067c1c708be 0x3444b88b3089a 0x2b639c80ac81a3 0x1f400b80c50121))) (q (q (w 0xe4431c826f15aa 0xb8c1a18090802f 0x2a9203ec3910406 0x8c16580c582da) (w 0x3a620e82bf00c2 0x190c4cd829903a1 0xa74089866681e3 0x32a079c2d300de)) (q (w 0x32e2fb804f809e 0x1ce408986670155 0x106413740ab80de 0x24161848b06e2) (w 0x185407ac7931302 0x5b404f83ec81ef 0xe4411e8b26813f 0x3a40c280fe821b))))) (q (q (q (q (w 0x7143c9898114ca 0x12fc53d80e9912e 0x2b207fc615038a 0x27c037806d154a) (w 0x43452f88310536 0x185407f884704de 0x165c25f80f710b6 0x225c0e287930892)) (q (w 0xc407a409f86a6 0x3d600688b3112e 0x3de0368aa501e5 0xa54005837f009d) (w 0x165c086884701d2 0x246c42d87930892 0x3da005c04d038a 0xa6c0f3804f018a))) (q (q (w 0x246c026800b1062 0x165c04f80f50b7e 0x21f43c980d10892 0x344598897038a) (w 0x29442d400b86a6 0x4b419583151032 0x354005804d849e 0x13cc079400b90fa)) (q (w 0x2a9416085270da2 0x21f43c98b4b10b6 0x29440c404f90da 0x2b45008193108e) (w 0x1af40178b17084a 0x1e4c22482cb00de 0x185444b81c5097e 0xa0a04fc1fd0b2e)))) (q (q (q (w 0x1074052c4250146 0x13cc59d83310052 0x1e4c04f83ad154a 0x27e4368897038a) (w 0x3161bc8aa307dd 0xeb41f681650129 0x20c414d80c50156 0x12fc0278615013e)) (q (w 0x1e4c06884490b2e 0x22cc44b81c510fa 0x71a027c86d001a 0x149c04ac0cf0bea) (w 0x2d2c42d8aa50582 0x27e436887d0f26 0x14ec016804711f5 0x64c2de8819086e))) (q (q (w 0xb2c41886bd005e 0x211c20983ab0536 0x28042868aa5018a 0x1e4c2248597012a) (w 0x263c14d80ca805f 0xcc40528028812b 0x20c418e84f31676 0xbc1d68aa5012a)) (q (w 0x3442248597013e 0x225c0e2887d0f26 0x13c436800d1166 0x340e2891b0016) (w 0x2e06a887d009a 0x2ec02a402f92a6 0x13e27c8ae4809b 0x15652f862d0505)))))) (q (q (q (q (q (w 0x18b42da804f0045 0x13e432a82bd057e 0x8c0dd4095839a 0xd6c1414023857e) (w 0x10a4334862d1402 0x93c1a588470caa 0x295a04fc86d0f26 0x107417c811f0096)) (q (w 0xbc34c809e8097 0x3444b800b115e 0x1b413e8278813f 0x41c232406d822e) (w 0xd2c500809d08f6 0x174c319802f10da 0x3444b887d0f26 0x2c34c8847049e))) (q (q (w 0x271407d409f813e 0x6540178699031e 0x2e006800b013e 0x12017c3910ce5) (w 0x272c14140058016 0x23bc3e8409f9476 0x2b92052c28104e6 0x1d9c11d40ab8f32)) (q (w 0x3162f984f08177 0x2cb2065c40501c1 0x49452b40cf8a5e 0x1b8c3a040d18a1e) (w 0x38623884df0182 0xf32074c343028d 0x195424580090e8a 0xa0c16d806e81e7)))) (q (q (q (w 0x1b42798aa5080a 0x124a036c6690f26 0xbe411386190e66 0x53a07ac43f06e2) (w 0x9ec0d4808d139a 0xb2416380f50056 0xae079836d0caa 0x4b419580e91031)) (q (w 0x1416680bb00da 0x2c454836d10fa 0x10e2036c00d112e 0x8e40a584290c5a) (w 0x15fc079802b00da 0x22a43c981c50caa 0x23600688970016 0x3a62f985c70b65))) (q (q (w 0xb8c0648273041d 0x3261c883430946 0x1952046c08d115d 0x1b2011c35b0046) (w 0x3444b8a7f01ae 0x273406581e280db 0x1b440c80c91062 0x21f451d879306a6)) (q (w 0x22a41b68669059a 0x28d421f89970142 0x1b6005800d112e 0x25540c880e901dd) (w 0x284036886d0056 0x1e4c0e28655132e 0x21f400588a91476 0x234457800d112e))))) (q (q (q (q (w 0x1724023841e8057 0x28d42098963086e 0x216c01681c50052 0x4b419583151032) (w 0x225c43e8005060e 0xa6046802b001a 0x15431684290045 0xa411c88470047)) (q (w 0x21f43c9808d1476 0x225c00588a9115e 0x15dc4544029801a 0x1524070859a8057) (w 0xb340158a3b133a 0x22a443e84f90c66 0x2ac01140478136 0x143c0238239108e))) (q (q (w 0x13e42978a5f0caa 0x21f43c980050052 0x3444b800b115e 0x1c2c26f402981aa) (w 0x15627c80d0808f 0xdbc14082730f69 0x1b62fd80030722 0xce329817d0065)) (q (w 0xc5415c843b0125 0x1b63c9806d108e 0x16cc2da84250bf1 0x2361ad841b0e8e) (w 0x84049c4650b65 0x65c1bc83e88043 0x2344e480208137 0x7bc04d80250043)))) (q (q (q (w 0x21b427980c70f3e 0x216c18a806d1696 0x1e4c43e88971152 0x14319800b001a) (w 0x19a012c0290ba6 0x2bcc1b782370502 0xe2fd800304e6 0xa0c4e489cf07b9)) (q (w 0x1bc36d891f0682 0x9cc033824300db 0x9cc016408d8502 0x28ec501808c805b) (w 0xb342bf806c8143 0x12a4171406d8982 0xfb40cc88190666 0x19bc033806d04ea))) (q (q (w 0x182c073828104e6 0x7b4010406d814a 0x12f42bf808d03ce 0x18cc03685bf0b7a) (w 0xb343c985fb0ba6 0x13cc001886d0136 0x2064199845a8043 0x225c010866f133a)) (q (w 0xb440c4021814a 0xb6012812d0656 0x76a036c4c102a9 0x1440cb85f912b6) (w 0x1bc04687090e72 0x1b42de84bd070a 0xa0413980670486 0xeb416685d30c66))))))))) (q (q (q (q (q (q (q (w 0x146001886d0756 0x2342cd84b50b79 0xeac0288a3b0142 0xb340168021075a) (w 0x14012800310da 0x22a400688970052 0x7144e440218016 0xb7405b842d08ca)) (q (w 0x211c04e82d906ea 0x21b401082390696 0x18cc0068793112e 0x1401480030ba6) (w 0x1952001c0d510fa 0x9616580218066 0xb6001800b0055 0x7040a8810f0555))) (q (q (w 0x80c251864506de 0x26742878819015e 0x21f444b88a909f2 0x2c0068391005a) (w 0xb643680030052 0xee41be84250125 0x2fc05b80490a1a 0x211c27c8aa90572)) (q (w 0x1e4c43e889710b6 0x14602b85d30c66 0x144016835303b9 0xc0028029001a) (w 0xb941998018800b 0x2aa405780050722 0x340058003112e 0x11dc04c84ee800b)))) (q (q (q (w 0x152452b859b095e 0x1443689550aee 0xa42e989c9083a 0x13e42868aa90f26) (w 0x3444b800b1152 0x11fc02a40058006 0x13e4286841d14ca 0x1e4c22b89710056)) (q (w 0x2aa405b887d0426 0x22a442384f90a1a 0x2c001800d112e 0x14e2001c0d5000a) (w 0x424080899b099e 0x80c17188250122 0xf42f5839100fa 0x21c400186991126))) (q (q (w 0x2c6431c4005801a 0xc1c88005051e 0x1412080b4800b 0x224c4278985037e) (w 0x1a2c11f800d1122 0x29a002c0030d32 0x27641b783d50026 0xe4431c825d15aa)) (q (w 0x3c2005c03d0002 0x28c37b87390086 0x1212009c955130a 0x14b401b8a9f02de) (w 0x4c42a80350582 0x297c20e8b791486 0x143c00f89550a1a 0x22ea009c4f9131a))))) (q (q (q (q (w 0x9544c281bf03e2 0x165c166801304b6 0x2c05a803d0bd6 0x1434c868b047e) (w 0x18fa009c0030002 0xa640568643096a 0x48c090811f05ce 0x297c52b841d0286)) (q (w 0x7c5bc89550a1a 0x4c27c898d0a1e 0x2d401e85eb0b2e 0x1a64345823f0016) (w 0x1eb40018001000a 0x1a2c11f800b016a 0x400284f90d32 0x16001865b0006))) (q (q (w 0x14009c56d09c1 0x2e1a002c0030d16 0x1cf417d81db0dc2 0x297c2868033083a) (w 0x263a280090caa 0x215c27c8aa9131a 0x229443c878b1126 0x1f458f88248033)) (q (w 0x7e006889100c6 0x2d64082814108c5 0x1294045887f00b2 0x165415a8065091e) (w 0x80c171801f005e 0x1dec00180010722 0x344388931111e 0x1e4430401f8826)))) (q (q (q (w 0x235c0b481bf003e 0x2244447884f130a 0xc00082cd0032 0x80a00fc00d000a) (w 0x13e44c281bf11fa 0x41668019003e 0xa6002800d0006 0xae04082130595)) (q (w 0x21240b4852b10ba 0x17b446b802905c2 0x6400f891509f2 0xc0008005059a) (w 0x843994029801a 0x1ac08c854f08ee 0x14340298203083a 0x219c5548391015e))) (q (q (w 0x13e401488a310aa 0x6400f891514be 0xc0008005059a 0xbe40154021801a) (w 0x195416082c91096 0x143420e80530bda 0x23a442a402989f2 0xd4c4aa82e10052)) (q (w 0x7c27c89150042 0xc00082cd0032 0x203200cc00d000a 0x1a240008455156a) (w 0x7e006888f0006 0x8618a80db0b65 0xa8c1b9808707f9 0x842f585f10ce6)))))) (q (q (q (q (q (w 0xb0404d8655018a 0xc5400f88611332 0x1dec4478871109e 0x434482cd001a) (w 0x544035401f8006 0xe44017877d0b2a 0x2124004850e8043 0x13e44c6877310ca)) (q (w 0x297c0fb80ce8013 0x16c23882c110a6 0x107416382f90e7a 0x138c32a82c90a1a) (w 0x92a014c00109f2 0x214c0778173032e 0xb0416485f3083a 0x255452f850d09c6))) (q (q (w 0x18cc00486550052 0xc00084f9131a 0xb3400f84f90f7e 0x2600280030002) (w 0x224442a80f910cd 0x84000800d0012 0x2600180190d12 0x2400cc65b0005)) (q (w 0x100c30c83708013 0x5ac0a181210be6 0x143c2a582c9076e 0x7e32a895514be) (w 0x1cc06f808502b1 0x42bb801d0d4e 0xc54449888f0ef6 0x21c40e28097109e)))) (q (q (q (w 0xc0048005001a 0xc448d80248053 0x1e0c45288530832 0x2404b800109f2) (w 0x9601480050006 0x16fc3708635008d 0x246c511810b0182 0x2ad41798987011e)) (q (w 0x26342d984f90aee 0x13e4287891514be 0x288c4d081828057 0x215c0fb80531476) (w 0x2bc10181bf0056 0x14342878213083a 0xb340128a5f122a 0x2404b800109f2))) (q (q (w 0x9601480050006 0x740a280310659 0x5403f80ed0b3a 0x2aa402984f91096) (w 0x2404b800110f2 0x1401288750006 0xc5405940158052 0x224c438884f10c2)) (q (w 0xb34000877b111e 0x13e4170401d812e 0xc429582ca804b 0x2454015807b00a6) (w 0xc5410984f90a1a 0xc0008097004a 0x28ec51184e48053 0x21244aa81f7133a))))) (q (q (q (q (w 0x1434287841d0052 0x427c8025122a 0x7427c87bf0006 0x241668001001a) (w 0x6400a80050006 0xc0068128800b 0x5634580128013 0x5411f800b02c5)) (q (w 0x65427c868b0d32 0x140018001001a 0xe4447e84a2802b 0x4006819509f2) (w 0x6340b180050006 0x65427c81af1326 0x140018001001a 0x7600280150422))) (q (q (w 0xb9c2d981cb013d 0x1954012c2c50586 0x240d28071083a 0x8444c9818d123e) (w 0x65427c81af0386 0x77c00a81d5001a 0x40028011003a 0x109402540098006)) (q (w 0x7840f280df052e 0x3ec29f852d0a1a 0x70c48f81b70012 0x340ca81af09f2) (w 0x77c00d80030002 0x27a004c005003a 0xb0c01282e70bee 0x6940bf8981058a)))) (q (q (q (w 0x740ef8009012e 0x6bc0e18211123e 0x754001800d032a 0xc32d8005002a) (w 0x1a6411f800a800b 0x26bc42740098d16 0xafc1bd842c8017 0x2c02786550572)) (q (w 0x400681c506ce 0x5600280030072 0x540af868b0205 0x196c0028003001a) (w 0x28ec01140158006 0x214c3b7885503ee 0x195411c82b91096 0xe400a81c50016))) (q (q (w 0x2e001800d000a 0xae442b8a7b0871 0x213a00aca650caa 0x13e400a401b8b8a) (w 0xe4000891f0036 0xc006800b012e 0x5ea005c019000a 0x2c32d81af0572)) (q (w 0x3400080050072 0x5c01740038006 0x15b400185930d3a 0x2e1dd80b0800b) (w 0x1e4c42d841901e5 0x5646a8208801b 0x17b4001826f001a 0x362b488971166))))))) (q (q (q (q (q (q (w 0x21b441883370829 0x22cc001808314a6 0x22bc00688470522 0x15a4001869d038a) (w 0x682006c0030b26 0x69c142401789f2 0xe241264019867e 0x7607e80028037)) (q (w 0xc1dd86e50d45 0x1b9409781b48047 0x9600183bb0e62 0x9fa014c0bd1525) (w 0x1e4c03b402b807e 0x211c42d82b91152 0x3401588971166 0xb62e2827e8057))) (q (q (w 0x8e01580231645 0xbe45785ed004d 0x8e00688b30046 0x941a58029004d) (w 0x225c4f783250056 0x3442388190046 0x9600688b3005e 0x237c20e857f0305)) (q (w 0x2724519870d0a1a 0xf8c0e2836d14f6 0x9407688470f26 0x22a401188970006) (w 0x2062011c8b3001a 0xa642d8025956a 0x22a4012801d0045 0x2aa200ec85b001a)))) (q (q (q (w 0xcf400e8897043e 0x8ea012c0230006 0xc19e839b081a 0x9fa012c023004a) (w 0x1c014401d803a 0x22a4001852f1116 0x3400e88970046 0x6fc2d780d2800f)) (q (w 0x1ab431b8273040a 0x225c003802703d2 0x944188319003a 0x22cc011800d10b6) (w 0x97c1368152800f 0x1dc4351813304b2 0x112c0668985115e 0x8240df8aab0736))) (q (q (w 0x2aac05784eb0006 0x8c00688b3000e 0x126c06140078006 0x2dfa006c0070006) (w 0x196c006401d8936 0x984134400d800e 0x1bca011c0031222 0x96001800d067a)) (q (w 0xcf401281eb00cd 0x1c006805f1222 0x3640cd40258006 0xfdc0398a2f01ba) (w 0x2d0403a84ff0aee 0x21a2013c0010b72 0x9c41688570a42 0x8c121832f0936))))) (q (q (q (q (w 0xf8c50882610d46 0x1c00689110bd6 0x1652011c0250006 0xaac48885eb11aa) (w 0x1c02f80010046 0x2012011c00d0006 0xb24163884f029e 0x6432a85b90582)) (q (w 0x82405a8243038a 0x4c00485690c72 0x17ac012802302ee 0x1c346800d1222) (w 0x181c11d40078006 0xe6c05440098316 0x6c400cc0070006 0x6bc06a800109fe))) (q (q (w 0x8e0038181000e 0x250a012c7790005 0xc19b838b0776 0xc34d8008804f) (w 0xc1cd8a948013 0x1a41cf83be8053 0xacc34d85c9126e 0x24011402b8006)) (q (w 0x1df401580e2805f 0x7fc0ab879502f2 0x1a6c1cd833d1246 0x112015c0030566) (w 0x222a013c023004e 0x1df401488f30b92 0x7fc0ab88970786 0x9c1cd8317004a)))) (q (q (q (w 0xcdc32d802f0d36 0x9601180030566 0x74012803f005d 0x9401784ff0006) (w 0xc044802a804f 0x960118025004e 0x8c0128699004d 0x9652981b68047)) (q (w 0x9e32d800701a9 0xd2c52d40298012 0x211c07288971062 0x196c022402b8046) (w 0x9c34d800b0052 0x1c5c522400b8006 0x1322014c2a50082 0xc1cd869b14e6))) (q (q (w 0xe8c25582aa805f 0xc34d80bb0a3a 0x9c005832f005e 0xae452c400b8006) (w 0x214c41f888f039a 0x2c02b80231052 0x288c1a98248804f 0x170401588f11542)) (q (w 0x225c15c898b0092 0x15dc3c9885b108e 0x9c27f800b00ae 0x2c00184ff003a) (w 0x343bc800d0012 0x294c0d2401d8006 0xae00e80d4804f 0x6bc01580eb0001)))))) (q (q (q (q (q (w 0x740ca818f0016 0xbe24d80028057 0x63c005802d035d 0x80200ec01d0056) (w 0x82013c779004e 0x86001811d0d36 0xae44780f910c9 0x2442d8017112d)) (q (w 0x2c00e80070042 0x21240fb801e802f 0x7e3b78855109e 0x7c01588e90075) (w 0x714488877d0732 0xc08e8021002e 0x2c00e80070012 0x7e27c8162802f))) (q (q (w 0x7a010c01701a9 0x2c0108001005e 0x1a000c017032a 0x35400080030ef2) (w 0xc3bc80188017 0x600e80010016 0xa8400780610e29 0x1f14210841704e2)) (q (w 0x16d443f85b3040e 0xc1f18095039a 0x254401400b939a 0x1084014400f901a) (w 0x2c2da887f0172 0xc1f181cd012a 0x134288400b939a 0x19a4211804100ba)))) (q (q (q (w 0x2c41d883909f2 0x8c00d89cd123e 0x27a451c82a28017 0x21842f882bb0172) (w 0x73404a85b50b66 0xb240a74017939a 0x20d427c865512aa 0x273448f80171076)) (q (w 0x42cb800b0892 0x254c011801b0c66 0x204a005c00f0002 0x22444208867133e) (w 0x6c00089530016 0x25a4400400b8046 0x206c41284f90046 0x99a005c0230016))) (q (q (w 0x69c419800f8672 0x3c42740178006 0xc0d38017012a 0x215200bc00b0002) (w 0x2c0d38017001e 0x207200bc0010006 0x2c0d38017001e 0x2e00080230006)) (q (w 0x254c00582ed056d 0x6e2005c0090002 0x63c27c80010106 0x164c0058009032a) (w 0x77a004c0030002 0x1c0d28023004a 0x164c0048007031e 0x32004c0030002))))) (q (q (w 0x2e00480030ef2 0x2c0ef8027031d 0x434e80230012 0x1a6400340098006) (w 0x22003c0090002 0x52005c0010d32 0xc34e80130022 0x58c0008009000e)) (w 0x9bc002819509f2 0x2c00080090032 0x8569000e 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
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
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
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
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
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
  have u62 := (R u126 Z3158 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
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
  have good : Claims4 f s2174530 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4015,(R u1 Z15 1),(R u1 Z15 1)⟩,Z957,(R u1 Z1644 1),(R u126 Z2787 126)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4104,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1139 71),Z1886,(R u123 Z3256 123)⟩,⟨Z565,(R u123 Z1367 123),(R u57 (R u43 Z2078 43) 57),Z3498⟩,⟨(R u71 Z729 71),(R Z1505 u62 62),(R u43 Z2393 43),Z3922⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4035,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1003,(R u50 Z1705 50),Z2836⟩,⟨⟨(R u1 Z382 1),(R Z4139 u63 63),(R u1 Z382 1),(R u1 Z382 1)⟩,Z1187,(R u70 Z1941 70),Z3315⟩,⟨Z596,Z1388,(R u43 Z2185 43),Z3611⟩,⟨Z772,(R u126 Z1525 126),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3946⟩⟩,⟨⟨⟨Z161,Z4058,Z161,Z161⟩,(R Z1056 u69 69),(R u51 (R u43 Z1763 43) 51),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z442,(R u57 Z1229 57),(R u7 Z1978 7),Z3357⟩,⟨(R u6 Z635 6),Z1414,(R Z2272 u107 107),Z3696⟩,⟨Z847,Z1564,(R (R (R u51 (R Z2617 u49 49) 51) u52 52) u179 179),Z3972⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4079,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1097 70),Z1846,(R u123 Z3083 123)⟩,⟨(R u43 Z493 43),(R (R Z1295 u58 58) u154 154),Z2035,Z3417⟩,⟨(R u7 Z691 7),(R (R Z1452 u61 61) u157 157),(R u126 (R u110 Z2361 110) 126),Z3900⟩,⟨Z900,Z1586,(R (R Z2747 u113 113) u125 125),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4019,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z976 u52 52) u148 148),(R (R Z1661 u49 49) u161 161),(R Z2802 u114 114)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4110,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1152 71),(R Z1900 u69 69),(R u126 Z3292 126)⟩,⟨Z569,Z1376,Z2117,Z3517⟩,⟨Z739,Z1509,Z2418,Z3930⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4040,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1022,Z1720,Z2847⟩,⟨⟨(R u65 Z396 65),(R Z4146 u63 63),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1196,(R u110 (R u70 Z1949 70) 110),Z3320⟩,⟨(R Z604 u5 5),Z1393,(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z3635⟩,⟨Z787,Z1535,Z2470,Z3951⟩⟩,⟨⟨⟨Z189,Z4063,Z189,Z189⟩,(R u6 Z1069 6),Z1799,Z2903⟩,⟨Z459,(R u57 Z1235 57),(R u71 Z2000 71),Z3376⟩,⟨(R u6 Z650 6),Z1418,(R (R (R Z2297 u46 46) u61 61) u173 173),Z3811⟩,⟨(R u50 Z854 50),Z1569,Z2692,(R Z3978 u63 63)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4086,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1103 70),Z1850,Z3098⟩,⟨(R Z524 u107 107),(R (R Z1320 u89 89) u122 122),Z2048,Z3443⟩,⟨(R u7 Z700 7),(R (R Z1476 u89 89) u125 125),(R u126 (R u110 Z2367 110) 126),Z3906⟩,⟨(R u51 Z907 51),(R (R Z1610 u64 64) u160 160),(R (R Z2752 u113 113) u125 125),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4024,(R u65 Z27 65),(R u65 Z27 65)⟩,Z990,(R (R Z1687 u105 105) u113 113),Z2810⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4118,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1158,(R u6 Z1912 6),Z3300⟩,⟨Z575,Z1380,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3545⟩,⟨Z749,(R u126 Z1514 126),(R Z2430 u107 107),Z3934⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4047 u63 63),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1034,(R Z1743 u114 114),(R Z2857 u115 115)⟩,⟨⟨Z424,Z4162,Z424,Z424⟩,Z1204,(R u7 Z1965 7),Z3325⟩,⟨Z618,Z1403,Z2262,Z3663⟩,⟨(R u1 Z795 1),Z1540,(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z3956⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4068,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1076 6),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2911⟩,⟨Z474,Z1274,Z2014,Z3384⟩,⟨(R u110 (R u70 Z668 70) 110),Z1426,(R (R Z2302 u61 61) u173 173),Z3825⟩,⟨Z866,Z1573,(R (R Z2697 u114 114) u115 115),Z3982⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4091,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1116 7),Z1866,(R u126 (R u110 Z3204 110) 126)⟩,⟨Z532,Z1336,Z2059,Z3470⟩,⟨(R u7 Z706 7),(R (R Z1480 u89 89) u125 125),(R u126 (R u110 Z2374 110) 126),Z3910⟩,⟨(R u51 Z916 51),Z1623,(R u50 Z2759 50),Z4005⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4031 u63 63),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z999,Z1698,(R u51 Z2819 51)⟩,⟨⟨(R u1 Z373 1),Z4132,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1178,(R u6 Z1924 6),(R u126 Z3304 126)⟩,⟨Z580,Z1384,(R u110 Z2161 110),Z3559⟩,⟨Z758,Z1519,Z2444,Z3940⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4051,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1045,(R u43 Z1748 43),Z2869⟩,⟨Z433,(R u57 Z1220 57),(R u7 Z1973 7),Z3351⟩,⟨(R Z627 u69 69),Z1407,Z2266,Z3689⟩,⟨(R u1 Z806 1),(R Z1560 u63 63),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3964⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4074,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1089 70),Z1833,(R u123 (R u121 Z3029 121) 123)⟩,⟨(R u43 Z484 43),Z1286,Z2025,Z3390⟩,⟨(R u110 (R u70 Z677 70) 110),Z1445,(R (R Z2328 u105 105) u125 125),Z3896⟩,⟨Z882,Z1582,(R (R Z2723 u49 49) u181 181),Z3986⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4098,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1127 7),(R Z1876 u5 5),(R u123 Z3244 123)⟩,⟨(R (R Z552 u44 44) u140 140),(R (R Z1346 u59 59) u155 155),(R u57 Z2070 57),Z3489⟩,⟨(R u71 Z720 71),Z1484,Z2384,Z3916⟩,⟨(R Z947 u115 115),Z1637,(R Z2777 u62 62),Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4016,(R u1 Z16 1),(R u1 Z16 1)⟩,Z963,(R u1 Z1647 1),(R u126 Z2788 126)⟩,⟨⟨Z315,Z4105,Z315,Z315⟩,(R u71 Z1142 71),Z1890,Z3257⟩,⟨Z566,(R u123 Z1368 123),(R u57 (R u43 Z2080 43) 57),Z3500⟩,⟨(R u71 Z730 71),(R Z1506 u62 62),(R u43 Z2395 43),Z3923⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4036,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1004,(R u50 Z1707 50),Z2840⟩,⟨⟨(R u1 Z383 1),Z4142,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1190,(R u70 Z1944 70),Z3317⟩,⟨Z599,Z1390,(R u43 Z2188 43),Z3613⟩,⟨Z777,(R u126 Z1526 126),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3947⟩⟩,⟨⟨⟨Z162,Z4059,Z162,Z162⟩,Z1057,Z1773,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z443,(R u57 Z1231 57),(R u71 Z1988 71),Z3372⟩,⟨(R u6 Z638 6),Z1415,(R Z2274 u107 107),Z3756⟩,⟨(R u50 Z849 50),Z1565,(R (R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59) u179 179),Z3973⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4081,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1099 70),Z1847,(R u123 Z3085 123)⟩,⟨Z495,(R (R Z1317 u89 89) u122 122),Z2038,Z3420⟩,⟨(R u7 Z694 7),(R (R Z1453 u61 61) u157 157),(R u110 Z2362 110),Z3901⟩,⟨(R u51 Z902 51),Z1587,(R (R Z2748 u113 113) u125 125),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4020,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z977 u52 52) u148 148),(R u65 Z1670 65),Z2806⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4112 u63 63),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1153 71),(R Z1901 u69 69),(R u126 Z3293 126)⟩,⟨Z570,Z1377,Z2126,Z3519⟩,⟨Z742,(R u126 Z1511 126),Z2422,Z3931⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4043,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1025 u5 5),Z1721,(R Z2853 u115 115)⟩,⟨⟨(R u65 Z399 65),Z4158,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1198,(R u110 (R u70 Z1951 70) 110),Z3321⟩,⟨Z609,Z1394,(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z3639⟩,⟨Z789,Z1536,(R u110 Z2473 110),Z3952⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4064,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1071 6),Z1800,Z2907⟩,⟨Z463,Z1237,(R u71 Z2004 71),Z3378⟩,⟨(R (R Z656 u46 46) u142 142),Z1421,(R (R (R Z2299 u46 46) u61 61) u173 173),Z3816⟩,⟨(R u50 Z858 50),Z1570,Z2693,Z3979⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4087,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1105,Z1851,(R Z3104 u122 122)⟩,⟨(R Z526 u107 107),(R Z1321 u122 122),Z2049,Z3445⟩,⟨(R u7 Z701 7),(R (R Z1477 u89 89) u125 125),(R u126 (R u110 Z2369 110) 126),Z3907⟩,⟨Z909,(R (R Z1611 u64 64) u160 160),Z2753,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4027,(R u65 Z31 65),(R u65 Z31 65)⟩,Z992,Z1693,(R u51 Z2812 51)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4119,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1163,(R u6 Z1915 6),(R u126 Z3301 126)⟩,⟨Z577,Z1381,(R (R (R Z2142 u46 46) u58 58) u170 170),Z3546⟩,⟨Z751,(R u126 Z1516 126),(R Z2431 u107 107),(R Z3937 u63 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4048,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1035,(R Z1744 u114 114),Z2859⟩,⟨⟨Z425,(R Z4164 u63 63),Z425,Z425⟩,Z1207,(R u7 Z1967 7),Z3326⟩,⟨Z619,Z1404,Z2263,Z3665⟩,⟨(R u1 Z798 1),Z1545,(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z3957⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4069,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1077 6),(R (R (R Z1825 u44 44) u52 52) u164 164),(R u57 Z2928 57)⟩,⟨Z477,Z1277,Z2016,Z3385⟩,⟨(R u70 Z670 70),Z1428,(R u110 Z2304 110),Z3854⟩,⟨Z872,Z1575,Z2700,Z3983⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4093,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1118 7),Z1869,(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩,⟨Z538,Z1339,Z2061,Z3471⟩,⟨(R Z709 u143 143),Z1481,(R u110 Z2377 110),Z3911⟩,⟨Z919,Z1634,(R u50 Z2760 50),Z4006⟩⟩⟩,⟨⟨⟨⟨Z35,Z4032,Z35,Z35⟩,Z1000,(R u50 Z1699 50),(R Z2830 u63 63)⟩,⟨⟨(R u1 Z376 1),Z4135,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1181,(R u70 Z1935 70),(R u126 Z3305 126)⟩,⟨Z581,Z1385,(R (R Z2167 u105 105) u122 122),Z3602⟩,⟨Z760,(R u126 Z1520 126),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3941⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4052,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1048,(R u43 Z1751 43),Z2875⟩,⟨Z434,(R u57 Z1223 57),(R u7 Z1974 7),Z3352⟩,⟨(R Z628 u69 69),Z1409,Z2267,Z3690⟩,⟨(R u65 Z821 65),Z1561,(R u51 Z2613 51),Z3969⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4076 u63 63),(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1091 70),Z1837,(R u123 (R u121 Z3038 121) 123)⟩,⟨Z486,(R (R Z1291 u58 58) u154 154),Z2028,Z3412⟩,⟨(R u110 (R u70 Z679 70) 110),(R Z1449 u157 157),(R u110 Z2356 110),Z3897⟩,⟨(R Z894 u114 114),Z1583,(R (R Z2724 u61 61) u181 181),Z3987⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4099,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1129 7),Z1879,Z3245⟩,⟨(R (R Z553 u44 44) u140 140),(R (R Z1347 u59 59) u155 155),(R u57 Z2072 57),Z3491⟩,⟨(R u71 Z721 71),Z1487,Z2386,Z3917⟩,⟨(R Z950 u115 115),Z1638,(R u126 Z2781 126),Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4017,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z973 u52 52) u148 148),(R u1 Z1649 1),(R u126 Z2793 126)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4108,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1144 71),Z1892,(R Z3261 u125 125)⟩,⟨Z567,(R Z1369 u89 89),(R u57 Z2081 57),Z3501⟩,⟨(R u71 Z732 71),(R Z1507 u62 62),(R Z2406 u63 63),Z3924⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4037,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1013,(R u50 Z1710 50),Z2841⟩,⟨⟨(R u1 Z385 1),Z4143,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1193,(R u110 (R u70 Z1946 70) 110),Z3318⟩,⟨(R Z601 u5 5),Z1391,(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z3632⟩,⟨Z781,Z1528,(R u110 Z2462 110),Z3948⟩⟩,⟨⟨⟨Z164,Z4060,Z164,Z164⟩,(R u6 Z1060 6),(R (R Z1797 u107 107) u115 115),Z2890⟩,⟨Z450,(R u57 Z1232 57),(R u71 Z1994 71),Z3373⟩,⟨(R u6 Z644 6),Z1416,Z2276,Z3757⟩,⟨Z850,Z1566,(R (R (R (R u51 Z2619 51) u52 52) u59 59) u179 179),Z3974⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4082,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1100 70),Z1848,(R u123 Z3088 123)⟩,⟨Z501,(R (R Z1318 u89 89) u122 122),Z2042,Z3427⟩,⟨(R u7 Z695 7),(R (R Z1454 u61 61) u157 157),(R u126 (R u110 Z2363 110) 126),Z3902⟩,⟨Z903,Z1590,(R Z2750 u125 125),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4021,(R u65 Z25 65),(R u65 Z25 65)⟩,Z978,(R u65 Z1673 65),(R u51 Z2807 51)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4114,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1155 71),(R Z1903 u69 69),(R u126 Z3294 126)⟩,⟨Z573,Z1378,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3522⟩,⟨Z743,Z1512,Z2424,Z3932⟩⟩,⟨⟨⟨Z88,Z4044,Z88,Z88⟩,(R Z1027 u5 5),Z1730,(R Z2854 u115 115)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4159,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1200,Z1958,Z3322⟩,⟨Z612,Z1395,Z2260,Z3641⟩,⟨Z791,Z1537,Z2486,Z3953⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4065,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u6 Z1073 6),(R (R (R Z1820 u44 44) u52 52) u164 164),Z2909⟩,⟨Z466,Z1269,Z2005,Z3380⟩,⟨(R u70 Z664 70),Z1423,(R (R (R Z2300 u46 46) u61 61) u173 173),Z3817⟩,⟨(R u50 Z860 50),Z1571,(R (R Z2694 u114 114) u115 115),Z3980⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4089 u63 63),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1110,Z1852,(R u126 (R u110 Z3198 110) 126)⟩,⟨Z527,Z1322,Z2051,Z3446⟩,⟨(R u7 Z703 7),(R Z1478 u125 125),(R u126 (R u110 Z2371 110) 126),Z3908⟩,⟨(R u51 Z911 51),(R (R Z1612 u64 64) u160 160),(R u50 Z2754 50),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4028,(R u65 Z32 65),(R u65 Z32 65)⟩,Z997,Z1695,(R u51 Z2813 51)⟩,⟨⟨Z368,Z4120,Z368,Z368⟩,Z1172,(R u6 Z1918 6),(R u126 Z3302 126)⟩,⟨Z578,Z1382,(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z3547⟩,⟨Z752,(R u126 Z1517 126),(R Z2433 u107 107),(R Z3938 u63 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4049,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1037,(R Z1745 u114 114),Z2862⟩,⟨⟨Z428,(R Z4166 u63 63),Z428,Z428⟩,Z1212,(R u7 Z1968 7),Z3327⟩,⟨Z622,Z1405,Z2264,Z3668⟩,⟨(R u1 Z800 1),Z1546,(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z3958⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4072,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1079 u150 150),Z1828,(R (R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z480,Z1280,Z2019,Z3386⟩,⟨(R u70 Z673 70),Z1429,(R u110 Z2306 110),Z3866⟩,⟨Z873,Z1576,(R (R (R Z2721 u49 49) u61 61) u181 181),Z3984⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4094,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1120 7),(R Z1874 u5 5),(R u123 Z3242 123)⟩,⟨(R (R Z550 u44 44) u140 140),(R (R Z1344 u59 59) u155 155),Z2063,Z3472⟩,⟨(R u71 Z714 71),Z1482,Z2382,Z3912⟩,⟨Z926,Z1635,(R u50 Z2765 50),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4033,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1001,(R u50 Z1701 50),Z2834⟩,⟨⟨(R u1 Z377 1),Z4136,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1184,(R u70 Z1938 70),(R u126 Z3306 126)⟩,⟨Z586,Z1386,(R u43 Z2181 43),Z3603⟩,⟨Z761,(R u126 Z1522 126),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3942⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4054,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1051 u69 69),(R u51 (R u43 Z1754 43) 51),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z437,(R u57 Z1225 57),(R u7 Z1976 7),Z3353⟩,⟨(R Z631 u69 69),Z1412,Z2269,Z3691⟩,⟨(R u65 Z824 65),Z1562,(R (R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59) u179 179),Z3970⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4077,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1093 70),Z1839,(R u123 (R (R Z3050 u107 107) u115 115) 123)⟩,⟨(R u43 Z487 43),(R (R Z1292 u58 58) u154 154),Z2033,Z3413⟩,⟨Z686,(R (R Z1450 u61 61) u157 157),(R u126 (R u110 Z2358 110) 126),Z3898⟩,⟨(R Z896 u114 114),Z1584,(R (R (R Z2725 u49 49) u61 61) u181 181),Z3988⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4101 u63 63),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1130 7),Z1881,Z3246⟩,⟨Z554,(R u123 Z1355 123),(R u57 Z2074 57),Z3495⟩,⟨(R u71 Z723 71),Z1492,(R u43 Z2387 43),Z3918⟩,⟨Z951,Z1639,Z2782,(R Z4013 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4018,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z975 u52 52) u148 148),(R u1 Z1653 1),(R u126 Z2794 126)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4109,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1150 71),Z1895,(R u126 Z3291 126)⟩,⟨Z568,Z1375,(R u57 Z2083 57),Z3505⟩,⟨Z735,Z1508,Z2416,Z3929⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4039,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1019,Z1715,Z2846⟩,⟨⟨(R Z391 u137 137),Z4144,(R Z391 u137 137),(R Z391 u137 137)⟩,Z1194,(R u70 Z1947 70),Z3319⟩,⟨(R Z602 u5 5),Z1392,(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),Z3633⟩,⟨Z784,Z1534,(R u110 Z2465 110),Z3950⟩⟩,⟨⟨⟨Z187,(R Z4062 u63 63),Z187,Z187⟩,(R u6 Z1063 6),(R (R Z1798 u107 107) u115 115),Z2896⟩,⟨Z457,(R u57 Z1234 57),(R u71 Z1999 71),Z3375⟩,⟨(R u6 Z647 6),Z1417,Z2289,Z3810⟩,⟨(R u50 Z852 50),Z1567,Z2691,(R Z3977 u63 63)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4085,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1102 70),Z1849,Z3097⟩,⟨Z506,(R (R Z1319 u89 89) u122 122),Z2045,Z3441⟩,⟨(R u7 Z697 7),Z1468,(R u126 (R u110 Z2365 110) 126),Z3904⟩,⟨(R u51 Z905 51),(R (R Z1609 u64 64) u160 160),(R (R Z2751 u113 113) u125 125),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4023,(R u65 Z26 65),(R u65 Z26 65)⟩,Z981,(R u65 Z1679 65),Z2809⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4115,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1156 71),Z1905,Z3299⟩,⟨Z574,Z1379,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z3524⟩,⟨Z745,Z1513,(R Z2429 u107 107),Z3933⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4045,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1032,(R Z1742 u114 114),(R Z2855 u115 115)⟩,⟨⟨Z421,(R Z4161 u63 63),Z421,Z421⟩,Z1202,(R u7 Z1962 7),Z3323⟩,⟨Z616,Z1402,Z2261,Z3661⟩,⟨Z792,Z1539,(R u50 Z2560 50),Z3954⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4066,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1074 6),(R (R (R Z1823 u44 44) u52 52) u164 164),Z2910⟩,⟨Z469,Z1271,Z2011,Z3382⟩,⟨(R u70 Z667 70),Z1424,(R (R (R Z2301 u46 46) u61 61) u173 173),Z3823⟩,⟨(R u50 Z863 50),Z1572,(R (R Z2695 u114 114) u115 115),Z3981⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4090,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1113 7),Z1860,(R u126 (R u110 Z3200 110) 126)⟩,⟨Z528,Z1334,Z2054,Z3469⟩,⟨(R u7 Z704 7),(R (R Z1479 u89 89) u125 125),(R u126 (R u110 Z2372 110) 126),Z3909⟩,⟨(R u51 Z913 51),(R (R Z1613 u64 64) u160 160),Z2757,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4029,(R u65 Z33 65),(R u65 Z33 65)⟩,Z998,(R u50 Z1696 50),(R u51 Z2818 51)⟩,⟨⟨(R u1 Z370 1),(R Z4122 u63 63),(R u1 Z370 1),(R u1 Z370 1)⟩,Z1174,(R u6 Z1921 6),(R u126 Z3303 126)⟩,⟨Z579,Z1383,(R u110 Z2156 110),Z3550⟩,⟨Z755,Z1518,Z2435,Z3939⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4050,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1039,Z1746,Z2863⟩,⟨Z431,Z1213,(R u7 Z1971 7),Z3328⟩,⟨Z625,Z1406,Z2265,Z3670⟩,⟨(R u1 Z804 1),(R Z1558 u63 63),(R (R (R u50 (R Z2566 u49 49) 50) u58 58) u178 178),Z3962⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4073,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1086 70),Z1831,(R u123 (R u121 Z3026 121) 123)⟩,⟨(R u43 Z481 43),Z1283,Z2022,Z3388⟩,⟨(R u110 (R u70 Z674 70) 110),Z1434,(R u110 Z2311 110),Z3868⟩,⟨Z876,Z1581,(R (R (R Z2722 u49 49) u61 61) u181 181),Z3985⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4097,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1122 7),(R Z1875 u5 5),(R u123 Z3243 123)⟩,⟨(R (R Z551 u44 44) u140 140),(R (R Z1345 u59 59) u155 155),(R u57 (R u43 Z2067 43) 57),Z3488⟩,⟨(R u71 Z717 71),Z1483,(R u43 Z2383 43),Z3914⟩,⟨Z929,Z1636,(R u50 Z2766 50),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4034,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1002,Z1704,Z2835⟩,⟨⟨(R u1 Z379 1),Z4137,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1186,(R u110 (R u70 Z1940 70) 110),Z3310⟩,⟨Z590,Z1387,(R u43 Z2183 43),Z3610⟩,⟨Z771,(R u126 Z1523 126),(R (R (R Z2459 u46 46) u64 64) u176 176),Z3944⟩⟩,⟨⟨⟨Z141,Z4055,Z141,Z141⟩,(R Z1053 u69 69),(R u51 (R u43 Z1760 43) 51),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z440,(R u57 Z1226 57),(R u7 Z1977 7),Z3355⟩,⟨Z633,Z1413,(R Z2270 u107 107),Z3692⟩,⟨Z845,Z1563,(R (R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59) u179 179),Z3971⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4078,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1095 70),Z1841,Z3052⟩,⟨(R u43 Z490 43),(R (R Z1293 u58 58) u154 154),Z2034,Z3415⟩,⟨(R u7 Z688 7),(R (R Z1451 u61 61) u157 157),(R u110 Z2360 110),Z3899⟩,⟨Z898,Z1585,(R (R (R Z2726 u49 49) u61 61) u181 181),Z3989⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4102,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1132 u151 151),Z1884,Z3247⟩,⟨Z557,Z1365,(R u57 (R u43 Z2076 43) 57),Z3496⟩,⟨(R u71 Z726 71),Z1493,(R u43 Z2389 43),Z3921⟩,⟨Z952,Z1640,Z2783,(R Z4014 u63 63)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
