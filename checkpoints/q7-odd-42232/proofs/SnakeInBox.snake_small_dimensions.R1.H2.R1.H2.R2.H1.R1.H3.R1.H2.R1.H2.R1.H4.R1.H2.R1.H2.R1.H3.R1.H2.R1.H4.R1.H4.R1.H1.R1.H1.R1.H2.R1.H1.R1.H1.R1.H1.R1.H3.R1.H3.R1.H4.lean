import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2473924 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 917511) (lf 286739) (lf 286739)) (lf 97318121824421) (lf 127007486173379) (lf 69826438291535)) (node (node (lf 139273) (lf 102266795671606) (lf 139273) (lf 139273)) (lf 12819226791) (lf 7449731143) (lf 3211535)) (node (lf 88520954912905) (lf 11437260579116744491030) (lf 122610379350219) (lf 3227973)) (node (lf 1319065) (lf 103916399665309) (lf 1612349146651181094) (lf 3539325))) (node (node (node (lf 303109) (lf 1736849) (lf 303109) (lf 303109)) (lf 10994736874783114616866) (lf 128107668906181) (lf 2007267)) (node (node (lf 10134659219) (lf 12483231802) (lf 10134659219) (lf 10134659219)) (lf 3691421747) (lf 12396716465226540220432) (lf 3424537)) (node (lf 102814874558611) (lf 31339638497305) (lf 14832853149) (lf 3424599)) (node (lf 2751766563) (lf 105015911309487) (lf 128108541313192) (lf 10201636888))) (node (node (node (lf 40134926082057) (lf 100065759117336) (lf 40134926082057) (lf 40134926082057)) (lf 3288703013) (lf 129206375243971) (lf 208915598770236)) (node (node (lf 117108257235091) (lf 1736828) (lf 117108257235091) (lf 117108257235091)) (lf 12550824099) (lf 14698569875) (lf 3457321)) (node (lf 10805813403) (lf 1531963) (lf 14967087313) (lf 3408231)) (node (lf 56627600613411) (lf 5570601027) (lf 1071986469458690218) (lf 15704563818))) (node (node (node (lf 1679517) (lf 128654135607336) (lf 1679517) (lf 1679517)) (lf 3288719403) (lf 13758980293) (lf 3350935)) (node (node (lf 3691175955) (lf 15704506474) (lf 3691175955) (lf 3691175955)) (lf 134702322458773) (lf 188022797254678) (lf 3178809)) (node (lf 10805829787) (lf 846779546229620890) (lf 15772475619) (lf 3424627)) (node (lf 127005338427555) (lf 117111478853827) (lf 8389500973) (lf 12080021511)))) (node (node (node (node (lf 1335429) (lf 1015815) (lf 1335429) (lf 1335429)) (lf 97318121808009) (lf 44535120453701) (lf 131407411994831)) (node (node (lf 1187977) (lf 126456051843126) (lf 1187977) (lf 1187977)) (lf 1450033) (lf 14966989007) (lf 3326223)) (node (lf 7969822190145161576596) (lf 855785096552530086) (lf 999920078253867210) (lf 3424585)) (node (lf 3422855203) (lf 69823216705591) (lf 131407277777095) (lf 3441023))) (node (node (node (lf 1351813) (lf 15704342545) (lf 1351813) (lf 1351813)) (lf 129204227498147) (lf 7969930299079227113608) (lf 1859763)) (node (node (lf 10403111059) (lf 119860189937736) (lf 10403111059) (lf 10403111059)) (lf 3959873587) (lf 14027432137) (lf 3195163)) (node (lf 120409073901723) (lf 11511025036863824265240) (lf 14832803997) (lf 3391835)) (node (lf 3557105701) (lf 1564861) (lf 59930565173323) (lf 12080685108))) (node (node (node (lf 110512261243017) (lf 126454038577176) (lf 110512261243017) (lf 110512261243017)) (lf 7315234853) (lf 129207314800843) (lf 210015244632158)) (node (node (lf 117108525703317) (lf 14630649946) (lf 117108525703317) (lf 117108525703317)) (lf 33538661834789) (lf 134704470204565) (lf 3178801)) (node (lf 10805813397) (lf 11584834534455804051498) (lf 1826977) (lf 3391851)) (node (lf 56628540137507) (lf 6644392003) (lf 1941613) (lf 1089656))) (node (node (node (lf 9961593105864873607174) (lf 11275321384) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228243499) (lf 15906513101) (lf 3514795)) (node (node (lf 100615582834835) (lf 1015928) (lf 100615582834835) (lf 100615582834835)) (lf 9002839869819446395028) (lf 14564368585) (lf 3522875)) (node (lf 12819095707) (lf 33539064504349) (lf 15772442787) (lf 3424633)) (node (lf 8486285992611741450374) (lf 954873085387358340) (lf 1957999) (lf 12482723847)))) (node (node (node (node (lf 1597575) (lf 11275477032) (lf 1597575) (lf 1597575)) (lf 6789194545579406164104) (lf 1477220814650114056) (lf 1657386792662171728)) (node (node (lf 1204243) (lf 12214829110) (lf 1204243) (lf 1204243)) (lf 11216124826914795126800) (lf 16040714443) (lf 3522835)) (node (lf 1269787) (lf 855784546461073558) (lf 999919527894007962) (lf 3293515)) (node (lf 11208532131) (lf 69823216672799) (lf 1071984270166999238) (lf 1105925))) (node (node (node (lf 188423) (lf 983057) (lf 188423) (lf 188423)) (lf 129205167055019) (lf 1663051) (lf 16443408564)) (node (node (lf 7748434236364146507923) (lf 13422755912) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959840787) (lf 680003) (lf 3277089)) (node (lf 4093878299) (lf 101717107974297) (lf 6376087583) (lf 3318163)) (node (lf 99517145063587) (lf 1548465) (lf 13355938164705535279146) (lf 12483338298))) (node (node (node (lf 237573) (lf 10201563160) (lf 237573) (lf 237573)) (lf 12684992683) (lf 5167996997) (lf 3162371)) (node (node (lf 7822122132367603810436) (lf 128658296356966) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11363464596172608782372) (lf 9002984002601856041108) (lf 3375413)) (node (lf 1302559) (lf 105016045559963) (lf 843875) (lf 3342703)) (node (lf 88859811120685952352403462) (lf 13624729795) (lf 8389501035) (lf 1089662))) (node (node (node (lf 1302663) (lf 14228553780) (lf 1302663) (lf 1302663)) (lf 7449600047) (lf 8707854109071898132676) (lf 3227913)) (node (lf 819738705199775878) (lf 34638441930791) (lf 1794139) (lf 3309885)) (node (lf 14966841503) (lf 68723570810925) (lf 195720318304324) (lf 3539321)) (node (lf 22542605918217) (lf 4899528771) (lf 62129856897103) (lf 1736711)))) (node (node (node (node (lf 873787397950718084) (lf 12482723857) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560118009301034123400) (lf 128106595147973) (lf 811091)) (node (node (lf 5570207763) (lf 119859250413626) (lf 5570207763) (lf 5570207763)) (lf 11879702697) (lf 1712209) (lf 3227927)) (node (lf 10404224882845128286226) (lf 66524279136309) (lf 1567303803656044572) (lf 3244369)) (node (lf 12013854883) (lf 12819325103) (lf 1071983720075411622) (lf 1187845))) (node (node (node (lf 1237127) (lf 1032209) (lf 1237127) (lf 1237127)) (lf 1417261) (lf 113813212455107) (lf 25233924152)) (node (node (lf 29139004497941) (lf 15436775526) (lf 29139004497941) (lf 29139004497941)) (lf 12148170899) (lf 14698586323) (lf 3211559)) (node (lf 6241394717) (lf 12416622761) (lf 8523603999) (lf 3424613)) (node (lf 810742502000967812) (lf 855787295642878112) (lf 130307900137643) (lf 14630469637))) (node (node (node (lf 1286289) (lf 102265856147496) (lf 1286289) (lf 1286289)) (lf 15906218149) (lf 6241787981) (lf 3227907)) (node (node (lf 1677910035) (lf 15436071014) (lf 1677910035) (lf 1677910035)) (lf 11363464596172608667668) (lf 6376022039) (lf 3522869)) (node (lf 6375596059) (lf 102816351084699) (lf 7181492323) (lf 3457393)) (node (lf 100617059377319) (lf 42336097181763) (lf 7584194605) (lf 10200743943))) (node (node (node (lf 1695903) (lf 12080513076) (lf 1695903) (lf 1695903)) (lf 16040468655) (lf 6376005711) (lf 3260685)) (node (lf 10330428900450345598996) (lf 11437260579666835947558) (lf 12765570287955625001034) (lf 3350935)) (node (lf 10805829785) (lf 12685107381) (lf 195720318058532) (lf 3391869)) (node (lf 10920724719606218145828) (lf 6912860231) (lf 69826438324327) (lf 15435874311))))) (node (node (node (node (node (lf 548883) (lf 1106032) (lf 548883) (lf 548883)) (lf 128104447402149) (lf 927851487757353094) (lf 69826438291503)) (node (node (lf 270353) (lf 109963377180726) (lf 270353) (lf 270353)) (lf 16040452263) (lf 7449862223) (lf 3244303)) (node (lf 119307280490633) (lf 105015777091735) (lf 121510733439179) (lf 3342661)) (node (lf 1335331) (lf 12685058221) (lf 1612345298024710182) (lf 3359103))) (node (node (node (lf 565253) (lf 14630920282) (lf 565253) (lf 565253)) (lf 102816082665643) (lf 128106595131529) (lf 2007251)) (node (node (lf 10403094675) (lf 12483264570) (lf 10403094675) (lf 10403094675)) (lf 3959857203) (lf 114912858317001) (lf 3490073)) (node (lf 120409073885339) (lf 66524279119913) (lf 121510733455565) (lf 3490135)) (node (lf 3557072931) (lf 105015911309471) (lf 15638003880) (lf 11274616837))) (node (node (node (lf 79790579942186610048679940) (lf 102264782405656) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4094042157) (lf 129207314784459) (lf 208915598639164)) (node (node (lf 117108525670547) (lf 1736830) (lf 117108525670547) (lf 117108525670547)) (lf 12550824083) (lf 119311307415701) (lf 3162411)) (node (lf 10537361557) (lf 34638710399019) (lf 1827037) (lf 3424615)) (node (lf 30239724216359) (lf 5033746499) (lf 1071986469458493610) (lf 917509))) (node (node (node (lf 1679533) (lf 11275206696) (lf 1679533) (lf 1679533)) (lf 3288719399) (lf 14832738507) (lf 3416479)) (node (node (lf 3691241495) (lf 983152) (lf 3691241495) (lf 3691241495)) (lf 6936804533563976614036) (lf 188021991850006) (lf 3359035)) (node (lf 10805829783) (lf 855786745484361882) (lf 15504007363) (lf 3252619)) (node (lf 127005875298467) (lf 117111747289283) (lf 15906717900) (lf 12080701492)))) (node (node (node (node (lf 1597573) (lf 1106044) (lf 1597573) (lf 1597573)) (lf 128104984289445) (lf 40136939708425) (lf 131407411994799)) (node (node (lf 1319057) (lf 128655075131446) (lf 1319057) (lf 1319057)) (lf 62125695688745) (lf 16040730831) (lf 3391763)) (node (lf 7969822186296669536392) (lf 855785096552530070) (lf 999920078253867162) (lf 3457353)) (node (lf 2886000675) (lf 69823216705583) (lf 131407277777063) (lf 3473791))) (node (node (node (lf 1613957) (lf 15704662122) (lf 1613957) (lf 1613957)) (lf 129205167038635) (lf 8560262138234951729288) (lf 1728691)) (node (node (lf 14161207443) (lf 126457259802696) (lf 14161207443) (lf 14161207443)) (lf 3691405347) (lf 941365585509941392) (lf 3277083)) (node (lf 120409073868947) (lf 11511308765289750265880) (lf 995415378645057692) (lf 3178845)) (node (lf 3557138469) (lf 1564857) (lf 61030076801067) (lf 12214255621))) (node (node (node (lf 6198790635083801870468) (lf 128653061865496) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7315365933) (lf 129207314768067) (lf 210015244632126)) (node (node (lf 117110136316053) (lf 14630715482) (lf 117110136316053) (lf 117110136316053)) (lf 33538930286629) (lf 9003002018649834406084) (lf 3211569)) (node (lf 12684861589) (lf 11584834534455804051482) (lf 1810641) (lf 3457387)) (node (lf 56628540203047) (lf 13356277955) (lf 7584194667) (lf 1015813))) (node (node (node (lf 1302673) (lf 100067638165556) (lf 1302673) (lf 1302673)) (lf 7449468971) (lf 14832738501) (lf 3547567)) (node (node (lf 100615985504407) (lf 1032312) (lf 100615985504407) (lf 100615985504407)) (lf 9002857884217955877012) (lf 14564368537) (lf 3178813)) (node (lf 14966579355) (lf 68723570860085) (lf 1053968771877191842) (lf 3449251)) (node (lf 8486322024707295297670) (lf 954875284410613892) (lf 62129856929895) (lf 12483354682)))) (node (node (node (node (lf 1335443) (lf 12080021521) (lf 1335443) (lf 1335443)) (lf 8560118009301034123428) (lf 1477224663142154248) (lf 1657386792662171696)) (node (node (lf 1543675923) (lf 12214845494) (lf 1543675923) (lf 1543675923)) (lf 11216124826914660876304) (lf 14966972615) (lf 3178773)) (node (lf 50031738724379) (lf 1515577) (lf 1810525) (lf 3342667)) (node (lf 11476967587) (lf 11732412989545260630046) (lf 1071984270166999206) (lf 1089543))) (node (node (node (lf 319495) (lf 1187960) (lf 319495) (lf 319495)) (lf 129205167022243) (lf 50033081294923) (lf 3080313)) (node (node (lf 1220629) (lf 13422788680) (lf 1220629) (lf 1220629)) (lf 12282405043) (lf 679955) (lf 3178789)) (node (lf 6241361947) (lf 12416639145) (lf 69825364451407) (lf 3514795)) (node (lf 99517413499043) (lf 1548449) (lf 13355929156955920744490) (lf 13422862408))) (node (node (node (lf 368669) (lf 10201579544) (lf 368669) (lf 368669)) (lf 15906218155) (lf 6241755211) (lf 3187075)) (node (node (lf 7822230220957683957892) (lf 15435956326) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11363464596172608782356) (lf 9003002017000365523092) (lf 3391797)) (node (lf 2214846487) (lf 103916399648939) (lf 876643) (lf 3375473)) (node (lf 96218610196643) (lf 14161600707) (lf 7315742765) (lf 1187847))) (node (node (node (lf 1433735) (lf 119858847760436) (lf 1433735) (lf 1433735)) (lf 11879702699) (lf 1695823) (lf 3178765)) (node (lf 819742003801809030) (lf 34638441930775) (lf 52233044189211) (lf 3162431)) (node (lf 1318945) (lf 68723570810909) (lf 195720318304292) (lf 3187075)) (node (lf 31339370061861) (lf 5302198343) (lf 62129856897071) (lf 1736839)))) (node (node (node (node (lf 1089541) (lf 12483436602) (lf 1089541) (lf 1089541)) (lf 8560118009301034107016) (lf 128107132035271) (lf 811059)) (node (node (lf 1812127763) (lf 126456320278586) (lf 1812127763) (lf 1812127763)) (lf 11879686313) (lf 62127843434569) (lf 3277079)) (node (lf 10404368998033204142098) (lf 31339772715033) (lf 1567320846287601692) (lf 3342673)) (node (lf 8338730055520019054755) (lf 12819325087) (lf 128108608430249) (lf 1089553))) (node (node (node (lf 1368199) (lf 1187966) (lf 1368199) (lf 1368199)) (lf 3288703019) (lf 120410416455883) (lf 25233924152)) (node (node (lf 10182728842672787832836) (lf 15705210986) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12550856883) (lf 14295916739) (lf 3227943)) (node (lf 4093878293) (lf 12416622745) (lf 14967070927) (lf 3457381)) (node (lf 810742502202318980) (lf 1597507) (lf 131407411962059) (lf 14630821978))) (node (node (node (lf 1417361) (lf 14228455464) (lf 1417361) (lf 1417361)) (lf 15906349229) (lf 6241755205) (lf 3293443)) (node (node (lf 30238650343447) (lf 15704391786) (lf 30238650343447) (lf 30238650343447)) (lf 99517816152213) (lf 5570617367) (lf 3359031)) (node (lf 4228112407) (lf 855787295844221098) (lf 6913024067) (lf 3482023)) (node (lf 127005338443943) (lf 4899512387) (lf 68727060930637) (lf 10201653272))) (node (node (node (lf 1695919) (lf 12080578612) (lf 1695919) (lf 1695919)) (lf 11745452199) (lf 7449747535) (lf 3293453)) (node (lf 10330428896601853558792) (lf 11437260579666835947542) (lf 12765570287955625000986) (lf 3547567)) (node (lf 1319071) (lf 12685107373) (lf 1892455) (lf 3416479)) (node (lf 10920724715757726105608) (lf 98531217785703672605851654) (lf 61030076833839) (lf 15436144742))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 983047) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 97318121824393) (lf 1035941177349128326) (lf 110620845065368920025317422)) (node (node (lf 401425) (lf 14228570166) (lf 401425) (lf 401425)) (lf 16040583343) (lf 14027448523) (lf 3260687)) (node (lf 6789122479188201341064) (lf 105015642841239) (lf 122610245001371) (lf 3162439)) (node (lf 2617548835) (lf 12685058205) (lf 1612349146650951718) (lf 3383707))) (node (node (node (lf 1122437) (lf 15435874321) (lf 1122437) (lf 1122437)) (lf 129204361732267) (lf 128107132035209) (lf 2007219)) (node (node (lf 12013707411) (lf 12483280954) (lf 12013707411) (lf 12013707411)) (lf 3557187619) (lf 14027448525) (lf 3522841)) (node (lf 102815008776339) (lf 66524279119897) (lf 121510733455517) (lf 3539287)) (node (lf 29140078370853) (lf 860289795624386718) (lf 1925227) (lf 11275378728))) (node (node (node (lf 79791760533807327459983364) (lf 14228324376) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7315267629) (lf 120410416439491) (lf 1711436585126035516)) (node (node (lf 117110136283283) (lf 126458467762266) (lf 117110136283283) (lf 117110136283283)) (lf 1482805) (lf 134705007206597) (lf 3195179)) (node (lf 12684861595) (lf 33539064487979) (lf 14967054545) (lf 3457383)) (node (lf 56628003282983) (lf 6644359235) (lf 1062978719843958954) (lf 1089648))) (node (node (node (lf 918828892453732484) (lf 11275272232) (lf 918828892453732484) (lf 918828892453732484)) (lf 4228259887) (lf 15906480331) (lf 3449251)) (node (node (lf 84022336846697872777953286) (lf 1015920) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 9002857885867424759972) (lf 188022797156374) (lf 3391803)) (node (lf 12819112095) (lf 1548349) (lf 15504007331) (lf 3375481)) (node (lf 127005875364007) (lf 117111747322053) (lf 15906717868) (lf 12214255623)))) (node (node (node (node (lf 1204359) (lf 1106046) (lf 1204359) (lf 1204359)) (lf 128105521160357) (lf 44535120437257) (lf 131407344681134)) (node (node (lf 1450129) (lf 12214730806) (lf 1450129) (lf 1450129)) (lf 62125695672361) (lf 13893198023) (lf 3473683)) (node (lf 7969822190145161576584) (lf 828762948696850582) (lf 999920078253801626) (lf 3162443)) (node (lf 3422871587) (lf 69823216705567) (lf 128108608413863) (lf 3506559))) (node (node (node (lf 1105927) (lf 917521) (lf 1105927) (lf 1105927)) (lf 102816082649251) (lf 8560262142083443769480) (lf 134155586912434)) (node (node (lf 12013756563) (lf 128656283091016) (lf 12013756563) (lf 12013756563)) (lf 3691405331) (lf 1728595) (lf 3178785)) (node (lf 837756402579759250) (lf 12416639157) (lf 1826911) (lf 3195229)) (node (lf 88253503491431971867082756) (lf 1564833) (lf 13355938164705535475786) (lf 12214902838))) (node (node (node (lf 7379382255801213173892) (lf 10201464856) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11879686315) (lf 1053955576194228418) (lf 210015244501054)) (node (node (lf 117110136348821) (lf 14630748250) (lf 117110136348821) (lf 117110136348821)) (lf 33538930286613) (lf 8117540287063797563540) (lf 3244337)) (node (lf 14832345237) (lf 11584825526706189451290) (lf 999920078052524192) (lf 3285391)) (node (lf 88858040197222780681601030) (lf 13624713411) (lf 68727060930667) (lf 1089660))) (node (node (node (lf 1433745) (lf 102266661453876) (lf 1433745) (lf 1433745)) (lf 4228243495) (lf 15906480325) (lf 3383707)) (node (node (lf 100615985488019) (lf 1032316) (lf 100615985488019) (lf 100615985488019)) (lf 9002857885867424645268) (lf 119311307448473) (lf 3195197)) (node (lf 12819095703) (lf 68723570860077) (lf 7315677221) (lf 3473785)) (node (lf 1384489) (lf 954875284611965060) (lf 69826572574827) (lf 13422362631)))) (node (node (node (node (lf 1597587) (lf 12080783412) (lf 1597587) (lf 1597587)) (lf 8560081976655523119240) (lf 1477224663142137864) (lf 1657386792661942320)) (node (node (lf 1812111379) (lf 109963645616186) (lf 1812111379) (lf 1812111379)) (lf 97318524526761) (lf 16040714439) (lf 3227925)) (node (lf 50031738740763) (lf 31339772813353) (lf 68725718605901) (lf 3178833)) (node (lf 12013838499) (lf 11732696719070832476190) (lf 1044962122311188646) (lf 1106053))) (node (node (node (lf 581639) (lf 1015825) (lf 581639) (lf 581639)) (lf 837765199746654370) (lf 12175256455500821782594) (lf 25233924152)) (node (node (lf 29138736029715) (lf 13422805064) (lf 29138736029715) (lf 29138736029715)) (lf 12550840499) (lf 6107586627) (lf 3195173)) (node (lf 2214830101) (lf 12416639129) (lf 69825364451359) (lf 3375461)) (node (lf 99517413531813) (lf 1515681) (lf 131407546245323) (lf 1736709))) (node (node (node (lf 630829) (lf 98967321215016) (lf 630829) (lf 630829)) (lf 11879686309) (lf 7315497035) (lf 3195139)) (node (node (lf 1237015) (lf 15436021862) (lf 1237015) (lf 1237015)) (lf 11363446580124630417428) (lf 9003002018649834291348) (lf 3424565)) (node (lf 2080595991) (lf 103916399583387) (lf 811075) (lf 3408241)) (node (lf 100616656707747) (lf 8338874188302428700867) (lf 8389533805) (lf 1105937))) (node (node (node (lf 1695879) (lf 126455917625396) (lf 1695879) (lf 1695879)) (lf 11879702695) (lf 5436465227) (lf 3195149)) (node (lf 819742003734659206) (lf 34638307680279) (lf 51133398278219) (lf 3277119)) (node (lf 1297054836638056464) (lf 11658617006051033448476) (lf 195719646969892) (lf 3219847)) (node (lf 26940786647049) (lf 6912811079) (lf 69826572574799) (lf 14630469639)))) (node (node (node (node (lf 73733) (lf 13422960712) (lf 73733) (lf 73733)) (lf 1400875) (lf 128107132035269) (lf 679987)) (node (node (lf 5570224147) (lf 128655343566906) (lf 5570224147) (lf 5570224147)) (lf 797232803100295312) (lf 62127843418185) (lf 3375385)) (node (lf 102815008792731) (lf 66524279136297) (lf 14832853205) (lf 3359063)) (node (lf 1351717) (lf 12819292335) (lf 15638249672) (lf 1187973))) (node (node (node (lf 1630343) (lf 92369177608216) (lf 1630343) (lf 1630343)) (lf 3020251173) (lf 129206509478091) (lf 68726792364093)) (node (node (lf 10182836931262867980292) (lf 1736816) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12282388643) (lf 14295916691) (lf 3309863)) (node (lf 6241361941) (lf 101716973658265) (lf 14967070879) (lf 3506533)) (node (lf 1368103) (lf 4765294659) (lf 129207851638955) (lf 15435874309))) (node (node (node (lf 1679505) (lf 119858042454056) (lf 1679505) (lf 1679505)) (lf 8707709976289488486564) (lf 7315497029) (lf 3318163)) (node (node (lf 2080579607) (lf 15704457322) (lf 2080579607) (lf 2080579607)) (lf 103916265447589) (lf 6375923735) (lf 3408183)) (node (lf 6375596055) (lf 855787295844221082) (lf 6913024035) (lf 3359091)) (node (lf 127005875314855) (lf 5167980613) (lf 68727060930605) (lf 11274616839))) (node (node (node (lf 927837191354318982) (lf 12080611380) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819226795) (lf 6375989323) (lf 3326221)) (node (lf 10330428900450345598984) (lf 11437233557518980268054) (lf 12765561280206010400794) (lf 3178821)) (node (lf 10805813401) (lf 12685107357) (lf 61029808136231) (lf 3441021)) (node (lf 10920724719606218145800) (lf 127007083520195) (lf 69826438324303) (lf 15704342535))))) (node (node (node (node (node (lf 1204357) (lf 1106040) (lf 1204357) (lf 1204357)) (lf 128104984289447) (lf 1646665) (lf 110621361574202983892762670)) (node (node (lf 663569) (lf 119858981978166) (lf 663569) (lf 663569)) (lf 8781505959783715651750) (lf 14027448519) (lf 3293455)) (node (lf 7969714099905612644488) (lf 105015642742935) (lf 120410684874907) (lf 3211591)) (node (lf 2885984291) (lf 1564735) (lf 128108608643239) (lf 3408255))) (node (node (node (lf 1220741) (lf 15436226662) (lf 1220741) (lf 1220741)) (lf 102815948431523) (lf 128107668906121) (lf 1859795)) (node (node (lf 14161191059) (lf 14228717640) (lf 14161191059) (lf 14161191059)) (lf 3557187603) (lf 14027448521) (lf 3162395)) (node (lf 120407194820755) (lf 66524279021593) (lf 14832804045) (lf 3359067)) (node (lf 3020234789) (lf 12819341497) (lf 61030211084331) (lf 12080021509))) (node (node (node (lf 79791760605864921497911300) (lf 119856968712216) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4094009381) (lf 129206509461699) (lf 69826438225983)) (node (node (lf 99516339658901) (lf 128657491050586) (lf 99516339658901) (lf 99516339658901)) (lf 33538930286643) (lf 121510330671253) (lf 3309867)) (node (lf 14832345243) (lf 34638576115739) (lf 1827033) (lf 3359083)) (node (lf 56628540153895) (lf 5570650179) (lf 1071985919098699946) (lf 983045))) (node (node (node (lf 253959) (lf 11275305000) (lf 253959) (lf 253959)) (lf 7449485359) (lf 14027432133) (lf 3482023)) (node (node (lf 87421443301523) (lf 1032304) (lf 87421443301523) (lf 87421443301523)) (lf 9002857885867424759956) (lf 1540282755110715414) (lf 3440955)) (node (lf 10671579287) (lf 33539064504365) (lf 15772442819) (lf 3408249)) (node (lf 6715398561535624495238) (lf 918844288368394372) (lf 15906472108) (lf 12214919222)))) (node (node (node (node (lf 1335431) (lf 10201735192) (lf 1335431) (lf 1335431)) (lf 128104984289417) (lf 12101424440460528091144) (lf 131407076245678)) (node (node (lf 1712273) (lf 12214796342) (lf 1712273) (lf 1712273)) (lf 11215841098488869093392) (lf 14966972619) (lf 3490067)) (node (lf 7969822190145161560200) (lf 855785096552431766) (lf 990912328639266970) (lf 3195211)) (node (lf 6644097059) (lf 69823216672815) (lf 131407143297191) (lf 57349))) (node (node (node (lf 73735) (lf 1187952) (lf 73735) (lf 73735)) (lf 129204361715875) (lf 8560262142083443753096) (lf 16443416757)) (node (node (lf 14161240211) (lf 13422690376) (lf 14161240211) (lf 14161240211)) (lf 3959840803) (lf 745555) (lf 3211553)) (node (lf 981871590655615122) (lf 101717107974313) (lf 8523604059) (lf 3277149)) (node (lf 95119098552483) (lf 1548473) (lf 13355938164705535475754) (lf 12482723845))) (node (node (node (lf 7379454313395251101828) (lf 10201530392) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11611234469) (lf 1679437) (lf 1720444884026638398)) (node (node (lf 6641530511650192507012) (lf 14630764634) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 33538661720085) (lf 9003002018649834406036) (lf 3309873)) (node (lf 14832607389) (lf 11584834533905444192282) (lf 1859683) (lf 3309935)) (node (lf 88859811084653856798556166) (lf 15235326147) (lf 62129722712141) (lf 1032197))) (node (node (node (lf 1695889) (lf 109963242962996) (lf 1695889) (lf 1695889)) (lf 7449468967) (lf 15906611405) (lf 3178761)) (node (lf 711652314142883974) (lf 1499191) (lf 14564270233) (lf 3277117)) (node (lf 14966579351) (lf 68723570860061) (lf 7315431461) (lf 3506553)) (node (lf 26940786663461) (lf 1630279) (lf 69826572574823) (lf 13422878792)))) (node (node (node (node (lf 1597603) (lf 12215001142) (lf 1597603) (lf 1597603)) (lf 8560118005452542083208) (lf 114912455614661) (lf 1657386792527724592)) (node (node (lf 3422724115) (lf 14228602938) (lf 3422724115) (lf 3422724115)) (lf 11879702701) (lf 16040845519) (lf 3277077)) (node (lf 50031738707987) (lf 31339772813337) (lf 68725718605853) (lf 3211601)) (node (lf 11476983971) (lf 12819325111) (lf 1071984270166769830) (lf 139269))) (node (node (node (lf 1122439) (lf 1187964) (lf 1122439) (lf 1122439)) (lf 1053937981860438178) (lf 12175328513094859710530) (lf 25233924152)) (node (node (lf 29139004465171) (lf 14631469146) (lf 29139004465171) (lf 29139004465171)) (lf 12148170915) (lf 6107586579) (lf 3162407)) (node (lf 4093911069) (lf 101717107875993) (lf 8523604047) (lf 3391845)) (node (lf 774711505958748292) (lf 1450145) (lf 131407546245291) (lf 1736837))) (node (node (node (lf 9887797121271134814212) (lf 100066832859176) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12684992677) (lf 5436448837) (lf 3219847)) (node (node (lf 30238247673875) (lf 15436054630) (lf 30238247673875) (lf 30238247673875)) (lf 11363464594523139899412) (lf 6376022087) (lf 3506485)) (node (lf 4228112411) (lf 105015911211163) (lf 811043) (lf 3441009)) (node (lf 127004935774371) (lf 1613893) (lf 7584194637) (lf 1187975))) (node (node (node (lf 1433759) (lf 128654940913716) (lf 1433759) (lf 1433759)) (lf 12819243183) (lf 5436465223) (lf 3244301)) (node (lf 1253401) (lf 34638307581975) (lf 51133398278171) (lf 3309887)) (node (lf 10805829785) (lf 11658900734477227884572) (lf 1603340847549022244) (lf 3375485)) (node (lf 89462576903014139050622984) (lf 6912794691) (lf 69826572574767) (lf 14630838362)))) (node (node (node (node (lf 172037) (lf 1736721) (lf 172037) (lf 172037)) (lf 10994520702001000833058) (lf 114912455598217) (lf 203416228479026)) (node (node (lf 82814444134824463330082835) (lf 12483166266) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1466419) (lf 12396576851988690042896) (lf 3408153)) (node (lf 120407194837147) (lf 66524279136281) (lf 14832853197) (lf 3408215)) (node (lf 29139809902627) (lf 12819292319) (lf 15638249640) (lf 10200743941))) (node (node (node (lf 1122313) (lf 98966247473176) (lf 1122313) (lf 1122313)) (lf 7315234859) (lf 120410282221763) (lf 208915598770268)) (node (node (lf 99516071190675) (lf 1736824) (lf 99516071190675) (lf 99516071190675)) (lf 12282388627) (lf 14698569923) (lf 3408169)) (node (lf 6241624093) (lf 12416524441) (lf 122610177917086) (lf 3359079)) (node (lf 30239321546787) (lf 5033730115) (lf 1071986469458690250) (lf 15436128358))) (node (node (node (lf 1417373) (lf 126455112319016) (lf 1417373) (lf 1417373)) (lf 1433647) (lf 7315628109) (lf 3326211)) (node (node (lf 3691192343) (lf 15704490090) (lf 3691192343) (lf 3691192343)) (lf 103916265447573) (lf 188022797254726) (lf 3424567)) (node (lf 6375858207) (lf 855787295844155546) (lf 7181459523) (lf 3391859)) (node (lf 100617059360931) (lf 11953832472922519257092) (lf 8389501005) (lf 11275395112))) (node (node (node (lf 1187857) (lf 12080627764) (lf 1187857) (lf 1187857)) (lf 16040452267) (lf 6375989319) (lf 3162383)) (node (lf 10330428900450345582600) (lf 11437260579666835849238) (lf 12765570287405265141786) (lf 3195205)) (node (lf 1319069) (lf 103916399665325) (lf 1612349146651181126) (lf 3473789)) (node (lf 10920724719606218129416) (lf 127007486189767) (lf 69826438324271) (lf 15704580202))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x432477c1dd0b29 0xf342df48f1866e 0x1e143b248f3879e 0x23d630f86350eba) (w 0x18fc47bc6650ef9 0x23ee340806891f3 0x1dd434048fd8cae 0x23fe00280690caa)) (q (w 0x192a480c1c90396 0x18a447749038712 0xad41bc835c91df 0x241e3b98714920b) (w 0x242633687650c65 0x1b6a483c9070cfd 0x24363b2890b8f0a 0x1944487c7730ce5))) (q (q (w 0x1712488c00500ae 0x12489c5670896 0x17ac2c049158ca2 0x246632b8674922f) (w 0x2476340891b80ae 0x66a357c7750d5d 0x1194032491f8502 0x24862e085c704b6)) (q (w 0x248e26084bf0031 0xbea492c5610c59 0x199c39d492781be 0x24a61cd835c8e77) (w 0xb52495c12b0a15 0x1d6c3a2492d8166 0x38c0708900925f 0x24c63bd87669203)))) (q (q (q (w 0x94c03249338e6e 0xa1403e493588ca 0x1d1e3c28746926f 0x17442d649398eee) (w 0x172c2d7493b8aa6 0x8cc2e3493d8aa6 0x24de24a8936927f 0x1bf638687730df9)) (q (w 0x195c32a85550009 0x250e06284ce9283 0x25162ed85dd00ad 0x1cfa4a3c5510ae5) (w 0xdac16849498f0a 0x24c4369494b8546 0x1dac3c449318c72 0x18ea4a7c721129b))) (q (q (w 0x1b0433389518eda 0x8400f82d492a7 0x1d9431d49558546 0x187a4acc66d12af) (w 0x19b4371495b853e 0x1aea4aec3490dc7 0xaf400c495f8ec6 0x1d6c3b64961857e)) (q (w 0x15442ba49638e16 0x1da43b5875692cb 0x25a6499863892cf 0x1e0a4b5c9490ec9) (w 0x25be3b2896d8f0a 0x25c62f7863b0c96 0x25ce159832f0619 0x1b624bac96f0c6d))))) (q (q (q (q (w 0x180c034466b8cd6 0x25de28e850a8db3 0x25da4bcc93105a1 0x120c36c497b8972) (w 0x19b43c1864d0c96 0x1e5c3c786370eca 0x254e4a981fa8db3 0x1e8c4bec021003a)) (q (w 0xacc196830a92ff 0x260e296864c9303 0x1d9c4c2c77b0ef1 0x262631d8643130f) (w 0x25fa4c5c3e30995 0x199c360497f865e 0x1db44978580931b 0x19b43a98612931f))) (q (q (w 0xaec18549918f06 0x7de0fb87a29327 0x265633687830c99 0x19224cbc5f50c91) (w 0x251a4ccc4df0902 0x1dd4354499b8baa 0x267615a835c8d53 0x267e32684830c95)) (q (w 0x1da2353c7730d4d 0xf9426549a18cca 0x25364a6864a9347 0x1dbc4d2c7330d45) (w 0x26a63bd8736934f 0x1b4a4bac9750c91 0x11ec32449ab8ef6 0x26be140807c935b)))) (q (q (q (w 0x25ca34fc9ab0d3d 0x24243c149b183ba 0x164a4dac64b1367 0xe5c4c949b783ba) (w 0x15442f785809327 0x26ee2a885829373 0x17bc4dec5510afd 0x270647b86d4937f)) (q (w 0x2596011802112c9 0x18cc3b386630e6e 0x1cd42ba49c38f7a 0x1cd24e2c7830cda) (w 0x180432449c792da 0x19b439f89ba9393 0x175431f495792ae 0x27364b287bc9397))) (q (q (w 0x198603486610d11 0x1a2615a837905c9 0xc4418581bd12fd 0x1b6615986d9070e) (w 0x270a4bfc4791359 0x6f44be49ad83ba 0xe5c19983110f46 0xb543d7829f1326)) (q (w 0x1754320495592aa 0x270e1fa857e92fb 0x7740fb49cf8ab2 0x1b6403487bd04ce) (w 0x5d435686530cfe 0x193432581bd0a6e 0x26041968387061a 0x8400e878f0566)))))) (q (q (q (q (q (w 0x19b43c180510f2e 0x1db433386c10eca 0x25543d340518c6e 0x1b4c35180ff00a2) (w 0x1d9c3b786630cd2 0x8400f801d0c6e 0x7de357872c80a3 0x1f3a333c7750dd9)) (q (w 0x1f1c06e80d500a2 0x1bd2028c0df0f56 0xe4c357c6850e9a 0x26b44b946c180d2) (w 0xc9c19287a30f4e 0x1f1c06f87ab00a2 0x252439a405181aa 0x1bb63c2871c8db3))) (q (q (w 0x1afa37ac76b0e41 0x25b43bb46bf8ef6 0xc323cbc63f0e43 0x6f42cc4949837a) (w 0x25ce0c0810c92ab 0x18ca385c75b0e15 0x26cc32649ad9342 0x274e3b3863293a3)) (q (w 0xa6c10d49d58cc6 0x2766499863293af 0x276e06584eb0211 0x164235fc6bf0da5) (w 0xcfc4b949dd87fe 0x277e02080fe92e7 0xc224f0c46b07d5 0x1e0c48149e38666)))) (q (q (q (w 0x142a4f2c7770cda 0x11841f549e78972 0x1dcc38649e9879a 0x1a1c398874e8e1b) (w 0x1de24f5c0690c0a 0x27be31f89ed93aa 0x23e439c49f18b9a 0x174431f49f38ae2)) (q (w 0x27de1fa84de93eb 0x1248ac6531229 0xb24328861f0966 0x19cc40a86530346) (w 0x4fc41080570c5e 0x19041ee83db048e 0x17442b885730c7e 0x1f4c3cc807f0aa6))) (q (q (w 0x19b43ae882b106e 0x198c3bc87370eca 0x27e641986330ece 0x2082135c26b043d) (w 0x27e64fc881d09d2 0x205a47ec8fd0ce9 0x1da24fdc21903ba 0xc9431b48f991f2)) (q (w 0x27fe19f881093fb 0x2052339c67300ad 0x242439f4a018672 0x280e05c82d29213) (w 0x98c03f86cb051d 0x195c37f83de940b 0xef422b8409140a 0x16042bf86110c26))))) (q (q (q (q (w 0x19b4332873f0eae 0x1e6431987650ed2 0x1d5c309824103da 0x20cc31987690cca) (w 0x172c2f587370ae2 0x195e4158553105e 0x280205ec6930179 0x203c06f82fd0542)) (q (w 0x1a4e410831309d6 0xefc2d6826b0b65 0x194c32886c3000a 0xaa415681ad0d66) (w 0x6f434941898312 0x23404482150436 0x197435e4215833a 0x14136865b039e))) (q (q (w 0x1e6430e84b305f6 0x243c35b426b8fa6 0x99c09a81cf00ae 0x184407d80fd0482) (w 0x138c204840b0c2e 0x1e6403f818504d6 0x185a135c0df0fa6 0x138c0c484090482)) (q (w 0x9ac17e861d0542 0x13ac407831f01be 0x20741ee83db1042 0x1f4c3cc82150b36) (w 0x209c0f687490aa6 0x19b438e86db0ade 0x1da433287570eca 0x18cc3b786690d46)))) (q (q (q (w 0x85648e80688313 0x842135c7750ca9 0x62440b81dd0666 0x20ac0468089105e) (w 0x62632b8827033a 0x154c2b7c5cb0ae1 0x20ac39b882f0b67 0x253436f41898312)) (q (w 0x624419465585f2 0x195e154861e8313 0x20dc32ec5d10c81 0x1b6c3c2869c8ccb) (w 0x1a7619688168d27 0x243e28983d709a5 0x3d2332c6651055 0xba408282b90566))) (q (q (w 0x22403587d70196 0x1de4332491d8116 0x7c407d466586ca 0x2cc40b80df05fa) (w 0xb94176829f0566 0x19a436d86a30cca 0x18e43b2876f0cda 0x27e448e880f064e)) (q (w 0x20440d48815033a 0x199641088330312 0x3ec02084e91039 0x12c448a491d8626) (w 0xf6c1f88410929b 0x28161ee85709403 0x2cc48e80df0d39 0x1a8c41081a9102a))))))) (q (q (q (q (q (q (w 0xc4c31c876f0cd2 0x20cc0c488110cca 0x194c09a80bc8d3b 0x24740f8865101fa) (w 0x12cc06f82fd000a 0xacc4ad88170962 0x1e6434e82eb053e 0x20ac2a989f90fa6)) (q (w 0x20540d0875f033a 0x19b436d88210352 0x1dbc33486a30eca 0x204433283130c72) (w 0x203a05ec8330312 0x6a440a80bd0676 0x2f60c488110cca 0x15c432284ad121d))) (q (q (w 0x20dc40d85d10cae 0xb7c1968379102e 0x208433280bd06ca 0x62440881a9102a) (w 0x27e439b875f0ef2 0x18ea05ec82b0aa6 0x17e42c04189864e 0x2f64ea80bc83e3)) (q (w 0x184a16fc8f70e71 0x2f4419464583de 0x19462fc857e817b 0x19b4329c7350ae5) (w 0x154c2b946578f06 0x198c39b85728ccb 0x1662334c6370ece 0x27642b9469d83c6)))) (q (q (q (w 0xc4c18f89fa91ef 0x1932487c08d0112 0x17b4324491d870e 0x35438e84e092b7) (w 0x13824eac10d0cda 0x1bb43b249f981be 0x281e0d482d493f7 0x203a504c3650c85)) (q (w 0x542b54a0b821a 0x1d7430f456b8026 0x1dac3a1475d8cda 0x1b7e3b586de941b) (w 0x15c2507c1c70b01 0x26cc3244a118b92 0x15ae2b5862c9427 0x24fa50ac2bb06b5))) (q (q (w 0x17bc509493f8ad2 0x286647c8634942f 0x18fc50dc7210c91 0x287e065810e943b) (w 0x1e0c510c7850ea5 0x23e2512c6111447 0x289e31a88f98baa 0x198e33187790c7d)) (q (w 0x1cfc33687770c7d 0x28a61b586428cdb 0x27e2515c5d50c25 0x6a44084a2d895e) (w 0x28c62ea8570945f 0x243e193890f1021 0x1a247cc8f90c65 0xbdc2c24a338d06))))) (q (q (q (q (w 0x28d62e5866485ef 0x1d6251bc3f51379 0x17a43254a398eb6 0x28f62f485be9477) (w 0x20bc41b851311f1 0x25bc3244a3f9066 0x25664ac873e9483 0xd72517ca2f05a9)) (q (w 0xcfc1dc4a438152 0x1e743eb8960948b 0x291e056812c92c3 0x20aa524c06b00b2) (w 0x17bc2f688270ac2 0x29362de83629497 0xb9a527c5d50c21 0x1dac3844a51818a))) (q (q (w 0x19b44df47098efa 0x1dac350466d8baa 0x1ccc3c686488d43 0x1dac39c47238e46) (w 0x137626e84128f1b 0x198e30886630ea9 0xb42529c5511461 0x1d3434d4a558546)) (q (w 0x295e03480e50d0a 0x2966013802b09a5 0x1b662bf86d90ae1 0x19fa52dc3cd0899) (w 0x154c4684a5d8ee6 0xa844404a5f8aa2 0xec4d74a618546 0x298e3af861e935f)))) (q (q (q (w 0x29961cf80eb0615 0xba4172814b01a1 0xebc1d4830894cf 0x11de23b84de8753) (w 0x1932534ca251205 0x1392535c3910a72 0xfd4536c63313f6 0xaa41c4834a94df)) (q (w 0x29ce0ee830894e3 0x15cc2bc855507bd 0x2be057856a94eb 0x15ae2f180630bc9) (w 0xc6443883790771 0x51449045e38626 0x1d522f2c36306b6 0x184c490c641130a))) (q (q (w 0x29e62a8858094ef 0x18cc3b6875b0e8a 0x22e415d8309037a 0xccc15d830903ba) (w 0x22e42f788bc94f7 0xccc1848a7b03ba 0x18642714a7b8576 0x29ee53d88c294fb)) (q (w 0x29fe1bc837d01a5 0x230239fca210e7d 0x1902510c36512fa 0x29ec45f4a8186ca) (w 0x29f653e857e94f7 0x1240c084ef0219 0x115c1de83de9507 0x1d642b889bf0c22)))))) (q (q (q (q (q (w 0x1dac3ad87390e86 0x17bc2a887890f16 0xa240de8210950b 0x15cc3098581033a) (w 0x1d6c39b87590e8a 0x15443b3876d0ef6 0x290e1618a42950f 0xec4168819d0425)) (q (w 0x24b40874a8986ca 0x86410b83b7033a 0x1b4c36d82fd037a 0x1d9c3b2877b0f0a) (w 0x24b618c86350542 0x1d8c30a86cd051d 0xf7c21487010932 0x6742ba83d7077a))) (q (q (w 0x6f40e583ef0422 0x1d643a289b9137e 0x1d6c2eb85d90e6e 0x1d9c3b68a870ef6) (w 0x17bc2a8840703da 0x1b3615a835a8397 0x1a2545c23306b5 0x17e43244907920e)) (q (w 0x1a43578394951b 0x1532357c5f10be6 0xe3c4834a8f8952 0x192c4bf849f02be) (w 0x230c40f87f10c92 0x15262a483b89523 0x13bc2f181cb0c69 0x207c3da80490302)))) (q (q (q (w 0x166c45c8a7b110a 0x15320e5c8bf117a 0x2a1c2898425084e 0x5bc0b18633144e) (w 0x175442280f3063e 0x1fcc2f788c10396 0x166c45c8a7b110a 0x72e46188bf117a)) (q (w 0x18cc54385d51181 0x109646188bf0bde 0x22e445e81cb041e 0xc6417e41cb8b36) (w 0x2a1e127835a884f 0x43c1dc80a114fd 0x29fe02484ef0302 0x2a4e3bd87790c81))) (q (q (w 0x18cc1dc876706ca 0x175453f80f302c6 0x1fcc53d88c10f6e 0x24b2079c8bd117e) (w 0x35444288bf09de 0x21c407880490396 0x290c07a8167120a 0x3cc1d887f314f6)) (q (w 0x3ce390864081e3 0x211406f831f01f9 0x10940e5c03f0092 0x166c45c83b902e6) (w 0x1dbc39986a3117a 0x29ec44288bf0c66 0x1d9c3bd87791442 0x109645f88bd0c66))))) (q (q (q (q (w 0xfea390c94f13f1 0x1dcc29b83bd0e0a 0x19bc2ba84e109c6 0xbf4023861b0c3a) (w 0x211406f831f01fa 0x1ed43f889b91506 0x5cc20381ed103e 0x1d143b3877b0e6e)) (q (w 0x1c7436d876d0eb6 0x1ccc35187650f0a 0x22f40de86330ede 0x86c10c819d1186) (w 0x1dbc39986a30396 0xee40b988bf0c66 0x10940788a7b110a 0x12406f8844808f))) (q (q (w 0x6740de821b05fa 0x1b4c36d82d11512 0x1d9c3b2877b0f0a 0xa8445f85e30c66) (w 0xd941bc83b310e2 0x29ec4428425008e 0x72e2cb88b8808f 0x2a0a212c3ef0b21)) (q (w 0x17dc48340f181e2 0x29ac22c897f093e 0x175451386170c26 0x211418f88c31182) (w 0x1dac3ac878901e2 0x18cc3b687690eb6 0x101c40f87f1117e 0x22f41448a7b110a)))) (q (q (q (w 0x65c1ad4047808e 0x11ec30b40f18332 0x11ee0c981b88333 0x73a37fc7750dfd) (w 0x1a0c15587630d76 0x191c03482ff05f6 0x8c41ad46838a72 0x290426b861e8d77)) (q (w 0x154446189bf0bde 0xa842cd88b9117a 0x1d143b3877b0ebe 0x21c431a876d0eb6) (w 0x22fc53d88850672 0xbe2382c0470626 0x2a423a2c26504c6 0x17543088a2708b2))) (q (q (w 0x1c023afc8bf1182 0x15f40e5492d8ec6 0x230c32384e507de 0x72e0de80df0bd2) (w 0x15f602b89190d95 0x1d7c45e4919851e 0x37c17e82fb0396 0xcfc42284070e0a)) (q (w 0x1db43ad87590542 0x1b6c3b4876b0f12 0x18d43b287850e3a 0x29ec442833910e2) (w 0x11e0238313117e 0x18420e5c26b0009 0x10244df426b9242 0x1dac39c87430ae2)))))))) (q (q (q (q (q (q (q (w 0x1d7e4c2871e8e0b 0x184c3208371051d 0x28862e686409243 0x290e3bd877912f9) (w 0x15c253fc9ad0ead 0x1394270840b0c32 0x37c18f80fd0d06 0x14bc25784de8817)) (q (w 0x12741f785191507 0xa2410386170b32 0x102c42281810772 0x18fc1b2813f02ea) (w 0x175439686b10c82 0x1a142b087750e9a 0x22e403488bb0d02 0x17dc2f785f50bda))) (q (q (w 0x7b440f87f10bd2 0x1d9c3bd87790e6e 0x1b6c3b6875b0eb2 0x1a8c3b287850e3a) (w 0x1e24535876f0e66 0x2a2631987690ed6 0x19043098243051d 0x19fc3b986c90baa)) (q (w 0x19241c7853700d2 0x29ac544867f8c96 0x1dac3bc87590f12 0x1db43b4877b0eb6) (w 0x207c3f886330ece 0x221402388a703da 0x2a2646188bf14f6 0x19ee02b87310cf5)))) (q (q (q (w 0xdcc1b8849d0af9 0x15f632086111242 0x26e2490ca891181 0x18d4178c64b05e2) (w 0x1e143a187690f06 0x1d0e3ab87530ed6 0x6f44fc861d05f9 0x37c18f82190d06)) (q (w 0x20843db8845009a 0x7b43f9881f0fe2 0x1e0e09e82d28d07 0x190c43889450542) (w 0x178c1b283790c82 0x1ed434181810772 0x1d9c3bd86d30ef2 0x1d943c2871d0db6))) (q (q (w 0x1a043ba86750bde 0x1dac3c48a6b00d2 0x22fc02386330ed2 0x1fc42fb8a7b110a) (w 0x15e22f1c81f0bea 0x12bc12384df0812 0x127428c80570a5e 0x190430b863f027e)) (q (w 0xa242ea881f0f6a 0x1dd433a872d0bc6 0x230453580690d02 0x207c3f885f70bea) (w 0x1de439b88c31242 0x1d6c3ac87670ef6 0x1da43b587890eda 0x18cc3b287850e3a))))) (q (q (q (q (w 0x221445f8047114e 0x29ac33f45e394f6 0x1d643c485e31182 0x1dec3ad876b0ef2) (w 0x18cc3b3876d0ed2 0x7b440f87f11186 0x178e53d8885117e 0x19d605c837305a5)) (q (w 0x102a33fc5610b31 0x1d3435885d502ea 0x17bc2fa80690d0a 0xe3c0f6881f0fe2) (w 0x23f44a2440b8722 0x102c324857d0a6e 0xe3c1c888c10cea 0x1a8c46180df05f6))) (q (q (w 0x1d643c486db0e3a 0x1ccc39b87790da6 0x1dec3ad876b0f0a 0x1db43b487650ede) (w 0x21c415089fd0ece 0xc4c19f8339108a 0x207c3da87f10bc6 0x22fc02388a703da)) (q (w 0xbe2023ca7b110a 0x190a205c27104de 0x11c45e457d86e6 0x178e1fa8a7c808f) (w 0x190a340ca5d00d1 0x8ac1ad4683827a 0x1b4e0b5835c8d47 0x1d2236dca930ecd)))) (q (q (q (w 0x14bc45b471d8ef6 0x1b563b586d48e6f 0x1d263b2896d12b5 0x15323acc049021d) (w 0x1b6c31b48fd8a5a 0x1d2e3ad874a8db7 0x127a3adc317124d 0x1c642b8863f08b6)) (q (w 0x1dec3b187390ef2 0x1e243c387010ed6 0x192c3a18611150a 0xe1c40f87b50baa) (w 0xe641cd807d08e6 0xe5c44287f31042 0x22f42f78551117e 0x101c46080471186))) (q (q (w 0x1c1430847019172 0x175432587430f12 0x17bc38088a71182 0x22144618387117a) (w 0x154445f8047072e 0x143445b47019172 0x1c6649185088e0b 0x11242b086090b7d)) (q (w 0x1d0e22c86108e73 0x14bc45b84490e31 0x1fcc3db859903ae 0x1c1238cc52d0ac2) (w 0x12342e383570a5e 0x1934289852d0e32 0xe1c3be87890c7e 0x20841cc839b00fa)))))) (q (q (q (q (q (w 0x11c46188c10fe6 0x1da43b587010ac2 0x17a42f688bb0c66 0x230c45f88c10baa) (w 0x22fc4618387136a 0x1932023c8bd008e 0x1dac3c487018a5e 0x11242e247058ed2)) (q (w 0x1da622485088e33 0x29ca3bcc0490219 0xac4f449218576 0x25162308a5a9247) (w 0x6e20dbc029036d 0xac1f641b98052 0xf9e01583e687db 0x7a21f5c02b07d5))) (q (q (w 0xec0f541e98076 0x6ee01481ba83d7 0x79a07ac03901e9 0xe407741e78076) (w 0x24de01e893681df 0x12a026c0370099 0x23414e404b806e 0x34e01380d2853b)) (q (w 0x33a068c02701a1 0x23c25540cf804e 0xde01b804e8957 0x100a027c02b07d1) (w 0xf420243e9807a 0x101601589e08807 0x128223dc24f08f5 0x7402144a1810e)))) (q (q (q (w 0x11600e80448087 0xf7a24fc087093d 0xd41fd43df8046 0x74601981d087f7) (w 0x73a0e6c0330399 0xc407241cf8066 0x6b601081ac81cb 0x2ea147c085051d)) (q (w 0x20c0ba40bb803e 0x5d604282928107 0x2992148c0850521 0x17ac4e74293866a) (w 0x2be05680ae8bd7 0x1b62480c0311201 0x17bc35746d98aa2 0x196632c80048d5f))) (q (q (w 0x1232dc65b0009 0x19e402b40058cbe 0x19de33b80568cbf 0x1a202bc67d00ad) (w 0x1a1c03446798d0a 0x19f6346809e80d3 0x27a342c68f013d 0x1a2c04f46878d22)) (q (w 0x187e3b0861e813f 0x1a92342c7330d09 0x1bec374468b8df6 0x1a1e37d86868d1b) (w 0x1b92347c7850e4d 0x1dec39446918ef6 0x27e3bd809e8d4b 0x187a372c77b14c5))))) (q (q (q (q (w 0x1dcc35b461f8ed6 0x1b0e3b986c28d6f 0x1ad2374c7730de5 0x1dd436246b58eea) (w 0x1bce3ba870e8d8b 0x19c237dc7750e59 0x1d8c34a46718ec6 0x1a663b186988d2b)) (q (w 0x197a32cc7630cb1 0x1d3433c465f8e9a 0x1c3e39887108cf3 0x1a232dc7310cb5) (w 0x1be400240698e62 0x15e37c8056800b 0x6201cc0390031 0x1e4400c407580ea))) (q (q (w 0xb601680188df3 0x6201dc03b0031 0x1c400c403d807a 0x1ce039801880e3) (w 0x62388c7d50031 0x1fdc00c47278fae 0x1cb63f580188e53 0x62398c7df0031)) (q (w 0x1f6c00c47338ff6 0x1d863f180188e9b 0x623b1c7ef0031 0x203400c476b8ffe) (w 0x1dd640380188ee7 0x623bdc80b0031 0x1fcc00c47858fce 0x6640180188f23)))) (q (q (q (w 0x1f2006c00d00f9 0x4403e400f801e 0x1f63ca807c8023 0x112021c02f0085) (w 0x2040214045805e 0x11604080448087 0x12a026c0250099 0x9401b404b804a)) (q (w 0x206014847a806f 0xb223dc01b0df1 0x1e6c388402d8f26 0x1c463ce87268df3) (w 0x1ca203ec79d00f9 0x1ec439647278f76 0x1cb63d287308e53 0x1d32398c7bf0e65))) (q (q (w 0x1ea43b047338f42 0x1d863d987628e9b 0x1dca3b1c7c10ed5 0x1f243ba476b8fa2) (w 0x1dd63e6877a8ee7 0x1e423bdc7ad0f09 0x1f1400c47858f6e 0x1e460d389468033)) (q (w 0x1e562df82530b8d 0x6da3cec44b07a9 0x1eee17482e704ae 0x179a3dfc1a91295) (w 0xbf23e0c5bf0f2a 0xec2cc47cd89b6 0x18409647d5807a 0x1efc4e086408faf))))))) (q (q (q (q (q (q (w 0x1f023dfc36b0baa 0x4223edc3cd07c6 0x12f431647df8196 0x37c44347e38572) (w 0x1efc43d47e7908e 0xda3f5c8651142 0xadc0db40378112 0x10a23f7c2e705da)) (q (w 0xf9421447f387c2 0x1fee0b780ee8fef 0x1ffe25d85670c59 0x200e2b482b70c59) (w 0x201e014802705d1 0x236a405c3890c99 0x15c2406c5d50ba2 0x17442b849c18aa6))) (q (q (w 0x23824f0ca5f139f 0x5ac09649e99382 0x22344ad888a93fb 0x17444704a5b9016) (w 0x7c24f4c9e914bb 0x124c20141f18ab2 0x124c24783d494c7 0x171c3ca823494cb)) (q (w 0x29f603d848f14f7 0x66a542c1e10b31 0x7fa544c27f0506 0x222a548c3270082) (w 0xc7441e4a938ba2 0xc9c4204a95863e 0x139254aca9510ae 0xe141734a9781be)))) (q (q (q (w 0x197254cc62f019a 0x8cc2f24987930e 0x2a7611285c29537 0x215a54fc2a905f1) (w 0x21aa550c8550632 0x2a86550831d0646 0x23ea551c4af09c1 0x15443724aa58d52)) (q (w 0x154445c4aa78ece 0x2aae37287869553 0x2a9408c4aad9016 0x340078726954b) (w 0x13fa411c8230022 0x45c4884aaf8136 0x2ace19186349563 0x85255ac6290615))) (q (q (w 0x185255bc38d0716 0x12541f44ab98516 0x2af61c482fa9577 0x2afe21b870d0ce5) (w 0x742560c1c703e1 0x7460ff81fd030a 0xd9e1b381a505a1 0x23fa561c5f912e9)) (q (w 0x1932562c1c50382 0x25bc4054ac7871a 0x12dc32c496f8c6a 0xd9e1518366896f) (w 0x17b44814ac98646 0x2b362ae88fe9597 0x15e2567c48f1289 0x1d9c4d48ad18352))))) (q (q (q (q (w 0x6a44988a5495a7 0x105256bc36515ab 0x3401d44158082 0x15842e04ad98022) (w 0x99c13781f895b7 0x2b7e2a988dc95bb 0x194a570c5ed11b9 0x65c11a46538eba)) (q (w 0x25062ab894095c7 0x21e2572c48109bd 0x2ba643b8ae78bda 0x2bae43c85ef10e9) (w 0xd32576c55310ed 0x14dc4cc4aef8442 0x16ae2d582209333 0x1b42578c32315a9))) (q (q (w 0x1b461b3823f12ba 0x197c04a86ab0235 0x2576151836705a6 0x3ea579c18b0699) (w 0x7600f801d00a2 0x190257ac1a905ad 0x2740724af785be 0x1b4204ec4e509be)) (q (w 0x18dc40240e58546 0x2be600787728da3 0x7fa57dc00f0e59 0x6941b382450d7e) (w 0x146432f872e834b 0x19d434f80fe8d7f 0x69435f8139027a 0xdac514864108be)))) (q (q (q (w 0x1b5437341a58546 0x4cc09e834b05a6 0x190422f80e50d7e 0x396151836b1452) (w 0x7f234fc15712b9 0x26c08d41fd84ca 0x13cc326409b82aa 0x1d94348896d0696)) (q (w 0x3c3a6411b8ece 0x55640a800d0022 0xdb44aec5e10c81 0x2bfe319887a95fb) (w 0x104a55ec2a91579 0x23ea240c97f0902 0x2ae2580c38d0716 0x8fc1a44ab98bee))) (q (q (w 0x281a11fc36d0c82 0x280a581c7671356 0x7ea501c2a306d2 0xd3a0c5c2210316) (w 0x117c48d4b058442 0x2c1e3238b010c22 0x1e0a584c9410dc9 0x116448d436986d2)) (q (w 0x2aca583cb01160e 0xa8c1b44b039606 0x50c05180ce86d3 0x1b941e284de819f) (w 0xf1606c81cb0962 0xbc01981a903f5 0x2c360b5850e9617 0x2c3e27d845309fd)))))) (q (q (q (q (q (w 0x1842588c11309f5 0x249a2e7c49d0b9e 0x2acc4744b138712 0x2c564d988be9567) (w 0x142258bc1cb1601 0x10641f34b0d961a 0x27f42874b198796 0x280c1b3891a9637)) (q (w 0xdac4be4b1d8642 0xd340cf8220963f 0x2c8e0598af49643 0x19ec4148adb1049) (w 0x17a42fb82210d8e 0x8416b4829843a 0x17743094adb803e 0x12c426f4b25851a))) (q (q (w 0x252c34f8b20964f 0x290e52187868d3f 0x1a7a590c28f0c2d 0x19ec363836b0546) (w 0x2ca6521864c8d3f 0x2c9a595c55111b1 0xdac5784b2d87e2 0x142c06784d295e3)) (q (w 0x246c0d38a74965f 0x11841f34b318dfe 0x160259ac3cd1667 0x251a2aec55d0382) (w 0x19164dc85d50c8a 0xdb459bc5dd0c81 0x2cee49686769673 0xb542b980b51281)))) (q (q (q (w 0x2c7459ec1a90bae 0x20d440482a3167f 0x26ac4d483230f96 0xa2456b83b89683) (w 0x1140c0833503a2 0x257c4c68b4110a2 0x28cc3b3876d0ce2 0x17bc2fa86351602)) (q (w 0x23a447288910646 0xe1c2038809106a 0x19241c58389071a 0x1e244d08ab283a3) (w 0x19320e8c1d115af 0x2ada0e8c1d115ae 0xa8c29b8b01167a 0x2b243e588351012))) (q (q (w 0x26ac4d483231406 0xd9414483b895af 0x126456a8b3d8c2a 0x2334460851d0a9a) (w 0xe1c191852d0a5e 0xcd427781810c8e 0x2b5c1c4889110a2 0x2cfc47d4ad59472)) (q (w 0x20d440482a30a72 0xd3a56bc3230f96 0x279c08881a90316 0x1b1402288c10a3a) (w 0x28cc47d88cd0ce2 0x101c15185390a5e 0xc8c41a88090a5a 0x17b42fb8ad71592))))) (q (q (q (q (w 0x25b456a899f0c96 0x26a44d58691131a 0x2acc3b3876d0eca 0x62e0e888e911ca) (w 0x67c372818f03f5 0x3f420983c509b6 0x280c58e8083093a 0x26ac19182a30082)) (q (w 0xfbc2d1859083a3 0x1a6c46f8561013a 0xe2c404838d0cf2 0x1ac40e888d7106a) (w 0x17bc2fa867911f6 0x256c1c6838b0bd2 0x2024326880b0c92 0x239447487cb106a))) (q (q (w 0x1c2c4c687671166 0x1d944b686ed0eda 0x746559876f134a 0x1274308845d0829) (w 0x3f21e2c647156e 0x2c74041849d09ba 0x17dc33c88fb0d62 0x14e429b83c50c96)) (q (w 0xd9e501804106ce 0xd9a1e2c6b10105 0xc8c3e588351012 0x126459e82d286cf) (w 0x1474087854d0166 0x2244460833509d6 0xa8c1c383890c8e 0x21440c0852d1356)))) (q (q (q (w 0x12aa22ec52f119a 0x14242a684490886 0x230427584b90a3a 0x117432585ed11be) (w 0xc8c472852f119a 0xd9c42881810a5a 0x1c2c4b689a503a2 0x1d943b789ab1472)) (q (w 0x2acc45987670eda 0x62c01b88e911ca 0x11633780448317 0x138a0e8c5ed0c95) (w 0x192a1b3c0350062 0x12ae1c5845d8bee 0x137604380850c29 0x256a30ac5530c3d))) (q (q (w 0x1a6e2d98671938e 0x23420c5c18b10cd 0x2ace324895b0bde 0xfa251ac1a91469) (w 0x1d72564c3d1091a 0x14742674ad59282 0x2bc44714ad78972 0x1a363468780967b)) (q (w 0x2cfe3bb868f09f1 0x2ada56bcb2315ad 0x2bd2591c5150a2e 0x2c8a57ac36b0546) (w 0x1c7c4c28a291672 0x2cc08480d509c2 0x12bc32485f515ea 0x2b5c4658a4315eb))))))))) (q (q (q (q (q (q (q (q (w 0x1f1c189836b0546 0xc844278831100a 0xc8c45f87bf0646 0x1e044be4a438f7e) (w 0x2ca41b58a430cd6 0xc8c190884f0302 0x62c59e836b0f7e 0x1e062898a288cd7)) (q (w 0x232c059851d0999 0x2b4457a82d707ae 0x1ddc3c686d512da 0x6a42ea86410efa) (w 0x1f1c311836b0546 0x18c44278831100a 0xc8c190884f0302 0x2cf459487bf0626))) (q (q (w 0x19ae0c5836b0cd6 0xf6432087090829 0x2c7432c85db093a 0x13ac458884f016a) (w 0x20143e3836b09d2 0x2c041ecca331062 0xe2c1c68831100a 0x213c27588be8e13)) (q (w 0x2bc43df8a438642 0x19ae0c5866b167a 0x169e1a485a70c95 0x1a7c36184f315dd) (w 0x2b6c32384dd0ce6 0x1a7e1b482a306d6 0xd2432585ef1051 0x176c2e6819f0d3e)))) (q (q (q (w 0xb4425583690b92 0x28a43208b3915b6 0x26ac3488a3912da 0x1d9c3b68765130a) (w 0xdac15183230c6a 0x1a7c1a087ea8d3f 0x126452747bf967a 0x232c45f851d0a9a)) (q (w 0x28e40c086470a5a 0xc844278b1f0efe 0x1efc2978b3d0d3e 0x4444bd88be8f7f) (w 0x2c7c3bb86e30696 0x14b41b582a31196 0x1efc2978b3d0d3e 0x213c02081a48f7f))) (q (q (w 0x22fc27484eb1162 0x1c220d2c8310f8e 0xb4c0cf88bf0a6e 0x6943be86d51296) (w 0x14bc521836b0546 0x20c43e380e4834b 0x23ea072c69f034a 0x22fc0cf815907b2)) (q (w 0xb4c1a584ab133e 0x1b54371896d1296 0xa8c072877d0eee 0x694418880506d6) (w 0x1efc2978a430d3e 0x62c3358b3d0d3e 0x67e345872481cb 0x69637387890b4d))))) (q (q (q (q (w 0x21944f68b1f10c5 0x61c11e822087b3 0x62c07283d8847b 0x60419a810e81cb) (w 0xf6629986488317 0x169e013802b09a9 0x2c5a335c181021d 0xe2345c3f107e6)) (q (w 0x29ea34fc00f0022 0x156448b47098c52 0x2d415382d28e4b 0x12c41f884e28f7f) (w 0xbec13682fc8fd7 0x245e0af88fa9053 0x15943b1494b88fe 0x1cfc3094a438ac6))) (q (q (w 0x175413682651372 0x246c4a5473f8bde 0x98c09f89189297 0x1374309824708b6) (w 0x26e4322863f0c82 0x28e44a3857112ca 0x1e2c3c68a0d130a 0x15442ea87890f0e)) (q (w 0x115c24f46458bde 0x116424f4a7b88fe 0x15c439d877f0c7e 0x1844340871514f6) (w 0x57c2a885d509ba 0xfd401a864b0e7e 0x17bc322864908fe 0x252e01a894a8e2b)))) (q (q (q (w 0x91c4a586331061 0x18fc320845b027e 0x26144a3857112ca 0x1d5c3aa878d1342) (w 0x19242a885d50e2a 0x17bc322864b0e7e 0x7cc4ab88048e2b 0x1b3c340828f0066)) (q (w 0x91c33d867312fe 0x13743088613027e 0x26143ab89470c82 0x2834011845b1352) (w 0x15fc36c866d0e82 0x19240af873f0e2a 0x15442f786450c96 0xa9437244dd8baa))) (q (q (w 0xdc44ae46458aae 0x155c152861e8cdb 0x14cc22a8abe8db3 0x13ec27e83c90b52) (w 0xf7a1e4c6a50dca 0x186c168445588a2 0x1e3436a85a98ae6 0x127c59887168e2b)) (q (w 0x1d060b0854c8e7f 0x251e30889670c69 0x25761ae825106c5 0xfe61fb83f911fd) (w 0x143a4b2c1ab0cc9 0x1d743bb4a7b891e 0x2b5e2ea8018957f 0x1cc252cca590f6d)))))) (q (q (q (q (q (w 0x1df43204adb89ba 0x67e0cf80fa95df 0x2bc62aa85571229 0x19a252cc51314b1) (w 0x18dc3b94af58352 0x18ac3128a58962f 0x2c7611885c094b3 0x2ca61c7840b0c95)) (q (w 0x2c004800715ad 0x2cf64f686409663 0x27ba5a0c36b0db5 0x24003877314b2) (w 0x1c3ba8b310016 0x41a52cc00b0012 0x9c012818109de 0x2d161bc835a9687))) (q (q (w 0xc4c18c88070f51 0x263c31a480794b2 0x1b6a4c7c1c7063a 0x1d743b24b4786ca) (w 0x197c37783749693 0x2d3631787b69697 0xd7247ac55311e9 0xefc21a4a099412)) (q (w 0xe9e1d382ea969f 0x19aa5a8c3190f91 0x1afa335c027004a 0x8fc08d836908be) (w 0x26144d586911452 0x6c36d86370ece 0xdac1c482a90f36 0x169c31184cc8237)))) (q (q (q (w 0x46c3b943698f0a 0x2c004800716a2 0x694110411b8fa2 0x1cb43208349037e) (w 0xba4175833906ca 0x2c00480070052 0xe2411f8a59004e 0x1a43638b4d0552)) (q (w 0xbec17c840b02ba 0x242c325880b133e 0x26844c2869112da 0x1e4c31b87670eca) (w 0x6961c482a90f36 0x1f440d28b4d100d 0x1f243d6811b0f52 0x2c3ba411b8f62))) (q (q (w 0x46c0d2c0070012 0xddc32f86ee8237 0x8fe25c84d2837f 0x240038a270031) (w 0x6943d683190016 0x1bbe27487b68b4f 0x1c25684cd0f09 0xac013800b0012)) (q (w 0x37c5a187a0900f 0x27ec2714b4381aa 0xcfc3354b518c6e 0x201c5a18b5096a7) (w 0xac012842b07de 0x166c56d48078632 0x1c00c86ef100e 0x1bbe289800b0012))))) (q (q (q (q (w 0xe3c24d849d0429 0x1924325861102be 0x201e3cd87930036 0x2b6e1c880db05f5) (w 0x1b245a1c4591641 0x102c47d86811236 0x175433688070bea 0x26143cd87930036)) (q (w 0x19d44b6876d1472 0x242c56d87671356 0xa8418c86370eca 0x2b6e1b88b36900f) (w 0x2c004800706d1 0xda6289802b004e 0x13ac39988070f89 0x7b40058009000e))) (q (q (w 0xda43db86ef0f66 0x169c3e881a50f5a 0x35c05a868686d3 0x1b943228555122a) (w 0x35e15087930036 0x13ac03e8167020d 0xd7423982310302 0x20a41c388fb06b6)) (q (w 0x245448d809305f6 0x15543c2845b0ec6 0x2bd456885530aae 0x2400d80070c7a) (w 0x1e4c01380250016 0x242c4d48a590f36 0xb544c2866d0eca 0x26ac168837306ca)))) (q (q (q (w 0x6a415086350ece 0x1332012c7a10632 0xf24393851d0972 0x1e1405d84eb0132) (w 0x2c004801b000e 0x1e843cd802b004e 0x177c33b869505aa 0xb441b9879b0c7e)) (q (w 0x19b400d82a11356 0xc6431a8767130a 0x1f604a81188057 0xd0435380250056) (w 0x26ac168837305aa 0x6a415086350ece 0x116c31f40258632 0x2662ef8ad10057))) (q (q (w 0xe4417d815d0c99 0x2a443a2829082bb 0x15d42ea83c107be 0x46406b861915ea) (w 0x24b40ae8025016a 0x19cc33b86cb0d4e 0xb441b980991236 0x25b4485866d05aa)) (q (w 0x26a44c289ab131a 0x1d9c3b687650ee2 0xd043cd801b0c6a 0x1dd40d483190542) (w 0x960058009000e 0x1cb206bc5fd0d01 0x240038369004a 0x46c3d687d10016))))))) (q (q (q (q (q (q (w 0x4662f6893c804b 0x1ea41bc8b4d05d5 0x29640138029004a 0x27da012c7c90236) (w 0xfcc26f411b93f6 0x257c0e742918a6e 0xf0613d85c086d3 0x15321e4c47f0afd)) (q (w 0x144c31f45a782f6 0xcd40c083b88bfb 0x142424b85be8d0f 0xa431782e88d2b) (w 0x2d4a013ca59004e 0x1e9419287a109d6 0xc4c013874d0646 0x2c00487850ee6))) (q (q (w 0x177c35f4029800e 0x1dc629784e08ddf 0x24523d2c0d51291 0x15542ba47ad854a) (w 0x17e432547b387b6 0xc341cf80ee8f8b 0x9452c80070612 0x190c3778b408f93)) (q (w 0x1c043ba866d06d6 0x1ec41c38a030fa2 0x1e6c00d89930616 0x26ac4c2802514b2) (w 0x18ec3b2896d0ece 0x1dcc013874d0052 0x1bbe0058009000e 0x1dd23b8c4af0ee1)))) (q (q (q (w 0x1dc439389e70f02 0x1f440058009000e 0x2c013874d0f62 0x2822013c009000e) (w 0x1dc439389e70a26 0x59c01387750fa2 0x35407787fb060e 0x296439987c90dde)) (q (w 0x1bb43b38985004a 0x1dcc014863b0eca 0x9e0058009000e 0x9e01384eb0cd5) (w 0x1eda1e0c2830781 0xf040f44027804e 0x19ae38183de8783 0x2722377c4dd0031))) (q (q (w 0x2e416c47818a6e 0x19b43ba47b186e6 0x1ede0058009000e 0x190a3e4c5350c99) (w 0x2cc40d247d18a2e 0x26a40d4861b0ae6 0xccc396863b0ece 0x1c01380250ee6)) (q (w 0x696014800b0012 0x155c2aa80991221 0x1e4c00d8b310ae6 0x26144d481a90f36) (w 0xccc396863b0ece 0x1c01380250ee6 0x1dd4014800b0012 0x2d40058009000e))))) (q (q (q (q (w 0x6a40d282d50172 0x1cb431d87671356 0x9c01287730666 0xa40058009000e) (w 0x2e6297895a8037 0x2c5a0d2c16701dd 0x2c00480071342 0x1df43db40078052)) (q (w 0x1ea2003c01b000e 0x940138007065a 0x15843058b1c800f 0x1c19a87a08013) (w 0xc3a003c025004e 0xa9416a400b8666 0xe5c490401b8346 0x1f5439840258666))) (q (q (w 0x245a013c5e90bde 0xa844bc402988f2 0x1c01347938632 0x1e6e1278234804f) (w 0x18ca0a2c1450259 0x14bc32447a19692 0x1ede23683e68f53 0x1922f5c9090bd5)) (q (w 0x1c49a4065800e 0x201e0038a668ff7 0x1f522f2c0070bc9 0x1c01e47d5800e) (w 0xee003803a807b 0xe203ac00700e9 0x1c0384039800e 0x1ce003807280e3)))) (q (q (q (w 0x2b62484c0071535 0x1c34f4911800e 0xef61de8b26800f 0x29e17480a7100d) (w 0x3c008800d0e65 0x29ec4f3469f901e 0x17a44aa48078972 0x245e1c4890305f2)) (q (w 0x24d631a89330b65 0x252601180210af1 0x2556065862f05cd 0xb8e176862505c5) (w 0xad438484650bcd 0x443bd42ed856e 0x25e640b800f001a 0xdc41c986e90ce5))) (q (q (w 0x177c5024a0386d6 0x28260ed8592940b 0x13e40ab81331549 0x12d425b4a5989fe) (w 0x11bc0a78064896b 0x222426e8892896f 0x15b43724a678c16 0x176c1b7867294f7)) (q (w 0x117254dc63f0c86 0xb0c3bd445d84ca 0x247c2f24aa58582 0x247e2b485b504b2) (w 0x19256cc6610ea1 0x17121bfc37f0702 0x540684b178466 0x2c9e4798b32963b)))))) (q (q (q (q (q (w 0x16b23e6c61d0f99 0x8041dc4b318b96 0xd740cb8141036e 0xcb4171830906b6) (w 0x2412599c05f072e 0x2cce1cb8b330286 0x20dc59bc4dd105d 0x15d430d82d49683)) (q (w 0x18bc06584ce9693 0x8641918810969b 0x32c38881e302aa 0x43408780a101ea) (w 0x1bc189890f101e 0x22c044806d00d6 0x22c47e408d811a 0x6a44ff490f811e))) (q (q (w 0x2cc065815505aa 0x1ac0378107021a 0x27fe045808900da 0x72c41785f511f5) (w 0x77440885750342 0x2a5c40b89610622 0x9c40ad89ff101e 0x354324864d070e)) (q (w 0x186430e84b30962 0x25b437684df09ca 0x1d9c3b289a91356 0xf5c1f5808d0c6e) (w 0x10b421783ef0796 0x22403f879900ba 0x243c41387d3011e 0x20da046cb41147e)))) (q (q (q (w 0x23ec4a085710baa 0x1fc3cc85f70bea 0x20bc1eb86490fa6 0x258448e831093ff) (w 0x10a248ec58d07fa 0x36440b891d13fe 0x23c04480df01ba 0x3544138a3f121e)) (q (w 0x27fe0d48b4892c3 0xcc4214815507ae 0x1b4035806f123a 0x4342cd8811011e) (w 0x22404581070166 0x32c4ff8154923b 0x1b4035806f1042 0x6c0e549ff8166))) (q (q (w 0x17d406588fb02aa 0xef432488210bee 0x205c07180e113fe 0x203c08380b3123a) (w 0x1ac3cc806f12c2 0x22c044807f00da 0x204451f890f0fa6 0x354413882f0b36)) (q (w 0xc4c1938a0a877b 0x22c04480d5077a 0x26ac4d4859b1022 0x1d94376896d0ece) (w 0x2d04413808d0c66 0x15d40d081ca877b 0x10a41fd83d70e0e 0x186425984b10bea))))) (q (q (q (q (w 0x13942708a4107de 0x1d944d486ed077a 0x18cc408882f0ece 0x28fc487808d0b36) (w 0x23c0448799080e 0x2365a088270fa6 0x206c047c2b50c59 0x68440a868b0c5e)) (q (w 0xf9c2ba83cf0352 0x1fc3cc805d07ae 0x281a1dec81d0fa6 0x18bc05981550646) (w 0x1bc1de84cb099a 0x26ac4d4806d00d6 0x28fc487864d0ece 0xef6319876512da))) (q (q (w 0x6f40ee8427102d 0x1bc317859902aa 0x23ca1fdc06d00d6 0x132c1eb83e71422) (w 0x17b4525882b07f6 0x20841de8811105e 0x12b430c861d0966 0x1bb427284e107de)) (q (w 0x1d942f489a91216 0x243c3198a410ece 0x2d04413805d147e 0x28407a43bd811a) (w 0x20821fdc10f021a 0x158c51f83e70996 0x209c02e86210c4e 0x2602213c08d1682)))) (q (q (q (w 0x19341c3868b81aa 0x25b451f890f077a 0x2b52383c6330eca 0x1f4c3cc80e105ea) (w 0x24c15382d4902b 0x204432c83230352 0x16640aa81dd0c8a 0xfc440a88170e0e)) (q (w 0x137c47d8a3307de 0x1ac3cc806f0522 0x26ac3e9807f00da 0x192413885e902b6) (w 0x20741de86ed0c9a 0x243c0468767084e 0x18cc3b2896d147e 0x1332046cb41104e))) (q (q (w 0xc941eb801b0166 0x1a640d1809d0aea 0x1e6447d8a330396 0x20ba00dc7d300fe) (w 0x1c1c0aa801b0bea 0x1b4035806f102e 0x1924138815b1356 0x26a437688210c9a)) (q (w 0x25b451f890f0ece 0x186425686330eca 0x23426d84b10966 0x28bc0aa401b877a) (w 0x41c19d833f0166 0xbcc06f880f021a 0x1934046861d0036 0x1d9c3b289ab12da)))))))) (q (q (q (q (q (q (q (w 0x1bc51f890f0c66 0x22c044806d00d6 0x265a00dc3bd01aa 0x2aac380408992da) (w 0xf3c1f3408b895e 0x24e095850e811b 0x27ca04ec3cf07d5 0x46c31943bd8baa)) (q (w 0x16c02e85e68237 0x20ec00d883280bb 0x109e00d883a87e3 0x136e41d8b37104d) (w 0x20ac05e85d111ed 0x153c1f884db0ac2 0x1a0c16c40bd9066 0xfc64d5898506e6))) (q (q (w 0x15d226dc5d10ae5 0x20da26fc6331266 0x172c47b40bd817a 0x1a6611987108d07) (w 0x1842383c44b0a11 0x1c4223cc4790906 0x2b60568a490582 0x20ac2e0844b0d31)) (q (w 0x2f4324895b0bd2 0x2046260892a8d33 0x2056376896d1331 0x29ca241c48315c9) (w 0x90c309490f8666 0x138248ec5dd0c82 0x192a495c0dd0a72 0x26662fb8961871e)))) (q (q (q (w 0x28ea4f9c4bf0c59 0x2b6c10a49ff870e 0x56c2704a079332 0x1a62517c64d1417) (w 0x4c09646998256 0x1642e08699046a 0x2f4036806b00b6 0x256c41586490bd2)) (q (w 0x12e4285850900ba 0x1d944b68a3f1042 0x2a6a02cc83b105e 0x1bdc1c98b391646) (w 0x24ac4fc868100d2 0x17dc02c8823095e 0x1bc324864d0112 0x1fc036806b0f32))) (q (q (w 0x25b43b389850fa6 0x20dc31987650dda 0x13ac4078547105e 0x208441d88330036) (w 0x16e30785c080b3 0x2a6c583813f12f9 0x1e641c58b390d02 0x20ec41787d300fe)) (q (w 0x28e43b38985106e 0x1fc360405d8eda 0x117451543938fa6 0x20ec41b882f0726) (w 0x1d944b6876d1472 0xde43df81548727 0x8cc0e5835b06ca 0x112c05687110306))))) (q (q (q (q (w 0x1b4035879900de 0x1462056c12b0fa6 0x17342e78641027e 0x1bec056882b13e2) (w 0xc7c4cc87eb11f6 0x14244f3839301be 0xe1c323805d1036 0x261451f87d300fe)) (q (w 0x1db451c87671356 0x18cc3b286ed12da 0x203c2a3882f106e 0x14dc419801b09d6) (w 0x14bc41184b90a72 0x1b4037883b00b2 0x72a02ec82100d6 0x1fac17d82ab055a))) (q (q (w 0x1f4c3cc80df063e 0x16440ee85a2815b 0xfa405688170b32 0x23ec41385090896) (w 0x17b42fb85ef1056 0x12e402e864b0bd2 0x14dc29c852f1046 0x13ac2a3880f00b2)) (q (w 0x1b4035806f0036 0x208405e87d300fe 0x242c4b68407147e 0x20cc31987650dda) (w 0x246a00dc82f1076 0x27da02cc5170a2a 0x287a02ec4af0a5e 0x13a4213406b89d6)))) (q (q (q (w 0x20cc410801b103a 0x1b6052862c8037 0x6da037c5d90ce5 0x674172407f8322) (w 0x154c32e857306ca 0x6ec0cd40a58ba2 0xa843ad40ad83c6 0x172c0ce88f6817b)) (q (w 0x9b453c41bb8aa6 0x1a0a1c9c6030c96 0x2b6430344278aa6 0x155c0c285728d07) (w 0x1bde1e883e88d33 0x73c35b86c9051d 0x1c4615082fc8d6f 0x16a64d489ab0b51))) (q (q (w 0xcf427680cb0eb1 0x1e661b28b3c8eb7 0x6da3dfc2330b81 0xdac32047d38326) (w 0x32c19e82e88fd7 0x205e48d8028901f 0x2a7a40dc0150259 0x3c488481d8712)) (q (w 0x208e00d89ae9043 0x34008800f0fa9 0x2a40d248278036 0x20ae4ee8826834b) (w 0x3c00680110e61 0x121c217482f8036 0x158452144878856 0x64e0c9879a9067)))))) (q (q (q (q (q (w 0x11523cdc27b15c5 0x15a458b4455877e 0x1f8e31787e2906f 0xa241dc5651509) (w 0x15643284029810e 0x244624b8a7c8ca3 0x1f6a495c5531661 0xc8c57a47db879e)) (q (w 0x27760198ac4935f 0xfe24f8c2c501c9 0x7b407243f9806a 0x27de1b98a0281cb) (w 0x19239fc0870e7d 0x25924fcc01b0286 0x16944f049658ba6 0x280e16280e493c3))) (q (q (w 0x208248bc2a9122d 0x28ae14188218036 0xfaa49bc16d126d 0x28ee215842d08ce) (w 0x3c008800d0ee9 0x8c42f24a3f8036 0x290e00d86250c42 0x15c2524c1d90611)) (q (w 0x340034a4b8aa2 0x2a40964a7d8036 0x2a5e2ea889e950b 0x144428481470259) (w 0x2162555c623153f 0x2afc31f4ac58352 0x2b56231844c957f 0x2b6643682a910d5)))) (q (q (q (w 0x1ca4e7c553139d 0x48c0958065123e 0x247e00d844b0886 0x14e4326815b09cd) (w 0x2a2412b835a95c7 0x8bc48f85c1050a 0x112c0aa80650e9a 0x189431084490886)) (q (w 0x6c09581230252 0x2a260eb8216923f 0x21e2572c1d913c5 0x21d443f8af589ba) (w 0x28e43094b078c16 0x2cc60738070962f 0x2cde1c482a90601 0x13f427c815900f9))) (q (q (w 0x71c0e481ac80fb 0x13f618f886a82b3 0x21da5a0c5f910ed 0x27fc43f4b518d36) (w 0x27fe57f876512da 0x25b443f83871305 0x188c2858aff0eca 0x8f42ab85769307)) (q (w 0x21ac154834f0442 0x169448f886d073a 0x146402a845b0ad6 0x1724320863f027e) (w 0x1d9c34889851352 0x188c29685090222 0x14e447d86fb0d8a 0x267c3f088130c9a))))) (q (q (q (q (w 0x5a40aa825f10fa 0x21cc318851d1306 0x25b443f83870e02 0x2ba211ecaff0eca) (w 0x55413e823d0b82 0x14744c1864b02d2 0x1c0443989ff0c62 0x25b443f83870c42)) (q (w 0x25da11ecaff0eca 0x1c0443945778c46 0x21fc1c387009027 0x247e57f876512da) (w 0x1d944b68ae70c95 0x25de43f838715fe 0x21dc2df84491025 0x17a411e862112ee))) (q (q (w 0x1d944b683870c96 0x1532409c87f15fe 0x1da443943ad875a 0x14b411e8623123e) (w 0x1d944b683870c9a 0x204c2e4863f0a26 0x2bfc3b3898510fe 0x25b43258ae910fa)) (q (w 0x21fc1c38aff0eca 0x1da60b38a84847b 0xfa4409c01501dd 0x1d3248fc07700f6) (w 0x8da4bbc2c30582 0x8d24c1c017088e 0x170c2b489ff84fa 0x443944a858b7e)))) (q (q (q (w 0x2b9e00d800f001a 0x17142df827f0469 0x2d4e291850e95ff 0x6c293852900c9) (w 0x134c27483e696ab 0x5c43694b57899e 0x165449b85928da7 0x2bea49bc01b061a)) (q (w 0x1fba57dc01b0022 0xb8a3f7c0c70676 0xdfa5acc25b04b2 0x11bc269437f8036) (w 0x4457c4b5b88da 0x95c0dc4af98036 0x136e2a984da96bb 0x12f417481b10071))) (q (q (w 0x2d7e317862b0976 0x6c292852300c9 0x8ac091806496c3 0x6c312835b06ba) (w 0x19600d806496c7 0x12a026c01b0099 0x6c3fd404b8036 0x179600d85e48ff7)) (q (w 0x32008c01b0021 0x6c007400d8036 0x242600d8908801f 0x12da003c01b000d) (w 0xba4550401b8036 0x89c1ad44b78626 0x192c4cf89ea96cb 0xdf41bd806493d7))))))) (q (q (q (q (q (q (w 0x8be117800e96cf 0x1a0447d80591535 0x2ce4326899f0a6a 0x25b42558767130a) (w 0x1a0454d40598eca 0xe361c68b391646 0x1641c685f507b1 0x1d944c2896d0956)) (q (w 0xd142d740598ece 0x1e243c3871d0c3e 0x164c55d8594868b 0xf660d882e4871b) (w 0x1424091844300c9 0x2aee25c89e71537 0x19254dca9b0a15 0xc32591c3850706))) (q (q (w 0xcd44c94b6983ba 0x35e2ff80d696d7 0x221445c802510b5 0x2d5426745ff912e) (w 0x1044a94b6d89d6 0x269c07d4953864e 0x269e19380410c76 0x2dbe159832f1491)) (q (w 0x2dc6159832f14e5 0x2dce305860914f9 0xcb41ce8a7d0619 0x2dd61cf88230566) (w 0x125c0b88285001d 0x34008876a96ef 0x5c424b828516f3 0x2df649b890e96f7)))) (q (q (q (w 0x2da25bfc39706b9 0x2ddc5bd4b698666 0x166c1fe88ee96ef 0x2dee1b58a2091df) (w 0x2ac24a1c62f1285 0x6d417141138226 0x2a260d88a889563 0x143a169c93105a5)) (q (w 0x24c625c8807128a 0x16025bcc00f16f1 0x1c1a2fdc1c50bf6 0x256453c4707897e) (w 0x59c05480f492b3 0x2e0622c86be94f3 0x127409f82430d7d 0x184c30886410c7e))) (q (q (w 0x1db44c28a390baa 0x11ec27886330ece 0x1d457c85e90df2 0x25e25c1c07300e2) (w 0x2e161898319061a 0x17bc2f688330e61 0x1a6c45e4027804e 0x237a5c3c8c31176)) (q (w 0x2e2647288ed0d36 0x238c5c5c55309bd 0x14b45c34b8d91b6 0x15e25c8c509171f) (w 0x109c46f4b93901a 0xeb25cbc8e9172b 0x13c1f5842108ce 0x248c41b8b8f002e))))) (q (q (q (q (w 0x7444754b9987ae 0x25b43b6863311ba 0x2e4c5cdc7350e76 0x6745c68b97171a) (w 0x168c2b281d70336 0x271c2b84b8d8b3a 0x154c5cec64d172f 0x184a5cfc8e711b6)) (q (w 0x268451c863315c2 0x27a432687890f16 0x2b8612e82891736 0x2b840ce8b9b0af1) (w 0x2e863c6857895c3 0x2034296838715c1 0xe1c296880d173e 0x2e341f280651712))) (q (q (w 0xf5c41b85090a5a 0xd5c25c82c1070e 0x2e6440383510246 0xf9c21083ac86a3) (w 0xd4421d8505090a 0xd4600b8b99100e 0x10ee46983f5115d 0x21a452e89af10fd)) (q (w 0x278446e4a5d91d6 0x2b863c689a10c66 0x15d252eca5d11d9 0x18cc45f4b8d8f1a) (w 0x2e8e58a864c9733 0x23b4319893313d1 0x271c4f04ba591d6 0x237446a88e90f8a)))) (q (q (q (w 0x2ea619d8954974f 0x23a25d5c62f05c9 0x18cc5d6c8dd139e 0x4b429d850c975f) (w 0x4c00b83eb00c2 0x2ec61a880791246 0x2ece591832d05c9 0x15c25dac5b311bd)) (q (w 0x2ed44724bb7901a 0x2ede4d48bb7176b 0xf9c030812d100d 0xd445d880170026) (w 0x50c0964bb980f2 0x3340d980649777 0x227a5d9c2bd1766 0x166c0564bbd89ba))) (q (q (w 0x14ec2a640ad857a 0x4c403812d0282 0x2ee4210841d00f2 0x66a1a8c3511762) (w 0x4b413e850f0c56 0x2ec6009800f1046 0x2ee60b881690a19 0x5c0274bb19762)) (q (w 0x193431a88ea977f 0x1cd439d896d0eda 0x137c5d388ea9783 0x2f0e52f819d174f) (w 0x6741c38a5f174d 0x27164e2864c974f 0xa142df883b174d 0x2ee40308bb1001e)))))) (q (q (q (w 0x5c1eb83eb1246 0x2e9e1a88bbf0832 0x17025d8c0e510f5 0x14225dfc28504fa) (w 0xfac49180611636 0x5c0098ba70c4e 0x2e9e1cc800e9637 0x23aa5e2c50d0252)) (q (w 0x23925c5c8e11716 0x2f1e40688df0b96 0x248c5e28171174d 0x66a58dcb1b06a2) (w 0x15a45df4bc5845a 0x18409689309793 0x2c6c00b801307ce 0x106441d4bcb80ee))) (q (q (w 0x133a5e6c2851796 0x12e42868aab1776 0x1884312819a9557 0x4c4988bbb099e) (w 0x27145c54bcf8972 0x24d24e2c52d14be 0x238447388930632 0xe1c1eb89c49717)) (w 0xd444a28aab179a 0x10845e7819d0026 0x1dc140827d1796 0x4e2cbc91636)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089733908562725355524),(3,927837191354376338),(4,1062978720179380399),(5,855784545857093782),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,106663500726384),(13,130306960498860),(14,153935386189829),(18,127006143865001),(19,7158066364011812626543),(20,14462675240287337824262),(21,1711436585125912645),(22,106663500726279),(27,13423149193),(28,106663500767378),(29,106663836401810),(30,109414427410578),(33,145138219417609),(34,213310087823369),(35,14228611241),(37,11275534473),(38,13423018121),(39,116561655931074),(40,1677910021),(43,15089778950057228369924),(44,7646782895129759473395760938139652),(45,71335294362929937731928234),(46,1540300898462031945),(50,13691617436),(52,14942214005766452543494),(53,7859141737248246145160),(54,1099002567986421907),(55,117269973957713831009583108),(56,106663500832914),(57,106664373272722),(58,113812473921682),(62,7018411948854286449054533474811925),(63,94569275646117),(64,12080996517),(65,158331889238044),(68,1860056472676450383),(69,572011034853228594),(70,124808261599429),(71,1099002567986733237),(73,8117553796212875288723),(76,14021128846211247677481),(77,1270064574820999191),(78,124808798503109),(79,126033542186047456325828627),(82,940942033257674580739329335403),(83,604178820025059910451648037016),(86,4726373434260714278068591955099811),(87,1099006967375159443),(92,1720444884228071515),(93,1243008891927830546),(94,1396149973036736537),(103,98966449619093),(104,954848893111279762),(105,954862087519248530),(107,117572721930475793989894150),(114,810717755874910249),(119,86871620378770),(120,855787295844130979),(121,210564866211900),(122,100066162565266),(137,15121510078609214046209153087049875460),(140,1630372891680661546),(141,544992186069565513),(162,851282594758877330),(170,927840490963058740),(172,88255385108873683681992741),(174,115463853326510728799469599),(186,1369155862660481064),(196,206716306530329),(197,972878135094837384),(201,102266259726501),(204,13577312606038266601520),(207,12654718649889257062408),(210,10403119255),(214,10773132750418941878306),(219,94569275629730),(220,98967590576290),(221,90717830389867),(223,307032101584110996091390001156),(229,14499438098204019703812),(230,10846928735012546469922),(231,10847144907794660253730),(232,1720444884228071486),(243,819750800968704162),(244,1035923583082487970),(245,1035927981531652258),(248,1612358492768493606),(251,2859297),(254,89462835193463266739535880),(266,1582216129875072045039775274549252),(279,1058459173606678686),(286,134702993670196),(287,9003002020299101733012),(309,4612194985665668710460),(327,1369121227842879528),(328,1540300897052647497),(329,100617260621977),(334,97318457409704),(361,4464382312605236477972),(367,3121509),(369,846777897163456660),(374,71939831082206804470775980),(376,945894393560868001294238294071),(379,108202919603114775992000535),(418,948295319537619351837998555195),(424,584378126589245836465085604003),(435,22951903239),(436,14647174186978827886626),(447,112162871140533),(454,8560329705973391835302),(457,1720571878760570927),(467,73751522485993985518370964),(468,103916131205286),(470,999920078052524223),(478,563012082405703748),(480,71335294362929935181734050),(482,219904540393500),(484,13208364209366475989071),(492,73751411801025943633731747),(495,1459208065542299714),(499,112163609419970),(500,113263121064130),(501,116561924366530),(502,116561924391109),(504,15385147538217070002205),(508,255037108223340089959562477572),(509,65288783480752204265234568),(513,126457663250626),(514,121510263562434),(517,11437481256048577101871),(522,12101424440460393652249),(530,1071984270166999111),(531,66528037658660),(541,126457259884615),(554,178125917454405),(558,1720444884227596335),(571,1540282755110805583),(572,1657386792527847503),(573,106663500726277),(576,115464517409327620523892744),(577,188023938105423),(579,8560262141533687939208),(591,1513254010252525640),(592,1513271052884099148),(597,1720444884227678255),(602,14647124667723489001476),(603,604169751863855624926106951737),(621,195721459228708),(622,69827377897575),(623,66527030706212),(638,6715425557287482589209),(676,1004407183126233264),(686,1612349146650714147),(693,1941738),(695,1603343596932317252),(699,1103503969195040922),(702,1711436584051974173),(723,999920078052524191),(724,15385070979222629425188),(725,90069069184355891866329122),(729,195720653922372),(743,13577312605488443662409),(753,13209409048328652005398),(754,71939757254703061325463722),(757,544997684500291657),(765,13208350698567593484329),(766,208922041360492),(767,954819199988318248),(778,231454378967090),(783,231453774987314),(802,229253677752355),(808,1612358492768493638),(809,486442641329111076),(810,38387453335714659312222246),(811,210563725279268),(812,14647012050793696116740),(813,14942159955973048942596),(814,208915598762044),(815,14794631044877875544068),(816,15089787958356128956422),(817,4612194985665668808784),(818,195720318378020),(819,3219773),(820,544994935116857380),(821,1837510434241421378),(822,208915598319661),(824,1607854893543809118),(825,14315015698961427202052),(826,93091900048575593386844185),(827,14610163604140780027908),(828,14794640053176776130566),(829,14942204997467551956996),(830,128149162370373057381564435),(831,1071985919434211494),(832,14351918195407746891782),(833,2555858464789129534723152861593606),(834,129660319644891343849947155),(835,855787295575769241),(836,1098981125765111972),(837,104465887043607),(838,3121467),(839,3383643),(840,3416379),(841,2547993),(842,584378731273521082861757259978),(844,195720317820963),(845,572019282264440900),(846,8781690634857772146851),(847,927837191354384408),(848,3449113),(849,8670825501939333480621),(850,3416411),(851,3186971),(852,3219739),(855,279808000370303285935342747654),(858,3219749),(859,30829416388282042290593826),(861,8670825501939333480623),(863,28110846062271158846357508),(864,193137688850243785514731831302),(865,3186987),(866,3219755),(870,855787295844245674),(872,25233391623),(873,1004406083547447455),(874,3449141),(876,231452701007907),(877,563016481123041336),(879,3449143),(881,3383611),(882,229254751731762),(884,3187007),(886,3383639),(887,7158066364011812724839),(889,3219787),(890,3449175),(891,113263322398919),(892,106663500726289),(893,3219805),(894,2711877),(895,3219781),(896,210015244476478),(898,207266465407038),(899,1058467972988494019),(900,71939757146614470708412578),(901,3481929),(902,3187019),(903,3318091),(904,11437233557519181594646),(906,15532644931812305838116),(908,8707921672962852905130),(910,3416427),(912,1724930339832782873),(913,188574767890526),(914,1612350796187099174),(915,981891382267494490),(916,873800593164091450),(918,873790697559441448),(920,1035934577795940454),(921,873787398353469464),(923,119860995547231),(924,1062978720179642575),(925,3481957),(927,7220805238432106194649495996956676),(928,8191345279406278172827),(929,13577312605488510902349),(930,11437233557518980358191),(931,3383659),(932,1697926886091219038),(933,3481963),(934,873797294629208116),(940,65289410679062857581273236),(941,7859218298442515480729),(942,227055728476210),(943,3121495),(944,900826588974825544),(945,1053948976305422442),(948,102265051635863),(949,106663500726398),(952,188025011920918),(953,106663500726392),(954,106663500726396),(956,65289410679062857581273238),(957,873798394140835894),(960,210015244574799),(961,93090719474970923953963037),(962,116561252991122),(966,3449189),(968,1603340847884378153),(969,544968543952085028),(970,1071985919098699949),(971,210564866211932),(972,103912238424172),(973,102266125508775),(974,71032730817084561135534275),(976,66527030820914),(978,828762948695810071),(980,210015244632155),(982,117570471166459235906142212),(984,93091900048575592447320089),(985,195717969240100),(987,130305551278274),(989,73751264213560905136619668),(991,8781713157805590405283),(992,1071985919098716362),(994,1720444883825385534),(996,1720444882751307807),(998,11437355163505415086118),(1000,1711436583984922653),(1001,94569476980901),(1002,8781690634857503539346),(1003,923340188796805266),(1005,1071985918226243779),(1007,65289853400927223680278678),(1009,124259109609619),(1011,981884784526180375),(1013,1711436585125765173),(1015,73751411787510196278108313),(1017,65289853509024612403929224),(1019,65289853509026811628535944),(1021,130305752391836),(1023,1099007515990450354),(1025,1099007515789009059),(1027,990912328840634522),(1029,1720444882952609847),(1030,15704498285),(1031,73752334124717180357738649),(1032,999920078253678739),(1033,107212988154007),(1034,227057674633295),(1035,15786225513309700026372409321471393796),(1037,878304192523108507),(1038,11437553315291949621286),(1040,113261375971486),(1041,113262516822174),(1043,8781690634858308944030),(1044,11437233557518980341782),(1045,71939646596776409353797790),(1047,1035941175671111782),(1049,127008827916394),(1051,1062978718233223331),(1053,1071983718196175011),(1143,8523301092793580413097),(1144,65288746528717261354745992),(1145,1071986469458452675),(1146,544994384287301682),(1147,66527702040612),(1148,68727597834332),(1149,14462598659850004201478),(1150,990910679237263455),(1151,1582191371073917402547305542893572),(1152,255039224581488759049312927748),(1153,1720444884026351671),(1154,104466155479194),(1155,12433456811741953523718),(1156,71939757254703061325463715),(1157,3383607),(1158,3088695),(1159,1040435979809603753),(1160,8670987650768714547362),(1161,1062978719374139562),(1162,14351864145614343290884),(1163,7748648061243099940566988172492855),(1164,188181697009966716149051817988),(1165,14499483139698522718212),(1166,14021182889409192509485),(1167,900829338626359447),(1168,8523251548799699968169),(1169,14228742341),(1170,1099007517198532786),(1171,11437260579666835947545),(1172,846779546229530778),(1173,1630365194897940554),(1174,3252549),(1175,3481959),(1176,8634067138824910708890),(1177,3088741),(1178,544997684500004920),(1179,574474002033287802400930152614),(1180,3121515),(1181,1630371791967707210),(1182,1630365194897940522),(1183,1071985917487964323),(1184,1769969080590188548),(1185,8117540287063797440659),(1186,128656686538949),(1187,4464621033075992297528),(1188,23891640325),(1189,1927017100693637863179502787624964),(1190,14351940706808008589316),(1191,3137879),(1192,28455149624),(1193,4464440851153048338457),(1194,7859159753297432559769),(1195,544992184458739750),(1196,544996034964029478),(1197,1720444884228071518),(1198,855786745484386458),(1199,3252519),(1200,1720444884026318895),(1201,3088713),(1202,195720250826797),(1203,3088753),(1204,23958855736),(1205,3088743),(1206,3383679),(1207,4686017981958144327735),(1208,4686017992406457630776),(1209,972870438513459336),(1210,572023680512278584),(1211,873801144128135220),(1212,927841590474686518),(1213,122060489269402),(1214,208915598811196),(1215,210015244394575),(1216,104465887043734),(1217,7637866384454172639403),(1218,3416445),(1219,207266331320380),(1220,563016480049299512),(1221,73752592536779443454714051),(1222,3481897),(1223,4464607518428148195369),(1224,1724940787072729136),(1225,102816686727318),(1226,227057674731582),(1227,1720444884227965007),(1228,1720444884227645487),(1229,1603350194404778020),(1230,855787295844245658),(1231,210015244378174),(1232,3449209),(1233,73752592536779443454714057),(1234,3514649),(1235,4464440851152175808532),(1236,3416421),(1237,3416373),(1238,3448953),(1239,544994935116832809),(1240,1040432131384615062),(1241,3137657),(1242,69827109437502),(1243,8781695141208057634985),(1244,1612358493171146790),(1245,196819494158374),(1246,196819964190790),(1247,1612358493171146822),(1248,195720318378052),(1249,1612349146651181129),(1250,4787225613019101847282686123958435),(1251,3137893),(1252,1720444883556876367),(1253,208915598811228),(1254,23892639749),(1255,195721459228740),(1256,69827109306430),(1257,3407993),(1258,1022603761233105776229372117074),(1259,8560118007651766665352),(1260,2924665),(1261,7859141737248246145174),(1262,2089281327771039405301756061679620),(1263,84627500849882925092773908),(1264,1603407919570575428),(1265,855784546461098150),(1266,1715941284398981175),(1267,999920078253891738),(1268,1603410118661087300),(1269,63473212942080005790860637184259653638),(1270,3121273),(1271,68727597793372),(1272,92367500042293),(1273,1099002568590778546),(1274,208915598762076),(1275,20770729053268071102268319071845089284),(1276,112161730027669),(1277,3088727),(1278,1004404981955256466),(1279,860289794953273506),(1280,180324806451208),(1281,69822948220969),(1282,1603350193397932105),(1283,285881048315881405365339527150540499401830322768232452),(1284,8781695141208057569449),(1285,1540282755110658079),(1286,3449191),(1287,13208364209366475661353),(1288,195728975347780),(1289,69827109437534),(1290,855787295844262058),(1291,572023680713678942),(1292,563016481123303480),(1293,209465488818270),(1294,4686036005156035477596),(1295,65289853400927223680278664),(1296,1711436585461702716),(1297,3137905),(1298,1724940787072729168),(1299,563016481458847800),(1300,1711436584052023349),(1301,131405465313438),(1302,1540282755714572313),(1303,14094852773211955413023),(1304,1603350194404737092),(1305,14610172612439680614406),(1306,1603343596931948585),(1307,196819964190793),(1308,3481969),(1309,70125667485961969869537416),(1310,1062978719843958895),(1311,113261375897724),(1312,207266465562718),(1313,9039976582034362949807),(1314,7010609521507941220505),(1315,837767947586076827),(1316,7010591510958326538409),(1317,195720318345284),(1318,71032767638504118662086810),(1319,1657393389933281360),(1320,73752334156245677089636499),(1321,1603350194404778052),(1322,11363464597822077575204),(1323,1582161660512826952449269436645382),(1324,3858156880637391879129872562009310750438457350),(1325,14094366414690983854139),(1326,1053941280126517346),(1327,15705358435),(1328,102266795630643),(1329,126458804101314),(1330,8338932739496235008195),(1331,72241988511440084516347958),(1332,38387564232380472663433271),(1333,210015244181535),(1334,66526762287126),(1335,544992186069491734),(1336,11585127268431583174682),(1337,8523251547150365376681),(1338,107606351922292306368299012),(1339,4612194985665668546608),(1340,12215083159),(1341,1878060973500547109),(1342,113261375897751),(1343,3022969),(1344,208919893876844),(1345,188025011920966),(1346,71939794188730202729169068),(1347,7010609527555859259557),(1348,70126220762172394527023240),(1349,8670825501939333480611),(1350,1720444883825385566),(1351,8191345279406077190304),(1352,89464975092337560468619289),(1353,1053942376752324662),(1354,819747501359702073),(1355,102262970884154),(1356,959367887847833757),(1357,71032583247640519694049452),(1358,8781713157803979694253),(1359,67103463608383188885553298),(1360,819754099503210553),(1361,188022797328406),(1362,873801144262352950),(1363,207264854720562),(1364,15436775523),(1366,38387010757986372278476850),(1367,104575551794423932041486355),(1368,6936804533563641110676),(1369,14094366441079263076446),(1370,1022421581367271574),(1371,21103076649220553042591711637287256068),(1372,13577375657530682105897),(1373,71032583247640519895376044),(1374,11437553315291949621270),(1375,4612172461069388365874),(1376,13208440772759499759657),(1377,4686017989107923009592),(1378,837761893560393765),(1379,1720444882952609823),(1380,13624737991),(1381,14093884491596361588791),(1382,17115818597420148480787023611411087364),(1383,128657827389637),(1384,1603340845535633449),(1385,1697916437710413865),(1386,1053963822665654466),(1387,873787397950644333),(1388,837769598329061427),(1389,1711436585461260333),(1390,10920972421984172711972),(1391,15704457315),(1392,1896144101419491396),(1393,14094852773211150008351),(1394,855784546461147305),(1395,927843789497942074),(1396,1053941277374930996),(1397,1035926878865449012),(1398,128654940856372),(1399,230905831325756),(1400,1751954682080706564),(1401,94902890714777103783714842),(1402,810717760304504884),(1403,196271215050812),(1404,927837191354335352),(1405,7600842277073078861864),(1406,208915598368813),(1407,71335294344902343740719266),(1408,118479416146543790858043398),(1409,4464364296557258154004),(1410,52178243255081865064906414398525161498),(1411,8818602112113389314100),(1412,126045016204989685613772804),(1413,1333096279584350215),(1414,990912328639266975),(1415,12765570287405265166362),(1416,104575551798932480008347677),(1417,93696436758871651297673241),(1418,3137748),(1419,1914091971422289968),(1420,128106796474565),(1421,584378126589245839213864673443),(1422,954870333856481429),(1423,1711436585461309493),(1424,911215751445781187544700256296),(1425,13691756725),(1426,13577366650333440614441),(1427,8781713157804047007941),(1428,115463853326510728799469615),(1429,15436071011),(1430,188022797180995),(1431,4949457655167451004376256423035032),(1432,873787398823288983),(1433,6936818045462571794589),(1434,13624737989),(1435,11437553315291882373142),(1436,1711436585461309485),(1437,11990725945674023698436),(1438,68727597793340),(1439,14056842373115293614154),(1440,8633886944255435137076),(1441,7464679435843839546930022219874344),(1442,855786745685754026),(1443,851249057170817080),(1444,107605761446326966176481300),(1445,188185324230183448801647394820),(1446,8117540287063797440665),(1447,12175256455500821782597),(1448,70728801847341623550705716),(1449,8080633286467893411994),(1450,14832804012),(1451,73752592523266994902417556),(1452,1067454278904684692),(1453,9003078578194030895252),(1454,103915929772194),(1455,64383085249239957565005972),(1456,121510733455532),(1457,74055377407511161772409019),(1458,7010609527555859259555),(1459,13691756731),(1460,1040432131183288470),(1461,102816619372694),(1462,9002970490151155998868),(1463,855784546662473897),(1464,1040435979809628329),(1465,1076489519061254295),(1466,113262516953269),(1467,131406606360702),(1468,113261375897726),(1469,14020088508102268641333),(1470,574474002033256276653447127206),(1471,846779546565230746),(1472,28110846084789156983209988),(1473,591801534625102036360774950985),(1474,4178617137600627886631051141259317),(1475,128657088299076),(1476,128651182719044),(1477,8633895950905604866101),(1478,231453774872612),(1479,128657827463236),(1480,70730278001253119644221508),(1481,1603410118593511460),(1482,1053910490646716452),(1483,210563725279300),(1484,3080404),(1485,196278529957950),(1486,4685959437364360675390),(1487,8633580689034272342078),(1488,231454445961252),(1489,116556756140094),(1490,15704506436),(1491,927846539149467806),(1492,959370086871089305),(1493,7859159753297432559780),(1494,195728774201412),(1495,206732078694468),(1496,810717759968600105),(1497,73752334228302721371627669),(1498,195728774234180),(1499,229263878668356),(1500,990912328102305951),(1501,837756402512601234),(1502,837739358068727866),(1503,1062978719843868847),(1504,196269134299192),(1505,1053968767715409982),(1506,68311208692247067823997091),(1507,1917037)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2473924,get4 s2473924 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2473924 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2aae0b8816913cd 0x2c6c55589c5001d 0x2aac5d349c586a2 0xd464e283511636) (w 0x271620c83cb009d 0x2c6e20e846707d9 0x13c1f680150fad 0x2f264f488ec974f)) (q (w 0x238a5e1cbc30421 0x20343204bcb89ba 0x237c2b788e4979b 0x12fc2608072979f) (w 0x18cc5db876697a3 0x29725e9c8bf176f 0xe9c3dd4a5d973a 0x18c05181b714ba))) (q (q (w 0x18a42b1809d00e6 0xe1c1eb854f0c42 0x29760518bba874f 0x2e2e4758b8b10fd) (w 0xa144e283a70b31 0xf5c5c4880d0502 0xe9e03b8ba70b36 0xeac1d38bc30b3d)) (q (w 0x9dc140838707ae 0x1dc5d384230a5a 0xd445e8850f0a12 0x15bc47143a79246) (w 0x1e344d0863311ba 0x15be5d2864d0f12 0x27162968ba31749 0xfaa5cec32d0f75)))) (q (q (q (w 0x1f5e008800d0fae 0x2e8e25f84c100e9 0xec5d3c3ab0619 0x18ac25f84c10072) (w 0x14225ddc9230a1e 0x1f5c5d18bc38a76 0x248c5dc83a51776 0x2eb21d3c351074e)) (q (w 0x19343c489a10c6a 0x625d6cbc11792 0x4400687630d36 0x2e6c2d94bbb96f2) (w 0x142425f87630032 0xe1c1eb89c51022 0x3400c49c59246 0xe9c1a889c497a3))) (q (q (w 0x228449a889e874f 0x2a407749c5913a 0x2f5e1e583e897ab 0x20345e68ba10ef9) (w 0xb9c1748365033a 0x25142844ba18672 0x2f661d384b900f6 0x2f5a5edc3131759)) (q (w 0x2cd42844bdd8832 0x26845d74bdf8842 0x2e9432687890f1a 0x224c18c887e975f) (w 0x2d065a0887497c3 0x23a44718b7b10f5 0x14225f1c8a111ba 0x12141d64be58972))))) (q (q (q (q (w 0x12e45ef8be5128a 0x1216562886c875b 0x2eea562c2b305d1 0xe741d6852d0a76) (w 0x2f221d6caab07ae 0xf8c0324b9b9736 0x3341088073036a 0x2d34267804d018a)) (q (w 0xb2c5a84bbb8c5e 0x1e345d68b93179a 0x19343c389850f12 0x151c5dd4b519712) (w 0x168c5ed8b9b16a2 0xf5c2968bc7173e 0x250c5a88b8a9727 0x2e4c21083e100e6))) (q (q (w 0x14b45e383d7173e 0xe94140827717b2 0x12e41a88387075a 0x1d21d6c3a71556) (w 0x2eba4a1c945079a 0x250c284852d07ae 0x12e41d689310256 0xe9e1a88387074e)) (q (w 0xbaa00ec01d0f3d 0x2dec43f43ad9646 0x21f25a8c8e111ce 0x21fa072c86701ca) (w 0x3944514ae995d2 0x23ac5d8886481cb 0x18344134b7b9142 0x22945a888ec8c1b)))) (q (q (q (w 0x1d944c2896d0c9a 0x17ac46c4b518ece 0x17ae47088b511ce 0x123c049c4c10125) (w 0x250c284448f801a 0x27443b549439022 0x2a745424b938ee6 0x18c57f4a9d850a)) (q (w 0x4428783eb0c4e 0x2a125cdc9230fae 0x125c04e8a8580c6 0x2e6c5d185091222) (w 0x2e6e4918bb9153a 0x19345f08bc10ae9 0x23525c6cb8d0f12 0x2e7e47588e91796))) (q (q (w 0x167c108819d171a 0xa041c3839d0756 0x12e426780c504ee 0x133c52e89e70a5a) (w 0x158403984210846 0x23cc593854f0c42 0xf5c1428bbf153a 0xe9c5cd8aab0972)) (q (w 0x1084267427786a2 0x142c59a8a5d0503 0xf9a54ec4b90a12 0x2bfa542cb27150a) (w 0x4b4030805f011a 0x2be2046cb350a1e 0x1d43b58b2793a2 0x12e41c3808d07c2)))))) (q (q (q (q (q (w 0xd441d38b9b1556 0x2a12046c52d04ee 0x201c24b8a5d0502 0x2a740468015001a) (w 0xe9c5cd8aab0972 0x2e9a140c27706a2 0x1424224882314fa 0x321d2c3a50972)) (q (w 0x18941d2808d1222 0x2e6c55582810c42 0x23613b8351074e 0x143431383570b89) (w 0x23cc03942778a12 0xd5c2874281850a 0xa162df85c30c4e 0x125c008852d1725))) (q (q (w 0x24c13b8281050a 0xd441c389231772 0x2be213bc08d074e 0x1d41c385e9136a) (w 0x20ba140c76b00e6 0xa042e085610dde 0x1d41158a3f0ed6 0x1c1c4088abb00e6)) (q (w 0x2aac04683a706a2 0xe64046428184ee 0x1e2450689c2874b 0x153c2b0882f0c9e) (w 0xd5c00885c50ec2 0x143c2f4849716ee 0x12e41c38b35050a 0xa16555848f0a5a)))) (q (q (q (w 0x1dac03a852d164d 0xe1c14283e10c9f 0xe9424783a706a2 0x9dc555808d0502) (w 0x9de1bf82ea811b 0xa060a381690259 0x26a44c2863f179d 0xa0425f8510850b)) (q (w 0x2344918405002a 0x2e62140c08d0a86 0x238a1a8c73b0eda 0xa121d2c8e9077a) (w 0xa161d289d3178e 0xb9a1d2c1dd0b31 0x2c8c17343a7865a 0x23428e8280877b))) (q (q (w 0x150e1598b9c8503 0x8a400785690e31 0x201e24b80108e33 0x2b12411c3311589) (w 0x27c44384911865e 0x1924e1c8971186 0xae40384a858a42 0x232555c62d1006)) (q (w 0xad413b4b27880a 0xa1652f828484ef 0x21f444880bd10a1 0x239c51888ec817b) (w 0x23428e8b269463 0x2dde11585c4964f 0xd4445e85b31175 0x201a2d9c3d706a3))))) (q (q (q (q (w 0x23cc1ab851102e2 0xf3425f85c5177e 0x14742d94171879e 0x2c9c0b8808d06af) (w 0x14741f5408d8502 0x17e446d417188d6 0x17b4468428191a6 0x2282140c2810bde)) (q (w 0x1e44a245f98c66 0x4b2403c509153a 0x6a443e4b27801a 0xf9c2358508971b) (w 0x2a4c4e04b93966a 0x273c44e4a939116 0x1cec18f8950939f 0x23ac4498bc910a6))) (q (q (w 0x2a4c1c489ce92a3 0x228c1c48890939f 0x2e6e54a86349733 0x3400388210621) (w 0x2e760f28310800f 0x1d9c5d1c9a9139d 0x2e9e5d686351732 0x2e9c54a8b4d1541)) (q (w 0x202c4e389c0975b 0x2374474888f0ba2 0x13ac54a4baf9142 0x2eb65d78ba7175a) (w 0x161e31685870621 0xcbc4888203061d 0x27f25d8c5870b42 0x2972057c50f015e)))) (q (q (q (w 0xe244424a5d82d6 0x14343a0812c9773 0xe40ef8a7c9777 0x2b620efc30b0612) (w 0x29742874a6194c2 0x30c0394ad98a12 0x17025e0c065046a 0xd325e4c569045e)) (q (w 0x12dc5d34bcb86d6 0x161c0db8ba5175e 0x27f43b48a470026 0x143c56c8b0d0a5a) (w 0x248c03080630a12 0x167c1eb840507d6 0x2f3e2488944896f 0x133a5d6cbad1715))) (q (q (w 0x2f66403893114ba 0x168c21084b702e2 0x166c14244b7811a 0xa16289846b07ce) (w 0x2e5e1408b970c91 0x1842cd80af0a11 0x2be1f5804f1246 0x2d463b38ba316a1)) (q (w 0x18ca4e3c9c7139d 0x2e245d78ba116a2 0x2d4626e888c939f 0x243c5d28a13175d) (w 0x2f740ed85990bd2 0x14b429e853b0c1a 0x167459a83d717ca 0x2e8e0da8baa9743))))))) (q (q (q (q (q (q (w 0x291c2c389cf1749 0xf9c2ce80610ed2 0x14b40b584210986 0x2bc403893117b2) (w 0xf5c25b828507ae 0x18945ce40af811a 0xf5c4918b90850b 0xc2c00981e6896f)) (q (w 0x5fc1da8769025a 0x153403c807b0b32 0x18842848945179e 0x1064210859f0c4a) (w 0xe20bfc5a3083a 0x2a413f805f015a 0x79414285990ed2 0x5ac29d8bad0c1a))) (q (q (w 0x18bc498817f0a5a 0x188404683d7096e 0x168c20c859f015e 0x5fe2628404815b) (w 0xc24188833717a9 0x2b843be41e783b2 0x297c5db88e917c6 0x14242cd89230c5e)) (q (w 0xa160bf83d71726 0xa042b789c70c91 0x166c5d28b6f14be 0x2e2402786310fae) (w 0x79c003441987ae 0x1c5cb8b8a800f 0x18bc5d0859b14be 0x14ec4a2850f0832)))) (q (q (q (w 0x2b4142852d0a7a 0x2bc310862502fe 0x1e5e3808d07ae 0x2f4a056c4b906a1) (w 0x2b400340af94be 0x8bc57f400787ae 0x248c03185c5161a 0x158439c840507d6)) (q (w 0x182c0b58b2682ff 0x2e4c2df8b5300c2 0x15840bf8b3507ce 0x234a142c59b0e72) (w 0x10662bc85510baa 0x21e2093c12700e1 0x66a25bc89f1452 0x294c00c44c58452))) (q (q (w 0x3451f882f001e 0x74e0e9819a8adf 0x21f2306c9d90add 0x74c0394631960e) (w 0x1bbc5bc41d3844a 0x1bbe51f882f001e 0x1bba3ebcb2b1461 0x19243eb46ef801a)) (q (w 0x1d9c3b289a912da 0x25160be8758900f 0x271e44d880b1111 0x17bc446880b113d) (w 0x26a44b687d7138e 0x273e3b38765100e 0x189405849d98c66 0x10642ba4a31899e))))) (q (q (q (q (w 0x25b43eb864b1732 0x10663b387651352 0x294e18c83251081 0x2e7c20c86350c62) (w 0x9742f4860b033a 0x2c9c18582250b82 0x189431780650ed2 0xed41d983b70c42)) (q (w 0x153454e81410302 0x107422484431246 0x2e4c284850b0842 0x1c0b8808d07ae) (w 0x170413d8598876b 0x161a1dbc5610c16 0x1d343bd862f0566 0x2de432789f10712))) (q (q (w 0x3453e800f15ce 0x2340bf8285076e 0x1c1da853b17ba 0x16fc13f85c482ff) (w 0x17041128bc084ff 0x89613f84431792 0x5260a4814b0771 0x1940d7806d00e5)) (q (w 0x18d418982110292 0x17a41418279100e 0x110c5cf84cf044a 0x273a036c6ef04fe) (w 0x844189863513c6 0x52613d82730102 0xc644488a671119 0x18d418983090c62)))) (q (q (q (w 0x17042f48283100e 0x1b4312862f0292 0x5c41eb827f1246 0x2762036c6ef173e) (w 0xf5c491850f03ce 0x7644ec41498a5a 0x16f40328295050e 0x133c56c80c30b76)) (q (w 0x15a4039814907ca 0x108c03686210c52 0x167c5cf86ef0842 0x14b429d817f0b3a) (w 0x5c404683d7076a 0x10743a0406d800e 0x14f45c9850b0842 0x1432036c17100da))) (q (q (w 0x526096822f092e 0x2eea0bfc33905d1 0x171457f81490a7a 0x18403184210b7e) (w 0xfac0278b1b1246 0x189c25c84c1080a 0xe2003c00700da 0x20ec3ea406d8142)) (q (w 0xaa444740a1904e 0x41e0be81068293 0x88208fc11f00c9 0x7661a6834b04d2) (w 0x2f0a0f3c53d0b4d 0xec00542258892 0xa5c12e42838072 0xa16224869484bb)))))) (q (q (q (q (q (w 0x143214ac95b113d 0x2dea14bc16f02ce 0x2a401c434b8c66 0x22744f888768153) (w 0x227c4f88878869b 0x296c14a889c876b 0x2c8c19c8baa852b 0x10662e68612876f)) (q (w 0xc3a20ac9630829 0x2d3220ec82114fa 0x27742c1450d89d6 0x16ee0758a7c8b4f) (w 0x27020f2c1e50611 0x1c437745bd8f1a 0x3ba318c07300ea 0x6745d54297852e))) (q (q (w 0x9fc307464f86ca 0x20dc03a86958b7e 0x201e5e2800e8e83 0x183241dc3930429) (w 0x1dcc039807500e2 0x258e0ce85788c1b 0xf5c3c2883706a1 0x273e00389230126)) (q (w 0x273a4ecc9851799 0x89c31849cf880a 0xf941bf806506b6 0x31406682b50b3a) (w 0x278e31784b9099e 0x161c296869b12a1 0x1d8c01c89430032 0x1941ad822b044e)))) (q (q (q (w 0xad41eb83e506fe 0x133c06280cd169a 0x161e4f1862f0972 0x15940d881d7100d) (w 0x20cc2df4951856a 0x1dac5c1869b0ec6 0x25443b087750032 0x2e4c586852d0a76)) (q (w 0xf5c2c38b350b46 0x18bc25c84cf018a 0x23400389cf13c6 0x1dec06f8a6e8b0f) (w 0x1dcc3b087330e62 0x6c40bf47338a5a 0x2ec45c985a10e66 0x143459a8093052e))) (q (q (w 0x161c21084c3056a 0x273c25c862f000e 0x20cc51e4297811a 0x18cc34d8a410ec6) (w 0x25443b980190ed6 0xf5c29d82970b46 0x14b459a8b0d0126 0x161c21080071726)) (q (w 0x2ea214bc9cf0972 0x9da2c3c2b506f2 0x131c5b0837f150e 0x273c317829708d6) (w 0x9de003808d056a 0x2d9214bc23306c5 0x1686032837f86f6 0x1cb431985d515a5))))) (q (q (q (q (w 0x1dcc3a687750032 0xf5c05688370e67 0x166c49184c1000e 0x2b625c8277009e) (w 0x1c1eb874106a1 0x12e449184c10c4e 0x2e3443340ad815a 0x2546113819a8e83)) (q (w 0x643b1869b0ed5 0x201c0f0800e939f 0x28f616088078aca 0xf5c4a1852d139d) (w 0x168c1f285a0939f 0x168616089310246 0x166250dca1b1799 0x286a52dc493092e))) (q (q (w 0xd6c14383650bd2 0x3c403822d0416 0xb045d28b8914b6 0x8b629681d70aca) (w 0x201e4ad85ed1321 0x16842cd822d1725 0x24c4094812b139e 0x1c04683d70b66)) (q (w 0x2044399422d815a 0x9c19189748b43 0x1d3400c876b0e5a 0x132451840278ee6) (w 0x123c316892302de 0x9c161812b0126 0x168c21085a10a5a 0x1584056827707ae)))) (q (q (q (w 0x9e11680070012 0x17a41ac8b8512e9 0x1d3401d80390ed6 0x16fc2e2852d0ee6) (w 0x2e4c5a98093161a 0x166c0278b3507ce 0x1ce40568277004e 0x8b400380090ac2)) (q (w 0x3c0948362804f 0x2401382c10466 0x1c046822d0e72 0xc64187877a804f) (w 0x13e01c803b0626 0x142c230812300c9 0x2b0c3b5422d8a12 0x1d343988763009e))) (q (q (w 0x14b456780930ee6 0x1c13b808d1286 0x8b21acc027015a 0x1922116c2c106fe) (w 0x25b44f4837f8502 0x13263be87770f1a 0x89c03283e506a1 0x13245e6836506b6)) (q (w 0x14b416083d71712 0x8b4567850f0246 0x1c1ac80ad011a 0x15ba113c0270b3a) (w 0x1dcc039804f12d2 0xdec1ad82c112ee 0x2a6c22481290456 0xf5c40885090a16)))))))) (q (q (q (q (q (q (q (w 0x2b40038277011a 0x2c2116c227004e 0xb0414b435182de 0x143c1aa85c4852f) (w 0xd4c039805a86b3 0x17bc4ba405b8586 0x1cc400c876b009e 0x123a027c7730e9a)) (q (w 0x1940a5804f06a2 0x16c1b1822b0462 0x141414b82850a5a 0xb04545405b86b2) (w 0x18a42828a4c8297 0x20dc282829686a3 0xd74161860c852f 0x8b414b83d70a0a))) (q (q (w 0x89c013808d000e 0x89c05682850d2a 0x24c3064353804e 0xa5c1eb835306a2) (w 0x2340038227045a 0x118402d4353804e 0x183c2e1405b86b2 0x143c039807506aa)) (q (w 0xd4c02d83510126 0x9dc046822d052e 0x89c01380ad000e 0xa1413f8010804f) (w 0x97202dc4bf161a 0x8342a440938446 0xa6c29d80110126 0x238c33889c08127)))) (q (q (q (w 0x23404940ad91ba 0xf8c03283e10b46 0x2e3c1f18b670246 0x12fc2878b0d07ae) (w 0x9c1e683cf00b6 0x238c2e580ac8127 0x6a442d40ad91ba 0x26845cd420d90e2)) (q (w 0xa5453c8789020e 0xed43a4834c820f 0x2e9c5d742238696 0xc4c19c83331716) (w 0x14ec00882990772 0xcb417142278a5a 0x2e940568223020e 0x168c0db84210846))) (q (q (w 0x14b400b83d7044e 0x27f40a0805f028a 0x2b64586808d002a 0x143c04983cf00b6) (w 0x24e01383cd097e 0x1422056c31d1109 0x9c1e684bf0126 0x27045688860804f)) (q (w 0x24c4e088768127 0x14ec29e80108127 0x5060b88026820f 0x14041e7827f020d) (w 0x19220a0c141004e 0x9a0a2c8c3162a 0xf5c5c341718a3a 0x5060b881410a5a))))) (q (q (q (q (w 0x2ba111c2510b89 0x14840328b7707ae 0x11ac0b8809d1246 0x1a540574227804e) (w 0xf5c113812d00f2 0x248c2888015013a 0xfac25f81410a42 0x2be013846b02e2)) (q (w 0x25b448589171109 0x89e44b86350eca 0x2f1c31f85bd0ef9 0x14840328b771176) (w 0xf5c491809d1182 0x5c4013846b0a26 0x22844f2863e813b 0x22f411385d5111e))) (q (q (w 0x26041dc83131186 0xfb4460859b1386 0x944126851d1632 0xd5c47989130bd2) (w 0x1da4096806502c2 0xf341e78511028e 0x2740038015097e 0x9c2358513011a)) (q (w 0x132a003c0af0282 0x147c54240278a3a 0x2765df86ba811b 0x2be20a0c2bb1549) (w 0xecc2a64147801a 0xdec078895082c3 0x5c64c28a2081e3 0x1424091843f00c9)))) (q (q (q (w 0x192a113c4bf0a16 0xfd4459422d8f2e 0x9765b089e684a3 0xd6a13bc2bb16fd) (w 0x192a142c37b04a6 0x2d9c13b42978502 0x216418e88808697 0x12e428e850c869b)) (q (w 0x104c22b84a086a3 0x7140fe43538822 0xc8c193883e83fb 0xdac151834886ab) (w 0x198438d835286af 0x1cc196841c86a7 0xc64442435980e2 0xc6444143b390e2))) (q (q (w 0xbdc2f143eb90de 0x156c2bf42f787ea 0x10860748038883b 0x2232211c74b0f15) (w 0xc2a22bc89f1206 0xd140b8446196ea 0x6a426d41718f0e 0x123e1cb835a868b)) (q (w 0x1286159832d0611 0x91c22d813f1295 0x197432883930f8a 0x25b426d89e113ea) (w 0x1d944d48985125e 0x2d3a264c7670eda 0x93c3e9450188fa 0x132c1f089e2849f)))))) (q (q (q (q (q (w 0x18bc25c84e90a3a 0xf5c50880ae8a0b 0x12e427480268a93 0x177c0158a4a804f) (w 0x192015c9851352 0x117c2b8456f8456 0x16ce2b3879c8b43 0x192c132826d03f1)) (q (w 0x48c2b741f995ba 0x2bea091c35d06b6 0x4f416c4265801a 0x16f65b08aba8adf) (w 0x177e2b482c11211 0x140e313850316ed 0x18c0da82b5076d 0x259416f866c876f))) (q (q (w 0xb5c0d181d885bf 0x2adc362813d0266 0x28a457e864d1602 0x26ac348802b12da) (w 0xdac3b38765130a 0x2d9c5b1460d8546 0x48a307c4b90996 0x6d4108465196ce)) (q (w 0x1d1c39a46718672 0x1c6e13e835c8d77 0x2d32396c2c106c1 0x1374460473189da) (w 0x74c3774733917a 0x8cc0cd41d38e0e 0x6bc0b381d28e73 0x6040248065021a)))) (q (q (q (w 0x33c2218631067e 0x189431781430146 0x13344bd85090c42 0x15241128707004e) (w 0x1d9c26489a911b6 0x13743e1882d0aa2 0x14b4274851d0972 0x15dc0c080ce835f)) (q (w 0x13342a6862f03a7 0x12e41f284a9004e 0x18ca264c4e90a3a 0x41c37741af835e) (w 0x290c25484c903ce 0x21e4306889f0c1e 0x17a411283870c5e 0xdfc32689c9004e))) (q (q (w 0x25b42a48649151a 0x15443b387651352 0x137440087c3105a 0x18cc274851d0972) (w 0x16742cf8733035e 0x123c3b44107973e 0x434040825714f2 0xcfc0c080490422)) (q (w 0x50c4fc80cf0536 0x6f4312862f0aee 0x15244dc8027099a 0x1d9c3b689a9125e) (w 0x13a428e84b90aa2 0x14b439986330992 0x23945cf859d0b3e 0x17bc52040cf820e))))) (q (q (q (q (w 0x41c067863311ca 0x116440b40cf973e 0x1844325824308ba 0x2d0a083c13f0c26) (w 0x1b24395851900aa 0x4fc08385f70d02 0x28e44b6863f0c82 0x1d9c3b68765130a)) (q (w 0x17543de87f9104a 0x13c431985390a6e 0x41e46b88d303da 0x2bc1f28ba30bcd) (w 0x18bc4e380270566 0xd941c388b90a0a 0x26144b686410c9a 0x175408387670eca))) (q (q (w 0x16745cf88d711a6 0x18cc2cf8339019e 0xf840274027973e 0x113c091860f0586) (w 0x177c45c84e90d7e 0x4fc44d85e9070e 0x2acc326851306ca 0x190433687eb0c92)) (q (w 0x1d944c2896d0c7e 0x1ef441284f10ece 0x21d446b88d30baa 0x33c08380270c66) (w 0x9e5cf859d0b3e 0x1afa027ca1711ad 0x18fc123813f08b6 0x20e427889850c82)))) (q (q (q (w 0x266c3eb85d50f9e 0x236447387671352 0x2e7c319802711da 0x2be2a888f6804f) (w 0x33e43683251085 0x1b3a083c4d70c91 0x12fc2d941238e1e 0x159c225805a835f)) (q (w 0x5541b58ae680b7 0x123e4e584b683cf 0x18fa264cb9511c9 0xa6c1dc4505952e) (w 0xef619c83bc8a93 0x15de19c81b105c5 0x1676006800f15ad 0x432091c123051d))) (q (q (w 0x27ba0b2c16502da 0x20645a5459f978e 0x1836088834e8b67 0x18322d0c45b0b41) (w 0xc5443d460d843a 0x230c5dc8896862b 0x26a44c280a48c1f 0xacc5ba81de814b)) (q (w 0x1d265de88a48ddf 0x230a331c5d50cc5 0x3c5e847338e66 0x1dae23785e68e9b) (w 0x1dce47285ef11d9 0x3421dac3b511cd 0x1712051c0a30286 0x192a068c27f0326))))))) (q (q (q (q (q (q (w 0x12cc4a641438f0e 0x1e5e04a81d884ff 0x25da00dc25b0035 0x11445a7425b856a) (w 0x1f4e03d89828f3b 0x2cca280c4510a01 0x159434e47d78566 0x205e1518bca8d3b)) (q (w 0x2eca338c29b0ce1 0x15642fd48258c5e 0xd6603a83588bf7 0x1fba2cec0110b39) (w 0xb0407847ef80be 0x16ce3d785b281e3 0x222377c32d0ddd 0x252453a40898a6e))) (q (q (w 0x1cfe4a4873e906f 0x1fba1c0c3810fad 0x17340b847d7870a 0x44007876082e3) (w 0x1d2445145cd801a 0x1fbe2ea88e68ec3 0x224241cc2a91559 0x159c4f948f396a2)) (q (w 0xe1c2f485de9213 0x1072489c64d0c92 0xaec184441d87ee 0x24c64ae82369247) (w 0x2c2399c7331171 0xfb2058c0bf01ce 0xe8452443ed88da 0xf3c51d49438576)))) (q (q (q (w 0x2b5428543cf8856 0x1c6c1b0494d8a22 0x18402f85e68e37 0x21fc57a887c80bf) (w 0x23cc444495190ea 0x1374426495d9126 0x1d8444d49779092 0x89e04682268ec3)) (q (w 0x19324bdc2310bc9 0x25dc42840f381e6 0x2686139835a9307 0x12562c984950b29) (w 0x26e6248848d0b21 0x16524e1c5ed1175 0x192a4e3c03b007a 0x172c2a985ad0846))) (q (q (w 0x10041ea44238bda 0x1244246869c9397 0x270e4e188bc891b 0x9d613c82750b25) (w 0x171a13cc93106c5 0x182c50449318c16 0x27862b1862c939f 0x23a24f1cb6706b5)) (q (w 0x29122e8c8dd0ba2 0x26bc43349e582ee 0x32c17149ef90fa 0x27e625c8b2e93e7) (w 0xf524fec4b30dc9 0x1bf43ce4a0987fa 0xdac44f445588aa 0x2f3237ec8e510f2))))) (q (q (q (q (w 0x4b22d6c5ad1272 0x186030843f00e2 0x20fa096c33f0ef1 0x235a27eca5309fa) (w 0x47c12e4779937a 0x976317880e823f 0x1662407c03114ad 0x1ad40d6493987d2)) (q (w 0x223418c8878835b 0x230447c88bc8d6b 0x34030844c937b 0x186006894d153e) (w 0x113631a89d90ecd 0x44006800f0ec5 0x1d36008874c8ec7 0x11d43ce82610245))) (q (q (w 0x24f430881f30482 0x1c7451c85731256 0x1e1c3c588070f1a 0x154c2e589750f12) (w 0x23942f6895b0d36 0x14b427888ed11be 0x17b4495412391d2 0x22043f5886a84c3)) (q (w 0xe9631483a48d37 0x61413182410d6d 0x19dc25a86be830b 0x168416483730dca) (w 0x26142a989f50cba 0x26a426d81a312ca 0xa9c05a82d484c7 0x23e447346b7864a)))) (q (q (q (w 0x201e00a80f48f3b 0x24ae5918ab100c9 0x10b4215817d08ce 0x5f619f80490eb2) (w 0x8624a6c2010b29 0x1924ecc1db0532 0x10ac2338b230a92 0x1d641fe80c7085a)) (q (w 0x39c0b6817700e2 0xcfc0248a8909de 0x26dc07a40e78b36 0x32c05f848b079e) (w 0x29f41ff817d085a 0x1242cd89d901ce 0x39e39984ef067e 0x3d423582b90779))) (q (q (w 0x2d7c0bb84d10e62 0x39c3ad80cb0c5e 0x1cc20bec4ef067e 0x2d7c26883bd08d6) (w 0x13bc19f80cb0c5e 0x39e0be82b301ce 0x39e073804912e5 0x5f6319896b1375)) (q (w 0xef6314862b07a9 0x6e2073c4ef01cd 0x6e610c82170536 0x192037c5d700dd) (w 0x1c5457743cf9746 0x18e449984da88cf 0xf3411180648e2b 0x6c0a7856708d6)))))) (q (q (q (q (q (w 0x88e2938a8e829f 0x16142c185f31599 0x2c221e6c0e11202 0x1fda17ac0e105ea) (w 0x14bc391475b8952 0x1a1436b47238ee2 0xe1c141877a8daf 0x10743258539079a)) (q (w 0xb42f78a170bc6 0x1e041fa86f908f6 0x24bc4b686ed0e9a 0x34319876d0eca) (w 0x20bc0a38011001e 0xbd44bc43cd8b9a 0x56c138828311f6 0x1c043248771070e))) (q (q (w 0x1d944b686ed102a 0x11ec01686330ece 0x3c008800d0df2 0xa0e29784af028e) (w 0x51a17ac95b0e99 0x20cc05045e38c66 0xf432482f50bd2 0x25b4006800f0022)) (q (w 0x15424e8b2085eb 0x1a0437d86c90a32 0x1be4016899911f6 0x3400c88f9027e) (w 0x16743208011001e 0x940f347f7828e 0x19043fb877b1362 0x44007800d0b3a)))) (q (q (q (w 0x14dc4c281ed14fa 0x25b451f82f50a72 0x1d9c3b687651472 0x17341e682830bc6) (w 0x127c22e890683cf 0x23e4308861308b2 0x1be401680190b3a 0x1d944b6876d1472)) (q (w 0x3c00681470c66 0x192429c85370022 0x18c42cd85970bd2 0x2084319876512da) (w 0x3c008800d007a 0x1dd40f38407028e 0x2de4008800f001a 0xa0e4da814683cf))) (q (q (w 0x3401e85610141 0xc4217ac011001e 0x1140fe41418282 0x37c07083f9122a) (w 0x1574376898d05ee 0xbe40ad855b0b0a 0x24bc2c0861b05fa 0x242c0e3831d0eda)) (q (w 0x285c3a640458eca 0x169a0fec14716f2 0x12c40fe853909ae 0x1be423d87810966) (w 0x24bc008800f001a 0x18cc3b2896d0eda 0x51c0f3826516f2 0xe5c0a041fd8c32))))) (q (q (q (q (w 0x50450187288283 0x29f441086ef02aa 0x1dec0f3826516f2 0x506008800d001e) (w 0x2724300847f0b09 0x18cc0fe8aa685ef 0xfdc2c141fd828e 0x18cc3b6892f0c36)) (q (w 0x51c0f38265038e 0xbfa188c14103fa 0x1964519839101b6 0x180c2c3869f0622) (w 0xaac50781550e52 0x186c15082a9055a 0xc740e382f703fa 0x1be423d802d0282))) (q (q (w 0x24bc008800f001a 0x1d94485896d0eda 0x79c1328b790c66 0x3c0068785028e) (w 0xbd441740db8022 0x6fa0a0c5e901b6 0xb54168813b0496 0x189c2b08060837f)) (q (w 0x36c4178011001e 0x14b429787270142 0xf4325864d0bd2 0x1d944b680db105e) (w 0x3400781470c66 0xd643bd40618022 0xe1c501838902aa 0x3c006872900c2)))) (q (q (q (w 0x1860f382650022 0x8e409f85a11695 0xd6c11b865d13ea 0x209c2a788330ac2) (w 0x36c41786f908f6 0x18cc3b389851352 0x96c1a08147147e 0x441c3806106f2)) (q (w 0x2860068155001e 0x251c09f84591695 0x11ec2ce88f90c82 0xd043b389850df2) (w 0x5541ac8979063a 0x1841c38019164a 0x9940078011001a 0x28e405085e903ce))) (q (q (w 0x28fc0a386330eda 0x4fc0d383748033 0x1bac32e89f509b6 0x99437c802d01ae) (w 0x1d9c4c289a903ce 0x4400680610682 0x19343258539001e 0x18cc3b2896d0032)) (q (w 0x209a016c147147e 0x192c2f4802d1066 0x36c417800d0032 0x51c319876512da) (w 0x18c2de87848033 0x27e427584ca805b 0x147428485b5000e 0x19445b1862b0f0a))))))))) (q (q (q (q (q (q (q (q (w 0x1ea4393802d16ce 0x19242968387058a 0xa0c030876512da 0x208401e85950282) (w 0x36c4178561104e 0x18cc007800d0022 0x1d8a003c019028e 0x99400c8007068a)) (q (w 0x18cc3b389a903ce 0x1e5bc8147147e 0x361c683d30b29 0x1932007c11703b1) (w 0x1f92008c64904e2 0x6601880330e22 0x1dc2016cb610e61 0x2af201ec701129e))) (q (q (w 0x25b4485880b09b2 0x286126829c80c3 0x36e266862309a9 0x5060c084ef0259) (w 0x6c425e84bb0fa9 0xbb4236817f09a6 0x1584317876b0bce 0x24e20a3c33916b2)) (q (w 0x179c23684d30976 0x1ec30581db0ed6 0xce45ac85610c5e 0x6c403841558b36) (w 0x1f8c31584bb02fe 0x11b430484d3000e 0x18bc3b585e7028e 0x55419c8b590ac2)))) (q (q (q (w 0xce45ac85e6828f 0x5fc0d889c682ab 0x18bc31584bd0976 0x5fc5ad815482ff) (w 0x51e2b0862f028e 0x28242c7804d042d 0x18c23282ed07aa 0x5562b089cf0c56)) (q (w 0xf84032804d13ad 0x16d42c8417f88da 0x86c02683fd1412 0x5fc0aa80650536) (w 0x3142b08339138e 0xadc31580cd0196 0x202a0aac14705b6 0x228429784af0e42))) (q (q (w 0x23ac42788cb111e 0x221c59b889882ff 0xc020f3c7010fce 0x79c429889301be) (w 0x18cc3b2896d1216 0x5ec1dc838702fe 0x1c15982b5053e 0xec0d783bd088e)) (q (w 0x19c40de81db0b1a 0x32c032804d0536 0xadc19c8147019a 0x15ac591859b0572) (w 0x84414c82ec82f7 0x15ac19c858d0b12 0x1d4039800682ff 0x5fc1de8aab00e7))))) (q (q (q (q (w 0x32c16d804d0ad6 0x18c232846f09a6 0x18ac314862f02f6 0x1d62cd82b9056e) (w 0x162c065804d0ce1 0x15ac2f387db028e 0x1d42cd846d07ce 0x1d40aa856a80eb)) (q (w 0x2a6459183ce80eb 0x1ab404141478672 0x18bc25d89e082ab 0x1c4039417b80ea) (w 0x6c4039c17b00e3 0xce41738bab018a 0x2dc20bdc0750c5e 0x12f4269417f96ea))) (q (q (w 0x8420f3c62f018a 0x164c2cd804d0762 0x9740cd856b0b6e 0x1cc0eb81b10aca) (w 0x11bc0f3833902f6 0x1ce03a814708da 0x213203ac5ed11c5 0x1c20bdc88d063e)) (q (w 0x224a0f3c4c1097e 0x1a0fec853063e 0x8de0ed820713ca 0x4061dc81010421) (w 0x8464618b150c95 0x27fc125c5c70bd2 0x96e1c38561056a 0x9f4132c39b000d)))) (q (q (q (w 0x1004125827d93fe 0x96c173862307aa 0xe1c2bb856100e2 0x2c2125c3390772) (w 0x1a058c2b902d2 0x5a62b0827d1262 0x80e2c882030b31 0x18242e3804713fd)) (q (w 0xb9c31180b102d2 0x15841dc824b0572 0x842058c3390aee 0x5b40b3835f0c1e) (w 0x17a42db817f000e 0x8242c98495020a 0x2c414c820b0402 0x1cc07383ed0ac2))) (q (q (w 0x24ac23282e316b2 0x2c60c0833900be 0x416304860b000d 0x8420b4c20b1299) (w 0xce40b483b9070e 0x66a0b4c1770ac2 0x188c1ea807103ae 0xef4555420185ca)) (q (w 0x5a410086250c56 0x1c05f85610672 0x17a42da860b0b6e 0x2c403980e707da) (w 0x225c02c863282d3 0x1ed445e88bf116e 0x2304461881f0fe2 0x1c0d7839b0403)))))) (q (q (q (q (q (w 0x76c0eb803b046e 0x15840b485910b32 0x2fc03980e707da 0x188c17241698162) (w 0xec22383d5077a 0x1824101859903ae 0xfb42b0833902d2 0x2c405f807301ce)) (q (w 0x1e54023879a8077 0xf442b080730b8e 0x11c11a41698076 0x1e5413e81010532) (w 0x158403981690b8e 0x10041e880170162 0x512080c3390076 0x179c3b5846911fa))) (q (q (w 0x84c0bb81030536 0x16242c78007042e 0xce408085e90c16 0xec20080b100e6) (w 0x40e0b783fa8203 0x40417082db1249 0xee01d80b107a6 0x188c3b58ad90401)) (q (w 0xb9412985b90466 0x75c15b81b10336 0x2c405f803b00e2 0xee2b080730672) (w 0x29a058c45711cd 0x6da053c6230c56 0x10f400340bf84b2 0x4065b985bf0012)))) (q (q (q (w 0x51642985ed1095 0x18bc0668529099d 0x58e0b1854c82d3 0x784117860b050d) (w 0xe2c325419b800e 0x8cc39641af8c06 0x137421d89ba83c3 0x1c1c40880708403)) (q (w 0x30e06180708407 0x22aa104c5ef0f51 0x82e45788b309ba 0x8462e084910b89) (w 0x73a109c0df0079 0x18fa11bc5510aae 0x15941c6424b967e 0x5bc0034259802e))) (q (q (w 0xb0c038425b8926 0xadc15c807084fb 0xa1e30a88608507 0xe5c43489f110b1) (w 0xaec4d0829c853f 0xab4126835a855b 0x2cf2126c2bb0772 0x9e42b081010b92)) (q (w 0xd8c0cb827b03d2 0x28ac52189088203 0xaec184800703be 0x24bc100885e832f) (w 0x80c3b684ef03c6 0x129429d86330a9a 0xaec18481bd032e 0x1c9442f4197811a))))) (q (q (q (q (w 0x14b4113807103c6 0x1ddc506896d12b6 0x65c4308a210efa 0x3a40de8101025e) (w 0xdf41498b6b0612 0x9341b2837b16ce 0xa7c41e82bb0302 0x218c43489f110b2)) (q (w 0xc4c550832510ce 0x14d428040e990aa 0x87c363870f00d2 0x1fa4034410188fa) (w 0x3b401c41979032 0x3b64c188528073 0x29442b1856500e1 0x2bdc2bc41df8c52))) (q (q (w 0xa840d4865283d3 0x1f6c3db85be8403 0x32c4114203966a 0x1c304882a844f) (w 0x604277854c84f3 0x9f6160827c84f7 0xa2e255828b1321 0x1c213cc9cf04f1)) (q (w 0x100a14fc7e30ffe 0x12447842ad802e 0x3d600980f4856f 0x4ba077c01301dd) (w 0x5409740138026 0x5600a80d2825f 0x1c2048c09100e1 0xafc03840ab8156)))) (q (q (q (w 0xae625e807081a7 0x1c2095c12b00e1 0x49403840c18182 0x4860908070824b) (w 0x34a038c0c500e1 0x12ec15c40c5857a 0xae647780c481a7 0x2c4a016c4b90059)) (q (w 0x16942d642bf8552 0x1fac34683568587 0x158c2b2806c85c3 0xbd6015883a85db) (w 0x265a17bc0d509cd 0x200c03843118a6e 0xd5e0b680ee868b 0x7744878333126d))) (q (q (w 0x2cea1acc6250c42 0x14143208837027e 0xd8e3d78819152e 0x26a44c280990cda) (w 0x121419186350ece 0x101c450835910b2 0x225c451862f10da 0x2641b143599102)) (q (w 0x19b44d48859090a 0x1b3a1b1c98510da 0x185c2fa828f032e 0x8520cbc8a1128e) (w 0x7b40cb845912fe 0x21b418c866d06c6 0x1ebc40c87e90c5e 0x4fc450889f1332))))))) (q (q (q (q (q (q (w 0x14144528a970c82 0x1d9c4518897130a 0x25b4535876d1472 0xd6420388a50eca) (w 0x21b40738842842b 0x228418c831f069a 0x85431a437d85de 0x8561ac837d1142)) (q (w 0xd66436862f112d 0x1b944cd82c90c81 0xdf62a889a9130a 0x8541c5c7491135) (w 0x2a5c1be42159146 0x22643b388a3095e 0x85444f857b004e 0x9e450863306b2))) (q (q (w 0x225c31783631145 0x226c2cd85f90ece 0x9e2038215004e 0x36c35b84eb1085) (w 0xf5c33b80b30cb2 0x26ac5688adb05aa 0x15543b389a9130a 0x26bc31a861b0aae)) (q (w 0x20643f483230352 0x18ca10ac8a10f5e 0x220448783870e0a 0x36c05982d50632) (w 0x1adc452884309d6 0x186c2ab86770cb2 0x15e42b98adb07ae 0x26a44c289ab0f66)))) (q (q (q (w 0x18943d788190fd2 0x227c54b821510b2 0x21b44508027112a 0x281a1acc8a30c5e) (w 0x5744cc81970936 0x22543d788190fd2 0x25b43b68a39004e 0x261456d87651216)) (q (w 0x21b445185f90ece 0x13cc04f43638c5e 0x243c06a83870c9a 0x22941b1888116d2) (w 0x19cc25a86e515e2 0xb2c16482cf0cee 0x25b456d86410346 0x1d9c3b2898506b2))) (q (q (w 0x2a5c10a88590bf2 0x1ebc40c87e9113e 0x144c317886d0c4a 0x27e45185170a2a) (w 0x210c10ac4eb01b5 0xf5c16a86b70166 0x26bc568861b15e2 0xb2645087af0fd2)) (q (w 0xb6416880970f59 0x12143d982c90c7a 0x228c3d787e910b2 0x9c44a862f10da) (w 0x1d9c4d589a90a26 0x27c44b40278bf2 0xa4c1ce8ae6812f 0xc6442c888114e6))))) (q (q (q (q (w 0x22841898323019e 0x2b9a04fc86d0c4a 0x15ba164c39d073e 0x9c04c867306e6) (w 0x1ebc40c8859090a 0x261433689ab1352 0x18bc43685f90ece 0xb2448740279146)) (q (w 0x1afc22d85788593 0xb3e3c9813f0c7a 0x7b412f8197113d 0x49c0eb84c4832f) (w 0x14f408f844b13ce 0x11640cb8ae7161a 0x28e4310844f08be 0x1d9c4c2866d0eda))) (q (q (w 0x25b4440815d10da 0x27c01382c914c2 0x18942898623044a 0x17e43b2890b0c5e) (w 0x1e0a08fc8a3114a 0x67408f86bf06e6 0xb244408a61059e 0x26a4312809f004e)) (q (w 0x8944c2866d1356 0x1d9c3f48263113a 0x21b440c87af0bf2 0x225c45188a10c5e) (w 0x144c04b88990c46 0x1d9c4c28504804f 0x9e01388a30bf2 0x25e18c82a102b9)))) (q (q (q (w 0x9e45180270715 0xf2204fc9370611 0x15e208fc9c90c02 0x1be339806f0356) (w 0x1504265841717ad 0x2a40b3812e824f 0x2a40b380128153 0xcb41cb8993120a)) (q (w 0xc7447a40138702 0xacc23040a98552 0xe741cf8006832f 0xb2629c8a2e844b) (w 0x1dc2167c13901fd 0x15f2168c3870d16 0x30408543598a2e 0x19340ad8a6e8217))) (q (q (w 0xd8e319876512da 0x15fa1c0c33112a9 0x1382137c58304de 0xe2e257853101ba) (w 0x248a1c6c2b30149 0xa0c316439b872e 0x239408c88de877b 0x269c3d289528793)) (q (w 0x17d42998974879b 0x2ec0008796879f 0x2ee19d87de8003 0xf46312862b0995) (w 0xe1c1e9c70111cd 0x1e2408d88d3121e 0xf9e45784af135a 0x16642f4864911cd)))))) (q (q (q (q (q (w 0x18a40ee83d10796 0x12dc47243cb818a 0xacc01283cb0a26 0x26b43be878909d6) (w 0x12bc08d88d307ce 0x1d9208dc8e3115e 0x18cc0c084eb13aa 0xcd4257811b006e)) (q (w 0x1874169411b91c6 0x93419184e106ca 0x1bb406a80b3072e 0x43408783b510f2) (w 0x60427583510eca 0xcd443180370c66 0xf2e08d88c911c6 0x17a44c2867f1799))) (q (q (w 0x7743198a130ece 0xf9c1f78a6c87cf 0x29bc46980250dfa 0xf9e47288af11c6) (w 0xc3c1a981dd0875 0x1934240838702b6 0x1c2c4b686490022 0xfc319876d0eca)) (q (w 0xd441f380d512e6 0x20b4400833509d6 0x232447388af11c6 0x235a01fc3cb0236) (w 0x37c3b8411b8ee6 0x231a1f3c88b0797 0x1c21f6c8c90bda 0xb9a1fbc5630aca)))) (q (q (q (w 0x36447f440180e2 0x1dc29f440381ba 0xe84003407780f6 0x18b21d0c35b0746) (w 0x10cc47d441784fa 0x155408b81131282 0x4dc09d80fe822f 0x7942dd830a826f)) (q (w 0x155c157875c8617 0x18cc4b38616855f 0xacc1968baa8867 0x2ee27680ba8877) (w 0x115e0ee82b916f9 0x4a449444618b36 0x224c18e886888f7 0x1206004800688ff))) (q (q (w 0x2622242c7ff00e1 0x175421944918a2e 0x214043882d092b 0x12de4c28b1e894b) (w 0x205a252c4a51061 0x12ee27b84b5030e 0x12f640287c711fd 0x29ea093c545024d)) (q (w 0x1fac34882a30976 0x12ee4c2836b0c86 0x19ec34b86c70001 0x203433685a50cbe) (w 0x190c192845f027a 0x1a444c288e30fd6 0x7c52a84b7094a 0x26ac151836b05ae))))) (q (q (q (q (w 0x145c25d86768003 0x190c22f8021094a 0x26143f5824906d6 0x12c432d44bb8002) (w 0x76437286c70966 0x1a444c2865d0ada 0x205c0c382490042 0x1a4415186bf0266)) (q (w 0x41248021094a 0x1fac1b5864308be 0x12ec25b8801130a 0x622000c4b71002) (w 0x110c0a341d9882a 0x12e438385090506 0x1945aa89a28493 0xde415a8baa882b))) (q (q (w 0x2ddc04644a58672 0x16e2b3844b00b6 0x23aa25dc00113a5 0x51a25fc5130f3a) (w 0xacc1d344c18506 0x131622e828e874f 0x15842cc8b730619 0x13561f084d0899b)) (q (w 0x21404384951069 0x18ca042c831105a 0xf842654087930e 0x13de3178226892b) (w 0x141606283e107a1 0x18bc12e81b516d9 0x6c406941b58196 0x6d60da825d84ba)))) (q (q (q (w 0x32090c12100c9 0x75c5ae400d8c4e 0xec61d882190436 0x4b60bb8b310259) (w 0x49408e844100c9 0xb9a220c2330456 0xcbc4d8893705da 0x14a615981dd16e2)) (q (w 0xd9e31c89fb06cd 0x2014019803502f9 0xf1632f83c482fb 0xd9a298c565126d) (w 0x62299c805095a 0x448587e9004a 0x6631a87670eca 0xd426583d70821))) (q (q (w 0x14fe3f8862f005e 0x14fc06d81d30a99 0x74e3f8851d0996 0xc9433a83c501f9) (w 0x19c018878f15b6 0x2144048805005e 0x1f941c687fc80cf 0x1f74189831f0492)) (q (w 0x8fc05989a701f6 0x1f6403387e10c5e 0x1fd428e81d309d6 0x12b430e84af0a5a) (w 0x13941eb8499093a 0x2694208841309c6 0x26144d5870b0dda 0x1d9c3b687650ede)))))))) (q (q (q (q (q (q (q (w 0xc401a88010c66 0x201440487f1005e 0x643fc40678fda 0x66402880902fa) (w 0x5cc05982231255 0x139407e80fb0a5a 0xce43ec853302d2 0xd400c87e101ce)) (q (w 0x1d94376802f0062 0x13a4368876f134a 0x1afa00cc0670fe2 0x12bc09a8a190b42) (w 0xd9c07e80fb0c32 0x202401780310f1e 0x26943b389a9100a 0x69c04286d10ede))) (q (q (w 0x2634017803303f6 0x643ee86d10eda 0x1f642fe87308063 0x19c40487f10062) (w 0x2c2c3f08767130a 0x1db44c680190fba 0x175440040358da2 0xcec17441359012)) (q (w 0xc431587d90196 0x18bc0ce8135006a 0xbc58587e103f6 0x1db44c687f10066) (w 0x6600c87dd0da2 0x77448785310371 0x1f642cd80490572 0xc6419287dd0fca)))) (q (q (q (w 0x5f43fc87e10646 0x641898067100a 0xf9429380da805f 0x13b406583811646) (w 0xbc15987f100ce 0x133404387fc8063 0x14a403c83ff06ca 0x1f742cd817f03ba)) (q (w 0xacc01887d9064e 0x2014404817d0ff2 0x18bc00c831300ce 0x1f62018c7f1005e) (w 0xc7418f87dd01ce 0x6401780310fca 0x1df200cc80500ce 0x118c32180d1050e))) (q (q (w 0x12bc313851308de 0xf9442e84d101b6 0x2c8c43382a9005a 0xba442c836504ae) (w 0x13b406585871752 0xb6073833b0c5e 0x240a017c0e710b5 0xb401740318bd2)) (q (w 0x1c02016c0e710ae 0x1352017c77105e6 0x18ac31280338196 0x14bc40540358506) (w 0xb401a885a80cf 0x13b442d402d81ce 0xca016c0e7005a 0xa0c315862509da))))) (q (q (q (q (w 0xce016831d110a 0x201c5b680f50155 0x2ea405d838302de 0x21e0c0862f0196) (w 0xb418e8033110a 0x12a428f854c8177 0xb6056802c81eb 0xb45d482231645)) (q (w 0xcc0c084ef0176 0x36c20f827a805b 0x32c01a8087143e 0x60419d8513110a) (w 0xd45d4403389de 0x26241b288850177 0x13bc448802d0066 0x4d61a888c28067))) (q (q (w 0xe6436682730771 0x19020bec89702e7 0x5f41b28379152e 0x1d944c2896d1016) (w 0xb409a86350ece 0x60429683510066 0xcec29d853d000e 0xe6411886cc826b)) (q (w 0x23b44b788a306f2 0x14f400381350246 0xcc016852d0a76 0xd3c098809a8247) (w 0x8e42d5809b8692 0x1b1c3ae8065031e 0x1a403080c70d56 0x3544cf81090cf2)))) (q (q (q (w 0xe24481815d00c3 0x225c1548abd103a 0x25b43b3869109e2 0x97c31a87651216) (w 0x6419d8b2302e6 0x3d41a888c3010a 0xcc016818109de 0x12fc47640c78246)) (q (w 0x207403089028213 0x230c55e8b290712 0x1a44278833b0552 0x21400c890b12da) (w 0x18d43b28767112e 0x18415a847a80c3 0x1442098cb2302a2 0x1c6402d85030256))) (q (q (w 0x18fc2e4880d0892 0x23040468513000e 0x153431a8767130a 0x3d40988007094e) (w 0x31c016803306a2 0x16e0c0812309de 0x16c0308a6b0211 0x4c400384a70a9a)) (q (w 0x18d43b2896d018e 0x3d41a88033005a 0xce27781810246 0x230c3078701116d) (w 0x28202dc76512da 0x15842f283b90462 0x193445d85e9070e 0x22dc39980b90c92)))))) (q (q (q (q (q (w 0x1d944b688bd0e6e 0x18615a88c30c6a 0x2c8c19d863500b6 0xcc0c0802d01ce) (w 0x2362778b230176 0x18d402d837900c1 0xb4073833b0a4e 0x18604680330302)) (q (w 0xee41c3864d1185 0x1d9402d896d06f2 0x21a02dc33b0c6a 0x1dc14e805b006a) (w 0x12a4030827b0a5a 0x13bc019808d00c6 0xb601680e70302 0x282019c4ed0175))) (q (q (w 0x1754058403584e6 0x158413c405b8c7e 0x52445040618b36 0xc341ab830880ef) (w 0x217c26e8862810f 0x6404286ae811b 0x2ee04289dc8143 0x246a063c0850ce5)) (q (w 0x21433b40f5810a 0x15e04280568213 0x197a091c0850cf5 0x2140344131810a) (w 0x21433c40698032 0x21433041358032 0x6434041498032 0x2145194173810a)))) (q (q (q (w 0x21447d417d8032 0x6448a418f8032 0x74e00c86588373 0x120e5c0190395) (w 0x21435f40058032 0x21400c8ab683f7 0x640428b00847f 0x97e00c89408493)) (q (w 0xfe2139c0851295 0x640144279810a 0xa1e04289f68053 0x296214ec0190969) (w 0x162174c019010a 0x35a02cc0850032 0x2bc206bc019010a 0x21408943098032))) (q (q (w 0x644f541138032 0x641a94349810a 0x2145a5434f810a 0xd4e042891886a3) (w 0x203a13fc01904fd 0x2140df4357810a 0x21400c8262837f 0x21400c868284c7)) (q (w 0x64042804486cf 0x640428100808b 0x21400c82f48203 0x6404286c085eb) (w 0x1be042806e871b 0xf1600c80850805 0x45a1fcc0851701 0x12f200cc019010a))))) (q (q (q (q (w 0xc6c17f4085810a 0x67c3b8411781be 0xbfe0708308833f 0x223a114c22900c9) (w 0xc565508865062a 0x2372201c65d11d1 0x203431f407580ea 0x104e09f81fa8823)) (q (w 0x184a20fc1b10949 0x13b406d446388ba 0x34c0eb825888df 0x34c0f1800c84b3) (w 0x11ee379818e801b 0x282212ec62b04b9 0x18242e344ad8ac6 0x1c426744b58ac2))) (q (q (w 0xcf619e8ab0897b 0x31a1c0c2b30701 0x11ec21b44bf8e1a 0x21e15e808689ab) (w 0x4f416741918322 0x5f44af81cc857b 0x140e15a8b44859f 0x31a294c74506a5)) (q (w 0x17d40c7453184fe 0xa2e2fb828a8a67 0x1d6229fc6331195 0x128c2174541866e) (w 0x95410c44a387ca 0x10840854219842e 0x121c1f0821903aa 0x12419b84a300ca)))) (q (q (q (w 0x95607582b68217 0xade31a89330af1 0xcde19b84210619 0x133a243c33f1289) (w 0x2c0a251c6210c4e 0x299400345458646 0x15d4002866a8ab7 0x1630d82a5054e)) (q (w 0x1576470893511cd 0x121a22bc33308ad 0xcec4f944878192 0x15be362818e8adb) (w 0x1ac22becb5501b5 0x195209ac083026a 0xd720e1c5f70386 0x1a4c07d4125824a))) (q (q (w 0xdbc11f457f85f6 0x5e4075810c8b03 0x16164dc86f682f3 0x1b3a2c4c0110719) (w 0xc7c15f458f80d2 0x21ca2c9c8471132 0x12de3b384b700b2 0xcc41bc83970499)) (q (w 0x158404743318302 0x16761598924811f 0xb3a2d3c0b301b5 0x9be2a889bb04de) (w 0x12f2047c62f011d 0x192167c0d30c5e 0x132c26783e50186 0x5bc0b140c381a6))))))) (q (q (w 0xc1e183893682c7 0x251a160c2c10e71 0x28e4241847908ee 0x11de3b286ed0eda) (w 0xbe2241c699039d 0x5f2155c6990556 0x18bc14f436986d2 0x12f63b3853e853f)) (q (w 0x121c111821900c9 0x13ac0c080490b36 0x16ae16586408a7f 0x15442ea85ad8ae6) (w 0x231446489851352 0x444c83971242 0xc4c191885d097a 0x12f64658319110e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,229256563482677),(2,881436280218391847012558733316),(3,13825851550),(4,1062978720179380399),(5,855784545857093782),(6,8560329698827304501431),(7,52178243255090629814032643203130474515),(8,210015244501039),(9,119859318284469),(10,954870335467126933),(12,16451042332821105475138180444626051076),(13,15906611389),(14,153941828894725),(18,127006143865001),(19,16443195450),(20,1765463286167887918),(21,229256563843149),(22,905323592807555193),(23,14094852773211753881655),(24,1720506457818357815),(25,959377234166456473),(26,11879669928),(27,13423149193),(28,873798943896756375),(29,71637525822316302254284953),(30,69825095778326),(31,7859213795941325602910),(33,145138219417609),(34,113945723106197224978456580),(35,14228611241),(37,11275534473),(38,13423018121),(39,8486074299236911816798),(40,1677910021),(43,1842014031989407748),(44,113945944534685603877838852),(45,115466436136462700082217052),(46,1540300898462031945),(47,1941661),(48,1058472919515340958),(50,13691617436),(51,1720444882751283255),(52,222656339492894),(53,7859141737248246145160),(54,106663500767381),(55,960749069052707266935260413956),(56,959373385405841557),(57,1067480119575486633),(58,128651384258671),(59,102266796179507),(62,7018411948854286449054533474811925),(63,94569275646117),(64,12080996517),(65,158331889238044),(66,36270652577777240387076114),(67,828762947891519640),(68,227057674887247),(69,572011034853228594),(70,1035920281795797032),(71,8671010163269494595765),(72,13020446739),(73,13135135721761327120452),(75,115463853326546462927396895),(76,14021128846211247677481),(77,777511577262194832877031866391),(78,71335294344894647226482863),(79,70126220951325229083672742),(80,4169464116846073954334),(81,116558635663509),(82,126039519534694910909194347),(83,7822369847941442863256),(84,4464593996081776746537),(85,116011497177239),(86,954863184681312297),(87,66527702081572),(88,1720477324451643502),(92,1720444884228071515),(93,255039224581425708654999519236),(94,11437801079798351495230),(95,130303403532450),(96,959373384130699413),(97,604181238061297195832476795042),(98,13020618931),(99,1747438439814627332),(103,6862999526923884249145),(104,8707921672961711882405),(105,14295916706),(107,1751970081485447198),(109,990910679573102740),(114,837768498012741756),(115,110513066680473),(116,810740300024061992),(118,15436283928),(119,89620802109591),(120,8338784108061866098851),(121,4686036004055584063548),(122,1769956437951479812),(128,2576101250941131395784070798860322),(129,552186546304760354808939077768),(130,131407411994782),(131,1720444884026548295),(132,1783467236833591300),(133,4706053882527096574484179785580697),(137,225328059175747842285173432324),(139,11437260579116140511257),(140,1630372891680661546),(141,15436054639),(143,14094924830806597451855),(144,7527145383217088184475),(145,1823999633479925764),(146,58639912860837070832418975),(147,73752703203731437495369927),(149,986394983572717723),(150,65289410724098853989245081),(151,981891931754954907),(152,1805985234970443780),(154,351306061917175836),(155,10330451431642890444808),(160,110512261243030),(161,228706942304318),(162,1053925883272618008),(163,959378882964111529),(164,224855362748446),(165,1058450378654703779),(167,1058467421688979645),(170,213307470626844),(172,88255385108873683681992741),(174,115463853326510728799469599),(176,999920078052524221),(177,990910679237255319),(178,7969853728537095381128),(180,972894631594729629),(184,948299853193923863182257569851),(185,213860246470686),(186,1369155862660481064),(188,7969822202789947973768),(189,819738703186231353),(190,217708537167902),(191,1040444775902650537),(194,459394102711345189),(196,206716306530329),(197,972878135094837384),(199,215509513912350),(200,828762947824410776),(201,102266259726501),(203,927842690590482582),(204,13577312606038266601520),(205,71032915225967506482290846),(207,38386752332401215939969032),(210,10403119255),(214,14499375053308271304738),(215,1720444883556589615),(218,959366238378991769),(219,94569275629730),(220,1751936541212688388),(221,90717830389867),(223,51177793126404014208789262432135839748),(225,314470924420539200057605742633),(229,1769950939722170372),(230,10846928735012546469922),(231,10847144907794660253730),(232,1720444884228071486),(233,1787965338231652356),(236,4464472393944639283225),(239,73752998414688659489358005),(240,1058449279075770522),(242,8523251547150365376687),(243,14698569890),(244,563009331613106212),(245,1035927981531652258),(248,1612358492768493606),(251,2859297),(252,115463336817676664395079716),(253,3431499763460834820100),(254,819738703521849401),(256,3984938117768413618217),(257,8781708649257288401093),(260,1720444884228038747),(261,126457260007496),(262,116560313516069),(264,1062978719843999914),(265,572007184616316953),(266,990909029164458132),(268,8560118007651766681736),(273,8191327263358300266656),(274,13825990839),(275,9002970475308353093785),(276,1058458074095050908),(278,4686036005156035461182),(279,1058459173606678686),(283,1324112719359836199),(286,134702993670196),(287,314460346836157933512206548996),(292,1765480878152605755),(293,37782916783066031587999818),(294,57430913249740898260287648),(295,11476992165),(296,109959485120583),(298,65289410674559257953951897),(300,8560329698827304501417),(301,122608902586519),(302,959382731254735001),(303,216060678782980),(304,1630372891680661578),(305,1878069771271315460),(306,113262516986030),(309,4612194985665668710460),(311,886396200846194710691126198302),(313,235231579674516340720154148868),(314,1044962122311016623),(315,103366643867802),(316,31132459499919444575141892),(317,999920077515595929),(318,13020651699),(319,213860581916676),(320,128658296529007),(321,13020602547),(322,1067457577842262189),(323,2535489386385262585726113167949828),(325,4685981960857706684457),(327,1369121227842879528),(328,1540300897052647497),(329,100617260621977),(330,14094366416893698367582),(331,1720503715952058430),(334,1787979085415464964),(335,8670987645269411512482),(341,107605835413450544845873187),(342,126457663250595),(343,227054654545955),(347,544994933103591460),(348,1040442027123564713),(350,10330595546830966300680),(351,11437553315291949621273),(352,8670987630974753603747),(353,37782990633100968016298044),(356,1720563082667376671),(359,8117540287062723698850),(360,12618397204663467991103),(361,4464382312605236477972),(367,68726657818669),(368,4612172441275964235818),(369,846777897163456660),(372,57491017589530227767376192838092308498),(374,127008827957397),(376,945894393560868001294238294071),(378,567654465922341199449848743887566182514692),(379,1540314091997511750),(383,1751954684563873796),(387,574474002033287802400930152599),(388,213861655527428),(389,69823066997088299727077529),(392,210015244656719),(394,100067639099449),(408,842273747780305049),(411,58639654561374146215035033),(414,6936791018366443921556),(418,73753145925589205517770901),(420,945824577541351404649922805790),(421,112162736890010),(422,6863008542919232012345),(423,812122518572179546708199587848),(424,22971841336692315527544836),(425,22971398560786952654913540),(426,810731503931039785),(427,23576045938027306682605586),(428,1711436583984865309),(433,4686017986908295602207),(435,38085258972482823352860702),(436,30830486299436118354182174),(446,126035128889809657284673589),(447,1720503715952058462),(448,959370087005331609),(453,188022595510297),(454,2877975834164675854366),(457,1720571878760570927),(461,102816686727334),(464,7600905337914900496554),(466,8781690619463602692265),(467,1098981675453816980),(468,103916131205286),(470,9002929941811993804948),(472,70126220784692042669564040),(473,954863188641259577),(474,102266662355056),(475,959369537115234473),(478,1099002567986790581),(480,71335294362929935181734050),(482,23576488659887274802208772),(484,1630431716492410922),(485,1540300897656430617),(486,3732416506927949220889058504548372),(487,4686017992405652463672),(488,990910679573102771),(489,210014237843518),(492,73751411801025943633731747),(495,1459208065542299714),(499,103371791473002248791613465),(500,113263121064130),(501,7379517383580169338937),(502,1053962168095858778),(504,15385147538217070002205),(507,1040456322788008085),(508,3431499766209613889540),(509,65288783480752204265234568),(512,604179121629343531650795323554),(513,208915263217724),(514,121510263562434),(517,11437481256048577101871),(520,208922913775708),(521,3431499763461975801860),(522,73752444949314405024497820),(523,1099002567986790587),(524,13577366650333441122352),(526,196819964190787),(527,959369537115201699),(528,873798943896707223),(529,572019282264277054),(530,1071984270166999111),(531,66528037658660),(537,544997684567212080),(541,959370087005331620),(544,8670884048183659585691),(550,1053911040402096184),(554,405366852450582597),(555,8560329705973458854057),(558,1720444884227596335),(560,8523413686082866700457),(561,115465993148854618880311343),(563,4612172440176251281444),(567,8117526769666905809044),(571,113945723119710774451888184),(572,1657386792527847503),(573,181974409265182),(575,819747499614871609),(576,8707921675710759395486),(577,107605245117662175701565479),(578,73753145925573261525270677),(579,7969952817075417489561),(582,1040445327000658083),(583,1711470125062791260),(584,4612231004014105788445),(586,73752592536779443454681283),(591,1513254010252525640),(592,104465887043750),(593,1022438076189417620),(594,959369537115201700),(597,1720444884227678255),(598,8523341629039725543619),(602,1058472919918264490),(603,933472682719745616979136307204),(605,68727597391925),(606,981853444283768885),(607,1490733261054509060),(608,959378883836551337),(610,115463631965613179963539496),(612,128651182940196),(614,581901641235950890175106957470),(618,32039412254177979615526942),(621,195721459228708),(622,69827377897575),(623,66527030706212),(635,959367338091905177),(638,819754098429468729),(640,1486240109874995269),(641,104466155479210),(642,8117540287063193477299),(646,990909030104211609),(660,51509126438461276576852143461451923460),(664,3062501813999003467780),(665,14462819373070820950046),(671,571995401392052599014374555801),(672,65289410674559257953902740),(673,9002835366219147919508),(674,544964695325745172),(676,7010609525906256240800),(685,68312537001947109805899934),(686,1053911590157975608),(693,1941738),(694,959370086870974617),(695,164382223220766),(699,846776247090700436),(702,972894630655131796),(703,153521491862228800730728398856),(704,2576175528250441160254814041767940),(706,8560329705973593211079),(707,117110539198617),(708,945824576877142495766067462174),(711,167680758104094),(713,767588717676978180117901295671),(718,9003069580890380624053),(719,128651250049116),(720,195719647174733),(723,990910679573102613),(724,15385070979222629425188),(725,14020088505350134079525),(726,114861087508179586424184885),(729,56217854791930927072509980),(743,13577312605488443662409),(744,15704457325),(751,1071985916682657955),(757,1053968770064695417),(765,1612347497383321641),(767,954819199988318248),(774,11585325479042191155250),(783,231453774987314),(802,229253677752355),(807,7859141737249453350949),(809,486442641329111076),(811,210563725279268),(817,563012083211010128),(818,195720318378020),(819,3219773),(820,544994935116857380),(822,208915598319661),(824,815246651652620424),(830,128149162370373057381564435),(831,1071985919434211494),(834,129660319644891343849947155),(835,855787295575769241),(836,1098981125765111972),(839,3383643),(840,3416379),(842,8707921675162345914570),(845,114854815871939288167710774),(846,1071983718196240547),(848,3449113),(849,8670825501939333480621),(850,3416411),(851,3186971),(852,3219739),(858,819754096349020217),(859,11363739314099469885459),(861,2974053),(865,3186987),(866,3219755),(873,1004406083547447455),(874,3449141),(875,93392545056452468608761875),(876,231452701007907),(877,563016481123041336),(879,3449143),(881,3383611),(882,229254751731762),(884,3187007),(886,3383639),(889,3219787),(890,3449175),(893,3219805),(895,3219781),(896,210015244476478),(900,71939757146614470708412578),(901,3481929),(902,3187019),(904,11437233557519181594646),(906,563016481055899684),(909,846779546229661850),(910,3416427),(913,69826371084310),(921,1884372),(925,3481957),(927,881445951957044213214049804316),(928,98967321804837),(929,13577312605488510902349),(930,11437233557518980358191),(931,3383659),(933,3481963),(941,7969952819276588564616),(943,3121495),(944,15436562490),(948,102265051635863),(949,15906611372),(952,188025011920918),(956,1612415118758232134),(966,3449189),(968,1603340847884378153),(972,103912238424172),(976,66527030820914),(980,210015244632155),(984,93091900048575592447320089),(985,195717969240100),(989,73751264213560905136619668),(991,8781713157805590405283),(992,1071985919098716362),(994,1720444883825385534),(996,1720444882751307807),(998,11437355163505415086118),(1000,1711436583984922653),(1001,932356736383549611),(1003,1098977826156290201),(1015,8456740973),(1017,65289853509024612403929224),(1021,130305752391836),(1023,1099007515990450354),(1025,1099007515789009059),(1029,1720444882952609847),(1030,15704498285),(1033,107212988154007),(1034,227057674633295),(1037,878304192523108507),(1038,11437553315291949621286),(1042,7859231810341714550933),(1044,11437233557518980341782),(1051,13135541006139197554724),(1052,4685914399168258334775),(1145,100064081797174),(1147,66527702040612),(1148,68727597834332),(1150,990910679237263455),(1153,1720444884026351671),(1157,3383607),(1158,3088695),(1159,1040435979809603753),(1160,9002835366219215044756),(1161,14094370921041806483550),(1163,7748648061243099940566988172492855),(1166,14021182889409192509485),(1167,900829338626359447),(1170,1099007517198532786),(1171,11437260579666835947545),(1173,7527100343922078220436),(1174,3252549),(1175,3481959),(1176,8671010170415783207082),(1178,544997684500004920),(1181,1630371791967707210),(1182,1630365194897940522),(1183,1071985917487964323),(1185,842274297670394025),(1187,4464621033075992297528),(1188,23891640325),(1192,15436513332),(1193,4464440851153048338457),(1194,7859159753297432559769),(1195,544992184458739750),(1196,544996034964029478),(1197,1720444884228071518),(1198,15436529718),(1199,3252519),(1200,1720444884026318895),(1201,195724143591492),(1202,195720250826797),(1204,23958855736),(1206,3383679),(1207,4686017981958144327735),(1208,4686017992406457630776),(1209,972870438513459336),(1210,572023680512278584),(1211,1035911485702774808),(1213,71939757254703061325463727),(1214,208915598811196),(1215,210015244394575),(1216,104465887043734),(1218,3416445),(1220,563016480049299512),(1221,73752592536779443454714051),(1222,3481897),(1223,4464607518428148195369),(1225,102816686727318),(1226,227057674731582),(1228,1720444884227645487),(1229,1603350194404778020),(1230,855787295844245658),(1231,210015244378174),(1234,3514649),(1235,4464440851152175808532),(1236,3416421),(1237,3416373),(1238,3448953),(1239,544994935116832809),(1240,1040432131384615062),(1241,3137657),(1245,196819494158374),(1246,14228070492),(1247,1612358493171146822),(1248,195720318378052),(1249,128657088569455),(1250,1053944571949957176),(1253,69823804956935886315487427),(1254,23892639749),(1256,69827109306430),(1257,3407993),(1260,8560329682881969725576),(1261,7859141737248246145174),(1263,84627500849882925092773908),(1265,918838790139035818),(1268,1603410118661087300),(1270,3121273),(1271,6641584539450678804578),(1272,92367500042293),(1274,208915598762076),(1278,229254751469587),(1279,860289794953273506),(1280,180324806451208),(1281,69822948220969),(1282,1603350193397932105),(1285,1540282755110658079),(1290,855787295844262058),(1292,563016481123303480),(1294,4686036005156035477596),(1295,65289853400927223680278664),(1297,3137905),(1298,1724940787072729168),(1299,563016481458847800),(1302,1540282755714572313),(1306,1603343596931948585),(1307,196819964190793),(1308,3481969),(1310,8523323606392395554974),(1313,9039976582034362949807),(1315,837767947586076827),(1317,195720318345284),(1319,1657393389933281360),(1326,122608030015637),(1327,15705358435),(1329,126458804101314),(1330,8338932739496235008195),(1332,38387564232380472663433271),(1333,210015244181535),(1336,11585127268431583174682),(1337,8523251547150365376681),(1339,4612194985665668546608),(1340,12215083159),(1343,3022969),(1344,208919893876844),(1345,188025011920966),(1350,1720444883825385566),(1352,89464975092337560468619289),(1353,13135135722857952739382),(1354,819747501359702073),(1356,959367887847833757),(1361,188022797328406),(1364,15436775523),(1367,104575551794423932041486355),(1370,1022421581367271574),(1372,13577375657530682105897),(1374,11437553315291949621270),(1375,4612172461069388365874),(1376,13208440772759499759657),(1378,9002839870919159349396),(1379,1720444882952609823),(1380,13624737991),(1381,14093884491596361588791),(1384,1603340845535633449),(1389,1711436585461260333),(1390,10920972421984172711972),(1391,15704457315),(1393,14094852773211150008351),(1394,855784546461147305),(1396,128654940954676),(1397,1035926878865449012),(1398,128654940856372),(1401,94902890714777103783714842),(1406,208915598368813),(1407,71335294344902343740719266),(1410,52178243255081865064906414398525161498),(1415,12765570287405265166362),(1416,104575551798932480008347677),(1419,1914091971422289968),(1422,954870333856481429),(1423,1711436585461309493),(1424,911215751445781187544700256296),(1425,13691756725),(1426,13577366650333440614441),(1428,115463853326510728799469615),(1430,188022797180995),(1432,873787398823288983),(1434,13624737989),(1436,1711436585461309485),(1438,68727597793340),(1440,8634112153374935605300),(1443,851249057170817080),(1444,107605761446326966176481300),(1450,14832804012),(1451,73752592523266994902417556),(1459,13691756731),(1460,1040432131183288470),(1462,9002970490151155998868),(1464,1040435979809628329),(1469,102266662355064),(1484,837769594772881471),(1487,1884280),(1492,959370086871089305),(1493,7859159753297432559780),(1498,195728774234180),(1507,1917037),(1510,208922913775676),(1520,819754096684638265)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2473924 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21ca0bbc17704a9 0x262c1674255897a 0x232225ec62f01a6 0x9446245b78baa) (w 0x91c1b68899015e 0x16dc31f86410826 0x26141598147089e 0x18cc18f8767110e)) (q (w 0x232c3dc84eb108e 0x2eaa057c255116e 0x12f418981b10f32 0x22dc0a380af0a4e) (w 0x95415985b71196 0x2db41c1833c815f 0x16de06581b50c56 0x2bc443831f108e))) (q (q (w 0x95445b862f1196 0x95c03f83a8815f 0x32c11382b3074e 0xc9c18e8847110e) (w 0x22dc31780af10ba 0xda057c8cb04aa 0x13ac50f80db07ca 0x2d5459181810196)) (q (w 0x64425e42278706 0x9563178ac50323 0x262412282bd03f5 0x26344d28a910c82) (w 0x1d9c3b6876f130a 0x13a445481890082 0x1ee4562819d04aa 0x18bc19680af1196)))) (q (q (q (w 0x916423844f16aa 0x4e428c81f70105 0x3fc07d80dd1312 0x624020876f134a) (w 0x2bc46584e91152 0x262409c81fa83ef 0x269407f88c91672 0x1043b3876f130a)) (q (w 0x2bc46587b90312 0x16345314255889e 0x1d6c2178161010e 0x95445483e50952) (w 0x5c1bc8899065a 0x91405981f7097a 0x2d541b2844f108e 0x89c0258b230706))) (q (q (w 0x6420b0c32d10ba 0x1ac20c8c527065a 0x90c0a980830262 0x2a4407d813701fe) (w 0x1db43b7898d134a 0x7dc45480410312 0x1ee4227819109d2 0x67442380af1196)) (q (w 0x89422385c48107 0x3fe07d80d5061e 0x254c4d28567037a 0x22a43b788c70082) (w 0x2bc274863b0e2a 0x3fa09bc8cb065a 0x1dbc46389a50ace 0x254c0c48715037a))))) (q (q (q (q (w 0x232c19680af0082 0x144c51388c881ff 0x3fc45483e10996 0x1c405f824f026e) (w 0x674041882501a6 0xe9c17288470166 0x2bc465816112aa 0xcb4159862f10ba)) (q (w 0x232a07fc8b70107 0x232a09bc90b0b26 0x16840fd41538c6a 0x13744674161848e) (w 0x2dc407f4189919a 0x27fc2e140ff870e 0xe7c21e80ef00c6 0x1cc4d88147036a))) (q (q (w 0x22dc0418b7102fe 0xfb42f483410566 0x18d43b2896d0c96 0x62446280ff015e) (w 0x20e46788cd1196 0x4e04180131131 0x4fc1ba80550a31 0x1d9c4c28a190c82)) (q (w 0xb1446580af0c6a 0x5cc375872b0baa 0x221c4cc831114d6 0x18d43b2896d0026) (w 0x233446788cb015e 0x6044ed88b68107 0x2af409b80d50676 0x18d43b2890b0682)))) (q (q (q (w 0x232c46688cf015e 0x23240418013110e 0x20e1cc82648027 0x10d2077c0af02a5) (w 0x157c229847d097e 0x251a07fc5af0b62 0x1d0c23180f50052 0x2bc3dc86490c96)) (q (w 0x1ee420940af9196 0x9404c885c826f 0x1b3c04c8b2082a7 0x54c443809700d2) (w 0x17dc462813708b2 0x18fc05785ef0bea 0x232c00988730c82 0x482057c9851352))) (q (q (w 0x1104003843d0fa6 0x2ba090c2310456 0x25b448588990baa 0x1db43b284b71472) (w 0x4c3dc80ef0ece 0x4de1b9897c815f 0x261409b8adb015d 0x21cc46780ef0ece)) (q (w 0x4e46488cd0026 0x2a34057c15f0719 0x156408f8ac10f8a 0xaec18540ef8bf6) (w 0x12541674137866a 0x30a0a9c0d30c5e 0x30e5aa80d3092a 0x6da0c4c2b103a5)))))) (q (q (q (q (q (w 0xad417582e70672 0x9b41c6419186f2 0x89e15381d283ef 0x91613c82a713f9) (w 0xd9a12ac5690f7d 0x244c1bf426595ba 0xac62b482c084db 0xaf624b848b0a99)) (q (w 0x121210fc56f043d 0x155c00c42c185b6 0x6160f781848033 0x7be1b2819d0875) (w 0x4920a4c1490ea1 0x26bc43b412584fa 0x1d9c38e85af10c2 0x1642167ca5f0c6a))) (q (q (w 0x13c47443678b0a 0x1444009404f91ca 0xfb628480128753 0x23aa074c0e910c9) (w 0xd34450444197c2 0xece1d988be869b 0x22821f5c3eb1161 0x8cc09040cf819e)) (q (w 0x111e2b089308243 0x24aa231c4e90eb5 0x13a411144858672 0x77e31081de8447) (w 0xe820cbc32d032d 0x166c22b43a18576 0x121e276848688af 0x2b9209bc225026d)))) (q (q (q (w 0x1441e2448b873a 0xcde0628336878b 0xc1a24ac32713bd 0x13a420a4305860a) (w 0x10564f788e8860f 0x22fa24bc4c911d1 0x122409344b7937a 0x12261a0848e824f)) (q (w 0x1602085c4ed0215 0x18bc1a2448f86da 0x12fe2f588ea868b 0xec2126c3350499) (w 0xe3c0e14335875e 0xebe25c80128387 0x4a0f3c1e70025 0x112c00943b18886))) (q (q (w 0x112622480128887 0x4a225c51d0025 0x148400944b98a3e 0x142629d80128993) (w 0x4a288c53d0025 0x141c009443f887e 0x4a609480128a0f 0x4a28ec5250025)) (q (w 0x1114009451f8a46 0x4ae0958012888b 0x4a285c50b0025 0x13c409740138a1e) (w 0x13c6278852a825f 0x932181c3030609 0x45400c424d872e 0x45626281748033))))) (q (q (q (q (w 0x27a0bac44b07d9 0x214204fc56503c6 0xb1419280cf0002 0xc1607081ca819f) (w 0x2ae04380ab0619 0x4a14ec29d0211 0x213a186c3ed14ba 0x10c41f643218642)) (q (w 0x87e134821e898b 0x213a287c21d0a05 0x18ac2854317862e 0xd76094851106ba) (w 0x192005c1dd0015 0x3a2290c4b90992 0x1012291c2c50646 0x10a40a684c7002a))) (q (q (w 0x56277804904f6 0x53423584f10a41 0xfec12d81630a7e 0x276410c842d085e) (w 0x25cc47988890b36 0x13bc0248181021e 0xff409683fa829b 0x13bc0c0804903ae)) (q (w 0x43c00a895d02c7 0x40c27780490302 0x12427789730302 0xc541898441029a) (w 0x76c4ae401589fa 0x5361f083b28207 0x166c0eb842b025a 0x129c081800712ba)))) (q (q (q (w 0x124277888f002a 0xab40f5412d862a 0x129c081812d02c6 0xc54189888f002a) (w 0x19406483b28207 0x12a4087841b0432 0xc4c0c0888f002a 0x5618a804909de)) (q (w 0x43c2cd82ed0b29 0x12427789730302 0xc54189801512ba 0x5644784fd0206) (w 0xeca064c5d51679 0x25f4448410389d6 0x224406486b4821f 0x2cf2096c365111e))) (q (q (w 0x185c24e80f506e6 0x1b240c785d5022a 0x192c2fb899f02e6 0x223c4f6866c83b7) (w 0x7b453f81da83d7 0x22440f587ab062a 0x1104435801507d6 0x110429c888f0d6a)) (q (w 0x11044e8888f1366 0x1a1418441db911e 0x31c0ab815b0c32 0xb1c1b982870ae6) (w 0x43c00882cd0596 0x12744d4898512da 0x10cc3b387650ede 0x175444787ab0c66))))))) (q (q (q (q (q (q (w 0x191c58b410f9122 0x7ac319810f0eda 0xee414488910baa 0x11040c081db070e) (w 0x13f4189812d0d6a 0x541f5888f10d6 0x43e28483ec802b 0x11242df412d8892)) (q (w 0xee45b388a082af 0x15e20edc3870712 0xf743658557035a 0x90c1a98115140a) (w 0x1cbc02c8518835b 0x21fc3d3813106a2 0x7ae22c813f10fa 0x153406086d30ab5))) (q (q (w 0x8c406980db07a2 0xecc2e3893f09d6 0x194436846508da 0x12640f582391672) (w 0x25442b5856100be 0x18fc28985e90302 0x1d9c4c2864106ca 0x5418c86b510fa)) (q (w 0x4fc0d686170b92 0x28e44b6863f0c82 0x1db43b289a9130a 0x1e9c2e481ed0ece) (w 0xc6443f85f710fa 0x18cc35a8315002a 0xe1c2a441eb87d6 0x144c00d876b045a)))) (q (q (q (w 0x2d9c2a442198b92 0x21b42a684690bce 0x192c481852d070e 0x7ac10c89b30c92) (w 0xc6443f887d0302 0x40c1898315002a 0x7ae22180128207 0xcd425485490bcd)) (q (w 0x1daa10cc59b0a9a 0x5bc10c801b0a92 0x13bc0a083fb02ca 0x254400dc0490302) (w 0xc5418983190206 0x26142d64103802a 0x6c5cf42199352 0x6e18a81030626))) (q (q (w 0x1f04535844f09a9 0x17d42aa843112da 0x92c3bb85e90bee 0x238c31f8a1d157e) (w 0x14bc25785a511d2 0x25b4376802e8497 0x63c1c8803c850f 0x3d439185f70bea)) (q (w 0xab417f8572855b 0x19b432080c70596 0x145c14387350eee 0x238c3e3824b0a2a) (w 0xa3a143c8e90542 0xf7420942ad8bee 0x18fc32082cb0af2 0xb1e39a87770cda))))) (q (q (q (q (w 0xb5c10ac0b30429 0x1b5411c83710ed6 0x1724474863f0efa 0x21405b80c685ff) (w 0x155c05bc7c702e6 0x1e3436a857305ae 0x31c1b986410efa 0xbfa1f5c1730f8e)) (q (w 0xf6c1f580530a32 0x17241eb88bf07ba 0x5cc39588e91162 0x1d5424e861685ff) (w 0xdcc4d4811501ea 0xbfc0f4857906e2 0x23a445887c70b92 0xc440b986c9031e))) (q (q (w 0x191c27041e991c6 0x186412f80e10602 0x12c4259808485ff 0x1df453b82ff0c3e) (w 0x6ac32081cf022a 0x257c0f482cb0346 0x5cc0be818f0d92 0x1bb453583111332)) (q (w 0xa1c163896d1216 0x15ac5cf84dd0ac2 0x238c3e385c911d2 0x21ec00d88b10542) (w 0x110418a81ed002a 0x2894188401b8206 0x212081c49b0bea 0x111a042c0e301c2)))) (q (q (q (w 0x15e2071c007045e 0x1e340f4c9850b56 0x7a2117c7890f0e 0xc5c43d41e99352) (w 0x1392163c01509fa 0x6c16342ff87e6 0x1ad4064887c8037 0x1522064c0150632)) (q (w 0x5b41118065066a 0xbc20b6c3fb02de 0x1db43b2892f12da 0x21d435a8aeb0c66) (w 0x88e00a831910fe 0x112c285860d0b81 0x26b438086e7075e 0x17a4574852d0ac2))) (q (q (w 0x6c4d9864b1016 0xc6443f83890446 0xbc61d980150552 0x124277816507f5) (w 0x2cc40a6842a82cb 0x20410b81d702c6 0x5941fd8a7906be 0x166c0c084ef0282)) (q (w 0xd9416383130092 0x21b418a82230192 0x20600a831905e2 0x192c1f6844915d1) (w 0x14bc4b683af0896 0x18cc4e887650a5a 0x53643f83870106 0x2b242498a8307d9)))))) (q (q (q (q (q (w 0x81412c859707de 0x1e415e83fb041e 0xbc1ae800709d6 0x18cc3b2896d0dda) (w 0x2d541dc829910fe 0x21b4040814d0a92 0x5418c822305e2 0x3241b283b30302)) (q (w 0xbe1898315058e 0x1e62b0860902ad 0x492040c5f70a65 0xec4041800716ce) (w 0x9542df84490886 0x238a064c0090ac2 0x49601788e90cc6 0x22fc05984eb0af9))) (q (q (w 0x90403782d707ae 0xa3c029823906e2 0x1a40b986130d9e 0xe443c686d51472) (w 0x8b43be877f071e 0x126c24e85d50c7e 0xb1c18a81ed024a 0x5443d82a10f8e)) (q (w 0xbc47488b111c6 0x13ac47e40538882 0x1ddc4b688bf0c92 0x163a037c8e915b6) (w 0x266432581150722 0x190453b877712da 0x1924014864a824b 0x2a0c1fc40299332)))) (q (q (q (w 0x1e2411786f50812 0x4941b980f50052 0x126424d849d00de 0x175428988b10f8e) (w 0x19f40e9402991d2 0x104c08484f305e6 0x18642ab86490c96 0x8644b687b307ba)) (q (w 0x1d4c51c878d03d2 0xdc41b987570eaa 0x9ac30882cd0596 0xc540f685d50052) (w 0x5443d82a10f8e 0xbc47488b111c6 0x14c16381810882 0x16fc2b083668053))) (q (q (w 0x87417040538ac2 0x81c2e088a103b6 0xa1c2cc80c90762 0x17542df83131592) (w 0x14c474856111c6 0x17a403a85ef11aa 0xc5422081810052 0x5443d801b058e)) (q (w 0x38a00ac02f11c6 0x2bfc00983ed02d6 0xd8200dc0790762 0xa631485670256) (w 0x502029c3b10d29 0x166c024818102da 0x22fc037c4ed090e 0xb1c18a8313173e))))) (q (q (q (q (w 0x16fa00ac02f002a 0x2672017c4430ace 0x2404180070252 0x291a071c37900f2) (w 0x49600983ed02d6 0x18bc31583d901a5 0x2ea4315850c829b 0x34418682e282af)) (q (w 0x15a42b3840081a3 0x1c20b1c62f0c52 0x596317828307b2 0x1cba0b5c44907d9) (w 0x1fec1af41318262 0xf84256416d8026 0x18741a384fa83a7 0x76e0f1808683af))) (q (q (w 0x27020f4c15f1415 0x14dc17f420592d2 0x21e0ea8086840f 0x11ba0eac0d304ba) (w 0xd14175420f87ca 0x32c10742178ffe 0x43e222810e841f 0x20da10ec48d0969)) (q (w 0x87c49e4223834e 0xfb42a384ce845f 0xf0c1744241861a 0x191412240038006) (w 0x74e22181d2848b 0x89a12ac1a309bd 0x57c1174227854a 0x256c0e885ed08f2)))) (q (q (q (w 0x96612f87a0845f 0x1a0a4c1490c09 0x117c30b426b8a22 0x7ac0624287893a) (w 0x259411741eb8c56 0x1c743228a3912da 0x1d9c3b687651352 0x91626b82448533)) (q (w 0x11820c6c18d0399 0x57c0fb41cd8ac2 0xa96297896e83ef 0xaf609485110a15) (w 0x1e9a163cb290691 0x8c00f80211692 0x174c0d38572803f 0x81446d40218aa6))) (q (q (w 0x2da417684a28047 0xa520d3c50508ae 0x18cc3b2896d0a5e 0x14b456483ec840b) (w 0x96214ac96f122e 0x2af404080e109b2 0x242c0ae896f1206 0x96631b876512da)) (q (w 0x131214cc5cb0531 0xb364ad82610a5a 0x1334112825b02d5 0x7745b4890f0916) (w 0xc24063425b8666 0xb861aa80e885af 0x1a0e9c3af03a5 0x4a60b5850b0252)))))))) (q (q (q (q (q (q (q (w 0x8ba178c4430751 0x143c49e422f8342 0xbce0e885ed070e 0x74217fc587008d) (w 0x247c38443018686 0x1664487800b1592 0x192432685e9070e 0x7342b0802503ba)) (q (w 0x2fa18ac333010e 0x15841278211043a 0xc2e112830a8423 0x65405f42118422) (w 0xbca0cac56d1752 0xc5e32b85730d76 0x31434e81e71249 0x31603c802f07d2))) (q (q (w 0xd5c0d483230f61 0x9e417a84e304de 0x191416482a1054e 0x19b437689ab0f42) (w 0xe4c08f8767130a 0x1db4497876512da 0xf7c12a43358c66 0x15c06387030372)) (q (w 0x262409e82d284ab 0x12cc12a42d386e6 0xf0c57142558962 0x31c17a82e90372) (w 0x1a9429783590e02 0x2614336802b0002 0xd8a0dcc6450726 0xc9402142e98a72)))) (q (q (q (w 0xd3c05d82d30cde 0x187417482f502e6 0xcd425884b31376 0x2614336870b07ea) (w 0x25b41c9811f0ece 0x18cc3b6892f0eca 0xdc40d584668177 0x11c25d88968357)) (q (w 0x21340a2814285d3 0xcdc1c38853019e 0x7342b28563121e 0x9422b82b903ba) (w 0xc4c00a8523064a 0x25429a84fe819f 0x1c3404ac545086e 0x155418483cf031e))) (q (q (w 0x3d406386190c36 0x2644d781f903f6 0x11c42d820d1186 0x19b4320889706e6) (w 0x4131898d12da 0x1d944d489850d4a 0x289c31a87670eda 0x230443885d50f6a)) (q (w 0xc6425d85fe8287 0x22f42bd81430646 0x216a0a1c8c110e2 0x50c55489af05d2) (w 0x21c446088bd0baa 0x2044bf8a4e8287 0x50c45f41cd831e 0xa4413881488287))))) (q (q (q (q (w 0x12bc38087a90592 0x15ca106c6ed12da 0x1cfa0b0c13f02c2 0x15e430b81ff081a) (w 0x1d9c4d48247051a 0x18d43b6898d1472 0x16428a835103ff 0x2614320813f079e)) (q (w 0x289c2ea86350ece 0xb2409a80fc84e3 0x7d4343883f078a 0x2ae430b82b70512) (w 0x1e9c20983f908b6 0x1bb43b68a390baa 0x4fc1b2876f134a 0x25b4188887d144e))) (q (q (w 0x7fa09ac6350eca 0xc4411e813500aa 0x144c2748505124a 0xebc09f876512da) (w 0x5842aa85570c32 0x261432089a9144e 0x9c42ea86350ece 0x103a09ac87d0f4e)) (q (w 0xadc0fa85e9084a 0xfe422d8287149e 0x1c2c51c85d50826 0x289c09f86350eda) (w 0x2c942fa81fe847b 0x21bc2d1823d00aa 0x5842a78aed026a 0x4fc3b68a391352)))) (q (q (q (w 0x18d43b389850c82 0x21541388a270baa 0x21e40a1887d0f4e 0x94436413590fe) (w 0x8f63d3887d00b2 0x185c22b81ad10dd 0x1e9c0b083f90a9e 0xdb40f6813f0baa)) (q (w 0x9443684ab10fa 0xa1e43e85d50c82 0x28e44b68135047a 0x1db43b289a9130a) (w 0x21e451386350ece 0xb1a09ac87f10fa 0x2af211ec38902ba 0x8841ba83890136))) (q (q (w 0x199c37d851900aa 0x5740e686a90d8a 0x58430d85530aae 0x26a404dc13f0baa) (w 0x242c3b68a390d22 0x8863b2896d1332 0x19043d3887f04e2 0x18d43b389850baa)) (q (w 0x21e443e8a2710aa 0x73a148c13510d6 0xe2440e8b290556 0x3d41a886b90552) (w 0x242c4b687671352 0x2aba0e7c6350eca 0x8dc17c82fd0c8e 0x1bcc12f895f086e)))))) (q (q (q (q (q (w 0x15540ae81cd02fa 0x19a430986190c36 0x1754123824309b6 0x28e43b386a51352) (w 0x25b44cc890b0eda 0x289c28a86350eca 0x4fc1e78515039e 0x18d43b389850c82)) (q (w 0x19020e7ca270baa 0x18d43b389850442 0x21e40e78a270baa 0x4d4435829103da) (w 0x15ec43e87a710fe 0x4c6098851a826b 0x88609e813f05b1 0x4c211bc52f09f1))) (q (q (w 0xdda098c7cb0442 0x1f2c09186f11406 0x85442942438276 0xa461f782f6842b) (w 0x205416480110291 0x25b4257852f0f52 0x98c2bd81498dda 0x1d944d589a9003e)) (q (w 0x7e47281350ece 0x2764075810b000d 0x121c0a0804900de 0x18d2037c143067e) (w 0x4a200fc8e7003e 0x32400481050a22 0x18fc11081fa8013 0x26446d80090b92)))) (q (q (q (w 0x26144d582630cda 0x18d40d487671352 0x23943e183b510c6 0x7c22583af026a) (w 0x2440640c98286 0x110c2e340eb8b92 0x5b412981050256 0x17c2f3835d0296)) (q (w 0xd242a78009070e 0x15ec131816111b6 0x104c22783651352 0x227c075863f0c82) (w 0x261433687c30002 0x22341508b29012e 0x25b4485889f004a 0x18d43b387650002))) (q (q (w 0x23940a1844b075e 0x267c155836881d7 0x4d2085c389103a 0x7e064801f01d6) (w 0x239a064c0790901 0xefc11b401f803e 0x186c30e80050aea 0x175c2ec81bf0262)) (q (w 0x1f2002c7cb080e 0x90c37584510d4e 0x144c5aa823906ee 0x1514059813b01b6) (w 0x16a430c861b07ae 0x13a4002841515a2 0x1a944d589f10286 0x26a409a88670e82))))) (q (q (q (q (w 0x1600f86350ece 0x293c30b81a90559 0x1c5c496849f106e 0x48c07a81090d9e) (w 0x175451389490a2a 0x1db451c89a9079e 0x1d9c4c28adb06b2 0x4d4002807d8c6a)) (q (w 0x2242002c407003e 0x1bc42884570796 0x158437680050b36 0x1d944b680b911be) (w 0x101c03e801f0c6a 0xe32002c01f026a 0x443b88081060a 0x1ea4380864503d2))) (q (q (w 0x1f2c06dc4af0a5e 0x4d44f887410f66 0x25b43b389a9079e 0x7c31a87650dda) (w 0x2e62075c0051166 0x36c06a83410016 0x1c045968771070e 0x4d4098c7cb0a5e)) (q (w 0x1bb44b68767079e 0x18d445980eb0eca 0x36a002c01f000a 0x5ca06dc52f165a) (w 0x186430d8309012a 0x6a44d781f90f66 0x25b43b6898d0d4a 0x1d9c4d489490eca)))) (q (q (q (w 0x36a04ac70d0c6a 0xf3c2ea807d1292 0x1d94376896d1352 0x3ae31a87670002) (w 0x5b62ed85151431 0x1400f80eb0269 0x2274012888a800b 0xf5c2d3854481d7)) (q (w 0x50c20a8ad10c36 0x7fc16b41bf90ce 0x22cc09d80b507ba 0x13a42a2881510a2) (w 0x6fc30c861b09d6 0x172420a8ad10b52 0x28d415e88df0192 0x4d4433874101ca))) (q (q (w 0x26a43b287cb075e 0x112c00f86350ece 0x982064c143000a 0x39646f8bb508aa) (w 0x2f45cc82bd00c1 0x112c1d7845700de 0x3940a185610b36 0x1c744d488b30622)) (q (w 0x1d94485896d0ece 0x324002801f0c6a 0x14040af847a80c3 0x256c0e8826908fa) (w 0x237c5da83c904c2 0x3140b3810480df 0x243c005862503d6 0x243a05ec079044a))))))) (q (q (q (q (q (q (w 0xe1c275820307a2 0x25d432683150bd2 0x2b2433f40c58ac2 0x31429683ed0b6a) (w 0x1bc1d781dd017a 0x26a438e876512da 0x31622586350ece 0x19a40d18a010395)) (q (w 0x37c070804304be 0x242e484830e22 0x5cc45186bd0cde 0x57412c8069031e) (w 0x31444882a11332 0x1c2c3e583af0af6 0x25b4037890b0eda 0x1d9c4d4871d0eca))) (q (q (w 0x101c0f6844b0c6a 0x50c06480610622 0x18d43b2896d026a 0x24a021c01f000a) (w 0x10444a4841308b6 0x2b6c4d48bc7179a 0x18631a8767130a 0x179c22480830509)) (q (w 0x17a4004827d0f82 0x116404c894710b2 0x25243208413089e 0x26a44f885d5144e) (w 0x18d43b3898515b6 0x8c440d40098ac2 0x1c2df85c700be 0xfb40098511020a)))) (q (q (q (w 0x15840048443021e 0x7c09a844b00c2 0x10c0a18005075e 0x4540ae858e8013) (w 0x185c07585f70bea 0x98c30d8459149e 0x2b6c5e681610826 0x28e44b6890b1292)) (q (w 0x1d944d489850002 0x289c31a87670eda 0x7c09a8bc703da 0x4e0048043000a) (w 0x28f40cd839d0d35 0x54404b8091000e 0x110c22481730612 0x4540ce87c10d92))) (q (q (w 0x17a42fb85f50512 0x116c52786170af2 0xdcc20983f9089e 0x252456d864102c2) (w 0x261451c896d1216 0x1d9c3b687651352 0x4d42ea8a270c6a 0x240f68043003e)) (q (w 0x1600280130ac2 0xc242a286b70429 0x2b444d783d70c36 0x181a004c7cf0352) (w 0x1d3c20583530332 0x14a430940138246 0x9444982a10026 0x15ec063800910d2))))) (q (q (q (q (w 0x98c51385130baa 0x28e44d589a90f9e 0x2b6c3b2890b0eda 0x1d9c00088a5130a) (w 0xe52004c8ed0c6a 0xbe438886e902b6 0x9414788930d92 0x21a430d8267030a)) (q (w 0x168452786170af2 0x2422c845b0132 0x2b6c32088a506e6 0x26140008a391216) (w 0x1d9c3b687651352 0x23b42ea8a270c6a 0x50c09a801f000a 0x2bc4ba40058af6))) (q (q (w 0x280c08d8971131e 0x25b41c9811f11ca 0x18d43b68765125e 0x1544476886710fa) (w 0x402004c00511ae 0x190449d864b0686 0x1c744b68a4b0f22 0x7140e089a9130a)) (q (w 0x25d416787670eca 0x21545a0863512b2 0x1443f887510ee 0x98c4304013901a) (w 0x18d44d787670f46 0x14009880d14be 0x144a840138012 0x1b9415381b8803f)))) (q (q (q (w 0xcd2021c551095e 0x1862a880bb04aa 0x31c1e7809500f9 0x6a404c822103f6) (w 0x234c42f85d5144e 0xfc403040698cda 0x261433689a9139a 0x218c0d4802b09ba)) (q (w 0x26ac4e6806909ba 0x18d43b389a9130a 0x2400985a5003e 0x266c4734013800a) (w 0x236443481a900d3 0x4c31a87671352 0x2600f8009000a 0x25c44ba815f0489))) (q (q (w 0x1f2c472811b137e 0x1db449783930ece 0x18d43b2896d11da 0x1443e88d70aa2) (w 0xbd411f87c88027 0x2bf42a8811f0056 0xdbc248401f930a 0x1db44978767003e)) (q (w 0x7e31a876512da 0x178432082470ae5 0xf3c06d807c8127 0x27343b286ed12da) (w 0x1d9c46c80011352 0x24203ec8d30c6a 0x112418480830bbe 0x4543e086c90886)))))) (q (q (q (q (q (w 0x153c52786170bd2 0x7ec0b083f9089e 0x289c320813f00fa 0x234c46c88d10baa) (w 0x25b43b68a3903da 0x1d844c2866d0eca 0x26a44e682630002 0x10a03ec6350ece)) (q (w 0x154408f89a9139a 0x261433680608087 0x137431a87670056 0xb4c30e833480c3) (w 0x26a44e6855100c2 0x278a030c6350ece 0x18403e409184fa 0x4fc14e841280c3))) (q (q (w 0x266c32085a10346 0x26a42ea8a2706fa 0x18d43b389850cda 0x18447340958aa2) (w 0x26a44e6807d012a 0x4c4a886350ece 0x255a002c0050012 0x30425140098f9a)) (q (w 0x1861d781748027 0x110c1d882310121 0x18622580610252 0x1f606b896102e5) (w 0x290c2238443082d 0xe4417c40918462 0x2562fb80810906 0x2543098745051d)))) (q (q (q (w 0x1da40f540958d96 0x2f402f890f0016 0x25e2b08457044a 0x25a04cc15d0215) (w 0x25e1d7844b025a 0x92412f86c5001d 0x25c25787010c3e 0x12ac0d18099111e)) (q (w 0x119c3c686e30622 0x1df43bb86dd0f0e 0x2c7c000836b1406 0x50c4508b7b0546) (w 0x13745cf85a50f8e 0x23ac47185d50356 0x3e00288e910f6 0x41400380830121))) (q (q (w 0xebc22582bd025a 0x29ac04040918ac2 0x28e404a40818f52 0x1e243c5878d0dbe) (w 0x145c07a86b90102 0x223c150824b0a2a 0x13743e381ed004a 0x238c2ea81ab0ac2)) (q (w 0xc571409591d2 0xc443808011039a 0x25b4376868f0eaa 0x89c2b987351352) (w 0x12bc29785d50c36 0x2d436b82d48007 0xc329830901b2 0x6ac07a80c70212))))) (q (q (q (q (w 0x17542338373095e 0x19408e81048007 0x213c001844f0f82 0x8ac01a81210d0e) (w 0xaec13b835b0222 0xd042b087c7072e 0x21940d4846706ca 0x23a447185d5012a)) (q (w 0x40c1c880b68007 0x1b7c41b82d505f6 0x1e24070878d0daa 0x15c04083090e06) (w 0x155428a80f5018e 0x70c100824b0aae 0xdcc001888f0542 0x25443281a908ce))) (q (q (w 0x6ac0078091095e 0x238c5cf85d50ac2 0x21ec47487c70286 0x2852001c00511d6) (w 0x1d1c166400f872e 0x1b2408a8a350e6a 0x112c29c845d02e6 0x256c1888613075e)) (q (w 0x1e1c47180750172 0x23740d582630eaa 0x1f1c0a180030ba2 0x14475887b11d2) (w 0x462b380128007 0x112c15183870115 0x69c4508a730a9e 0x9419984570572)))) (q (q (q (w 0x1443cf401389d2 0x1461c58172806b 0x1f1454681f703e1 0x24bc4b680ee8103) (w 0x212a04ac76d0eca 0x18d204cc8ad134e 0x25642d88bb012a 0x1f42057c75f0ee1)) (q (w 0xc8443d40b586de 0x148c00240b786aa 0x214419280048177 0x31629c8ac6817b) (w 0x442f4897b000d 0xdfc1368649025a 0xd2a008c44b075e 0xfbc0368463025e))) (q (q (w 0x1c7c3c384e704da 0x326257852f01aa 0x2041d7806111b5 0xfc296853700ba) (w 0x22bc44f82ef072e 0x1842968010807f 0x10c01f83af02ee 0x227c15d839711ce)) (q (w 0x24bc4b686ed11b6 0x1db43b282630002 0x50c31984eb0ece 0x213400a87c311a6) (w 0xfe43c8005064a 0xaf4021c12d000d 0x21e401f80ba80c3 0x20625d88a4807f))))))))) (q (q (q (q (q (q (q (q (w 0xebc06bc94300c1 0x8644e940e18896 0x1401f85510baa 0x12ec44d40e592a2) (w 0xe32075c0e510ea 0x4414b845d0a72 0x1d543c386130622 0x1ef4468828104c6)) (q (w 0xaf41a085d509d6 0x112c06b83af0896 0xe5c15d82ef075e 0x9dc09780c08023) (w 0x190446883650296 0x5dc064898504c6 0x5040248541090e 0x13ac0c088750f7a))) (q (q (w 0x1bb406d4049872e 0x40c3b3876512da 0x4402488ab0c66 0x50c2ea80eb0682) (w 0x21243de8313007e 0x5443a8523064a 0x39446c80e5000a 0x25b408387788023)) (q (w 0x18cc3b68765125e 0x46c47687a1007f 0x235c2a8887d0546 0x12600888a30022) (w 0x25b446f820901c1 0x23b41a087650532 0xfc19f88d70c66 0x12400a811b11da)))) (q (q (q (w 0x23940a1887d000a 0x4443e80bb0022 0x46008887d017a 0x127450c845b03b1) (w 0x91c54840498bb6 0x2ee2ee828d0c82 0x2f642683cb1119 0xe2c1e588150b11)) (q (w 0x21341e984af0a5e 0x227a060c6ed12da 0xb2c21340c98976 0x26140008bcd113a) (w 0xe9206bc6330ece 0x243c00585e90522 0x1c7c3c383870c92 0x1754000836b01e6))) (q (q (w 0x36a005c025112a 0x44b686ed0f5e 0x18cc3b38765102a 0x25c257852f0016) (w 0x940a180c901ae 0x5400880cf0a46 0x25b4143400b800a 0x23e44d489851472)) (q (w 0x1d9c3b6876500b2 0x21b443c87a70c66 0x9ea064c011004a 0xc2c06bc509094e) (w 0x36e275844b0a0a 0x7cc3808a230c2d 0x11cc24f8837047e 0x15c18587170e06))))) (q (q (q (q (w 0x145c28a850501ea 0x261457e84890a26 0x101c2ea84eb1352 0x44189801501b6) (w 0x190428a848e81c3 0x6427c40e58912 0x145458781d7157e 0x154111401981ea)) (q (w 0x6428b8b1080ab 0x1ddc3c6868f00aa 0x73437f80e50efa 0x1e1c18880c50e02) (w 0x175414580e10eaa 0x36c29784af080e 0x660088313002a 0x10841f284390959))) (q (q (w 0x9340f18b6701a6 0x21b44c9839b026e 0x4400a83130032 0x60407488790f4e) (w 0x9d4021401985c2 0xd940b0868715da 0x1bb428986410ee2 0x1d9447c89a9130a)) (q (w 0xbb406a83030ece 0x62c0868633001a 0x6401b85a302f2 0x4400a83130baa) (w 0x13ac43c81810f4e 0x2c064814305c2 0x202005c005002a 0x2c43f8523004a)))) (q (q (q (w 0x2e0088005002a 0x1bb4098809700dd 0x2244d4871d12da 0x18cc0a187670eca) (w 0x33c29180251166 0x23944768005002a 0x16008800b10fa 0x2e7a005c37b0d45)) (q (w 0x3140b94011800a 0x40c3c380198956 0x228445886e10002 0x7b401280130656) (w 0xc00a82ef10f6 0x17540a188eb0022 0x10e00288e911c6 0x10e406985631395))) (q (q (w 0x2d9c0f1842107c6 0x93409b839b1326 0x3dc0c0804316f6 0x540088313000a) (w 0x29da021c1430006 0x237403a82df022a 0x3140b986c906d6 0x50c00988b10206)) (q (w 0x43c384ab0baa 0x228447588e910f6 0x10c05b8865004a 0x238c0088003002a) (w 0x1b641e24055800a 0x14bc2578771165a 0x1df42558055012e 0x2c7c081871f0f0e)))))) (q (q (q (q (q (w 0x4c45088b10002 0x213c05b8865004a 0x23a40a185d50086 0xc00a88e310f6) (w 0x600288eb0022 0x4cc5384003858a 0x28642098640800b 0x26a42a889850126)) (q (w 0x9e2008c6350ece 0x6f41e089570306 0x1934296816a8027 0x51a00ac387044a) (w 0x2ad400986950762 0x3e406a80d9061e 0xdbc4c4813d0272 0x5407680c505ea))) (q (q (w 0xebc225850d025a 0x1dbc4d2832d0566 0x20342e4811f0726 0x24c3b6892f0022) (w 0x1d944b68551130a 0x26a44e6801f0056 0x1ccc00086350ece 0x7bc32040138ec2)) (q (w 0x261447385d51336 0x4c31a87671352 0x4e00988c30002 0x104c21d845b12c5) (w 0x289c2ea864106ca 0x26a44c28afd11a6 0x43de86350ece 0x1640528148802b)))) (q (q (q (w 0xacc31a87670eca 0x431787bd065a 0x4c46c88b9002a 0x13a40a940138ec2) (w 0x63457940158002 0xfd424a858304de 0x4e453888411106 0x257c321813d0266)) (q (w 0x31417a817d06de 0x444068803002a 0x24c1c9811f0ec2 0x24bc4b689a5139a) (w 0x26a44c286910056 0x1d9c3b687650ede 0x18bc00985510c6a 0x41d7844b0a1a))) (q (q (w 0x18ec48682be8023 0x226c44488490057 0xebc225850d0022 0x1d82008c0010026) (w 0x1d9c4d489cd003e 0x222200fc0110c6a 0x4400f889b054a 0x1444240118026)) (q (w 0x31417a836f0c86 0x2734049811f112e 0x2614348892f12da 0x1d9c3b687651352) (w 0x4400985510c6a 0x1a2002c0111172 0x72413f86b302b2 0x1b9448580930012))))) (q (q (q (q (w 0x1d9c3b289a9130a 0x224c2a882a90c6a 0x1446c87cf114a 0x622002c0030026) (w 0x107401f87a1055e 0x3140be87cb0236 0x24bc08f88a3035e 0x23b44b685510eda)) (q (w 0x1446b86350eca 0x2604c8860800b 0x463d580591119 0x4e000844301a1) (w 0xc00fc09306a1 0x4052889c807f 0x1440634027804e 0x419780868087))) (q (q (w 0x2d54107806480a3 0x133422640558002 0x13dc1b2838300fe 0xffc14980e70066) (w 0x419d82b30616 0x230c02c889680d3 0x1ed403c807f917a 0x35a040c0050c6a)) (q (w 0xc2c4068a190a26 0xb4002833b0566 0x16445e40898002 0x9c04bc7b51186) (w 0x20404486350ece 0xcec159830b00d2 0x2060008005005a 0x131c1fe854b0851)))) (q (q (q (w 0x76c00a854300e2 0x12c196862f09d2 0x4002856108ae 0xe40b782f08113) (w 0x6940f1800703ce 0x8940cb84a103ca 0x419682b300f2 0xe403f86368073)) (q (w 0x18dc3b789a5003a 0x26600280810112 0x1584031851f0035 0x74c1de401b875e) (w 0x158431783af016f 0x29a062c001000a 0x29e00081e70362 0x326426802b1119))) (q (q (w 0x230c442802b1089 0x31404c80cf912e 0xf2c44040c58102 0x2ce413940d19086) (w 0x138c28b882905f6 0x5b406f82a9145a 0x214c44984af144e 0x26143e788a511ce)) (q (w 0x1d94376890b0ece 0xd455e40d78c6a 0x2f4068801100b2 0x1d9448586ed01ae) (w 0x26404080358c6a 0x1640684099818a 0x52062c7650dda 0xcb40ed8a190a26))))))) (q (q (q (q (q (q (w 0x264002880d0102 0xac44540d18002 0x271401189351096 0x112c26583d70aba) (w 0x2041d780d109d2 0x404c880d0c5e 0x18b45a381de8047 0xacc19681db01a6)) (q (w 0x35a015c0010c5e 0x2034011802b040a 0x8e04c8081000a 0x22f445d83010231) (w 0x3fa015cbcd112e 0x17b44ad81d10686 0x25b43b3871d1176 0xdb409f86370eca))) (q (q (w 0x2f3401388bd1186 0x269400e880d0822 0x261419682b30ede 0x8c04086370ece) (w 0x20406780010132 0x269400e807f0046 0x20401186370ede 0x9e4cc809a8047)) (q (w 0x1a444d4889f1102 0x25b43b68a390ece 0xc31a87651216 0x7d41e280fa8103) (w 0x12ac0b082b70aaa 0xc4442088570866 0x2864040881d0192 0x26943b2890b12da)))) (q (q (q (w 0x19044d489490ede 0x26631a8767130a 0xebc2b58561016d 0x401180050c5e) (w 0x1124311830c8137 0x84418582e505c6 0x2de000832d0566 0xc340368449032d)) (q (w 0x2fc0f382e3163a 0x19041b280b703b6 0x28643b38513130a 0x172419684570c6a) (w 0x17c00285610136 0x33a02fc0010046 0x404d805f005a 0x22202fc0230ad6))) (q (q (w 0x26a44a4807f00d2 0x17c2e486350ece 0x8e00280230ad6 0x8c016803500bd) (w 0x167400040238002 0x1a60a488e680bf 0x1e418540898baa 0x419682b30072)) (q (w 0x1e6154823c8073 0xeb4066822900e1 0x1704017824f0506 0x431785610036) (w 0x28e05184848137 0x4c2f4851300b5 0x158419c84c1005e 0x1d944b68767130a))))) (q (q (q (q (w 0x2c8c1d780390c6a 0x16e00080050036 0x252432084590825 0x289c2ea8a4f123a) (w 0x16c04d85e90162 0x28e43b389851352 0x18d43b2896d0eda 0x49202dc0050072)) (q (w 0xa0c2218013070a 0x1e444640138002 0x2c615482588137 0x242c4b6809b110a) (w 0x1ed405bc8971186 0x142bd803900b6 0x16e31a87650b4a 0xacc5b8839f04b5))) (q (q (w 0xec05380b70002 0x142bd833900e6 0x26a44a487650b4a 0x18fc289864106ca) (w 0x1d9c4c2805b0b92 0x229201dc0010c6a 0x6f404c40818102 0x2cc03885970306)) (q (w 0x1f0426984431592 0x26c30885e90406 0x28e42b085a50af6 0x1d94485896d0eda) (w 0x4fc1fc85a30a26 0xdb4209845b089e 0x17c4d489490102 0x65400283af0c5e)))) (q (q (q (w 0x18fc01d864106ca 0x1d9c4c2805b0b92 0x26600080230c6a 0x22d4434804910a5) (w 0xdb4209809911ce 0xebc0ca805f0102 0x26a44a480050c5e 0x172432083650c7e)) (q (w 0x18d43b3898500b6 0x126000803b0046 0xb8c18685b506cd 0xcb404f81e7017e) (w 0x2dc00085610566 0x144c01d85a30092 0x2524320863f06ca 0x142bd805b0b92))) (q (q (w 0x1d9c4c289a90b4a 0xee01186350eca 0x22d443483cd10a5 0x239c04d889e8093) (w 0x14202dc0050af6 0x170c0c9823509ee 0x51c3048063087a 0x1cc159817f0916)) (q (w 0x73c44040818002 0xc002857b0f5e 0x26403380108133 0x4631a876512da) (w 0x289c12e85130a19 0x169402d801101ae 0x1d94485896d0076 0x1404081ed0c6a)))))) (q (q (q (q (q (w 0x25c44b40118002 0x18d401d801100cf 0xd4402c80488023 0x2eac0ce81b70472) (w 0x2864320851706ca 0x74034816d0baa 0x27c2a180b30196 0x16942bd82b3065a)) (q (w 0x1d9c4c287650076 0x1431a876f134a 0x18bc01180110b46 0x2522008c0010006) (w 0x55c062401d8baa 0x19041b28a190a26 0x26144d4801d0baa 0x12600086350ece))) (q (q (w 0xd94024815701ad 0x175450c86410a26 0xec2d2801100b6 0x242c4b68767130a) (w 0x4600086350eca 0x4431a80670075 0xee10688ae8023 0x22742a985a1007d)) (q (w 0x25242088641027e 0xf34430403f901a 0x415988ad1096 0xe9c0ce80b309b6) (w 0x4317832d0876 0x16e03c888a8093 0x26a4034c55302c1 0x15ec02d86350ece)))) (q (q (q (w 0x1d94485896d000a 0x18d43b389a91292 0x12202dc011101a 0x286203cc0010702) (w 0x16e008880d00b6 0x2a422d81a10a61 0x224c43489e909b6 0xdb403c805b11c2)) (q (w 0x286401f8365027e 0x26a44a489850db6 0x4440686390ece 0xa54549405b8046) (w 0xce40a381df0566 0x26a44068a190a26 0x1d94485896d0ece 0x25e00083af0c6a))) (q (q (w 0x1e402d80b11525 0x113c22d855d012e 0xd9450c80050826 0xfc1b6880d1292) (w 0x18d43b389a9130a 0xfe0088023089a 0x2da4038839f1025 0x1e404383a716e2)) (q (w 0x55c01a82b3065a 0xd94002862f007e 0x26a450c8513089a 0x4440686350ece) (w 0x230a011c0010046 0x1d944b6871d0056 0x8c31a8767130a 0x2f447340118022))))) (q (q (q (q (w 0x216405d85b28047 0x17a015c003112a 0xd6000862f075e 0x25b44d4806f1182) (w 0x1d9c38e88ed0eca 0x4400288e50c6a 0x140588890800b 0x239447688a30f96)) (q (w 0xb4438040058022 0x1d94376896d11da 0x400280110c6a 0xfc5cc8700807f) (w 0x18d43b2896d000a 0x2202002c01111da 0x2112008c843063e 0x214a01fc885063e))) (q (q (w 0x9aa02dc869064e 0xf94412405f8a12 0x13a400a84cb099e 0x4317844b075e) (w 0x219c193885080f3 0x2f1c5408048812f 0xc9c42d4049812e 0x224418f88508133)) (q (w 0x219c18e88908137 0x257418f80ec814f 0x74c00d84c08153 0x4a058c00100e6) (w 0x6c0a384850a3a 0x2de00080730ac2 0x2ee00080cb04ba 0x235c08d82510ef1)))) (q (q (q (w 0xacc0da8732817b 0xec412040bf8002 0xacc0a385270c5e 0x1640a440c58002) (w 0x7542d280c500ba 0x1d9437680050626 0x1ea40b0405d8002 0x297c5e3859f179a)) (q (w 0x2614105805d0502 0x26a44e6876512da 0xc1c3b086330ece 0x2a640ea862f00c6) (w 0xacc0a380050626 0x2d4021405d8002 0x28dc59c85f30be2 0x12fc45a88e7018a))) (q (q (w 0x113c076805d11b2 0x1bb43b6892f130a 0x1d9c4d489cd0eca 0xc1c3b080bf0c66) (w 0x2a640ea862f00c6 0xacc0a380050626 0x1db449780bd0002 0x51c03183070c66)) (q (w 0xc4c31781d51532 0x10e00080050566 0x132425c80a30751 0x176000812d0892) (w 0x16da021c0430e65 0x2a4051c0010c5e 0x10e3998043000a 0x125a008c0110009)))))))) (q (q (q (q (w 0x24441b2819d167a 0x204c5e3806d05ce 0x18bc0518081010e 0xacc5b480050626) (w 0x40218b71073e 0x25b400c88bc80db 0x225c46186330eca 0x1407b83290dc2)) (q (w 0x5fc23982ef03da 0x4001806d0086 0x16402e89c28033 0x2744325852d117a) (w 0x1ed444b838702fe 0x2da440981dd0156 0x25b45b8839f0566 0x10c03686330eca))) (q (q (w 0x400c80050626 0x1b4460806d1186 0x15dc00b81648033 0x19042898365002a) (w 0xc4c4f680010c7e 0x28c04d817b0baa 0x22b200bc0050032 0x185c0a381ad0026)) (q (w 0x7ec03483f9089e 0x12ac0ef814d00b2 0xd941b7836d1292 0x26a451c896d0a26) (w 0x1db43b288f9167a 0x175400b86330ece 0x7f404d801102f6 0x1418980730146)))) (q (q (w 0xc00c804303da 0x145407a40118002 0x4e57e863f016a 0xdbc0d683f90865) (w 0x12dc45385d5167a 0x1d9c4c28b391352 0x1643b2896d0956 0x1ed445e80030c66)) (q (w 0x230444b88c3002f 0x400881ed01ce 0x1400c8011007e 0x1f5c1c180548023) (w 0x66000862f0066 0xce000818100d5 0x141898019006e 0x198022))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,180),(1,53),(2,12483239992),(3,13825851550),(4,579416390875329322548862304276),(5,1058450378587521197),(6,8560329698827304501431),(7,103366643867818),(8,12483633273),(9,118790981865642668830711812),(10,120960574890146),(11,64080447709230710353518632),(12,117110471860345),(13,71335294367426390466707546),(14,195721459277829),(15,63145550647117035265707238394784088068),(16,195720250761257),(17,1540331138320302171),(18,127006143865001),(19,2341928589257490584555788772810105389707122662754962800644),(20,71032767570948473843105882),(21,34713964669155128334969567125538099236061938155545),(22,905323592807555193),(23,1071986469458436186),(24,1720506457818357815),(25,117110337642632),(26,1058472920320761946),(27,13423149193),(28,1062978720179347546),(29,124828970144858678550642779),(30,69825095778326),(34,113945723106197224978456580),(35,14228611241),(36,63145550917022725022576088825925148729),(37,11275534473),(38,13423018121),(39,126452361035870),(40,100616656674968),(41,71335294362929937732182106),(42,959377233092509849),(43,1842014031989407748),(44,113945944534685603877838852),(45,756688308738662457),(47,14966702170),(48,8670960622022782468186),(50,13691617436),(51,1697973620234494043),(52,107598382924358211271630852),(55,945895610935841346584558051418),(56,959373385405841557),(57,1067480119575486633),(58,128651384258671),(59,102266796179507),(60,117111478739034),(62,117582129842010983120691230),(63,13909799896960975200260),(64,8671010163267883950249),(65,13825990843),(66,36270652577782188994740247),(68,15237573614768009035867),(69,572011034853228594),(70,1035920281795797032),(71,8671010163269494595765),(72,1058472920320794714),(73,1711563579859943469),(74,579420017652675576445501128760),(75,756688308604444729),(76,954855488099917849),(78,71335294344894647226482863),(79,8560329682882506670243),(80,4169464116846073954334),(82,126039519534694910909194347),(83,819747499480653881),(86,954863184681312297),(87,209465488662550),(88,71032915257498751858974810),(91,4766938249539340760075266115666010),(92,1720444884228071515),(93,581901641789362220134799974490),(96,15237695221853955252282),(97,9002984002601251864738),(99,1747438439814627332),(105,14295916706),(113,8707921675709484277850),(118,15436283928),(120,8338784108061866098851),(121,4686036004055584063548),(129,572019282331426889),(135,990907380635557978),(137,225328059175747842285173432324),(139,11437260579116140511257),(141,15436054639),(147,9003015527799247741127),(148,71032583247635570348114010),(149,873801142919979098),(150,1058466872805679194),(162,1053925883272618008),(163,959378882964111529),(165,1058450378654703779),(167,1058467421688979645),(170,213307470626844),(177,8670992148869508694197),(178,64382458077957500022628501),(180,972894631594729629),(184,948299853193923863182257569851),(199,215509513912350),(200,9002853380617925836948),(203,113261980065942),(207,38386752332401215939969032),(210,10403119255),(218,959366238378991769),(219,94569275629730),(221,90717830389867),(231,172884214037722246071604999626678025388036),(232,1720444884228071486),(233,8671010163268890681434),(237,1040432681274597528),(239,8523418196279832281269),(240,1058449279075770522),(242,8523251547150365376687),(243,14161297498),(257,8781708649257288401093),(259,1540300896851271702),(265,572007184616316953),(267,604185771422426768303044575396),(270,8671010159969147633827),(271,23576378033471526839533598),(274,13825990839),(278,4686036005156035461182),(279,520012608485546825750212538089488433618981),(292,1765480878152605755),(293,4766925844143722019293368443920434),(295,11476992165),(302,959382731254735001),(306,49183991702506676426975589881530843166),(312,2576175541247758906271572494196740),(321,13020602547),(325,4685981960857706684457),(335,8670987645269411512482),(344,1058448727910678691),(350,990907379293085786),(351,11437553315291949621273),(352,73753145925573260652855445),(353,37782990633100968016298044),(377,115465772058179096544157803),(383,102816485286041),(387,9002970490153102311580),(389,8523323604744403304601),(395,463044283272051745643356241956),(408,842273747780305049),(414,6936791018366443921556),(422,837769597523804217),(424,22971841336692315527544836),(448,959370087005331609),(453,188022595510297),(464,927844889882189994),(471,14295916634),(475,959369537115234473),(485,1540300897656430617),(499,103371791473002248791613465),(502,999920077649821786),(507,1040456322788008085),(513,208915263217724),(520,208922913775708),(524,13577366650333441122352),(527,959369537115201699),(529,572019282264277054),(541,959370087005331620),(543,112713566543962),(549,14832803930),(550,1053911040402096184),(571,113945723119710774451888184),(575,819747499614871609),(583,314474551788383930695167729668),(587,15704490020),(594,959369537115201700),(602,1058472919918264490),(603,1736796),(606,8117540287063461896354),(608,959378883836551337),(621,195721459228708),(635,959367338091905177),(641,104466155479210),(643,116012101099610),(645,999920077649428570),(646,990909030104211609),(655,121510330736730),(673,9002835366219147919508),(693,1941738),(703,153521491862228800730728398856),(707,117110539198617),(720,195719647174733),(743,13577312605488443662409),(807,7859141737249453350949),(811,210563725279268),(818,195720318378020),(824,815246651652620424),(836,1098981125765111972),(840,3416379),(848,3449113),(865,3186987),(877,563016481123041336),(879,3449143),(886,3383639),(889,3219787),(890,3449175),(896,210015244476478),(909,846779546229661850),(910,3416427),(921,1884372),(925,3481957),(933,3481963),(966,3449189),(972,103912238424172),(989,73751264213560905136619668),(1015,8456740973),(1017,65289853509024612403929224),(1029,1720444882952609847),(1030,15704498285),(1033,107212988154007),(1052,4685914399168258334775),(1147,66527702040612),(1148,68727597834332),(1157,3383607),(1166,14021182889409192509485),(1170,1099007517198532786),(1171,11437260579666835947545),(1182,1630365194897940522),(1188,23891640325),(1198,15436529718),(1206,3383679),(1211,1035911485702774808),(1216,104465887043734),(1218,3416445),(1222,3481897),(1223,4464607518428148195369),(1226,227057674731582),(1234,3514649),(1236,3416421),(1240,1040432131384615062),(1248,195720318378052),(1249,128657088569455),(1254,23892639749),(1274,208915598762076),(1292,563016481123303480),(1299,563016481458847800),(1308,3481969),(1319,1657393389933281360),(1327,15705358435),(1330,8338932739496235008195),(1332,38387564232380472663433271),(1333,210015244181535),(1354,819747501359702073),(1356,959367887847833757),(1361,188022797328406),(1381,14093884491596361588791),(1391,15704457315),(1406,208915598368813),(1410,52178243255081865064906414398525161498),(1434,13624737989),(1438,68727597793340),(1451,73752592523266994902417556),(1462,9002970490151155998868),(1464,1040435979809628329),(1487,1884280),(1493,7859159753297432559780),(1510,208922913775676)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2473924 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x25c4bb83270119 0xff42a587f2807f 0x210a021c4e9002a 0x145c28a80590056) (w 0x175447c801d167a 0x263402480350076 0x1d944d48985014a 0x10c31987670eda)) (q (w 0x15ec0ed854300e2 0x16c3178313007e 0x2a5415980970096 0x400880050032) (w 0xae04c88448033 0xe201dc0190e65 0x144c208863f0b92 0x199201cc05f0a9a))) (q (q (w 0x22ec4e1841903e6 0xe2024c85b0baa 0x1ec0c084ef094e 0x124289812c8073) (w 0x1d9c4d488bd096e 0x126319876d1472 0xe42d1809f03ce 0x1418982b30616)) (q (w 0x18cc3b389850076 0x1fc00080190022 0x230400c86330f6a 0xe600c88c30032) (w 0x29c01680ad002d 0x1401c834d08fe 0x5e00080110032 0x218a016c0670c65)))) (q (q (q (w 0x142a01cc84d064e 0x7940d2803b80be 0x144c0248225032e 0x76c0f3803911f2) (w 0x2a5401f82b3005a 0xc4c00b805b012e 0x400c8011000a 0x46056885a800b)) (q (w 0x459e864f11ed 0x417f8004802f 0x168409f801e8033 0x20342088a5f0db6) (w 0x27344c280050682 0xc31a87671352 0x19040018026803f 0x1a4451c896d1216))) (q (q (w 0x1db43b289a9130a 0x18d451385d50ece 0x230c00888bd110a 0x743e140278f6a) (w 0xcc42c38026803b 0x9e0008019000a 0x216c461801104e1 0x9c45e80030f6a)) (q (w 0x6400285870662 0x142c388c10002 0xebc28640118002 0x200cc0010896) (w 0xcbc00040278c5e 0xe619c8000805b 0x201fc1b30001 0xde4000404985ba))))) (q (q (q (q (w 0x16e15a800080b3 0x202ec2e70001 0xacc000406785d6 0x1b616d800080d7) (w 0x203dc0cb0001 0xcb4000407f819a 0x2364c08000810f 0x204cc6890001)) (q (w 0x2a64000409b8f76 0x28e5b88000813f 0x2053c9b10001 0x143400040a99756) (w 0x2b62c380008157 0x2052c0a50001 0xc1a840b58ce2 0x2fe1db8000817b))) (q (q (w 0x2062c1470001 0x5a4000407380e6 0x32e0ef80008193 0x2066c2830001) (w 0x1c400040cf89ee 0x3461c0800080e3 0x206bc25d0001 0x129400040d98876)) (q (w 0x3860da800081b7 0x2072c4c10001 0xcf400040e78a06 0x3ae1fb800081d3) (w 0x2077c41f0001 0x12f400040f58322 0x3e6160800081ef 0x2047c08f0001)))) (q (q (q (w 0x59400040ff853e 0x4160b180008203 0x2083c2170001 0xbcc00040e381c6) (w 0x618b80008213 0x9c2085c003039d 0x15a401440038006 0x16c1d7862c8053)) (q (w 0xc42d410d804e 0x4a41f18a648223 0x147c0808053013a 0x31405f80f5020a) (w 0x16c02c803901de 0x172400283af004e 0xe443264053901a 0x3043b2409d8a6a))) (q (q (w 0xd0402987ef0c66 0x3d2029c011000a 0x14a05fc027017e 0x16c00b40538baa) (w 0x3e405f4017800a 0x1401380ef01b6 0x14c52f80168183 0x39a00bc0c10072)) (q (w 0x12029c3990462 0x5e00b8047808e 0x164007824f01b1 0x41c1278028801f) (w 0x9c02d8059021a 0x1ccc0028017075e 0x71c05081168053 0xe2c43488d9008a)))))) (q (q (q (q (q (w 0x1bb44e680230796 0x1d9c3b289a91216 0x3c54a895d0c6a 0x3b400280170682) (w 0xa639980290022 0x440078a95003d 0x7e0028029002e 0xac46180951171)) (q (w 0x7c00880050682 0x19a00bc0170052 0x2200fc0e7049e 0x44425888b01be) (w 0x1d9c4d4894900d2 0xe6402f40098c66 0x93c59a80e707da 0x24059806709a6))) (q (q (w 0x1402c805b075e 0x38a004c513004e 0x244002402980e6 0x2243b24045802e) (w 0x17e00b857b0c66 0x158402d80ef01fd 0x25600280170113 0x2a54001810b10ad)) (q (w 0x1bb400e80230022 0x18d43b387651352 0x5c2bd8011152a 0xac402483a08007) (w 0x8cc0f181db043a 0x16c2b0801101fe 0x99448e4049800a 0x11dc1c580bd048e)))) (q (q (q (w 0x28e44c686ed167a 0x145c28a84af130a 0x239c3b3876d0eca 0x286443487cf10a6) (w 0x12454a80030c6a 0x1694022809500be 0x15ec00880050682 0x49c1f64045802e)) (q (w 0x130c21f847107aa 0x32c28f80f70202 0xe407780c5017e 0xebc013805b00b2) (w 0x1142b580050093 0x3c002405f802e 0x3c41d58098812b 0x3242b28307007e))) (q (q (w 0x9c00484e9002a 0x5c28983af000a 0x2a54226880d1432 0x114008805f012a) (w 0x1c43cc805c8013 0x28c02883a31026 0x1402d802d014e 0x2382016c0270022)) (q (w 0x24740a280a507ce 0x10440118517017a 0x261451c86ed003a 0x1db43b28b3d1352) (w 0x31422786330ece 0x1402d83410072 0xb400480270022 0x8e00b8045101a))))) (q (q (q (q (w 0x2f44d489850125 0x1d9c28b85150aa6 0x286422687cf11c2 0x25454a80030c6a) (w 0x11440680090046 0xe00880050682 0x12d40414009808e 0x8cc0f0814b0a0e)) (q (w 0x144c030805903ce 0x14c07185c90c7e 0x5c3198767130a 0x44445e4017800a) (w 0x7400b802b1186 0xc31987671352 0xea004c0090022 0x22f200bc05b0e36))) (q (q (w 0x1c7446188bb0212 0x18cc3b2896d0ece 0xe00280090006 0x263b286ed0795) (w 0x43c24b8053000d 0x3bc06d812b033a 0xebc2258017057a 0x263c448400780b2)) (q (w 0x15440038867001e 0x5e00288d70236 0x26a438e896d00dd 0x25c31a87670eca) (w 0x23b400b8091000e 0xc4728011000a 0x5e297804e800f 0x3bc062852701ed)))) (q (q (q (w 0x5c476401d80b6 0x237a00bc003000e 0x1404480db0376 0x18d40048890800b) (w 0x23b40028097012a 0xc472801110a2 0xc4608017000e 0x1605980668007)) (q (w 0x1f1a003c00311d1 0xc45f40098006 0x13440a780e88023 0x13ac0558b6d019a) (w 0x9c03d80d701c2 0x8e0398048802f 0x81c07e807d02a9 0x25b437689a514d6))) (q (q (w 0x4fc03487350e7a 0x237445884110806 0x1c001800901be 0x3ec0ce80048057) (w 0x1c3c686a109b6 0x1dfc1b28402800b 0x27040db873b00ce 0x134c5ab83d700c6)) (q (w 0x1c400180d3004e 0xee30d8570805b 0x2e7a01fc00311c5 0x175400340458006) (w 0x2c445f4047807e 0x22fa024c003008a 0x11400180490046 0x2d42c5821a8093))))))) (q (q (q (q (q (q (w 0x194036802f0536 0x6c03f80c501ca 0x2ec03980b7009a 0x22fc02283af0072) (w 0x11401480030092 0x11200dc003117e 0x84c42740298102 0xa44478389002e)) (q (w 0xc450801b11d6 0x1140448003117e 0x249200bc003117e 0x74c0668027075e) (w 0x95c02a401b808a 0x1c2014c0cf01a2 0x76c025809b0086 0x1ac043809f0052))) (q (q (w 0xa60228027002e 0x1a4408986c31609 0x15542ab836d018e 0x3cc28b85150f0e) (w 0x14bc12587010116 0x223c03b83890516 0x21942b085a50052 0x228447585d5002e)) (q (w 0xc00380090036 0x80a00dc045007e 0x1b7c26987890062 0xc6c2bf82bf0166) (w 0x64427804101be 0x9c43285610896 0x223c1c483af1162 0x1140018017006a)))) (q (q (q (w 0x2284475803500ee 0xa602280030036 0x23400980d5015d 0x23ac2ea83870492) (w 0xc00380091142 0x4c0c7402f807e 0xf43c380dd130a 0xcc427802f0e02)) (q (w 0x175445088eb010e 0xfc00180070012 0x1bd40428aa28027 0x20e43c485550aae) (w 0xa2c009888f1016 0x219429784af0206 0x22c445088eb0baa 0xa400b801b006e))) (q (q (w 0x22fc01f80070006 0x11404880138006 0x52c06140118022 0x13a4013805b0016) (w 0xec493400b80b2 0x1cd421486df07ae 0x26541ff84a70f12 0x2c1c380830e02)) (q (w 0x213c025888f0636 0x5c43280ad001e 0x4c29784e90baa 0xc02288eb0022) (w 0xc45f8007007e 0x114006808e8017 0x2c2d18013117e 0x7a006c003002e))))) (q (q (q (q (w 0x67c01e80b3070e 0x213c02080df0636 0x5c4328059015a 0x4400588b111d6) (w 0x16c013800d111e 0xc45f80030026 0x2c00188dc8017 0xb41dd8434801b)) (q (w 0x123c05186f30586 0x173c0e883870492 0x643aa878703b6 0x22c408180a50896) (w 0x23ac03a808700f2 0x11c0138adf00d6 0x240228007001a 0x22840058003007e))) (q (q (w 0x4600188bf0006 0x1d405c84af02e1 0x3401f8adf11d6 0x440058003000e) (w 0x3a008c0031142 0x4445f8045004a 0x11d4534400f8006 0xdbc02b8713086a)) (q (w 0xf1c2298bcd15fa 0x5c41168423130a 0x1d456583890f0e 0x2b7c007888f11d6) (w 0x11c01f8003001a 0x4600580070012 0xc1c00a83ab01e1 0x19c03f80eb0152)))) (q (q (q (w 0x112c013805b00b2 0x1df2009c045075e 0x22c4020802b000a 0xc6c000819d0026) (w 0x213c01180df10ca 0x223c4758027015a 0x16402d8adf001e 0x2c00680111142)) (q (w 0x11401f8003008e 0x108a000c003117e 0xe240b8822d09ea 0x223c47580751596) (w 0xfc56f8001001e 0x2c0238007001a 0x195c05c40058006 0x145c28a80bd048e))) (q (q (w 0x456f89f5179a 0x11c006800511d6 0x1c0048003007e 0x8bc26d40098016) (w 0x28e43a5896d0042 0x1df43bf87770f1a 0x13a400e88650012 0x3400288a111d6)) (q (w 0xc0038047007e 0x126c11d821e8023 0x24f404e864b030e 0x25b426d8a4f0832) (w 0x1ddc3c68a390e96 0x22c4004877d0efe 0x223c47580750022 0xfc0028001001e)))))) (q (w 0x2c0018007001a 0x3117e 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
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
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h42 h43 h44 h50 h52 h58 h59 h61 h64 h96 h107 h112 h114 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u128 (R u112 (R u96 Z3300 96) 112) 128)
  have u126 := (R u128 (R u112 (R u96 Z3306 96) 112) 128)
  have u124 := (R u128 (R u112 (R u96 Z3309 96) 112) 128)
  have u120 := (R u128 (R u112 (R u96 Z3310 96) 112) 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2473924 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3971 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,Z978,Z1784,Z2823⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4063,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1153 71),(R u7 Z1977 7),Z3384⟩,⟨Z564,(R Z1348 u59 59),Z2304,Z3635⟩,⟨(R u112 (R u96 Z784 96) 112),Z1513,(R (R Z2616 u52 52) u59 59),Z3879⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3994 u42 42),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1027 u5 5),Z1839,(R u121 Z2932 121)⟩,⟨⟨(R u65 Z396 65),(R Z4087 u124 124),(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1220 57),(R Z2035 u48 48),Z3434⟩,⟨Z612,Z1389,(R u112 Z2359 112),Z3719⟩,⟨(R u50 Z849 50),Z1571,(R (R Z2697 u114 114) u124 124),Z3904⟩⟩,⟨⟨⟨Z161,Z4017,Z161,Z161⟩,(R u6 Z1069 6),Z1884,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z451,(R (R Z4121 u42 42) u126 126),Z451,Z451⟩,(R u121 Z1260 121),(R u121 Z2109 121),Z3512⟩,⟨(R u70 Z661 70),Z1428,(R u112 Z2463 112),Z3786⟩,⟨Z902,(R u1 Z1649 1),(R Z2748 u125 125),Z3930⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4043,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1113 7),(R u70 Z1938 70),Z3328⟩,⟨⟨(R u43 Z490 43),(R Z4161 u127 127),(R u43 Z490 43),(R u43 Z490 43)⟩,Z1315,(R (R (R u43 Z2193 43) u44 44) u59 59),Z3581⟩,⟨(R u71 Z714 71),(R Z1479 u125 125),(R u121 Z2525 121),Z3837⟩,⟨Z937,Z1721,(R u50 Z2771 50),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3975 u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,Z989,Z1800,Z2844⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4071,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1163,(R u71 Z1993 71),Z3390⟩,⟨Z576,(R Z1370 u123 123),(R Z2323 u125 125),Z3654⟩,⟨(R u1 Z800 1),Z1547,Z2626,Z3883⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4005,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1037,Z1847,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z405 65),Z4104,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1229 57),(R u112 Z2048 112),Z3443⟩,⟨Z622,(R Z1396 u32 32),(R u112 Z2368 112),Z3735⟩,⟨(R u50 Z860 50),(R u128 (R u96 Z1617 96) 128),Z2706,Z3908⟩⟩,⟨⟨⟨Z187,Z4026,Z187,Z187⟩,(R u6 Z1076 6),Z1892,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z460,(R Z4136 u120 120),Z460,Z460⟩,Z1274,Z2163,Z3545⟩,⟨(R u70 Z670 70),(R Z1450 u61 61),(R u128 (R u112 Z2471 112) 128),Z3803⟩,⟨Z913,(R u1 Z1659 1),Z2753,(R Z3934 u124 124)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4047 u127 127),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1124 7),(R u70 Z1947 70),Z3337⟩,⟨⟨Z503,(R (R Z4165 u124 124) u126 126),Z503,Z503⟩,Z1319,(R u112 Z2260 112),Z3596⟩,⟨(R u71 Z726 71),Z1487,(R u121 Z2532 121),Z3860⟩,⟨Z947,(R Z1743 u114 114),Z2806,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3982,(R u65 Z27 65),(R u65 Z27 65)⟩,Z998,(R (R Z1823 u44 44) u52 52),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z368,(R Z4075 u126 126),Z368,Z368⟩,(R Z1187 u32 32),(R u71 Z2000 71),Z3410⟩,⟨Z580,(R Z1374 u123 123),(R Z2328 u125 125),Z3668⟩,⟨(R u65 Z821 65),Z1553,(R Z2641 u123 123),Z3896⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4009 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1045,Z1852,(R (R (R Z2998 u114 114) u124 124) u126 126)⟩,⟨⟨Z417,(R Z4110 u124 124),Z417,Z417⟩,(R u57 Z1235 57),(R u57 (R u43 Z2078 43) 57),Z3472⟩,⟨(R u6 Z641 6),Z1404,(R u43 Z2395 43),Z3756⟩,⟨Z873,(R u128 (R u96 Z1628 96) 128),(R Z2724 u61 61),Z3912⟩⟩,⟨⟨⟨(R u6 Z258 6),(R Z4030 u126 126),(R u6 Z258 6),(R u6 Z258 6)⟩,(R u70 Z1091 70),(R u6 Z1912 6),Z3317⟩,⟨⟨Z469,Z4153,Z469,Z469⟩,(R Z1291 u58 58),Z2167,Z3563⟩,⟨Z686,Z1457,(R u57 (R u50 Z2490 50) 57),Z3825⟩,⟨Z924,(R u65 Z1679 65),(R u50 Z2758 50),(R Z3938 u127 127)⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4052 u42 42),(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1130 7),Z1952,Z3353⟩,⟨(R Z524 u107 107),Z1327,Z2276,Z3603⟩,⟨(R u71 Z732 71),Z1499,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3864⟩,⟨Z954,(R u43 Z1748 43),Z2812,(R Z3957 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3987,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1002,Z1828,(R u57 Z2926 57)⟩,⟨⟨(R u1 Z377 1),Z4081,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u96 Z1194 96),Z2011,Z3425⟩,⟨(R Z601 u5 5),Z1379,(R (R Z2351 u42 42) u48 48),Z3691⟩,⟨(R u65 Z832 65),(R u96 Z1562 96),(R Z2646 u123 123),Z3900⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4013 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1057,Z1879,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z433,(R Z4117 u42 42),Z433,Z433⟩,(R u121 Z1252 121),(R u121 Z2096 121),Z3500⟩,⟨(R u6 Z648 6),(R u96 Z1412 96),(R u43 Z2401 43),Z3778⟩,⟨(R Z896 u114 114),(R u96 Z1634 96),Z2736,Z3921⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4034,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1102 70),(R u6 Z1920 6),Z3321⟩,⟨⟨(R u43 Z478 43),(R Z4157 u127 127),(R u43 Z478 43),(R u43 Z478 43)⟩,(R Z1295 u58 58),(R u43 Z2183 43),Z3570⟩,⟨(R u7 Z701 7),Z1471,(R u57 Z2499 57),Z3829⟩,⟨Z929,Z1694,(R u50 Z2766 50),Z3943⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4059 u120 120),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1146 71),(R u7 Z1967 7),Z3376⟩,⟨(R Z550 u44 44),(R Z1344 u59 59),(R Z2297 u61 61),Z3613⟩,⟨(R u112 Z772 112),(R u96 Z1508 96),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3874⟩,⟨(R Z973 u52 52),(R u43 Z1763 43),Z2817,Z3967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3972 u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,Z981,(R Z1794 u107 107),Z2824⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4065,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1155 71),(R u7 Z1978 7),Z3385⟩,⟨Z568,Z1354,Z2307,Z3641⟩,⟨Z792,(R u96 Z1518 96),(R (R Z2618 u52 52) u59 59),Z3880⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3998,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1032,Z1841,(R u121 Z2933 121)⟩,⟨⟨(R u65 Z399 65),(R Z4088 u126 126),(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1223 57),Z2038,Z3437⟩,⟨Z616,Z1390,Z2360,Z3722⟩,⟨(R u50 Z854 50),Z1572,(R (R (R Z2699 u114 114) u120 120) u124 124),Z3905⟩⟩,⟨⟨⟨Z162,Z4018,Z162,Z162⟩,(R u6 Z1071 6),Z1886,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z454,(R (R Z4122 u42 42) u127 127),Z454,Z454⟩,(R u121 Z1261 121),Z2158,Z3517⟩,⟨(R u70 Z664 70),Z1430,(R u128 (R u112 Z2464 112) 128),Z3787⟩,⟨Z903,(R u1 Z1653 1),(R Z2750 u125 125),(R Z3931 u120 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4044 u120 120),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1116 7),(R u70 Z1940 70),Z3331⟩,⟨⟨(R u43 Z493 43),(R (R Z4162 u120 120) u124 124),(R u43 Z493 43),(R u43 Z493 43)⟩,Z1316,(R (R (R u43 Z2194 43) u44 44) u59 59),Z3589⟩,⟨(R u71 Z717 71),(R Z1480 u125 125),(R u121 Z2528 121),Z3854⟩,⟨Z939,Z1724,(R (R (R Z2800 u114 114) u120 120) u126 126),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3976 u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,Z990,Z1803,Z2845⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4072,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1170,(R u71 Z1994 71),Z3403⟩,⟨Z577,(R Z1371 u123 123),(R Z2325 u125 125),Z3656⟩,⟨(R u1 Z804 1),Z1549,Z2627,Z3884⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4006,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1039,Z1849,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z409 65),Z4107,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u57 Z1231 57),(R Z2060 u120 120),Z3446⟩,⟨Z625,(R Z1400 u32 32),(R Z2380 u126 126),Z3742⟩,⟨(R u50 Z863 50),(R u128 (R u96 Z1620 96) 128),Z2713,Z3909⟩⟩,⟨⟨⟨Z188,Z4027,Z188,Z188⟩,(R u6 Z1077 6),Z1895,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z463,(R Z4137 u124 124),Z463,Z463⟩,Z1280,Z2164,Z3546⟩,⟨(R u70 Z676 70),(R Z1451 u61 61),(R u128 (R u112 Z2475 112) 128),Z3806⟩,⟨Z916,(R u65 Z1670 65),(R u50 Z2754 50),(R Z3935 u126 126)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4048,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1126 7),(R u70 Z1949 70),Z3339⟩,⟨⟨Z506,(R (R Z4166 u124 124) u127 127),Z506,Z506⟩,Z1320,(R u112 Z2262 112),Z3598⟩,⟨(R u71 Z727 71),Z1488,(R Z2537 u114 114),Z3861⟩,⟨Z950,(R Z1744 u114 114),Z2807,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3983,(R u65 Z31 65),(R u65 Z31 65)⟩,Z999,(R (R Z1824 u44 44) u52 52),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u1 Z370 1),(R Z4076 u127 127),(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1189 u32 32),(R u71 Z2002 71),Z3412⟩,⟨Z590,Z1375,Z2329,Z3670⟩,⟨(R u65 Z824 65),(R Z1555 u32 32),(R Z2642 u123 123),Z3897⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4010 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1048,Z1854,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z421,(R Z4111 u126 126),Z421,Z421⟩,(R u121 Z1246 121),(R u57 (R u43 Z2080 43) 57),Z3488⟩,⟨(R u6 Z642 6),(R u96 Z1406 96),Z2396,Z3763⟩,⟨Z876,(R u128 (R u96 Z1629 96) 128),(R Z2725 u61 61),Z3916⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z4031 u127 127),(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1093 70),(R u6 Z1914 6),Z3318⟩,⟨⟨Z472,(R Z4154 u120 120),Z472,Z472⟩,(R Z1292 u58 58),Z2168,Z3564⟩,⟨(R u7 Z691 7),Z1459,(R u57 (R u50 Z2493 50) 57),Z3826⟩,⟨Z925,(R u65 Z1681 65),(R u50 Z2760 50),Z3940⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4054,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1139 71),Z1958,Z3372⟩,⟨(R Z525 u107 107),Z1328,Z2280,Z3606⟩,⟨Z739,Z1500,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3866⟩,⟨Z962,(R u43 Z1751 43),Z2813,(R Z3958 u42 42)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3988,Z35,Z35⟩,Z1003,Z1831,(R u57 Z2927 57)⟩,⟨⟨(R u1 Z379 1),Z4084,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u96 Z1200 96),Z2017,Z3427⟩,⟨(R Z602 u5 5),Z1383,(R (R Z2355 u42 42) u48 48),Z3696⟩,⟨Z840,(R u96 Z1563 96),Z2683,Z3901⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4014 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1060 6),Z1880,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R Z443 u42 42),(R Z4118 u42 42),(R Z443 u42 42),(R Z443 u42 42)⟩,(R u121 Z1255 121),(R u121 Z2098 121),Z3501⟩,⟨(R u6 Z650 6),(R u96 Z1413 96),(R u112 Z2410 112),Z3780⟩,⟨(R Z897 u114 114),Z1640,Z2738,Z3922⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z4037 u42 42),(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1103 70),(R u6 Z1923 6),Z3325⟩,⟨⟨Z480,(R Z4158 u120 120),Z480,Z480⟩,Z1303,(R u43 Z2185 43),Z3572⟩,⟨(R u7 Z703 7),(R Z1476 u125 125),(R u57 Z2502 57),Z3830⟩,⟨Z931,(R u50 Z1696 50),Z2767,Z3944⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4060 u124 124),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1148 71),(R u7 Z1968 7),Z3378⟩,⟨(R Z551 u44 44),(R Z1345 u59 59),(R Z2299 u61 61),Z3620⟩,⟨(R u112 (R u96 Z775 96) 112),(R u96 Z1509 96),Z2594,Z3875⟩,⟨(R Z975 u52 52),Z1769,Z2819,Z3968⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3973 u124 124),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z983,(R Z1798 u107 107),Z2829⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4066 u42 42),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1156 71),(R u71 Z1988 71),Z3386⟩,⟨Z574,Z1360,Z2317,Z3642⟩,⟨(R u1 Z795 1),(R u96 Z1519 96),(R (R Z2619 u52 52) u59 59),Z3881⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4003,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1034,Z1844,(R u121 Z2934 121)⟩,⟨⟨(R u65 Z402 65),(R Z4089 u127 127),(R u65 Z402 65),(R u65 Z402 65)⟩,(R u57 Z1225 57),(R u112 Z2039 112),Z3439⟩,⟨Z618,Z1391,Z2362,Z3724⟩,⟨Z856,(R Z1586 u127 127),Z2700,Z3906⟩⟩,⟨⟨⟨Z163,(R Z4021 u42 42),Z163,Z163⟩,(R u6 Z1073 6),Z1889,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z457,Z4134,Z457,Z457⟩,Z1269,Z2160,Z3519⟩,⟨(R u70 Z667 70),Z1433,(R u112 Z2466 112),Z3789⟩,⟨Z905,(R u1 Z1656 1),(R Z2751 u125 125),(R Z3932 u120 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4045 u124 124),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1118 7),(R u70 Z1941 70),Z3333⟩,⟨⟨Z495,(R (R Z4163 u120 120) u126 126),Z495,Z495⟩,Z1317,(R (R (R u43 Z2195 43) u44 44) u59 59),Z3591⟩,⟨(R u71 Z720 71),Z1481,(R u121 Z2529 121),Z3858⟩,⟨Z942,Z1730,(R (R (R Z2801 u114 114) u120 120) u126 126),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3978 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,Z992,Z1812,(R (R Z2856 u120 120) u127 127)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4073 u120 120),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1176,(R u71 Z1997 71),Z3407⟩,⟨Z578,(R Z1372 u123 123),(R Z2326 u125 125),Z3661⟩,⟨(R u1 Z806 1),Z1550,Z2630,Z3885⟩⟩,⟨⟨⟨Z88,(R Z4007 u120 120),Z88,Z88⟩,Z1041,Z1850,(R (R (R u121 Z2945 121) u123 123) u125 125)⟩,⟨⟨(R u65 Z411 65),Z4108,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u57 Z1232 57),Z2064,Z3469⟩,⟨(R Z627 u69 69),(R u96 Z1402 96),Z2382,Z3743⟩,⟨Z866,(R u128 (R u96 Z1623 96) 128),(R Z2721 u61 61),Z3910⟩⟩,⟨⟨⟨Z189,(R Z4028 u120 120),Z189,Z189⟩,(R u70 Z1086 70),(R Z1901 u69 69),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z466,(R Z4138 u126 126),Z466,Z466⟩,Z1281,Z2165,Z3547⟩,⟨(R u70 Z677 70),(R Z1453 u61 61),(R u112 Z2483 112),Z3823⟩,⟨Z919,(R u65 Z1673 65),Z2755,(R Z3936 u126 126)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4049,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1127 7),(R u70 Z1950 70),Z3341⟩,⟨⟨Z512,(R (R Z4167 u126 126) u127 127),Z512,Z512⟩,Z1321,Z2264,Z3599⟩,⟨(R u71 Z729 71),Z1490,(R u50 Z2548 50),Z3862⟩,⟨Z951,(R Z1745 u114 114),Z2808,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3984,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1000,(R (R Z1825 u44 44) u52 52),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u1 Z373 1),Z4078,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1190,(R u71 Z2003 71),Z3415⟩,⟨Z596,Z1377,Z2337,Z3689⟩,⟨(R u65 Z826 65),(R Z1558 u32 32),(R Z2644 u123 123),Z3898⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4011 u126 126),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1051 u69 69),(R Z1874 u5 5),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z424,(R Z4112 u127 127),Z424,Z424⟩,(R u121 Z1249 121),(R u57 Z2081 57),Z3489⟩,⟨(R u6 Z644 6),(R u96 Z1407 96),Z2398,Z3775⟩,⟨Z882,(R u128 (R u96 Z1632 96) 128),Z2729,(R Z3917 u42 42)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4032,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1095 70),(R u6 Z1915 6),Z3319⟩,⟨⟨Z474,(R Z4155 u124 124),Z474,Z474⟩,(R Z1293 u58 58),Z2169,Z3566⟩,⟨(R u7 Z697 7),Z1462,(R u57 (R u50 Z2496 50) 57),Z3827⟩,⟨Z926,Z1687,(R u50 Z2764 50),Z3941⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4057,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1142 71),(R u7 Z1962 7),Z3373⟩,⟨(R Z526 u107 107),Z1334,Z2281,Z3610⟩,⟨(R (R Z763 u32 32) u48 48),(R Z1502 u32 32),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3868⟩,⟨Z963,(R u43 Z1754 43),Z2814,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3992,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1004,Z1837,(R u57 Z2928 57)⟩,⟨⟨(R u1 Z383 1),Z4085,(R u1 Z383 1),(R u1 Z383 1)⟩,(R Z1212 u120 120),Z2023,Z3432⟩,⟨Z609,Z1384,(R u112 Z2356 112),Z3716⟩,⟨Z845,(R u96 Z1565 96),(R (R (R Z2694 u114 114) u120 120) u124 124),Z3902⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4015,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1063 6),Z1881,Z3178⟩,⟨⟨(R Z446 u42 42),(R (R Z4119 u42 42) u120 120),(R Z446 u42 42),(R Z446 u42 42)⟩,(R u121 Z1257 121),(R u121 Z2100 121),Z3505⟩,⟨(R u6 Z651 6),Z1415,(R u112 Z2412 112),Z3782⟩,⟨Z898,(R u1 Z1644 1),Z2745,Z3927⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4039,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1105,(R u6 Z1924 6),Z3326⟩,⟨⟨(R u43 Z481 43),(R Z4159 u124 124),(R u43 Z481 43),(R u43 Z481 43)⟩,Z1306,(R u43 Z2188 43),Z3574⟩,⟨(R u7 Z704 7),(R Z1477 u125 125),(R u57 Z2503 57),Z3833⟩,⟨Z933,(R u50 Z1705 50),Z2768,Z3945⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4061 u126 126),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1150 71),(R u7 Z1973 7),Z3380⟩,⟨(R Z552 u44 44),(R Z1346 u59 59),(R Z2301 u61 61),Z3632⟩,⟨(R u96 Z777 96),(R u96 Z1510 96),Z2613,Z3876⟩,⟨(R Z976 u52 52),Z1775,Z2820,Z3969⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3974 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,Z984,Z1799,Z2832⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4068,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1158,(R u71 Z1991 71),Z3388⟩,⟨Z575,Z1365,Z2320,Z3644⟩,⟨(R u1 Z798 1),Z1534,Z2624,Z3882⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4004,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1035,Z1845,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z403 65),(R Z4102 u42 42),(R u65 Z403 65),(R u65 Z403 65)⟩,(R u57 Z1226 57),(R u112 Z2042 112),Z3441⟩,⟨Z619,Z1395,(R u112 Z2366 112),Z3733⟩,⟨(R u50 Z858 50),(R u96 Z1614 96),Z2704,Z3907⟩⟩,⟨⟨⟨Z164,Z4023,Z164,Z164⟩,(R u6 Z1074 6),Z1890,Z3231⟩,⟨⟨Z459,Z4135,Z459,Z459⟩,Z1270,Z2161,Z3524⟩,⟨(R u70 Z668 70),Z1440,(R u128 (R u112 Z2467 112) 128),Z3801⟩,⟨Z907,(R u1 Z1658 1),(R Z2752 u125 125),(R Z3933 u124 124)⟩⟩,⟨⟨⟨(R u7 Z292 7),(R Z4046 u126 126),(R u7 Z292 7),(R u7 Z292 7)⟩,(R u7 Z1120 7),(R u70 Z1944 70),Z3335⟩,⟨⟨Z501,(R (R Z4164 u120 120) u127 127),Z501,Z501⟩,Z1318,(R (R u43 Z2196 43) u59 59),Z3593⟩,⟨(R u71 Z723 71),Z1486,(R u121 Z2531 121),Z3859⟩,⟨Z945,(R Z1742 u114 114),(R (R (R Z2805 u114 114) u120 120) u126 126),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3980,(R u65 Z26 65),(R u65 Z26 65)⟩,Z996,(R Z1822 u52 52),(R (R Z2857 u120 120) u127 127)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4074 u124 124),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1184 u32 32),(R u71 Z1999 71),Z3408⟩,⟨Z579,(R Z1373 u123 123),(R Z2327 u125 125),Z3663⟩,⟨(R u1 Z808 1),Z1552,Z2639,Z3895⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4008 u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1043,Z1851,(R u121 Z2982 121)⟩,⟨⟨(R u65 Z412 65),(R Z4109 u120 120),(R u65 Z412 65),(R u65 Z412 65)⟩,(R u57 Z1234 57),(R u57 (R u43 Z2076 43) 57),Z3470⟩,⟨(R Z628 u69 69),Z1403,(R u43 Z2394 43),Z3746⟩,⟨Z872,(R u128 (R u96 Z1626 96) 128),(R Z2722 u61 61),Z3911⟩⟩,⟨⟨⟨Z190,(R Z4029 u124 124),Z190,Z190⟩,(R u70 Z1089 70),Z1905,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z468,(R Z4139 u127 127),Z468,Z468⟩,Z1286,Z2166,Z3550⟩,⟨(R u70 Z679 70),(R Z1454 u61 61),Z2488,Z3824⟩,⟨Z921,(R u65 Z1676 65),Z2756,(R Z3937 u127 127)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4051,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1129 7),(R u70 Z1951 70),Z3351⟩,⟨(R Z522 u107 107),Z1322,(R u112 Z2267 112),Z3602⟩,⟨(R u71 Z730 71),Z1491,(R u50 Z2560 50),Z3863⟩,⟨Z952,Z1746,Z2811,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3986,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1001,Z1826,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u1 Z376 1),(R Z4079 u42 42),(R u1 Z376 1),(R u1 Z376 1)⟩,(R u96 Z1191 96),(R u71 Z2004 71),Z3417⟩,⟨Z599,Z1378,Z2339,Z3690⟩,⟨(R u65 Z830 65),(R u96 Z1561 96),(R Z2645 u123 123),Z3899⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4012 u126 126),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1053 u69 69),(R Z1875 u5 5),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z427,(R Z4114 u42 42),Z427,Z427⟩,(R u121 Z1251 121),(R u57 Z2083 57),Z3498⟩,⟨(R u6 Z647 6),Z1409,(R u43 Z2399 43),Z3776⟩,⟨(R Z894 u114 114),(R u128 (R u96 Z1633 96) 128),Z2730,(R Z3918 u42 42)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4033,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1100 70),(R u6 Z1918 6),Z3320⟩,⟨⟨Z477,(R Z4156 u126 126),Z477,Z477⟩,(R Z1294 u58 58),(R u43 Z2181 43),Z3569⟩,⟨(R u7 Z700 7),Z1468,(R u57 (R u50 Z2497 50) 57),Z3828⟩,⟨Z928,Z1693,(R u50 Z2765 50),Z3942⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4058,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1144 71),(R u7 Z1965 7),Z3375⟩,⟨Z527,Z1339,Z2283,Z3611⟩,⟨(R u96 Z771 96),(R Z1505 u32 32),(R (R u50 Z2566 50) u58 58),Z3873⟩,⟨Z972,(R u43 Z1760 43),Z2815,Z3962⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3993 u42 42),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1025 u5 5),Z1838,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z391,(R Z4086 u120 120),Z391,Z391⟩,Z1216,(R Z2033 u48 48),Z3433⟩,⟨Z610,Z1385,(R u112 Z2357 112),Z3718⟩,⟨Z847,(R u96 Z1566 96),(R (R (R Z2695 u114 114) u120 120) u124 124),Z3903⟩⟩,⟨⟨⟨Z141,Z4016,Z141,Z141⟩,(R u6 Z1067 6),Z1883,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z450,(R (R Z4120 u42 42) u124 124),Z450,Z450⟩,(R u121 Z1258 121),(R u121 Z2107 121),Z3509⟩,⟨(R u6 Z653 6),(R u96 Z1418 96),(R (R Z2434 u107 107) u127 127),Z3784⟩,⟨Z900,(R u1 Z1647 1),(R Z2747 u125 125),Z3928⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4042,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1110,(R u6 Z1925 6),Z3327⟩,⟨⟨(R u43 Z484 43),(R Z4160 u126 126),(R u43 Z484 43),(R u43 Z484 43)⟩,Z1307,(R (R (R u43 Z2191 43) u44 44) u59 59),Z3575⟩,⟨(R u7 Z706 7),(R Z1478 u125 125),(R u57 Z2505 57),Z3835⟩,⟨Z935,(R Z1715 u42 42),(R u50 Z2770 50),Z3946⟩⟩,⟨⟨⟨Z315,(R Z4062 u127 127),Z315,Z315⟩,(R u71 Z1152 71),(R u7 Z1976 7),Z3382⟩,⟨(R Z553 u44 44),(R Z1347 u59 59),(R Z2302 u61 61),Z3633⟩,⟨(R u112 (R u96 Z781 96) 112),Z1512,(R (R Z2615 u52 52) u59 59),Z3877⟩,⟨(R Z977 u52 52),Z1778,Z2821,Z3970⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
