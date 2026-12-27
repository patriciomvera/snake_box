import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2466517 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3211543) (lf 286725) (lf 286725)) (node (lf 10846892702916925472774) (lf 131952670539816) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 105015911309487) (lf 53332555767885)) (node (node (lf 1695919) (lf 3227975) (lf 1695919) (lf 1695919)) (node (lf 7315234853) (lf 128657893703776) (lf 7315234853) (lf 7315234853)) (lf 117111747322053) (lf 136904835915977)) (node (node (lf 10330428896601853558792) (lf 3424627) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 11289668610479358230546) (lf 1053955576194228418) (lf 7584210991)) (node (node (lf 4228112407) (lf 12886007872) (lf 4228112407) (lf 4228112407)) (lf 11584834534455804051498) (lf 745555) (lf 208915598770268))) (node (node (node (lf 73733) (lf 3178789) (lf 73733) (lf 73733)) (node (lf 31339370061863) (lf 13423263816) (lf 31339370061863) (lf 31339370061863)) (lf 106115691421881) (lf 1843297)) (node (node (lf 3422740499) (lf 3375445) (lf 3422740499) (lf 3422740499)) (lf 3288719399) (lf 113812943986883) (lf 61030076801067)) (node (node (lf 7969822186296669536392) (lf 3383707) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103915996881045) (lf 15906480331) (lf 1080995317645164718)) (node (node (lf 53330676293663) (lf 16912539772) (lf 53330676293663) (lf 53330676293663)) (lf 33539064504365) (lf 118761551593620) (lf 141304224751857))) (node (node (node (lf 1630343) (lf 3178801) (lf 1630343) (lf 1630343)) (node (lf 8560081976655523119240) (lf 131953878499386) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9445602264933595545776) (lf 1153045214162190496)) (node (node (lf 83418980732527781374738436) (lf 3277149) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16040452263) (lf 119311039013061) (lf 68727060930667)) (node (node (lf 120409073885339) (lf 1491077) (lf 120409073885339) (lf 120409073885339)) (lf 35737953443865) (lf 13893198023) (lf 141303419347177)) (node (node (lf 8265006124671490523280) (lf 15033573472) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 139101174472891) (lf 136904298930377) (lf 3195139))) (node (node (node (lf 1286289) (lf 3440955) (lf 1286289) (lf 1286289)) (node (lf 102815948431523) (lf 131954818023496) (lf 102815948431523) (lf 102815948431523)) (lf 13624729795) (lf 195720318058532)) (node (node (lf 2080563219) (lf 3424615) (lf 2080563219) (lf 2080563219)) (lf 132503030849705) (lf 58829979639883) (lf 132507057873069)) (node (node (lf 4093878293) (lf 16107217008) (lf 4093878293) (lf 4093878293)) (lf 101716973658265) (lf 101553901350691461298487312) (lf 679987)) (node (node (lf 29140078370853) (lf 123155503644696) (lf 29140078370853) (lf 29140078370853)) (lf 9298023808194401632412) (lf 1558295504352788506) (lf 3244301)))) (node (node (node (node (lf 9518817198302440767492) (lf 3408153) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127004935774371) (lf 102266661453876) (lf 127004935774371) (lf 127004935774371)) (lf 864796144299262110) (lf 68725987057693)) (node (node (lf 401425) (lf 3424585) (lf 401425) (lf 401425)) (node (lf 11611234469) (lf 128658296356966) (lf 11611234469) (lf 11611234469)) (lf 954875284611965060) (lf 132506789159081)) (node (node (lf 119307280507029) (lf 3252619) (lf 119307280507029) (lf 119307280507029)) (lf 31339638579221) (lf 5436448843) (lf 7449960495)) (node (node (lf 12819112095) (lf 14228185172) (lf 12819112095) (lf 12819112095)) (lf 11584834533905444192282) (lf 6107586579) (lf 141304224653501))) (node (node (node (lf 1122437) (lf 3227943) (lf 1122437) (lf 1122437)) (node (lf 10920724715757726105608) (lf 15436529766) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 106115691389105) (lf 193520556703776)) (node (node (lf 10403094675) (lf 3490133) (lf 10403094675) (lf 10403094675)) (lf 4228243499) (lf 1035941177416278150) (lf 13355938164155175485482)) (node (node (lf 50029859676187) (lf 3506559) (lf 50029859676187) (lf 50029859676187)) (lf 103366241058964) (lf 1062963875027697860) (lf 1657386792662171728)) (node (node (lf 87045020344130017658339344) (lf 11275477032) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723570860061) (lf 118761551593620) (lf 141304224686273))) (node (node (node (lf 79791760533807327459983364) (lf 3277107) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1400875) (lf 116561118134336) (lf 1400875) (lf 1400875)) (lf 9445602263833815416992) (lf 811043)) (node (node (lf 117108525670547) (lf 3408225) (lf 117108525670547) (lf 117108525670547)) (lf 35737416622121) (lf 128107668971721) (lf 7315742765)) (node (node (lf 120409073868947) (lf 12885991488) (lf 120409073868947) (lf 120409073868947)) (lf 101717107974313) (lf 16040714439) (lf 141303419314385)) (node (node (lf 2886000675) (lf 16107315312) (lf 2886000675) (lf 2886000675)) (lf 139100906021037) (lf 1117015867454554312) (lf 3293443))) (node (node (node (lf 918828892453732484) (lf 3350935) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129204361715875) (lf 123159530176596) (lf 129204361715875) (lf 129204361715875)) (lf 4899512387) (lf 1612349146651181094)) (node (node (lf 100615985504407) (lf 3391851) (lf 100615985504407) (lf 100615985504407)) (lf 132504104607917) (lf 12175328519692063703115) (lf 139104396091565)) (node (node (lf 10537361557) (lf 16912523388) (lf 10537361557) (lf 10537361557)) (lf 136902151184553) (lf 132506252353743) (lf 1892535)) (node (node (lf 88253503491431971867082756) (lf 16644243480) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738356244511) (lf 122060489179290) (lf 3162383)))) (node (node (node (node (lf 1204359) (lf 3195163) (lf 1204359) (lf 1204359)) (node (lf 127005338427555) (lf 123157382692916) (lf 127005338427555) (lf 127005338427555)) (lf 35738356260897) (lf 105181121531399715726917660)) (node (node (lf 1450129) (lf 3195211) (lf 1450129) (lf 1450129)) (node (lf 12685025453) (lf 131957099724906) (lf 12685025453) (lf 12685025453)) (lf 56629748359235) (lf 1080992019110232232)) (node (node (lf 119307817394325) (lf 3375485) (lf 119307817394325) (lf 119307817394325)) (lf 33538930286629) (lf 5436448837) (lf 132507192090855)) (node (node (lf 14966579355) (lf 15436144742) (lf 14966579355) (lf 14966579355)) (lf 104466222637226) (lf 51132995510293) (lf 140754468831420))) (node (node (node (lf 1105927) (lf 3424553) (lf 1105927) (lf 1105927)) (node (lf 128104984289447) (lf 16912924796) (lf 128104984289447) (lf 128104984289447)) (lf 106115557171361) (lf 123710025113761)) (node (node (lf 29138736029715) (lf 3424599) (lf 29138736029715) (lf 29138736029715)) (lf 11879702699) (lf 44535120437257) (lf 131407411765419)) (node (node (lf 50031738707987) (lf 1089553) (lf 50031738707987) (lf 50031738707987)) (lf 12819292327) (lf 7449747535) (lf 132507192107241)) (node (node (lf 123708011454623) (lf 1491089) (lf 123708011454623) (lf 123708011454623)) (lf 68723839311917) (lf 22951804950) (lf 141303956119745))) (node (node (node (lf 7379382255801213173892) (lf 3473717) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 58827831877675) (lf 128655746220096) (lf 58827831877675) (lf 58827831877675)) (lf 6644342851) (lf 7181459523)) (node (node (lf 117110136316053) (lf 3514795) (lf 117110136316053) (lf 117110136316053)) (lf 62125695672361) (lf 8560226109437932765320) (lf 7584194637)) (node (node (lf 1286173) (lf 14228168788) (lf 1286173) (lf 1286173)) (lf 106115288719513) (lf 53331750412361) (lf 9445818464107210014928)) (node (node (lf 11208532131) (lf 92369177608216) (lf 11208532131) (lf 11208532131)) (lf 139101174472885) (lf 1794139) (lf 3449251))) (node (node (node (lf 9961593105864873607174) (lf 3547567) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1053937981860438178) (lf 16644735060) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 46734412161093) (lf 16040927463)) (node (node (lf 819742003801809030) (lf 3309935) (lf 819742003801809030) (lf 819742003801809030)) (lf 8855301943827497320592) (lf 120410282221763) (lf 1135037413930401964)) (node (node (lf 12684861589) (lf 11275395112) (lf 12684861589) (lf 12684861589)) (lf 9150449853405433594024) (lf 132506252353737) (lf 17249018041)) (node (node (lf 99517413531813) (lf 102265856147496) (lf 99517413531813) (lf 99517413531813)) (lf 4228341807) (lf 53332555817037) (lf 3293455)))) (node (node (node (node (lf 1597587) (lf 3522847) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 16644472884) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 11806208975238779568160) (lf 123160269373646)) (node (node (lf 1812111379) (lf 3178833) (lf 1812111379) (lf 1812111379)) (node (lf 15906349229) (lf 138554572243056) (lf 15906349229) (lf 15906349229)) (lf 56630151012419) (lf 61030211084363)) (node (node (lf 101715631349897) (lf 3473789) (lf 101715631349897) (lf 101715631349897)) (lf 11363446580124630417428) (lf 7315497029) (lf 131407411994831)) (node (node (lf 8191210140627843104918) (lf 16107233392) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1548349) (lf 12544200348022960848916) (lf 3129406))) (node (node (node (lf 581639) (lf 3244331) (lf 581639) (lf 581639)) (node (lf 101716705222793) (lf 119859250413626) (lf 101716705222793) (lf 101716705222793)) (lf 141300197728417) (lf 1013431976446263456)) (node (node (lf 46731190542357) (lf 3391835) (lf 46731190542357) (lf 46731190542357)) (lf 11745452199) (lf 1477224663142137864) (lf 129758144315562)) (node (node (lf 102815008792731) (lf 11275378728) (lf 102815008792731) (lf 102815008792731)) (lf 1515577) (lf 14027448523) (lf 141303419363561)) (node (node (lf 123708011454617) (lf 13422362641) (lf 123708011454617) (lf 123708011454617)) (lf 95507501207548606221221916) (lf 123709622493337) (lf 1157563659344150720))) (node (node (node (lf 368669) (lf 3211577) (lf 368669) (lf 368669)) (node (lf 10994520702001000833058) (lf 116561655005256) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 6644392003) (lf 195720318304324)) (node (node (lf 7822230220957683957892) (lf 3457381) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 91882494582086001678942224) (lf 1663051) (lf 8389501005)) (node (node (lf 6241361947) (lf 15436128358) (lf 6241361947) (lf 6241361947)) (lf 136901614297241) (lf 62128917192781) (lf 9445818464106941382832)) (node (node (lf 1351717) (lf 105563317338136) (lf 1351717) (lf 1351717)) (lf 139100905971869) (lf 50033349713947) (lf 3383707))) (node (node (node (lf 1433735) (lf 3195205) (lf 1433735) (lf 1433735)) (node (lf 3288703013) (lf 131956025983066) (lf 3288703013) (lf 3288703013)) (lf 97926090784102505085681668) (lf 1071984270166769830)) (node (node (lf 13745439023113) (lf 3457393) (lf 13745439023113) (lf 13745439023113)) (lf 3557187619) (lf 129206509461699) (lf 7584211051)) (node (node (lf 2214846487) (lf 1491079) (lf 2214846487) (lf 2214846487)) (lf 34638710399003) (lf 696403) (lf 141303956185273)) (node (node (lf 810742502202318980) (lf 119858042454056) (lf 810742502202318980) (lf 810742502202318980)) (lf 106115691405487) (lf 68725718605909) (lf 3227925))))) (node (node (node (node (node (lf 286739) (lf 3227927) (lf 286739) (lf 286739)) (node (lf 10847144907794593103878) (lf 16644374568) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 105015911309471) (lf 68725987057749)) (node (node (lf 927837191354318982) (lf 3342663) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315365933) (lf 131956428636256) (lf 7315365933) (lf 7315365933)) (lf 918844288368394372) (lf 128108608430249)) (node (node (lf 10330428900450345598984) (lf 3473779) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1482805) (lf 1053962173263995074) (lf 7449960551)) (node (node (lf 10551816850933027127318) (lf 13422362631) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 11584834534455804051482) (lf 680003) (lf 208915598770236))) (node (node (node (lf 172037) (lf 3227941) (lf 172037) (lf 172037)) (node (lf 31339370061861) (lf 14228570196) (lf 31339370061861) (lf 31339370061861)) (lf 106115691421873) (lf 193520556802128)) (node (node (lf 3422773267) (lf 3391829) (lf 3422773267) (lf 3422773267)) (lf 4228259887) (lf 127007083520195) (lf 13355938164705535475786)) (node (node (lf 7969822190145161576584) (lf 3408255) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103366442524836) (lf 14027432133) (lf 1076488969238724782)) (node (node (lf 53328528777241) (lf 10200743953) (lf 53328528777241) (lf 53328528777241)) (lf 33539064504349) (lf 14497259668) (lf 141304224751841))) (node (node (node (lf 1122313) (lf 3211569) (lf 1122313) (lf 1122313)) (node (lf 8560118005452542083208) (lf 16644522042) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9445602264933595545760) (lf 843875)) (node (node (lf 99516071190675) (lf 3342685) (lf 99516071190675) (lf 99516071190675)) (lf 16040583343) (lf 128107132035269) (lf 62129722712109)) (node (node (lf 102815008776339) (lf 12482723845) (lf 102815008776339) (lf 102815008776339)) (lf 1405154423310975000) (lf 14966972619) (lf 132507057856721)) (node (node (lf 1335331) (lf 15435874321) (lf 1335331) (lf 1335331)) (lf 103916399665325) (lf 123709622395033) (lf 3219847))) (node (node (node (lf 1417373) (lf 3522875) (lf 1417373) (lf 1417373)) (node (lf 129204227498147) (lf 16644636744) (lf 129204227498147) (lf 129204227498147)) (lf 111063963566275) (lf 1892455)) (node (node (lf 10256524826167014998022) (lf 3457383) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 132504104607919) (lf 58829979607107) (lf 139104127639757)) (node (node (lf 6241361941) (lf 2031621) (lf 6241361941) (lf 6241361941)) (lf 136901614280873) (lf 114912858317001) (lf 203416228479026)) (node (node (lf 3020234789) (lf 126454038577176) (lf 3020234789) (lf 3020234789)) (lf 9298010295745849426076) (lf 122610245001371) (lf 3260685)))) (node (node (node (node (lf 1204357) (lf 3424537) (lf 1204357) (lf 1204357)) (node (lf 100617059377319) (lf 105565196386356) (lf 100617059377319) (lf 100617059377319)) (lf 864796144030826654) (lf 68725718556749)) (node (node (lf 663569) (lf 3490121) (lf 663569) (lf 663569)) (node (lf 12684992683) (lf 131956831289446) (lf 12684992683) (lf 12684992683)) (lf 1630279) (lf 136904835670185)) (node (node (lf 119307817394327) (lf 3449251) (lf 119307817394327) (lf 119307817394327)) (lf 33538661834789) (lf 5167996997) (lf 7449927759)) (node (node (lf 14966595743) (lf 15033171975) (lf 14966595743) (lf 14966595743)) (lf 105016045559963) (lf 1744981) (lf 17181941996))) (node (node (node (lf 1220741) (lf 3309863) (lf 1220741) (lf 1220741)) (node (lf 10920724719606218129416) (lf 15704965226) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 106115691389089) (lf 123710025179345)) (node (node (lf 10403111059) (lf 3539285) (lf 10403111059) (lf 10403111059)) (lf 4228243495) (lf 1035941177349128326) (lf 131407546245323)) (node (node (lf 50031738724379) (lf 3539327) (lf 50031738724379) (lf 50031738724379)) (lf 846777897163456660) (lf 1695823) (lf 1657386792662171696)) (node (node (lf 87046201075363972919820304) (lf 12080021521) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 35738221977645) (lf 22951903302) (lf 141304224555201))) (node (node (node (lf 79791760605864921497911300) (lf 3375413) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 32438747504683) (lf 119859653066816) (lf 32438747504683) (lf 32438747504683)) (lf 1597507) (lf 7181492323)) (node (node (lf 117110136283283) (lf 3440993) (lf 117110136283283) (lf 117110136283283)) (lf 62125695688745) (lf 128107668906121) (lf 68726792478797)) (node (node (lf 837756402579759250) (lf 13422362629) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107974297) (lf 16040845519) (lf 141303419314353)) (node (node (lf 3422871587) (lf 2031633) (lf 3422871587) (lf 3422871587)) (lf 139100906021021) (lf 1008925627771322520) (lf 3326211))) (node (node (node (lf 385055) (lf 3375425) (lf 385055) (lf 385055)) (node (lf 129205167055019) (lf 126458065109076) (lf 129205167055019) (lf 129205167055019)) (lf 46734412128323) (lf 1612345298024710182)) (node (node (lf 100615985488019) (lf 3441003) (lf 100615985488019) (lf 100615985488019)) (lf 132504104607913) (lf 113813212455107) (lf 1135039063399416012)) (node (node (lf 12684861595) (lf 1105937) (lf 12684861595) (lf 12684861595)) (lf 136902151184537) (lf 123709085556937) (lf 16644882614)) (node (node (lf 95119098552483) (lf 138548666662936) (lf 95119098552483) (lf 95119098552483)) (lf 4362592315) (lf 14698496154) (lf 3211535)))) (node (node (node (node (lf 1335431) (lf 3244315) (lf 1335431) (lf 1335431)) (node (lf 8486285992611741450374) (lf 126455917625396) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 35738356228129) (lf 105181121517887267174711324)) (node (node (lf 1712273) (lf 3244363) (lf 1712273) (lf 1712273)) (node (lf 15906250925) (lf 16644915306) (lf 15906250925) (lf 15906250925)) (lf 5302198343) (lf 1117020816129196200)) (node (node (lf 101715094446217) (lf 3391869) (lf 101715094446217) (lf 101715094446217)) (lf 31339638464533) (lf 6241787981) (lf 132507192090831)) (node (node (lf 12819095703) (lf 15704342535) (lf 12819095703) (lf 12819095703)) (lf 104466222637210) (lf 1531274456545771588) (lf 16980476092))) (node (node (node (lf 73735) (lf 3457321) (lf 73735) (lf 73735)) (node (lf 128104984289445) (lf 105565599039546) (lf 128104984289445) (lf 128104984289445)) (lf 141300197728441) (lf 141302345490593)) (node (node (lf 29139004465171) (lf 3473751) (lf 29139004465171) (lf 29139004465171)) (lf 11879702695) (lf 1477224663142154308) (lf 130857723322570)) (node (node (lf 10404224882845128286226) (lf 10200743941) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12819292311) (lf 5302214727) (lf 141303419363565)) (node (node (lf 106113677893785) (lf 12482723857) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311901) (lf 188021991850006) (lf 141303419248833))) (node (node (node (lf 7379454313395251101828) (lf 3506485) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 58827026554915) (lf 131954281152576) (lf 58827026554915) (lf 58827026554915)) (lf 5033746499) (lf 7315677253)) (node (node (lf 117110136348821) (lf 3375461) (lf 117110136348821) (lf 117110136348821)) (lf 62126769446957) (lf 8560262138234951729288) (lf 7584194605)) (node (node (lf 2214830107) (lf 15033171973) (lf 2214830107) (lf 2214830107)) (lf 136902151184567) (lf 62128917192783) (lf 9445818464107210014896)) (node (node (lf 11476967587) (lf 98966247473176) (lf 11476967587) (lf 11476967587)) (lf 139101174472877) (lf 51133398278219) (lf 3482023))) (node (node (node (lf 1302673) (lf 3391811) (lf 1302673) (lf 1302673)) (node (lf 3288703019) (lf 138552693194836) (lf 3288703019) (lf 3288703019)) (lf 5167980613) (lf 15638257831)) (node (node (lf 819742003734659206) (lf 3375473) (lf 819742003734659206) (lf 819742003734659206)) (lf 8855301943827497287824) (lf 129206375243971) (lf 1135039063399170220)) (node (node (lf 846764701413228692) (lf 12080021511) (lf 846764701413228692) (lf 846764701413228692)) (lf 9150449853405433495704) (lf 8265082710607389065360) (lf 16712016089)) (node (node (lf 6641602578041397330052) (lf 105564391079976) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4228341791) (lf 68725987057755) (lf 3326223)))) (node (node (node (node (lf 1597603) (lf 3178785) (lf 1597603) (lf 1597603)) (node (lf 1384489) (lf 138550545711156) (lf 1384489) (lf 1384489)) (lf 11806208975238779502624) (lf 123160269373598)) (node (node (lf 3422724115) (lf 3211601) (lf 3422724115) (lf 3422724115)) (node (lf 8707709976289488486564) (lf 16913465468) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 6912794691) (lf 61030211084331)) (node (node (lf 6789122479188201341064) (lf 3506557) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11363464594523139899412) (lf 7315628109) (lf 131407411994799)) (node (node (lf 1318945) (lf 2031623) (lf 1318945) (lf 1318945)) (lf 35738222026805) (lf 1531274456545656852) (lf 25636487230))) (node (node (node (lf 1122439) (lf 3260715) (lf 1122439) (lf 1122439)) (node (lf 128105521225897) (lf 123157785346106) (lf 128105521225897) (lf 128105521225897)) (lf 106115288670369) (lf 1153045214564909216)) (node (node (lf 46732801155093) (lf 3440987) (lf 46732801155093) (lf 46732801155093)) (lf 12819226795) (lf 128106595147973) (lf 130857655943338)) (node (node (lf 120407194837147) (lf 12080021509) (lf 120407194837147) (lf 120407194837147)) (lf 35737953542185) (lf 14027448519) (lf 132507192074449)) (node (node (lf 7084274890716363292816) (lf 14227767313) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557187765) (lf 136903762026697) (lf 1157561459784024256))) (node (node (node (lf 630813) (lf 3277113) (lf 630813) (lf 630813)) (node (lf 10994736874783114616866) (lf 123158724870216) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 97322144410151951708749891) (lf 195720318304292)) (node (node (lf 1237015) (lf 3506533) (lf 1237015) (lf 1237015)) (lf 91882494649641645491191824) (lf 50032947060803) (lf 8389500973)) (node (node (lf 2214830101) (lf 15704342533) (lf 2214830101) (lf 2214830101)) (lf 106115288703145) (lf 62128917192777) (lf 9445818463007429755056)) (node (node (lf 29139809902627) (lf 109961363914776) (lf 29139809902627) (lf 29139809902627)) (lf 7084401006900703232156) (lf 1558296054712647754) (lf 3211529))) (node (node (node (lf 1695879) (lf 3227973) (lf 1695879) (lf 1695879)) (node (lf 4094042157) (lf 16644784218) (lf 4094042157) (lf 4094042157)) (lf 112713432342723) (lf 136905372803303)) (node (node (lf 18143619768329) (lf 3482023) (lf 18143619768329) (lf 18143619768329)) (lf 3557187603) (lf 129207314800843) (lf 7584211047)) (node (node (lf 4228128799) (lf 12482723847) (lf 4228128799) (lf 4228128799)) (lf 33539064422427) (lf 6107603027) (lf 1153058409375531192)) (node (node (lf 1368103) (lf 123156577386536) (lf 1368103) (lf 1368103)) (lf 106115691405471) (lf 51133398294557) (lf 3277077))))) (node (node (node (node (node (lf 548883) (lf 3277079) (lf 548883) (lf 548883)) (node (lf 96218610196643) (lf 138549740404776) (lf 96218610196643) (lf 96218610196643)) (lf 864796144299327662) (lf 53332555767837)) (node (node (lf 139273) (lf 3375433) (lf 139273) (lf 139273)) (node (lf 90673421238059478307651620) (lf 16644833376) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 954873085387358340) (lf 136905372803273)) (node (node (lf 10330428900450345582600) (lf 3506547) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 33538930286643) (lf 1053962173398212802) (lf 61030076833871)) (node (node (lf 10805829787) (lf 13422878792) (lf 10805829787) (lf 10805829787)) (lf 11584834534455803985946) (lf 679955) (lf 208915598639164))) (node (node (node (lf 303109) (lf 3309861) (lf 303109) (lf 303109)) (node (lf 10920724719606218145828) (lf 14631223386) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 106115691421857) (lf 193520556802080)) (node (node (lf 5570256915) (lf 3424597) (lf 5570256915) (lf 5570256915)) (lf 7449485359) (lf 127007486189767) (lf 13355938164705535475754)) (node (node (lf 7969822190145161560200) (lf 3441023) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103366442524820) (lf 15906513101) (lf 1974385)) (node (node (lf 53330676293661) (lf 10201735192) (lf 53330676293661) (lf 53330676293661)) (lf 68723570860085) (lf 118761551593620) (lf 141304224751809))) (node (node (node (lf 40134926082057) (lf 3309873) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118009301034123400) (lf 138550948364346) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9445602264933595480224) (lf 876643)) (node (node (lf 117108257235091) (lf 3318163) (lf 117108257235091) (lf 117108257235091)) (lf 8781505959783715651750) (lf 128107668906181) (lf 8389501035)) (node (node (lf 120407194820755) (lf 12483338298) (lf 120407194820755) (lf 120407194820755)) (lf 1405158271937216536) (lf 16040714443) (lf 132507057856689)) (node (node (lf 2617548835) (lf 15704342545) (lf 2617548835) (lf 2617548835)) (lf 103916399665309) (lf 136904298930329) (lf 3227907))) (node (node (node (lf 1679517) (lf 3277117) (lf 1679517) (lf 1679517)) (node (lf 129205167038635) (lf 138551887888456) (lf 129205167038635) (lf 129205167038635)) (lf 1613893) (lf 61029808365639)) (node (node (lf 87421443301523) (lf 3506535) (lf 87421443301523) (lf 87421443301523)) (lf 106114751766697) (lf 12175256455500821782594) (lf 139104127639725)) (node (node (lf 6241624093) (lf 2031749) (lf 6241624093) (lf 6241624093)) (lf 136901614280857) (lf 123709085573321) (lf 2040039)) (node (node (lf 3557105701) (lf 128653061865496) (lf 3557105701) (lf 3557105701)) (lf 9298023808193998979228) (lf 14899962058) (lf 3293453)))) (node (node (node (node (lf 1335429) (lf 3490073) (lf 1335429) (lf 1335429)) (node (lf 127005338443943) (lf 109963242962996) (lf 127005338443943) (lf 127005338443943)) (lf 860289795624386718) (lf 68725718556701)) (node (node (lf 1187977) (lf 3539273) (lf 1187977) (lf 1187977)) (node (lf 15906218155) (lf 16644882534) (lf 15906218155) (lf 15906218155)) (lf 43435608825923) (lf 1117024664621465800)) (node (node (lf 88520954912905) (lf 3187075) (lf 88520954912905) (lf 88520954912905)) (lf 33538661834773) (lf 6241755211) (lf 7449927727)) (node (node (lf 10671579287) (lf 15033491552) (lf 10671579287) (lf 10671579287)) (lf 103916399583387) (lf 51132995624981) (lf 140754468831420))) (node (node (node (lf 1351813) (lf 3375401) (lf 1351813) (lf 1351813)) (node (lf 97318121824421) (lf 16107618416) (lf 97318121824421) (lf 97318121824421)) (lf 141300197744825) (lf 141302345490649)) (node (node (lf 84672462880915) (lf 3359063) (lf 84672462880915) (lf 84672462880915)) (lf 7449468967) (lf 1646665) (lf 131407546245291)) (node (node (lf 50029859659795) (lf 1105925) (lf 50029859659795) (lf 50029859659795)) (lf 12819308727) (lf 5436465227) (lf 1657386792661942320)) (node (node (lf 106113677910169) (lf 12080783412) (lf 106113677910169) (lf 106113677910169)) (lf 35738221977629) (lf 22951903254) (lf 141303956250849))) (node (node (node (lf 110512261243017) (lf 3391797) (lf 110512261243017) (lf 110512261243017)) (node (lf 58827026571307) (lf 123158187999296) (lf 58827026571307) (lf 58827026571307)) (lf 4765294659) (lf 6913024067)) (node (node (lf 99516339658901) (lf 3473761) (lf 99516339658901) (lf 99516339658901)) (lf 62126769446959) (lf 8560262142083443769540) (lf 68726792478765)) (node (node (lf 981871590655615122) (lf 13422862408) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614297269) (lf 8781650092566125297862) (lf 132506789224625)) (node (node (lf 3422904355) (lf 2031761) (lf 3422904355) (lf 3422904355)) (lf 106115557138605) (lf 1117012018828214424) (lf 3350935))) (node (node (node (lf 647199) (lf 3408193) (lf 647199) (lf 647199)) (node (lf 129205167022243) (lf 128657088397396) (lf 129205167022243) (lf 129205167022243)) (lf 5167947843) (lf 1612349146650951718)) (node (node (lf 711652314142883974) (lf 3457387) (lf 711652314142883974) (lf 711652314142883974)) (lf 7084346957107568115856) (lf 120410416455883) (lf 1135039063399415980)) (node (node (lf 10805813397) (lf 10201653272) (lf 10805813397) (lf 10805813397)) (lf 136901614182553) (lf 132505178579145) (lf 17249018089)) (node (node (lf 99517145063587) (lf 98967321215016) (lf 99517145063587) (lf 99517145063587)) (lf 4362592303) (lf 122060489179290) (lf 3244303)))) (node (node (node (node (lf 1597575) (lf 3277083) (lf 1597575) (lf 1597575)) (node (lf 8486322021408760414342) (lf 128654940913716) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 35738356162593) (lf 123710025195727)) (node (node (lf 1204243) (lf 3260747) (lf 1204243) (lf 1204243)) (node (lf 12684992677) (lf 138554169589866) (lf 12684992677) (lf 12684992677)) (lf 56630151028807) (lf 1117024664621220008)) (node (node (lf 119307280490633) (lf 3416479) (lf 119307280490633) (lf 119307280490633)) (lf 11363464596172608782372) (lf 7315529805) (lf 132507192090799)) (node (node (lf 14966579351) (lf 15704580202) (lf 14966579351) (lf 14966579351)) (lf 103366643761306) (lf 1531274456545771540) (lf 3129454))) (node (node (node (lf 188423) (lf 3162411) (lf 188423) (lf 188423)) (node (lf 128105521160357) (lf 109963645616186) (lf 128105521160357) (lf 128105521160357)) (lf 106115557105825) (lf 123709622460577)) (node (node (lf 46732801122323) (lf 3490135) (lf 46732801122323) (lf 46732801122323)) (lf 12819243183) (lf 1477220814650114056) (lf 130857723322538)) (node (node (lf 10404368998033204142098) (lf 10201636888) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12282290327) (lf 7449731147) (lf 132507192107217)) (node (node (lf 123705863938201) (lf 12885426193) (lf 123705863938201) (lf 123705863938201)) (lf 68723570810925) (lf 123709622493385) (lf 1157563659344281824))) (node (node (node (lf 237573) (lf 3522869) (lf 237573) (lf 237573)) (node (lf 58827831894059) (lf 16644571200) (lf 58827831894059) (lf 58827831894059)) (lf 5570617411) (lf 7315677221)) (node (node (lf 6641530511650192507012) (lf 3391845) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 62126769446953) (lf 8560262142083443769480) (lf 68727060930637)) (node (node (lf 1946378261) (lf 15033475168) (lf 1946378261) (lf 1946378261)) (lf 101717107875993) (lf 53331750395977) (lf 8892402629997261095088)) (node (node (lf 11476983971) (lf 12215058456) (lf 11476983971) (lf 11476983971)) (lf 139101174472861) (lf 51133398278171) (lf 3514795))) (node (node (node (lf 1695889) (lf 3424579) (lf 1695889) (lf 1695889)) (node (lf 3020251173) (lf 123159932829786) (lf 3020251173) (lf 3020251173)) (lf 5704851525) (lf 16040911015)) (node (node (lf 1253401) (lf 3408241) (lf 1253401) (lf 1253401)) (lf 8855301943827363070096) (lf 129207314784459) (lf 1957999)) (node (node (lf 1302559) (lf 12080701492) (lf 1302559) (lf 1302559)) (lf 1531963) (lf 8855378520966094717072) (lf 16712016057)) (node (node (lf 774711505958748292) (lf 109962437656616) (lf 774711505958748292) (lf 774711505958748292)) (lf 11732417495893935505438) (lf 53332555816989) (lf 3178773)))) (node (node (node (node (lf 873787397950718084) (lf 3211553) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26940786663461) (lf 12483739706) (lf 26940786663461) (lf 26940786663461)) (lf 11806208975238511067168) (lf 123160269275294)) (node (node (lf 5570207763) (lf 3244369) (lf 5570207763) (lf 5570207763)) (lf 1433647) (lf 6912860231) (lf 59930565173291)) (node (node (lf 7969714099905612644488) (lf 3539325) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11363464596172608667668) (lf 14027432139) (lf 1080995317913796814)) (node (node (lf 35736342749209) (lf 2031751) (lf 35736342749209) (lf 35736342749209)) (lf 35738222026797) (lf 119311307415701) (lf 25636487230))) (node (node (node (lf 1237127) (lf 3309867) (lf 1237127) (lf 1237127)) (node (lf 6789194545579406164104) (lf 126456320278586) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197630113) (lf 1153045214564843680)) (node (node (lf 46732801187861) (lf 3490139) (lf 46732801187861) (lf 46732801187861)) (lf 16040452267) (lf 128107132035271) (lf 1941613)) (node (node (lf 102814874558611) (lf 12080685108) (lf 102814874558611) (lf 102814874558611)) (lf 35737953542169) (lf 14966989007) (lf 132507192074417)) (node (node (lf 8264866511433774596240) (lf 14228267092) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115557187757) (lf 119311307448473) (lf 3162371))) (node (node (node (lf 630829) (lf 3359035) (lf 630829) (lf 630829)) (node (lf 102816082665643) (lf 126457259802696) (lf 102816082665643) (lf 102816082665643)) (lf 13356277955) (lf 195719646969892)) (node (node (lf 1677910035) (lf 3359079) (lf 1677910035) (lf 1677910035)) (lf 132503030849709) (lf 58829979623499) (lf 139104396091627)) (node (node (lf 4093911069) (lf 15704563818) (lf 4093911069) (lf 4093911069)) (lf 106115288703129) (lf 101553310987325458780586000) (lf 811091)) (node (node (lf 2751766563) (lf 116558433779736) (lf 2751766563) (lf 2751766563)) (lf 9298023808194401697964) (lf 1558296054712647706) (lf 3178765))) (node (node (node (lf 1433759) (lf 3342661) (lf 1433759) (lf 1433759)) (node (lf 7315267629) (lf 138553095848026) (lf 7315267629) (lf 7315267629)) (lf 117111478853827) (lf 132506789404873)) (node (node (lf 31338296188951) (lf 3359091) (lf 31338296188951) (lf 31338296188951)) (lf 3959840803) (lf 129207314768067) (lf 62129856897071)) (node (node (lf 2080595991) (lf 12483354682) (lf 2080595991) (lf 2080595991)) (lf 34638576115739) (lf 5704933443) (lf 2072701)) (node (node (lf 56627600613411) (lf 126455112319016) (lf 56627600613411) (lf 56627600613411)) (lf 106115691372719) (lf 68725718605901) (lf 3326229))))) (node (node (node (node (node (lf 548899) (lf 3375385) (lf 548899) (lf 548899)) (node (lf 100616656707747) (lf 12215287860) (lf 100616656707747) (lf 100616656707747)) (lf 864796144299327646) (lf 68725987057741)) (node (node (lf 270353) (lf 3408201) (lf 270353) (lf 270353)) (node (lf 11879686315) (lf 138553498501216) (lf 11879686315) (lf 11879686315)) (lf 954875284410613892) (lf 136905372803241)) (node (node (lf 88520954929301) (lf 3539315) (lf 88520954929301) (lf 88520954929301)) (lf 31339638579237) (lf 1679437) (lf 7449960527)) (node (node (lf 10805829783) (lf 14227767303) (lf 10805829783) (lf 10805829783)) (lf 11584825526706189451290) (lf 6107586627) (lf 1711436585126035516))) (node (node (node (lf 565253) (lf 3211559) (lf 565253) (lf 565253)) (node (lf 10920688686960707141640) (lf 15033876576) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 141300197744829) (lf 1585320401323032608)) (node (node (lf 10134659219) (lf 3473749) (lf 10134659219) (lf 10134659219)) (lf 3154468903) (lf 1035937878814244998) (lf 13355929156955920744490)) (node (node (lf 1269787) (lf 3473791) (lf 1269787) (lf 1269787)) (lf 101167217803412) (lf 15906480325) (lf 62129856946257)) (node (node (lf 53330676293657) (lf 11274616849) (lf 53330676293657) (lf 53330676293657)) (lf 68723570860077) (lf 14295793812) (lf 141304224686305))) (node (node (node (lf 79790579942186610048679940) (lf 3227955) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8560118009301034107016) (lf 109964048269376) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9445602264933327044768) (lf 811075)) (node (node (lf 99516339626131) (lf 3375457) (lf 99516339626131) (lf 99516339626131)) (lf 1450033) (lf 128106595131529) (lf 7315742797)) (node (node (lf 120409073901723) (lf 12885426181) (lf 120409073901723) (lf 120409073901723)) (lf 106115288719541) (lf 14966972615) (lf 141303419347153)) (node (node (lf 2885984291) (lf 16107044881) (lf 2885984291) (lf 2885984291)) (lf 139100906021045) (lf 136903761928345) (lf 3260675))) (node (node (node (lf 1679533) (lf 3277119) (lf 1679533) (lf 1679533)) (node (lf 102816082649251) (lf 119860995244116) (lf 102816082649251) (lf 102816082649251)) (lf 46734143692867) (lf 1612349146651181126)) (node (node (lf 100615582834835) (lf 3359083) (lf 100615582834835) (lf 100615582834835)) (lf 132503030833321) (lf 12175328513094859710530) (lf 139104396091597)) (node (node (lf 10805813403) (lf 16912449541) (lf 10805813403) (lf 10805813403)) (lf 106115288604825) (lf 132505178595529) (lf 2039991)) (node (node (lf 3557138469) (lf 131951596797976) (lf 3557138469) (lf 3557138469)) (lf 1564735) (lf 14899962010) (lf 3326221)))) (node (node (node (node (lf 1597573) (lf 3162395) (lf 1597573) (lf 1597573)) (node (lf 100617059360931) (lf 116560312827956) (lf 100617059360931) (lf 100617059360931)) (lf 1581121) (lf 105180088500219139439820828)) (node (node (lf 1319057) (lf 3162443) (lf 1319057) (lf 1319057)) (node (lf 11879686309) (lf 138553901154406) (lf 11879686309) (lf 11879686309)) (lf 4899528771) (lf 1117024664621465768)) (node (node (lf 101715631349909) (lf 3219847) (lf 101715631349909) (lf 101715631349909)) (lf 29140480991253) (lf 7315497035) (lf 110620845065368920025317422)) (node (node (lf 12819095707) (lf 15435874311) (lf 12819095707) (lf 12819095707)) (lf 105015911211163) (lf 46734814781461) (lf 17181941948))) (node (node (node (lf 1613957) (lf 3408169) (lf 1613957) (lf 1613957)) (node (lf 128104447402149) (lf 2031798) (lf 128104447402149) (lf 128104447402149)) (lf 106115691323553) (lf 123710025179297)) (node (node (lf 1220629) (lf 3408215) (lf 1220629) (lf 1220629)) (lf 7449600047) (lf 44535120453701) (lf 130307900137643)) (node (node (lf 50031738740763) (lf 1089543) (lf 50031738740763) (lf 50031738740763)) (lf 105015642742935) (lf 5436465223) (lf 1657386792527724592)) (node (node (lf 123705863954585) (lf 1490961) (lf 123705863954585) (lf 123705863954585)) (lf 68723839311925) (lf 188021991850006) (lf 141303956250817))) (node (node (node (lf 6198790635083801870468) (lf 3424565) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 32438613270563) (lf 126456722931776) (lf 32438613270563) (lf 32438613270563)) (lf 5033730115) (lf 6913024035)) (node (node (lf 117108525703317) (lf 3490145) (lf 117108525703317) (lf 117108525703317)) (lf 35737416605737) (lf 7969930299079227113608) (lf 8389533805)) (node (node (lf 981886983952629915) (lf 14227767301) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115288719529) (lf 1712209) (lf 141303419117745)) (node (node (lf 6644129827) (lf 16912449553) (lf 6644129827) (lf 6644129827)) (lf 106115557138589) (lf 1117015867454455960) (lf 3416479))) (node (node (node (lf 647215) (lf 3522881) (lf 647215) (lf 647215)) (node (lf 837765199746654370) (lf 131955623329876) (lf 837765199746654370) (lf 837765199746654370)) (lf 5704818755) (lf 13208364209366475784230)) (node (node (lf 819738705199775878) (lf 3285391) (lf 819738705199775878) (lf 819738705199775878)) (lf 8855234388183685070992) (lf 129206509478091) (lf 1080994218401956012)) (node (node (lf 12684894365) (lf 11274616839) (lf 12684894365) (lf 12684894365)) (lf 7084382990303170461848) (lf 132506252353741) (lf 17249018073)) (node (node (lf 99517413499043) (lf 12215189544) (lf 99517413499043) (lf 99517413499043)) (lf 4362592287) (lf 53332555817045) (lf 3260687)))) (node (node (node (node (lf 1335443) (lf 3490079) (lf 1335443) (lf 1335443)) (node (lf 8486322024707362447494) (lf 131953475846196) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 11806208975238779568176) (lf 123710025195679)) (node (node (lf 1543675923) (lf 3342667) (lf 1543675923) (lf 1543675923)) (node (lf 15906218149) (lf 16644964464) (lf 15906218149) (lf 15906218149)) (lf 6912811079) (lf 1925227)) (node (node (lf 119309428007061) (lf 3441021) (lf 119309428007061) (lf 119309428007061)) (lf 11363464596172608782356) (lf 6241755205) (lf 132507192058063)) (node (node (lf 14966841503) (lf 16107044871) (lf 14966841503) (lf 14966841503)) (lf 104466155389082) (lf 1531270608053633044) (lf 25636487230))) (node (node (node (lf 319495) (lf 3195179) (lf 319495) (lf 319495)) (node (lf 128104447385737) (lf 116560715481146) (lf 128104447385737) (lf 128104447385737)) (lf 141300197728433) (lf 1153045214564909264)) (node (node (lf 29139004497941) (lf 3359067) (lf 29139004497941) (lf 29139004497941)) (lf 16040468655) (lf 1477224663142154248) (lf 1071986469458493610)) (node (node (lf 87421711769747) (lf 11274616837) (lf 87421711769747) (lf 87421711769747)) (lf 855785096552431766) (lf 7449731143) (lf 132507192107185)) (node (node (lf 123708011454621) (lf 12886089792) (lf 123708011454621) (lf 123708011454621)) (lf 68723570810909) (lf 136904298930389) (lf 1157563659344281792))) (node (node (node (lf 368645) (lf 3178809) (lf 368645) (lf 368645)) (node (lf 58827831861283) (lf 138551351017536) (lf 58827831861283) (lf 58827831861283)) (lf 6644359235) (lf 7315431461)) (node (node (lf 7822122132367603810436) (lf 3424613) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 91880723694654925561987088) (lf 8560262142083443753096) (lf 68727060930605)) (node (node (lf 4093878299) (lf 15435874309) (lf 4093878299) (lf 4093878299)) (lf 136901614297257) (lf 62127843418185) (lf 9445818464107209818288)) (node (node (lf 93469629776035) (lf 102264782405656) (lf 93469629776035) (lf 93469629776035)) (lf 139100905971885) (lf 51133398212635) (lf 3547567))) (node (node (node (lf 1302663) (lf 3178821) (lf 1302663) (lf 1302663)) (node (lf 7315234859) (lf 126458467762266) (lf 7315234859) (lf 7315234859)) (lf 5704884293) (lf 15503777959)) (node (node (lf 18143619768341) (lf 3441009) (lf 18143619768341) (lf 18143619768341)) (lf 3959857203) (lf 120410416439491) (lf 62129856929895)) (node (node (lf 2214846491) (lf 1490951) (lf 2214846491) (lf 2214846491)) (lf 34638710399027) (lf 8855446076609906966672) (lf 141303956185305)) (node (node (lf 810742502000967812) (lf 116559507521576) (lf 810742502000967812) (lf 810742502000967812)) (lf 106115691405495) (lf 51133398294605) (lf 3195157)))) (node (node (node (node (lf 1089541) (lf 3277089) (lf 1089541) (lf 1089541)) (node (lf 31338833174565) (lf 12886392896) (lf 31338833174565) (lf 31338833174565)) (lf 11806208974138999439392) (lf 122610177917086)) (node (node (lf 1812127763) (lf 3342673) (lf 1812127763) (lf 1812127763)) (lf 3288719403) (lf 98531217785703672605851654) (lf 59930564976683)) (node (node (lf 7969822190145161576596) (lf 3359103) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103916265447573) (lf 13758980293) (lf 1080995317913796782)) (node (node (lf 53328528793625) (lf 16912449543) (lf 53328528793625) (lf 53328528793625)) (lf 68723839311931) (lf 14497259716) (lf 25636487230))) (node (node (node (lf 1368199) (lf 3457325) (lf 1368199) (lf 1368199)) (node (lf 8560118009301034123428) (lf 128655343566906) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 7121298999747529801888) (lf 9445746397715736690848)) (node (node (lf 83417800140907063963435012) (lf 3539291) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12819226791) (lf 128107668906183) (lf 7584194667)) (node (node (lf 120407060603027) (lf 1490949) (lf 120407060603027) (lf 120407060603027)) (lf 31339638497305) (lf 16040730831) (lf 141303419363537)) (node (node (lf 8265006124671624773776) (lf 15033171985) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115557187741) (lf 136903762026649) (lf 3187075))) (node (node (node (lf 9887797121271134814212) (lf 3391803) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129204361732267) (lf 128656283091016) (lf 129204361732267) (lf 129204361732267)) (lf 13624713411) (lf 1603340847549022244)) (node (node (lf 2080579607) (lf 3408231) (lf 2080579607) (lf 2080579607)) (lf 106114751783081) (lf 58829174300739) (lf 132507057873101)) (node (node (lf 6241394717) (lf 16107044869) (lf 6241394717) (lf 6241394717)) (lf 136902151184565) (lf 101553901283135817486237712) (lf 811059)) (node (node (lf 3557072931) (lf 119856968712216) (lf 3557072931) (lf 3557072931)) (lf 9298023808194401697948) (lf 1558296054712582170) (lf 3195149))) (node (node (node (lf 1695903) (lf 3211591) (lf 1695903) (lf 1695903)) (node (lf 4094009381) (lf 126458870415456) (lf 4094009381) (lf 4094009381)) (lf 117111747289283) (lf 132506789404841)) (node (node (lf 10330320810210796666888) (lf 3391859) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 3959840787) (lf 981897982156300482) (lf 7584211023)) (node (node (lf 4228112411) (lf 12885426183) (lf 4228112411) (lf 4228112411)) (lf 32439015923739) (lf 5704933395) (lf 68726792364093)) (node (node (lf 56628003282983) (lf 128654135607336) (lf 56628003282983) (lf 56628003282983)) (lf 106115691372703) (lf 68725718605853) (lf 3162391))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x48a54ec0d10b49 0x117c3594a9f86aa 0x2a8e3e889169543 0x1fac0384aa58f02) (w 0x1f0448787ea954f 0x1e0a554c00900e2 0x2ab63678aab875e 0x1a2557c3bb0725)) (q (w 0x196a558c6e50dc6 0x24343ee4ab383b2 0x2455ac05f0f7a 0x2255cc0bd156f) (w 0x1bdc33447bd8f7a 0x2af63e187de9577 0x2b063f58abf80be 0x1aec14c852100d1))) (q (q (w 0xf2c5584ac38d6a 0x240f38ab4958b 0x2b1e3ec88a0956b 0x2d4564c7c10011) (w 0x2b1c4564acb8f86 0x2b3e3e988d8959b 0x179a568c48b0a99 0x65c2f34ad38292)) (q (w 0x2bc2ca4ad58726 0x2b6647d88e295af 0x17aa56dc5210f15 0xa340344add8a42) (w 0x19143544adf8a42 0x239e49088e695c3 0x1b1455586a31222 0x1b143514ae38c8a)))) (q (q (q (w 0x1afc3524ae58c8a 0x9b435d4ae78c8a 0x223c486887695d3 0xa7e14f825895d7) (w 0x1f0c3e086470011 0x2bbe1e6806895db 0x1972578c6430cb5 0x248446e4af388ea)) (q (w 0xbdc1d2831491bb 0x20ee477883a95eb 0x127432587050ccd 0x2be61e8878c95ef) (w 0x16aa57dc57b0b2d 0x2bfe2c08afd893a 0x22063f689091101 0x22c4580c90b1249))) (q (q (w 0x222e3ea888a9607 0xc62582c8d50cb9 0x2172583c0250046 0x2c261c0885d8fb2) (w 0x1972414c9091051 0x1f3c46a8b0b8c86 0x2c3e24a8666961b 0x247a588c5f30f09)) (q (w 0x2b3c4284b139242 0x2c5e48a88a2962b 0x2c6645488d110a5 0x23ec4534b1b8632) (w 0x2c7e2cb8b1d91b2 0x1f3c5824b218cba 0x2c163ea88a88f9f 0x21521e9c3d300d1))))) (q (q (q (q (w 0x247c3cb48558fae 0x8c57d4b238fb2 0x2c4c4254afb804e 0x2c9e48a8912964b) (w 0x167a2cdc6030b35 0x1f4c4194b2988fe 0x2cae1cf87849067 0x8c596c5790b2d)) (q (w 0x23cc3954b2f804e 0xe4a598c91f0fb2 0xbac2234b33878e 0x1f6448f8798966b) (w 0x16ac29b8794966f 0x2cee1e083929673 0x212a275c4eb08c5 0x243c4084b3d966e))) (q (q (w 0x203e486880e9023 0x19ba59fc4810b3d 0x2c043cb4b418e06 0x2036468880c9687) (w 0x23525a2c6e900d1 0x2d1e44388d5922a 0x1e52426c9151099 0x122c3334b498a62)) (q (w 0x2b1e563891e9697 0x231a5a6c2bf0105 0x1bec3344b4f9626 0x190c3354b518c86) (w 0x2d56321866696a7 0x2a8c4524b578df6 0x2d6e551884e96b3 0x2c2a5a2c6e71689)))) (q (q (q (w 0xc8a5aec027004a 0x2c7c5794b5f87a2 0x2d8e5ad878496c3 0x20c25b2cb1311a5) (w 0x1c2c3ca48319216 0x2da61e8878e96cf 0x228e45189151191 0x255a5b5c767127d)) (q (w 0x23645ae4b6d96ba 0x2dc65b2879496df 0x1e625b9c3a50705 0x1f343f94b7587ce) (w 0xbac21f47cd80e2 0xeec19147f386b6 0x9c011859a96ef 0x1ffc486881a8b37))) (q (q (w 0x2dee367878296f3 0x192c5bec4970ccd 0x1fbc477886696ff 0x258a1fac07107ea) (w 0x66c091486796d6 0x2db633d8b6c96d7 0x22b25c0c8dd11a5 0x2b342d54b839242)) (q (w 0x229c3e98b6e970b 0x242c4584b6f965e 0x2e2658185aa970f 0x2e3624b8b8b8f32) (w 0x1e045c7cb131221 0x1f4c46c865c9723 0x1bec5be47d3914e 0x1d6c15b875091b3)))))) (q (q (q (q (q (w 0x2e5617584409727 0xc925cbc6f50f29 0x170c31f4b9987a2 0xd9c0dc81229737) (w 0x151429c8758973b 0x2e861ea878e973f 0x1e2c37486e700d2 0xf4e1ea83d29747)) (q (w 0x191454687111525 0x1ea45d14ba58c86 0xf7c03183dc9747 0x117c28f848687bb) (w 0x223e486888e87bf 0x2ada3cdc3eb0f35 0x4ac09884e309ba 0x94412b85dd0bb6))) (q (q (w 0x1fc446288f0974f 0x164a5d4c0710e1e 0x2c7623a8659163a 0x19645d5caa511ad) (w 0x2ebe05d8316975b 0x16525d8c3af0f09 0x1e025d9c91b160a 0x125c2d54bb58d8a)) (q (w 0x1ef63df87bc976f 0x1ef23dfcb1f0cb1 0x11d432c4bb985f6 0x2ef605d85949777) (w 0x1f7402f4bbf8af2 0x2cb605d8b2c8fbb 0x1c25e0c0b7062d 0x2f0e0d28ac19582)))) (q (q (q (w 0x1f0e3e1846f1591 0x209c3e0c90f0f81 0x1afc32c4ac98012 0x26c25e3c645178b) (w 0x1e843c54bc98ece 0x2f3636287829797 0x191436384770cb1 0x2f4635e8792979f)) (q (w 0x27325e9c6030f01 0x1e9c3c54bd59792 0x2f66362878697af 0x19625edc5830f79) (w 0xd1c2244bdd88e6 0x2f86381866897bf 0x235a5f1c55b0e5d 0x8743954aa39546))) (q (q (w 0x2f9e37c879497cb 0x199a5f4caa31799 0x234c32d4beb8e06 0x21ba5f6c91f0fb2) (w 0x24ac20c87d78fae 0x2eec23a8b1e90df 0x2fbe1f587989777 0x1e525f8c6450cb5)) (q (w 0x18a25f9c6f917da 0x15e42ca4bf5833e 0x2fe61a989b097ef 0x2fce32286bf17e5) (w 0x164a5fdc6f50ccd 0x11d42c94bfd8af2 0x300616a872a97ff 0x1892601cacd0b59))))) (q (q (q (q (w 0x79418c4c05834e 0x1f644638624980f 0x79458548ad915a 0xc72605c4651813) (w 0x2e145fb4c0d83ca 0x1f544548bf6970b 0x1e123eac31910a6 0x2b342c948a98732)) (q (w 0x15e424b84750b56 0x22bc48a88fe959b 0x1f6447e8762981f 0x23f61cd83828fb3) (w 0x2382608c15b0c49 0x30564928c139216 0x1c260bc55b0c45 0x1af432c48819102))) (q (q (w 0x306e49287949833 0x1e523e8c8e10fa2 0x7945784c1d8df6 0x308623285a4983f) (w 0xdc61b880d106e5 0x3082208c4110c49 0x122c5fd4c23815e 0x309609385dc97f7)) (q (w 0x309e37b864b0ccd 0x2322614c1e50629 0x18943c28c2b964e 0x30be5c78794985b) (w 0x2e3c3c24c318f02 0x30d639086b29867 0x247e48f892111e5 0x215418a4c378e52)))) (q (q (q (w 0x30ee5c188c69873 0x1e1261ec8a90725 0x2d8c18a4c3f874a 0x233e46888ce96c7) (w 0x238e47d88e30ccd 0x125c620c5ab1166 0x1fb63f680709887 0x1bec24b8b890f29)) (q (w 0x92442f8380988b 0x1afc5f84c47922a 0x312e24b8b549893 0x2f9a626c8fb11f1) (w 0x1e6261bc6f9186e 0x2402627cb57182a 0x2c063b187951602 0x111a628c6430df6))) (q (q (w 0x24404783e717f2 0x314e56c88b297f3 0x31562ad84750965 0x1ad262bc367087d) (w 0x5743124c598dea 0x2226485888898b7 0x202a471c8e3124d 0x24a43ca480b9216)) (q (w 0x235a62ec8b511a2 0x2a9445248d79216 0x242c4524aa58b26 0x317e07b8bf6914b) (w 0x164a630c1d915e1 0xbdc18a4c638fa6 0x1fbc477880498cb 0x169a633c07101c6))))))) (q (q (q (q (q (q (w 0x16aa634c02b005e 0x2d12607c763181e 0x1962635c02b02e2 0x1402636c6671702) (w 0x2c5418a4c6f88be 0x1fa648687e898e3 0x2a22639c16b0bd5 0x307a63ac6430c8a)) (q (w 0x2872638c1e518e2 0xa441ed4c7785ee 0x31ee23a8c6298f3 0x28d451c857b17fd) (w 0xfc5a64c7d946e 0x2d1e5a384b4969b 0x1d8a63fc4af0c45 0x190c58e48ff91fe))) (q (q (w 0x32062928572963b 0x320e032806707b5 0x3216314852f0b55 0x1e12470cb4311c1) (w 0x245c465860918b6 0x101c03e84049687 0x5ac56d8068880b 0x101e2f385e50532)) (q (w 0x18c3774c5b8f1e 0xfac50f4c8780ca 0x11e2645c7971913 0x323632d86610c8e) (w 0x1bae37580670dd9 0xe5c1c8816b1585 0x7ec06d83368ddb 0x32463218668991f)))) (q (q (q (w 0x324e3d985710eb1 0x29ba64ac58114cd 0x9241cb4c978d9e 0x326e2a784ce9933) (w 0x2b9a64ec76714e1 0x51c0cc4c9f8492 0x59c0de4ca18362 0x122c64d4ca3830a)) (q (w 0x32961dd84429937 0x1e52653c26d0721 0x244c3c14ca98e06 0x2e3c3c14cab922a) (w 0x7640fd823e995b 0x32c62f98780995f 0x32ce02685c70245 0x135265ac1d50721))) (q (q (w 0x288a65bc54f0916 0x13408d4c9d993a 0x32ee0e981f69973 0x32f6054816901b1) (w 0x22c648588b10b59 0x32fe34585c70ef5 0x21e2660c3c10f19 0x9ac1c84879921e)) (q (w 0x21ee484887a9987 0xb5c02f8abd1085 0x1f063e08008957b 0x2c9c4574cc58fb6) (w 0x33260c58446998f 0x233647c88fb1199 0x23e63a985250eb1 0x299a665c6350eb5))))) (q (q (q (q (w 0x244c5bd4ccd8be6 0x1d7432c4913922a 0x33462c085aa999f 0x1f9602f88c50fc9) (w 0xc5a669c163062d 0x17a66ac0b7076e 0x1e041db83b50c0e 0xedc3c24cd78f06)) (q (w 0x9c266dc60919b3 0x13bc3594cdd851a 0x1fa63f4807099bf 0x1a2670c2650721) (w 0xe4a671c6df0dc2 0x9741624ce58322 0x1b34365805e99cf 0x1fac48787df19ae))) (q (q (w 0x1b2e66d870700e2 0x23a2366c1670885 0x242c42747df922a 0x213e35785ea8fd7) (w 0x23b2474c04d0249 0x99435c48ed91f6 0x33a602684d499af 0x33ae27d87190d65)) (q (w 0x33b62a5853d0eb1 0x1e3a677c91f0f2d 0x1340914cf18782 0x69c19e841899e7) (w 0xbc614382f099eb 0x33de0f681f104e1 0x31ba1efc02f07bd 0xac65e4c6f8a3e)))) (q (q (q (w 0x328e0478ca2997b 0x7d20f9c02d03e5 0xb40fb41f5805a 0x1226017848883ef) (w 0x121a241c02f0905 0xfc1094487805e 0x86601f82188427 0x6fa10ac03f0429)) (q (w 0xb40fc41bf811e 0x3ce01e80f283f3 0x3ba10bc03f042d 0xf407840ef807a) (w 0x3b601e80ec81e3 0xa7a0dec08f0379 0xec028429f84e6 0x70604781c080a3))) (q (q (w 0x6ea027c03b009d 0x24417a408f811e 0xbce04882f28377 0xbba176c09105d9) (w 0xac06c42ef8122 0x35e01580d681b3 0x15d2015c02b01a9 0x24c2bb40d58126)) (q (w 0x15ce049857285eb 0x121201dc03b00a5 0x104254402f805e 0x121602084a680a7) (w 0x3202253c0410955 0x24417840938126 0xbc61af8b768123 0x32ea254c7a51981)))))) (q (q (q (q (q (w 0x8c05f44ab8512 0x12e010804a817f 0x15822afc08b0abd 0x8402345618116) (w 0x860108048808f 0x11e2024c08b0ab9 0xe424f4479804e 0x80e01b8202893f)) (q (w 0x38a100c0370401 0x940f440e3806a 0xb5e04482d683d3 0x6aa060c0230181) (w 0x21c0d441ab810e 0xb6604482d88353 0x32ca16dc08905b5 0xdb465f455d86da))) (q (q (w 0x15de3258b408aeb 0x31b25a0c6f716fd 0x1f140044c6d8c86 0x1f1e3e380088f8b) (w 0x223e4c7c90011 0x1f8c02f40098f96 0x1f863f0805e8f97 0x1c202fc7e700bd)) (q (w 0x1fc403847e38fde 0x1f9e40b818280e3 0xa120c1c8190305 0x211c1804285907e) (w 0xc0642483008fdf 0x116a3f8c87508b5 0x240c3b1445b90e6 0x20664808762902f)))) (q (q (q (w 0x1d8a41fc9050ec5 0x23ec1424763920e 0x211e46888b4850b 0x1f9a424c8d11179) (w 0x21c443147e791a2 0x60e438818290c7 0x217a438c921116d 0x245445c485f922a)) (q (w 0x116e48a845a90e7 0x1fc243ac91511fd 0x242c40c47f19216 0x1ffe48687fe9033) (w 0x1fda41ac90d1069 0x243c41b47f7921e 0x22464878890906f 0x200a3fcc9090ff1))) (q (q (w 0x242441148039212 0x1f1648487c49047 0x22523f7c9090fdd 0x23bc3e3489591de) (w 0x1f2e47787ca8f8f 0x1f223f1c8ef0fc5 0x231403847c9918a 0x1ff643487fc80e3)) (q (w 0x17a004c8690011 0xf400e405f90d2 0x1ee03d801c807b 0x72434c92d0039) (w 0xfc00e40318062 0x106020801c807f 0x7203bc0770039 0x25ac00e407980f2))))) (q (q (q (q (w 0x22de4be801c916b 0x7245cc9710039 0x25b400e48bd9322 0x23464ba801c918b) (w 0x72477c9850039 0x267400e48fb932a 0x24064c6801c91ff 0x72481c9a10039)) (q (w 0x260400e490592f2 0x24264c4801c920f 0x20a00ec9990039 0x4c04140118022) (w 0x5600a80828027 0x11a025c0330095 0xcc01040478066 0xce042804a8043))) (q (q (w 0x82023c085008d 0xa40284021810a 0x13e014804e8097 0x242014c0290075) (w 0xb4255403b8562 0x7e00f8868805b 0x22d2018c92f0061 0xfdc59d40519262)) (q (w 0x2464a288b68107 0x22f2255c9391171 0x24d4462486992b2 0x22de49e88d0916b) (w 0x23ea45cc94d11dd 0x259447f48bd92ba 0x23464aa8900918b 0x2412477c9691205)))) (q (q (q (w 0x252448348fb9282 0x24064a8890891ff 0x2bc200ec9610039 0xa240f9490383c6) (w 0x1acc14686ba83e7 0x241e27e8462920b 0x242617b833b1851 0x13f427a84830b3d)) (q (w 0xc9414a81f49217 0x243e065890d864e 0x281a48ac1e515e9 0x7ca490c9d306b2) (w 0x1940a541f383a6 0x24c65ad8782925b 0x24d61d286cf122a 0x1ad2487c017121d))) (q (q (w 0x24d450c493d850e 0x27524a2ca031486 0xa24a6c9ef0682 0x654079408d811a) (w 0x257624084ce92b3 0x18724b4c19501d9 0x18624b5c07b00ee 0x187230cc61b00fe)) (q (w 0x152c390861b80fa 0x1b3c3628a9092db 0x25d6322865892e3 0x1b1432c4979917a) (w 0x18724c0cc7512fb 0x52a039c07500e6 0x1bdc35140758322 0x28b45f38a2a930b)))))))) (q (q (q (q (q (q (q (w 0x287464487989313 0x26463258be0931b 0x3c24cac547094d 0x150c23140f1832a) (w 0x241413749998a8e 0x267604085430d76 0x1ad24d0cce30d65 0x75a59dc26d19c6)) (q (w 0x6f25f0c2bd0582 0x1b145154c298316 0x32ce22f85ea9903 0x32ee06983cf0649) (w 0x130626084c50ea9 0x154e2ac85531581 0x189431181a3033e 0x266c4e58a9713d2))) (q (q (w 0x1bb265fc963150a 0x151c26a4cf984da 0x17cc53d4cfb8a7a 0xe6c4844cfd950a) (w 0x33fe1bc85dc9213 0x2aa2680c5810b59 0x20445534d038c92 0xfac59e89089a0b)) (q (w 0x191c32284e6967b 0x212c43887d90bb6 0xe641e98c650a0e 0x66c55384431122) (w 0xbdc31186251692 0x341e3cc83f107e6 0x1fac4398cff18c9 0x1e6468388cb1192)))) (q (q (q (w 0x165445288ba99ff 0x6a40a9815b0bba 0x18945a487e3103e 0x341e2bd85ef0c46) (w 0x177404c85371551 0x16542d586470c92 0x22945c3881910e6 0xcfc68388cb1192)) (q (w 0x1e541f983f119fe 0x15ec2f781e50f32 0x6a267fcb3d05ee 0x1ef40978d099036) (w 0x189404c81550176 0x342e32386490bba 0x340a686c3a1156d 0x2ec3ea4d038c8e))) (q (q (w 0x33fc19c835113d2 0x27344b28963145e 0x17bc0f289cb1336 0x290c59e8a5505ee) (w 0x233c6858bf68fab 0x24a4452881910e6 0x2cf43ea89251246 0x28642f7857b05ee)) (q (w 0x266c53d8a431536 0x29c44b18a851406 0x33fe32188748fab 0x1804685c4770b25) (w 0xe843de87dd1a1f 0x191c32480bd016a 0x213443a831918ca 0x2892688c2f7162e))))) (q (q (q (q (w 0x244414d138ece 0xe42998d15893e 0x139c44a881e9a2f 0x188c312852d0352) (w 0x345c2d58b83118e 0x2f405d80b5025e 0x1924322847508ee 0x17742ed86430c8e)) (q (w 0x2bec2c98bf71212 0x2c5c426887310ea 0x34662f7857b05ee 0x6a468dc7cb103d) (w 0x142405d83a11a3b 0x2fdc4848c650256 0x2c1442a85dd0bb6 0x206441f87631176))) (q (q (w 0x22c0f2857b05ee 0x11d405a8d149a3f 0x190c01c859317ee 0x343268ac6490c8e) (w 0x319409581310a12 0x21c442a85dd0bb6 0x192468a88a11156 0x7942bd8d1f0c8e)) (q (w 0x3436045852f0072 0x4c40d48b7901c5 0x20625bcc1790256 0x177445d88a51a2a) (w 0x343419d833f16f2 0x1894297886702f2 0x23242d585ad0c46 0xbdc2f78d19115e)))) (q (q (q (w 0x1af43c54b798af6 0x190c3b28a7e9a1b 0x289a68cc2f710ea 0x2de65bc8d1f8ece) (w 0x27ba690c8751245 0x1d944fe4d238ece 0x2de46914d258c86 0xfc46334b799a26)) (q (w 0x34a63b38a229a4f 0x1e2c3c783d51561 0x2de65bc8d289a57 0x345a696c767140d) (w 0x240a697c6430c92 0x224c3f084e70d92 0x21d417e87c51a2e 0x345e46a85331a5e))) (q (q (w 0xa125bccb791a59 0x11bc24f42858d92 0x17bc63e8593095a 0x28dc51c857b1476) (w 0x27c0a981329a63 0x1bec2af4d3382f2 0x164c69884ad08ee 0x177445d88a518fa)) (q (w 0x220c44f88151a66 0x5e415787cd0fc6 0x18943cc87950a5e 0x248c2d585ad0c46) (w 0x26cc4bd88af1192 0x28ec51c857b0bde 0x1f144094883946e 0x21d409982f91a63)))))) (q (q (q (q (q (w 0x16ac2d68d2f02fa 0x341668281329a67 0x18940bd8535055e 0x24a446387990f2a) (w 0x2d469988471706 0x176c256846f017a 0x31f42c98bf70bba 0x15ec4418b1710e6)) (q (w 0x26cc5048a390bde 0x28ec51b894312f6 0x2e9c3524b7996f2 0x1f5269ac87111ce) (w 0x14cc68a47d596f2 0x16ac68c85ef0bb6 0x2e1c40c887315f6 0x15e44928923114a))) (q (q (w 0x345a5bcc79905ee 0x11dc237815b012e 0x16b42ed862508ea 0x233c2c98bf70b56) (w 0x24a44528b8710e6 0x1e642f789251246 0x284449d89731356 0x344c2bc8b7913da)) (q (w 0x25ce6958a6c9277 0x249452488190c8a 0x1e6459e858105ee 0x27dc5338a0f14e6) (w 0x24ee49d89bd12a2 0x11bc05e80b51a65 0x2fdc2ee85db095a 0x21cc5c38c7d17fa)))) (q (q (q (w 0x220c2bd8925162e 0x282451c85ef0f32 0x28ec51b894312f6 0x26ae17b88749107) (w 0xe468b8d2f13da 0x114c28584750116 0x188c312815b012e 0x17bc2ca85db0b26)) (q (w 0x16b4538887315f6 0x2a1453d85810b56 0x24a44528b87119e 0x24ec3cc89251246) (w 0x212c48448839106 0x1f541f388829277 0x22c04386288fab 0x14dc440849e9107))) (q (q (w 0x220601c83f10f2a 0x28ac4a089b11a55 0x6a419f8c649473 0x28e46444afb86f2) (w 0x2a3a51cc6450ece 0x190c51c8b798eca 0x25c19f80c09473 0x1f741d0831b18ca)) (q (w 0x31f617b85f50be2 0x1774312812b15f5 0x1fa43fd881f18fa 0xfc43ca85370fc6) (w 0x2bee0c088830072 0x2bea63ec7f90fc1 0x248c48485ad10ce 0x231c42588471092))))) (q (q (q (q (w 0x1f6441f8875181e 0xbdc2c0858b1472 0x20040714a3983ca 0x25c19f812f0f82) (w 0xe6418d8c650706 0x16b401c88670f1e 0x1fac5c3885f0b56 0x16043cc89251246)) (q (w 0x192432381e505ee 0x1e625bcc64316f2 0x2de468bc8751246 0x28e651c82f70b02) (w 0x27fc5d18be71401 0x1e641f589f31a56 0x24e469288751246 0xbdc51c8a051352))) (q (q (w 0x4c455b49398b02 0x24e649c8d2c9353 0xa124f9c7670809 0x78c1ce82cf04a2) (w 0x344c49c8d1e83c7 0xb3e57d85ac850b 0x25944e68d2b1525 0x2cf452a86451273)) (q (w 0xb3c6074a399406 0x211c3ec884b118e 0x1e641f5883f1092 0xbdc2c088751246) (w 0x280c2c581e512c6 0xfcc1f88ac0859f 0x28e41678a7a95f7 0xa1454d8a19150a)))) (q (q (q (w 0x1e52142c3750faa 0x1c0c58042cf9246 0x1fe440947d58c96 0x2640bb81350182) (w 0xe0c67a841902a6 0xdac3bd4a39862e 0xb5419d84169603 0x34663eb892a96f3)) (q (w 0x188a692c79919ea 0x223c3ee4d2f919e 0xe840f083149a67 0x34e616a84169a6f) (w 0x34ee5018b79152d 0x17c42aac5550c45 0x7fc0fe8aa89a7b 0x35062c388749a7f))) (q (q (w 0x308c18c4d438ca2 0x308e46a884d0cba 0x35162ad86f90e51 0x30de35f855b186d) (w 0x2ffa6a3c5890f89 0x1ef26a4c57b0bde 0x139a6a5c57d0afe 0x6a431385090a5a)) (q (w 0x1f04004881d112e 0x116459e86450c92 0x176c0958131025e 0x35365de84598bba) (w 0x2c6e05d8b1b1779 0x21542ee8379062d 0x2ef445088ab10e2 0x15ec17b833f0176))))))) (q (q (q (q (q (q (w 0x233c6a643798bde 0x24a4452881910e6 0x1972455c9251246 0x163e18c875d0b1e) (w 0x2afa69bc2f71a6d 0x34426a6c6050c02 0x218c4954d4f83ca 0x1a422f8c729aa3)) (q (w 0x169c2dd85270906 0x31ce14c8c690b46 0x17ac6a9c0a900e9 0x31cc0b8806915b6) (w 0x1e2c14c8c6918b6 0x35441c14c5b8f1e 0x2fe40938c738f32 0x18403983db0bce))) (q (q (w 0x1e2c14c839906ea 0x150c63740618f1e 0xdd40308c5a80e7 0x2fcc4b9406185ee) (w 0x2cf45248ba314de 0x25464a889bd03ca 0x101e3c784070f15 0x186030895113ed)) (q (w 0x254602f88c30c25 0x28e24b9c7671461 0x1fac17b83eb0736 0x1f5c491885f124a) (w 0x1844b949bd9256 0x354c2d34061850a 0xf4c56d85270bd6 0x7946324a3987aa)))) (q (q (q (w 0x1e3c1cc89250fd6 0x35460f2866097f3 0x24e45d18be7152d 0xfac52a8c69139a) (w 0x2fe65018bf90f32 0x2a5c6a9c1e517e5 0x273452a89391746 0x31a45018bf90676)) (q (w 0x35560d4862697f3 0x355e36885590e51 0x12e25fccbf914e1 0x26409a4d59808a) (w 0x204441b825b070e 0xc5c0aa83829ab7 0x54008803e9abb 0x1845fc8a9a9abf))) (q (q (w 0x2fe605e831680c3 0x20626b0c2f70746 0x68420c4d638af2 0x15e42d64d658736) (w 0x35a613186b49acf 0x19462be86511031 0x1cac39482cb0aa5 0xdac1a989d48597)) (q (w 0x25063b389409ad7 0x26326b6c6fb149d 0x31944258b130ece 0x35be1ba878d0732) (w 0x1fac63283990f1d 0x35ce3b28a4e9ae3 0xfac35e82f718e2 0x348c6b889250f32))))) (q (q (q (q (w 0x7946b7878f0732 0x49c2f34d6f9a46 0x2ac44c94d718706 0x19144418d11125e) (w 0x233c583865b0eba 0x248c49488d70fd6 0x1af45d082f7124a 0x34464a08ba2925f)) (q (w 0x34aa6bac7671311 0x24bc6888d751282 0x7946b78bd50f16 0x1d9c50f492f9a46) (w 0x35de3b38a2a9adf 0x196c32289411562 0x7946bcc6bd1742 0x249446b878b17aa))) (q (q (w 0x2d42cb4d7b8f2a 0x2a9c44087c108ea 0x14dc33284570c92 0x16ac44187d90072) (w 0xfcc1f88579165e 0x2c4c58288cf0f32 0x35e446988db1706 0x348c6bd81e50f16)) (q (w 0xcec6b78bc905ee 0x96a332cd23125e 0x20543e2883b0ca2 0x4d44cd86519026) (w 0xc5c16481c7016a 0x105c1c1838118ca 0x217c1f5839b1aca 0x2c1c49587d71246)))) (q (q (q (w 0x1fac69b8d6105ee 0x188a41dca55124a 0xfac52a492f9692 0x174441d87991793) (w 0x35e60f28a029077 0x20ee332883b1405 0x11ae2be846b0b25 0x235c3f5858f1a9d)) (q (w 0x258c17b89251246 0x2a5a6bdc9cb1336 0x1c243808a930dba 0x35341cc8aa70f22) (w 0x266c4b18d3718ca 0x35ec3cc4d7d9396 0x80c1124d7f83ca 0x15e46018bfc9b03))) (q (q (w 0x2d405d847701c6 0x34dc18c8d7d0fba 0x272c4b182f71ac2 0x35f63228a929807) (w 0x80c38782d10449 0x1f6432286490c86 0x16ac3ec8d151a9a 0x20cc5c18b050af2)) (q (w 0x300c428884b10a6 0x2a9c41588f11006 0xbdc3f480710fda 0x1e544e5899b12c6) (w 0x2a5a112c1e51af6 0x1e5411286ff1746 0x27344b281e51af6 0x8966bf83f307e2)))))) (q (q (q (q (q (w 0x1c3e04280890455 0x199441d82251405 0x200e23a8596844b 0x190c41dc7691519) (w 0x248c517857910ea 0x300e37c8a9291e3 0x2e8c3c58a971562 0x1e544e689651742)) (q (w 0xcec52a82f711e2 0x199450182250cca 0x2a6a030c061050a 0xfcc693422592e6) (w 0x23c63b38a9a8ccb 0x1f020eac1d504dd 0x2ef42bec57d0afe 0x1841124ba19a9a))) (q (q (w 0x234c2bc87d880c3 0x1af454086450cb6 0xbdc0f2878b1a56 0x29324aac9c112aa) (w 0x25564fd8955167a 0x25545348c5b1509 0xdd40308a871382 0x19245764061850a)) (q (w 0x1f7423587c0850b 0x255623a84b488d7 0x270650b86fb1425 0x2862576c4771581) (w 0x28e42034d159a5a 0x345251cc78b0f1e 0x11ac553406180c2 0x349e497846b8fd2)))) (q (q (q (w 0x76c05a899b1396 0x358469b8b07062e 0xfcc17b83a518ca 0x245c3f588a507e2) (w 0x246c46789111626 0x6a26bdc603187e 0xa4440d83e302a2 0x14c422184470fd2)) (q (w 0x18943ca86230336 0x266c4e58a550a63 0x233c6bd8339067e 0x30fc488891b1626) (w 0xf9c3be83750c06 0x2a141f583f107e6 0x1fac48a481b9406 0x30fc6c1c9171aff))) (q (q (w 0x19926c3c6031b0b 0x15e42d68883006a 0xbdc0f2831b016a 0x24bc48b8b870fd6) (w 0x2444589891b119e 0xcfc3018c3f074a 0x79c6934d879b0e 0xc5c05a8b1303be)) (q (w 0xfcc17b8c651ac2 0x25bc49b89a707e2 0xc6c0ef857c9a4f 0x215c1a280bb177a) (w 0xbdc49787e9154e 0x349c4b78937134e 0x1fac58988cf1b0e 0x245c488891b114a))))) (q (q (q (q (w 0xfcc1d28603187e 0x2d9a4b7c3eb07e2 0x2b6440b4b899712 0x206c4b78d1e9a4f) (w 0x2d42ca481b80c2 0x76c2be457f8afe 0xc5c05a81348afb 0xc6a4b7c2f71ac2)) (q (w 0x361e0f28d61817a 0x30fc6c4cb371221 0x212a6c6c6031b17 0x2c2669b82771612) (w 0x2a126c7c0b50635 0x206c6c68d919a3e 0x6a4642481b80c2 0x36560bd86249b27))) (q (q (w 0x2a9c5a481a90c51 0x365e49288cb103a 0x4d26ccc6db157d 0xc5c3e58099102a) (w 0x36026cdc2f71a6e 0x4d416d800303ca 0x2a9c40a8b670dfe 0x2afc3e588271086)) (q (w 0x161404f85ac9b03 0x96c36587949b3b 0x76c3f28387107a 0xe946328d371b36) (w 0x336c1f883f305ee 0x24944308c3f0c0e 0x9246c083869b3f 0xfcc2e882f70d6a)))) (q (q (q (w 0x218435e83eb07e2 0x1b6c49287950dea 0xfcc3ca86cb1526 0x30fc3038cdb07e2) (w 0x20cc49283a50f06 0x266c2e88d9f10a2 0x214c40681009b03 0x35fc4338d808203)) (q (w 0x1a841c3480d9396 0x30404e80991032 0x1f8c55387fb1ab6 0x20366c1880c8d43) (w 0x20d412d869b0f29 0x366c0ed87dd070e 0xbdc5838c651a6e 0x249443083f107e6))) (q (q (w 0x181c1d2878319b6 0x36626adc917187e 0x181c1d2878319b6 0x1d9c4bb4d81987e) (w 0xfcc6c08aa69b3f 0x1d945144d8187e2 0x36045b38da18ece 0xd42d84d8190ce)) (q (w 0x212c5c18d810072 0x174448b89251ab6 0x1a7634e825a9ab7 0x2d243038d1d0c51) (w 0x35fc6ad4d1d925e 0x35fe3b389ae9ab7 0x36626adc80d1ab6 0x365c61f87830c0e))))))))) (q (q (q (q (q (q (q (q (w 0xfcc1d289171686 0x266c4b183eb07e2 0x25c2d84d819396 0x2a9c3fd85370182) (w 0x1b6c18d8abf0f96 0xfc41f982f703ca 0x1fac4e5899b12c6 0x181c66d8d81170e)) (q (w 0x14de1d28783187e 0x6a406085851909 0x1f2c40e8aa70ff6 0x79436d831b157e) (w 0xcfc4e5899b12c6 0x36660f0831a9b2f 0x231c58985370f29 0x336c3c186071b2e))) (q (q (w 0xfcc17b83a5187e 0x2e1c3f583eb07e2 0x20ea29bc33f1b02 0x18246cbcd97183e) (w 0x2c4c46785310c0e 0x2e1c29b89111236 0x1df46c088d70fd6 0xfcc1f382f7074a)) (q (w 0x272c4cd833907e2 0x28bc19f83eb14aa 0x1841ba881b1ab6 0x36965b3883a9b47) (w 0x3026d3c7031519 0x1f8c35087fb0006 0x36a60f2831a8d43 0x16b26d5c6cf1919)))) (q (q (q (w 0x1e0a04bc0970b0a 0x25c0604dad9546 0x13d42414daf8636 0x28b43598aa10d0a) (w 0x1bd436586fb1456 0x2a9a365c9af127e 0x87c55f866d093a 0x1fac609831b03c2)) (q (w 0x2bc3658795124a 0x181c35e859f0b46 0xe9461f8cdb0f06 0x24fc1f883f305ee) (w 0xcfc4ea85bf135e 0x784057831a843f 0x181c3048abf0b46 0x233c5b38531154e))) (q (q (w 0x244448d87eb1626 0x1d94514821f122e 0x26bc4ea85bf0ef6 0xdd43b3893f1912) (w 0xf9c17b83a50efa 0x367c19c83f107e6 0x368c69483eb067e 0x87e40d80611ab6)) (q (w 0x18922aac6070aa9 0x280a365c91b119e 0x87c6adc9ef0ece 0x31f663e80c0843f) (w 0x3352584c2f71611 0x357266accdb16b6 0x245c48887eb10ba 0x11543e24d5d99b6))))) (q (q (q (q (w 0x5f40ed85b10b5a 0x367406081350636 0x1f2c3f0880f0ff6 0x1142af4da38fba) (w 0x96c36086290206 0x1b40be81770182 0x226c3fc883d00d6 0x76c04c81039b36)) (q (w 0xe0455f87e10fca 0x2c1c63283170706 0x202c3f5885f119e 0x1e6449289231252) (w 0x1e0c3038b091396 0x174417b83a5187e 0xe946ae41779b12 0x217c1c14d5d85ee))) (q (q (w 0x1f843f281029b63 0x76c04c8883157e 0x319418b83830702 0x1fac42f88cf160e) (w 0x249449189291016 0x1e0c3038b090f32 0x357417b83a5187e 0x2c1e2e881039b06)) (q (w 0x302584c0131189 0x1fe40f2831b0132 0x36ce4b189cb0fc2 0x16fc44189331b45) (w 0x75c03e82169267 0x23ec2a181d90c3a 0x3142f385eb0636 0x1d9465989d5015e)))) (q (q (q (w 0x24cc3b385a30b3e 0x181c13b8db31b3e 0xe9461f8cdb0f06 0x92409385d105ee) (w 0x233c1c18381164e 0x24a43f58b8710be 0xcfc3cc89251246 0xbdc1d28c9d160e)) (q (w 0x2c1e00984aa9267 0x18410f89331ab5 0x1f2c460421f9036 0x87c6c8481b8c1e) (w 0x24ce0bf8d9a843f 0x27e0be809f0269 0x3612659cd7b14e1 0x17cc6c54d7b8be6))) (q (q (w 0x35ee6bd8a7a9b17 0x18943f4815b1a11 0x344a684c883125e 0x215448e8c3f0be6) (w 0x87c0308d7b122a 0x33326bdcd5b1b22 0x233c2984ccd8c06 0x30fc488891b1626)) (q (w 0x33f44cd89cb14aa 0xfcc1f383750efa 0xcfc030821f07e2 0x368e6bd83390676) (w 0x220c3b385311911 0xfcc1f3877d06ea 0x233c4888b1307e2 0x344c2f98c3f1236)))))) (q (q (q (q (q (w 0x87c0308da31b3e 0x35ec19f833b0672 0x1d9c53d45319b22 0x36446c58d7b944a) (w 0x356c10f80610a62 0x5400988b680c3 0x106210fc9ad0022 0x26b61cf8531834e)) (q (w 0xdf429a8d031031 0x21c42ee85db0262 0x1e0a681c9171222 0x36d61d38da38db6) (w 0x24bc1d385151581 0xfcc3c287810c46 0x28626dbc79907e2 0xfac4d64db980c2))) (q (q (w 0x36ee36d8902935b 0x1860308d2d1b71 0x188c0d485151a35 0xfc45534db98c4a) (w 0x9dc1c04dbd87e6 0x263a6dfc3a70f06 0x2bc6034dc18ed2 0x2a5c37d883a980f)) (q (w 0xfac54d8a550f52 0x370e03087950f32 0x2f0617b83a31781 0x22026e1cdc3145d) (w 0x16ac31484570ab6 0x214c5c187d9119e 0x1bec3cc83f31096 0x154c3144dc58f2a)))) (q (q (q (w 0xe8c6694dc78352 0x146c28b8d5099a7 0x114428584e69b93 0x206443985930bb6) (w 0x341c46588c9114a 0x29ea228c8910af6 0xbdc6694d078bde 0x372e60385a299a7)) (q (w 0x37360b480a90055 0x144e31485130c49 0x373e0d487e3103d 0x17aa2a9c5531aa9) (w 0x11425a4d558322 0x16b409886649ba3 0x17c45c388730bba 0x371c55f88cb1192))) (q (q (w 0x1f8c40f8dbd07d6 0x371e2c083f307e2 0x22fc1248863070d 0x4ac55885dd0d6a) (w 0xbdc0a885f50746 0x22bc43985e090c7 0x14098809709ce 0xe840f0831b0182)) (q (w 0xbdc6e38dc500ba 0x36f444887f717ce 0x207c1f581a90b02 0xfc43ca86ff0fc6) (w 0x1782002c79907e6 0x218c00248bf89ce 0x14342f040058b02 0x4ac2ee450d8bba))))) (q (q (q (q (w 0x32fc6e4895090c7 0x272c4b1858b07e2 0x18a42ac89509b8b 0x258c035819f197e) (w 0x32fe54b80f51396 0xf4c1c185071b35 0xb2c35e87930732 0x258c17b86fb1b8a)) (q (w 0x34dc4e5899b139a 0x1da45174d9b952e 0x32fc6cd8a8d1b8b 0x3134491885f11ae) (w 0x31a449488cf124e 0x1fac69b8bc101ea 0x26f452a87a9124a 0x162c2e88a03067e))) (q (q (w 0xc5a634c0611b86 0xbdc1d18cd31822 0x24a446789250fd6 0x36e428d89509823) (w 0xcec4de42cb8596 0x26f62de8dca92a3 0xb2c31481790b61 0x249c6268b871822)) (q (w 0x1fac69b8929119e 0x298c2ad8497124a 0x24943f582f7137a 0x266c4b185d10b16) (w 0x167a165c9e91396 0x302e2de89bd9816 0x125c39682210cd9 0xb2c6058a630ab6)))) (q (q (q (w 0x235c3b48a8d0df6 0x249c62689251826 0x1ea454b8c6913d2 0x1744501895114aa) (w 0x28bc0308dc30b16 0xe6c67a42219536 0x169a336c3eb0597 0x156c6ac8465180e)) (q (w 0xcfc49288890fd6 0x6a42ac8d1a980f 0x5e6312862302f2 0x24945c3806d1b25) (w 0x218a605c929119e 0x160467f48638bea 0x371454682f71246 0x8866e1822114f6))) (q (q (w 0x207443f8c0b093d 0x248c2bc8d4e893f 0x280c4e5899b12c6 0x21fe6e1822114e2) (w 0x2342e48b6b0c51 0x5e25b5c4ad0ab6 0x93c56541799a9a 0xe840f083870636)) (q (w 0x127c408809f02f2 0x21d422b80db16d6 0xbdc2bc85ab1ace 0x217c4928b870fd6) (w 0x280c49488cf1246 0x29c44e5899b12c6 0x2f45fb417993d2 0x249445281790c0a))))))) (q (q (q (q (q (q (w 0x5e633185d114e2 0x15ec2f7845910e9 0x21cc17b817914f6 0x280c49488cf1246) (w 0x5e6538899b12c6 0x786491857919fd 0x29c40bc82f7151a 0xcfc52a87a9152e)) (q (w 0x2a6c43f83390676 0x370c03082211406 0x20340bb4179950a 0x5de4068d5d0b16) (w 0x280c0bb8cfd1b09 0x36345384177950a 0x2a1450181771966 0x2e1c4678d9682ef))) (q (q (w 0x360448d88d70fd6 0x103c1d282f70a6e 0x1e641f883f30b16 0xcfc54286090c0e) (w 0x1ee45018177145e 0x88603081790efa 0x266c17b8d091b51 0x233c3cc83f107e6)) (q (w 0x30fc48b891b0fd6 0xcfc20783a50442 0x1df43dc8177150a 0x886501817900c2) (w 0x2c9c542858b0a6d 0x280c0bb82211246 0x36cc1c1424f82f2 0x336c303824f1b7e)))) (q (q (q (w 0x1fac593885f187e 0xbdc11089251246 0x2a1419f858b074a 0x886501817902ee) (w 0xc6c2ca857d1b79 0xfcc1f88d09125e 0x266c4b18a8505ee 0x22941d287991396)) (q (w 0x244458989170fd6 0x180c61f891b119e 0xcfc1108a71150a 0x1ee42078a0302ee) (w 0x5de03081790efa 0x14020bccd550bc9 0x1da452742218a82 0x1d9c644424f8df6))) (q (q (w 0x5dc4b987a508b3 0xe846cc449f80c2 0x1b4c39543a185ee 0x15f637d8d728a6f) (w 0x287a406c0750bd5 0x162c3b3879912a2 0x1840bb87a50ba2 0x127e0bb8973093e)) (q (w 0x20463d284590f31 0x79463283990f25 0x21fe19f89250fd6 0x153c26b84651aa1) (w 0x190c6114acb8e52 0x21fa5b5ca4f03ca 0x249446b8acb0d7a 0x19b45298927189a))))) (q (q (q (q (w 0x2daa43fc92b0fae 0xbdc2dd887f0d02 0x1f5c3368923067e 0x301c523487f9256) (w 0x19b452982f710fe 0x13c2be892b0fae 0x1f5c33689b714a6 0x1e9407a88111256)) (q (w 0x15f603081770f42 0x2942408cbef14a5 0x1e545f386f5000a 0x25244db89b512fe) (w 0x15f42c58a4b128e 0x5dc3d287a11022 0x96a002cbef00c2 0x1fd441a87bd1a86))) (q (q (w 0xb2404c81db0182 0xe0c1c08d37034a 0x106420b831718ca 0x294c1f5839b0676) (w 0xbdc53c899712be 0x1e946b747f590be 0x25261cd8b7890ff 0x1fd443f89b787d6)) (q (w 0x248c49587eb0fae 0x1e842be8005124a 0x162c0bb80610f4a 0x15f643888c6800b) (w 0x5dc24f800512e5 0x26341f5824e800b 0x20441ba87990f2a 0x76c328896e849f)))) (q (q (q (w 0xe0469b82c90132 0x105c18b8c650706 0xfac1cd833b1aca 0x29bc4cb895f14a6) (w 0x35ba164c7eb05ee 0x217c3eb82c9136e 0x93c49289231256 0x2cf4529424f8ba2)) (q (w 0x1bfc2288aa68593 0x2f9c1f983f106f2 0x26d417b87990f2a 0x17bc45585ef12fe) (w 0x292c4a3897f0af6 0x21aa1bcc2f71492 0xb5420b8451966e 0x127e1f5839b0676))) (q (q (w 0x1e8412782c906f2 0x15e42d5424f8f4a 0x14127897286f3 0x5da002c17700c2) (w 0x28b2002c0051a46 0xcfc49a824f8ece 0x5dc00280610f5e 0xe9448b8b7a8ca3)) (q (w 0x162c0f28dae8feb 0xe9417b8dbd0fee 0x1b3c65588c89023 0x7946d5487f9106) (w 0x336c48d88cf182e 0x21e402a805b0c12 0xe9443f8dbd1022 0x2e1c3f588d70b16)))))) (q (q (q (q (q (w 0x1e643ca86ff0fea 0x28a202ac7af049e 0xe945bd47f58ece 0xe1c0ed825a9023) (w 0x56c0a9831b10ff 0x22120a9c05905ee 0x367c02a48ab9706 0x168c0578da880ab)) (q (w 0x279c4b7c5bf128f 0x2c9c3c186cf05ee 0x15449289230fd6 0x1ebc00283a50ca2) (w 0x188a02ac17700c2 0x16ca328cc3f1856 0x1e641f988810cca 0x22c04386269103))) (q (q (w 0x8c012831a92ff 0x26de2c185aa936b 0xcfc22c8d8b0205 0x238c5b341038b16) (w 0x276224ac70b092a 0x24944a887eb12de 0x40c22c8d8b0f32 0x1542c583a505ee)) (q (w 0x21fa02ac00502ee 0x1fac42f8af51266 0x20f43ca89251246 0x1b5c57d87e50dfe) (w 0x26ec4c38a6f0d82 0x181c30185f3129e 0xfc41d28c3f0f06 0x360c17b833f19aa)))) (q (q (q (w 0x180c64b4103867e 0x21fe1d28c3f0f06 0x180c57d86ff14dd 0x180c4bf48e38c0e) (w 0x182447149339376 0x1c9c0f28c8c91c7 0x305c02d81530c4e 0x20dc43c881f0aa6)) (q (w 0x2f9c37f8dbd0fc6 0xfac1f883f314de 0x16e3ca82f7136a 0xfcc68e8dcf0c49) (w 0x1fac4da83eb07e2 0x16c6c382f7074a 0x26d442e88d711c6 0xbdc1d289170fd6))) (q (q (w 0x24cc4888b130f2a 0x16e43f891b119e 0x29bc37d876914d5 0xe8468486031446) (w 0xfac1f883f300b6 0x2c4c3ca89170fd6 0x21fc48d88cf1222 0x25dc5ab8dc080b7)) (q (w 0x304c02d8039132e 0x16e081887f122e 0x16a081cb5b062d 0xcfc5d7405b8f5e) (w 0x16e02d845882a7 0x34a21d0cb5b187d 0x18402a805b1b1a 0x248a002c00502ee))))) (q (q (q (q (w 0x1469140559226 0x147c2f5400582ee 0x183436b8afa80b7 0x30fc3c186ff0c16) (w 0x2154589891d0f2a 0xa12030c3a51096 0x1e622a9c1e51b1e 0x1fac18b405580aa)) (q (w 0x1a760e7869c8e4f 0x160028d1f02ed 0x1ca20bbc48f136d 0x12ca247c5590a32) (w 0x125c25948379156 0x22ae467862690ff 0x189a471c6cb187d 0xfac29849139856))) (q (q (w 0x24ce28f84828a63 0x7f4334495188be 0x1450c496f8c9e 0x276607185ac92ff) (w 0x160028d2d12fd 0xb6c13e83a70f05 0x188c615878084fb 0x1b3c5f28af092ff)) (q (w 0x317c6b34a5196a2 0x1e0a565cb87114a 0x2d6e1d386d78dae 0x2dae30483a90f09) (w 0x16aa4d6c3411359 0x125c5bcc6670eba 0x301e3d58a9a97cb 0x302e52a839b1a75)))) (q (q (q (w 0x34e2608c1c904b5 0x242452a4c238736 0x317e19d8a549857 0x30ac426886d1815) (w 0x146038bc99792 0xfac2288c22980f 0x302e62f8a9714aa 0x16045378a3914f1)) (q (w 0x28e64b089c90af2 0x29e623b86d11aa1 0x308e17b83a31ac1 0x1e5a615c05f113d) (w 0xd42d74c698df2 0x2fcc49c4c8d8072 0xd442214bf383ca 0x7943874c978372))) (q (q (w 0x32ae23a8bc68e1f 0x1c061f887010f2d 0x32ce04580890e59 0x2a6a65fcacf102d) (w 0x2f246038a9717e6 0x2fce5b28be69793 0x2f245014c07978e 0x1f543b28a8a9793)) (q (w 0x2a4417b83751472 0x1ec44b089c91a56 0x1bec54449619532 0x165a4e4c79517ce) (w 0x2f546954a399632 0x312266ac7b11282 0x33546bb8c4983ca 0x33546ba892511ae)))))))) (q (q (q (q (q (q (q (w 0x2f24002896112e6 0xb2424f8d6e92c3 0x200a164cbc912c2 0x255224fc5790176) (w 0xa641ed4803808a 0x25862bc89f692ab 0x20fa5d7c33d175d 0x33fe2cb8cd5960a)) (q (w 0xb265e482c91a45 0x2f26098812b0181 0x176a4a2c3751289 0x36a2684c91110e2) (w 0x251a68dc3a505ee 0x2bea4a3c3a505ee 0x30fc5ad860d0c16 0x16cc22b88809a3b))) (q (q (w 0x347448b8b871032 0x4943328029095a 0x1bfc68d80af016a 0x15e417b87950df6) (w 0x14bc04f85b29103 0x88c12d872d070e 0x27620edc2f703b6 0xc6a111c579016a)) (q (w 0x20f411185f903b6 0x1f2c3f28815100a 0x183430586c10dfe 0x30fc3c18b5b1a3a) (w 0x2e1c593885f189a 0x22044928923124e 0xbdc4a38a710af2 0x27344b18339074a)))) (q (q (q (w 0xcfc4f489cb1336 0x76e1f883f3126a 0x76c42a891d16f5 0x115c3de41db874a) (w 0x206407181cf0b66 0x2e1c2c0812f0262 0x6e40ed80548447 0xe9449a833f13d2)) (q (w 0x76e00282c9152e 0x2d448b86651161 0x1e5437f8d1b1a3a 0x3472030c0610af2) (w 0x2e1c59385ab0926 0x15e403089251246 0x170c2dc8a6314e2 0x258c49a833f13d2))) (q (q (w 0x359a030c9cb1336 0x16e45388223013e 0x203c4a2833f13d2 0x56455f87dd1002) (w 0x2d6c1c083830daa 0x2c9c42f8c3f0f06 0x1e644928923170e 0x258c4cd89cb00c2)) (q (w 0x1460581db152e 0x18616483a505ee 0x11e439784b1044d 0x80c350805d05a2) (w 0x21e414288290166 0x26d44188aa70fda 0x35443f582f70636 0x79432d86470c92))))) (q (q (q (q (w 0x145c45f40b391ae 0x1fdc4488d031792 0x24646268aa70166 0x26d4488887110ba) (w 0x35443f582f70636 0x79432d86470eba 0x1cba059c91711ae 0x367c059808b0112)) (q (w 0xfc41f983a50d9e 0x24646268935067e 0x1e5437f86fb17ce 0x196a059c9111626) (w 0x2a9c0f286cf0aa6 0x26d446b83f107e6 0xbdc1d289170fd6 0x244458987950dfe))) (q (q (w 0x16ca059c8110166 0x794367865b0eba 0x235c0598039006a 0x93c4088917170e) (w 0x224367872e8167 0x246462680b30116 0x93c02a824f1022 0x56440d4055874a)) (q (w 0x2ce2a98aa68113 0x1820edcb231221 0x96a02ac2c900aa 0x356a030c1c704ea) (w 0x1e9c3c7420380aa 0x9d617487568447 0x2952164c0a70055 0x25944e68a9b1746)))) (q (q (q (w 0x1772168c3eb0406 0xd4409244b18af6 0x15bc32045538372 0x4942b880288ccb) (w 0xa441f181710c82 0xa60dc8351088e 0x1a864e689651745 0x19f453146d594aa)) (q (w 0x2e9423a8a8d0ea2 0x15e43ec85970c86 0x2ec4258853160a 0x2f54688472f82a6) (w 0x80c168897308b2 0x28bc64b89e885a3 0x1fde19f891488b3 0x1d4433e89bd1519))) (q (q (w 0x1e543c186f50d7a 0x21545678b13123a 0xe943fb88511096 0xe1a3fbc5710f66) (w 0x20d455f81591822 0x8ac13e88411086 0x7945e686db0452 0x258c4e58a63008a)) (q (w 0x247461f87830a36 0x212c42a883310ba 0xcfc1d282f710a2 0x1fdc13ec9150453) (w 0xfc4392833f14e2 0x1410182d107d6 0x1ecc1f384590fef 0xfac52a8203000a)))))) (q (q (q (q (q (w 0x29c42da827c9003 0x9f61f583f1067e 0x9f44f485b914e1 0x80c39280051002) (w 0x1ecc22c480185a2 0x369457d445994aa 0x1e0c305860d0db6 0x2154589891d187e)) (q (w 0x266c4e58a2f1096 0xe9417b815312c6 0xfac1f384589067 0x1e0c35e872e88b3) (w 0x1ecc397c91d0ae2 0x54c52a88550452 0xbdc002880108b2 0xfac1f882030e4a))) (q (q (w 0x27a222cc2d1074a 0x20cc3fb40298052 0xdd43be845907ba 0x2f54517802905a2) (w 0x11641ee87b307ce 0x141ba82d10efa 0x125c41d40298406 0x15e45318b830b5e)) (q (w 0x5401e47f794e2 0x1cbc11448018026 0xcfc13e891510aa 0xe941f583f105ee) (w 0x2cc32e42298e4a 0x2004469884b0a56 0x36c07480e70fee 0xb8c1f181710236)))) (q (q (q (w 0x29c422384750522 0x6e41a8808d14c6 0x8a44f485c30b72 0x266c4e58a2f03ca) (w 0xa44b18965139a 0xdd422c83dd0f66 0xf9c10182f7000a 0xe943be83f107e6)) (q (w 0x192c55d402985a2 0x8a665d8aee8167 0x9f605882fb062d 0x1652168c35d16ed) (w 0x7a21eec3171632 0x210c41282d71556 0xa840b28abf0fca 0x1cac13f81c50a2e))) (q (q (w 0x29443c087831966 0x2bc432c8b5d16a2 0x235c6098b27189a 0x1b3c4928923124e) (w 0x272a22cc6fb0c86 0x367c4cd472f9afe 0x1e52419c7e90fef 0x21d222cc6fb08b2)) (q (w 0x368a41dc64905f2 0x77c55a4853876a 0x192417c88189103 0x22fe65f86589163) (w 0x23a49ac50b08f1 0x247c60049458316 0x242c2f5491f8f36 0xc524a3c5a31b9a))))) (q (q (q (q (w 0x1fac32d89658ebe 0x32fc62449b591ae 0x235447a49bd8c8a 0x1be432c89cd9802) (w 0x7944da49d98c8a 0x3372528c3af0676 0x2ad61c983950576 0x2aee15381c904b1)) (q (w 0xe5a577c1850c71 0xf9258cc3930516 0x2d6e1c983970516 0x19625e4c28d0729) (w 0x15c43204c0b91ae 0x325e22e84a69823 0x17aa65fc57109a9 0x149c0344d038282))) (q (q (w 0x34463c583c90796 0x1a268dcc5b0f1e 0x2aa268ec3d707b2 0x135a69bc49b093a) (w 0x314c3354d398d0a 0x1bc269dc5af18a7 0xc926a1c06500c6 0x35561b28d4f81a2)) (q (w 0x6fa5f8c1e717e1 0x150c2f54d598316 0x35860cd86249abb 0x2ada6b2c7d91221) (w 0x35d623b8d7388de 0x34fe33580df1a7d 0xc626bfc8a30c49 0x245c3c141018202)))) (q (q (q (w 0x24c649883169b03 0x2bcc18c875d1471 0x1ef251cc1e508ea 0x46a6c1c6470c92) (w 0x164a6c2c0db0336 0x1e0458b88750ca6 0x9ac35a4653964e 0x82c1fe83369b0f)) (q (w 0x36363d5878e9b17 0x2fda6c7c2df0589 0x2fda6c9c16502c2 0x364c20c815f02b6) (w 0x10740ae841682b7 0x10761f9879882bf 0xee26cbc3c10721 0x238a1dcc7cb10ca))) (q (q (w 0x113c27248658336 0x2e563d48b9491c7 0x17741f381270725 0xed436b4d998f32) (w 0x366e38387e88daf 0x367e3d786850ef5 0x2ec26d1c60317f9 0x180c18b87eb122e)) (q (w 0x3ca6d2c3af0176 0xeb45fc4da9830e 0x36ae161840a97f3 0x30fa6d7c26b072d) (w 0x17e42ca4db38c06 0x17e43c24db98af6 0x370e1e383289b83 0xc526e3c2a1082d))))))) (q (q (q (q (q (q (w 0x371a6e4c1cb038a 0x5ec3cc4dc78556 0x373e2a586b29b97 0x1c4c3594dd38bca) (w 0x25044624dd589f6 0x2e007800d0016 0x2ef2006c3ef1581 0x3e3018da50ec2)) (q (w 0x191e23486470cb9 0x2bca4a0c7030f2d 0x28e60f28a390ebe 0x110c21f874b0f69) (w 0x375e5c38d669b4b 0xc726ecc4590039 0x200a6edc3b7016e 0xfa40c14803892e))) (q (q (w 0x125c6684183825e 0xeac0f3831c87d3 0x11d458f8a389bbb 0x2c7e39a863c9473) (w 0x1e0a6efc18d01d9 0x2bd26f0c6db0762 0x1a1c3bd43a18742 0x378e05d8a3895eb)) (q (w 0xd3c19b4de58af2 0x77c17c83189bcf 0x1f1414187e09bd3 0x1d7c17d8d930cb6) (w 0x37a42378319063a 0x364e2bc859703ca 0x34aa6f5c1dd156d 0x240c6f54ded8f56)))) (q (q (q (w 0x11bc440490395e2 0xfbc3ce4deb88ee 0x37b60058dec9bdf 0x7d26f8c76711f5) (w 0x37ce192832906c6 0x11126facdf11189 0xa241374df782da 0x37ee0b5814a9bf3)) (q (w 0x4726fec51f09fd 0x16f40154dff8b7a 0x380e29384829c03 0x2e84019c7db0065) (w 0x69c6f48ddd020a 0x2c5624e058176 0x2ac60058ab0958b 0x1a2561c00b1585))) (q (q (w 0x2c56f40698016 0x2e8e0058ba295bf 0x2d121e9c00b07a5 0x2c6714b458016) (w 0x1bb600586ec99c7 0xfa020c00b0081 0x2c03d403f8016 0xf6005803c80f7)) (q (w 0x268203bc00b00ed 0x2c4b549a18016 0x1e6005807892d7 0x2cea67cc00b19f1) (w 0x2c6af4b3b8016 0x34ae0058d2a9abf 0x2002203c00b080d 0x2c68e48018016))))) (q (q (q (q (w 0x8a600582289a3b 0x346a688c00b1a21 0x11344db400b8016 0x26de1698ac0889b) (w 0x189268dc1710055 0x188a703c1a50c0a 0x22d22acc5590c02 0x269400980150022)) (q (w 0x139c44a88148c03 0x381c4518bf6912b 0x35742f348a3817a 0x9c0128660916b) (w 0x15c43d98640934b 0x4400a88fa9abb 0x2b024d8c9b10026 0x188c312855102ba))) (q (q (w 0x1b645ee415d8aaa 0x15c42da86368aa3 0x1fac4b2865c8aab 0xf643c7496591ae) (w 0xf2c5a24bdd9562 0x3412704c78f0f16 0x17842ed817f02b2 0x4cc17e88749c17)) (q (w 0x2a9c40a87c5050a 0x55415787e30fda 0x1e6429a817f0132 0x383643985db0962) (w 0x24a26a3c5871a8d 0x13c2684e0f9092 0xd940274e118b96 0x2e0c5bc4e1386c6)))) (q (q (q (w 0x161469f4b7991ba 0x16c4385875d0b06 0x23745c18b790b56 0xf0c1e280689a7f) (w 0x1ae270bc3231c2b 0x2a844994e1984da 0x386e35f86a29267 0x2ac270ec3c70721)) (q (w 0xd1c1924e1f87aa 0x388e41582009c43 0x325c26b4e2580e2 0x1d7c18c4e2789aa) (w 0x3442d14e298cba 0x48c05380f29c57 0x1f1c1804e2d824a 0x345e2c08d168603))) (q (q (w 0x38be17b833f18e1 0xc72718c1490bd5 0x15e46214e338732 0x38de2fc87809c6b) (w 0x2eb2552c6c11549 0x226c2af4e398d9e 0x30ae615855e9c77 0x196a71ec6d90f01)) (q (w 0x5241ca4e3f8d8a 0x390e0cf86249c83 0xca2722c4fd0bc9 0xe7c3c14e4781ae) (w 0x2e0c5898b389c93 0x392e06f85ac9673 0x29465558a51122d 0x393624b8d3f1109)))))) (q (q (q (q (q (w 0x164a4dbc2cd136d 0x1e12238c60b08e2 0x39461d98e4f8c1a 0x394e3cc81810b59) (w 0x2a9a72ac0170295 0x1b743c54e57855a 0x1be46778c009cb3 0x375e6eb892499df)) (q (w 0xc8a72dc1d103e9 0x2f3432d839903b2 0x3a72ec6c50c8a 0x7e40eb400f867a) (w 0x39863ed80209cbf 0x121a731c3ef0f31 0x30cc3cb4e6588ba 0x333e66785929ccf))) (q (q (w 0x3242734c35d1a9d 0xaae38687970556 0x802735c875115d 0x71432d4e6d9592) (w 0x180c71c46498c92 0x107c15182d89cdf 0x2d46624e718832 0x3444744047808e)) (q (w 0x333a662c3610b7a 0x1ad2667cb1711aa 0x2d2c2674e7384da 0x39d61e387929697) (w 0x1e0a73bc1d303e9 0xd841934e79874a 0x39f61d289309cf7 0x1e6273fc0170055)))) (q (q (q (w 0x2ff2740c5b11606 0x6845e14e83962e 0x12cc5bc88849787 0x4c6af4b79892e) (w 0x2d365ea8b4c9abf 0x377a742c0c50159 0x5447f4ddf8156 0x3a1e5ea80130022)) (q (w 0x4c008801510d1 0x14ec26b4e8997aa 0x74c6fc453b89a6 0x75615c81d49bf3) (w 0x24d213bc2770d39 0xd3c6c542b9889e 0x24d63258bea8d3b 0x386a4cec54b1339))) (q (q (w 0xc0c1014beb8c8a 0x34de01c8d368407 0xa26c5c0251bd5 0x20438f40298436) (w 0x5a4034471d8e3a 0x1b245f8471f97aa 0x260634b898097e3 0x27626f5c40f1319)) (q (w 0x86c02a49d98d7e 0xa6181802880ab 0x357a70dcccd0f01 0x3a2e1608d5f97aa) (w 0x91a746c04d0489 0x148c2434e8f809a 0x129c748c4d309aa 0x5400888ee9d27))))) (q (q (q (q (w 0x16aa74acbd50026 0x20dc5db4e979a6e 0x15e424b84750ab6 0x3a660b883e4906f) (w 0x179274dcd27184d 0x147417a4e9d87be 0xb1c11f45398a72 0x12ca74fc1d903f6)) (q (w 0x17e453a4ea19112 0x38e2666cccd14d2 0x3c4f14e398c86 0x3e5098a7f149e) (w 0x20065ea80111001 0x2902751c0ab0295 0x7944f84ea58d9e 0x3aa66b287809d4f))) (q (q (w 0x190c30186cf0af2 0x293c5268a531492 0x3ab624b8c6c9d57 0x170431b4eaf88ea) (w 0x19144be4eb18ae2 0xabc29a8ba892fb 0x21c43cc87950bb6 0x2e3c5f745359626)) (q (w 0x31b2759ce491753 0x3ade24b8eb58e06 0x3ae63cc81810b65 0x1e7a75dcc2f1769) (w 0x90a75ec8751246 0x180c5d64ebf8412 0x2e3c7244ec18c8a 0x338c3ab4e498f36)))) (q (q (q (w 0x3b0e5ea8631036e 0x2822762c28705d9 0xdb44744ec7800a 0x2f5411c804e9d93) (w 0x153c35e897e9d97 0x30aa4bfc7590ea6 0x11dc0b0849d0db6 0x16ac3c087850c46)) (q (w 0x2c9c4678bfd17ee 0x248c49488a5170e 0x180c5668579124a 0x1af42a787509d9b) (w 0x3b4602684ce9d9f 0x179a769c6890eb5 0x1a247464ed5831e 0x3b663818a149daf))) (q (q (w 0x3b5276dc1410729 0x1d1c31c4ed5832e 0x6347514edd8c76 0x3b7e00c80ec9d47) (w 0x3b8600d84f904e1 0x2bd61b487af15e9 0x3b8e56c89271839 0x3b965ea87a51a55)) (q (w 0x2f765ea8bdd0f15 0x242773c2bb04dd 0x2f540098011002a 0x14de16985368123) (w 0x1ae435982bd04dd 0x4400a8df49dd3 0x30546484eeb97aa 0x16d42414eed8f3a)))))))))) (q (q (w 0x3392777c5a30b4e 0x545834ce5832e 0x1ccc58f4b0797aa 0x2f5455886b4963f) (w 0x3bce3018bb49de3 0xd76066835d0649 0x2c2270acbd51c29 0x9f2584cbd5002a)) (q (w 0xa540fb4ef5867a 0x38fe3228e3e9def 0x2b1277cc2830771 0x2f545584ac597aa) (w 0x2b0e5ea8ac29563 0x12a034cbd500d1 0x2f54027404b97aa 0x9f))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,123157383282747),(4,15089733908562725355524),(5,77380587629354282248609936),(6,12961514582984054673821333534338498564),(7,6896588785366569477943561485598805),(8,927837191354343568),(9,927837191689978000),(10,927848737300267152),(14,1080970574069645424),(15,106663500726277),(16,145140366901257),(20,1116927346164015145),(21,810733705035423890),(22,12080996517),(23,116561655931074),(24,106663500726279),(25,215509111209993),(29,131954281685163),(30,106663500767378),(31,106663836401810),(32,109414427410578),(35,14124386225482306836784080913900290052),(36,12396644407632502292552),(37,13423018121),(39,11275534473),(40,106663500726289),(41,126457663258823),(42,1080962870575276073),(45,120410282172570),(47,15089778950057228369924),(48,1342130966160039973),(52,13691617436),(56,14942214005766452543494),(57,128657827389637),(58,1004404981955256466),(59,106663500832914),(60,106664373272722),(61,113812473921682),(65,1139516821147672730),(68,1947341606001797778061369744162820),(70,13423149193),(71,864779649745649816),(72,927843789497942074),(73,1067476271016558792),(75,22951403539),(79,1270064574820999191),(89,1612350796187099174),(95,10182836931263069331474),(96,10182981046451145187346),(106,1080978823360118984),(107,954848893111279762),(108,954862087519248530),(113,1252017190694215698),(118,86871620378770),(119,100065759912082),(120,122607761555607),(121,100066162565266),(128,138665304511909035328179175432),(129,14056689230934203318292),(169,93090424327064095132295193),(173,102770500966292360578662429),(174,3925101312243605753475342567640764150993436676),(175,11806208975238511067165),(187,22951829571),(188,14698496159),(193,130869577573471436820176918),(212,10625612834976808796184),(213,10625756967207516225564),(221,1080969475564863656),(222,1008894837821505688),(223,1008911880453079196),(224,1008911880453062808),(234,102266125508775),(237,25569378366),(240,210563389628466),(241,15680214383551335211049),(244,10773132750418941878306),(249,98967523492005),(250,94569275629730),(251,98967590576290),(252,98967590600869),(256,1324083581899038754),(257,131952670105653),(265,1035923583082487970),(266,1035927981128999074),(267,1035927981531660455),(268,1035927981531652258),(271,927840490963058740),(272,1053954476615459010),(273,139104395993276),(274,2064508),(276,64382827035359721331007632),(295,16712073328),(314,77380144857966262831554733),(315,1342132618984276011),(318,11363464596172608577555),(322,1769969080590188548),(335,1342104578082299938),(341,210030746722351),(348,1459212463790161989),(356,810733705035440277),(357,96717644530288698228908057),(359,3407982),(360,869297544567750809),(363,11215908654132681343016),(364,11216124826914795126824),(365,11216124835161333678124),(374,864788446912544936),(375,1080961229026328744),(376,1121502422638174372),(377,1080969475564880040),(378,1080987069898670284),(384,163425616528745694349412581380),(430,869298094323507353),(440,74961259993875254596665493),(444,22951927878),(464,4612100382032457539620),(476,1541621604640814286542195166150660),(489,1139522868864327824),(494,227806659927713056307292815380),(495,14228742341),(500,188023401308233),(506,193137991266184144307630505990),(514,105565935583414),(515,1153060607727722640),(520,12986944727637276745789),(526,25636069407),(550,22951796803),(552,2629694),(556,8389533799),(557,126034132625999394608021571),(565,31057935743269785079670584613980085083178251894788),(568,12544348966810664149065),(572,11953868503918762827842),(577,112163609419970),(578,126457260597442),(579,116561924366530),(580,116561924391109),(583,13577312605487772573765),(586,56631426146377),(591,1531270607449530393),(595,126457663250626),(596,1139547610761666747),(597,873790697559441448),(600,1558296054712672282),(608,72846562344929316084162736),(629,932357836096700611),(646,1558295504352813082),(649,193520556679200),(664,96717644530287598717304857),(666,68623667174746010257258095112324513798),(667,1657386792661819437),(668,131956429430987),(669,8560262141533687939208),(680,1603350193397932105),(681,68010047216058077268836488),(682,9445818456959444754633),(684,1585329197751640141),(686,9187383865151929393302),(687,12396716465226540220488),(688,12396716473473078771788),(697,1008921229322191048),(698,1153058407294771353),(699,1612347497383510054),(702,2892123),(703,1531274456545533971),(711,881506398395621404264207106084),(717,1531292599292960773),(768,927837191354384408),(780,15034212570),(781,123160269275311),(803,195717969240100),(804,195720317820963),(808,4612122918174146912309),(809,15385147558010427162674),(818,9445818456959042035872),(822,11806353092076055732249),(846,869295345141883030),(848,139104865886401),(869,209463475404832),(870,77378373754336014710841499),(874,139104865886272),(875,1711436585461260333),(885,138554573168874),(886,8781708629464334024848),(896,210014304690223),(903,1333096279584350225),(910,131957436268774),(911,112161730027669),(915,15532428756830967447572),(919,17),(945,237501088940082),(973,210014103412795),(990,14351864145614343290884),(991,3984938119419493122068),(992,14499438098204019703812),(993,118780098034396914232901636),(994,14647012050793696116740),(995,14794586003383372529668),(996,14942159955973048942596),(997,14794631044877875544068),(998,15089787958356128956422),(999,229254751617060),(1000,2941038),(1001,187473309761572),(1002,58830784970802),(1003,3547457),(1004,227055728476210),(1006,14315015698961427202052),(1007,3416427),(1008,14610163604140780027908),(1009,14794640053176776130566),(1010,14942204997467551956996),(1011,15827585656013958889494),(1012,14351918195407746891782),(1013,3449141),(1014,14610172612439680614406),(1015,14646976031894496624658),(1016,127243058445614023782727747),(1017,72844901930781155104465056),(1018,16711991398),(1019,7),(1020,3252501),(1022,3350805),(1023,3186967),(1024,113261375897751),(1025,12101528029849228484633),(1029,3449113),(1030,8228234256256012091538),(1031,3186971),(1032,1711436585461309493),(1035,233103042428978),(1036,231453774987314),(1037,1947341606001797778061369811271684),(1041,3252517),(1044,3252519),(1048,3449129),(1049,1751943139087859728),(1050,3186987),(1051,508963389251952713),(1053,229253677752355),(1055,235302065684530),(1059,3514711),(1060,3514715),(1062,3416373),(1063,1067482319001313434),(1065,208915598319661),(1066,3547445),(1070,3383611),(1071,3416379),(1073,12765583798204147130397),(1074,5940414595020385378357),(1075,5),(1076,1035934577795940454),(1079,14130498728526183071776),(1080,3383643),(1081,3416411),(1082,229254751731762),(1084,3219781),(1085,3252549),(1087,1477237307995660356),(1088,1541626553982344917482255098626052),(1089,23623114769),(1092,3449161),(1093,3514697),(1095,3187019),(1096,3219787),(1098,10441334570166161858626),(1105,3579082728198977789981),(1106,3449173),(1108,208919893876828),(1109,1932097572630560800),(1110,188572754477088),(1112,231452701007907),(1114,14698537114),(1115,873797294629208116),(1116,900826588974825544),(1118,1053948976305422442),(1119,486442641329258546),(1122,136352462291090),(1126,3023201),(1127,3514721),(1128,1008912980031717472),(1130,3416421),(1131,3449189),(1132,1612350795918622793),(1134,3383655),(1136,24092983358),(1137,12175256455500821782597),(1139,3383659),(1140,65289410679062857581273236),(1142,3481963),(1143,1135013769598091388),(1144,16912932988),(1148,9445818464106941358256),(1149,106664843034770),(1150,94903075195733588503314458),(1151,873803891698974784),(1152,954869784503271508),(1153,484580037162635844347011856612615077806084),(1154,130857655943341),(1155,1058466322244468931),(1156,1387144423317872681),(1157,8670956121723435049160),(1158,828761848514101396),(1159,959367887847751827),(1161,1715924790516776992),(1162,11363757331797856657449),(1167,4169459615995359879209),(1168,1121498024120844312),(1174,923340188796805266),(1175,1720568578212331599),(1176,37782916629923850497703956),(1177,8781713157804047007941),(1178,196819762864198),(1180,1153060609472340074),(1181,1855518784564404265),(1182,1071986469458288813),(1184,210013902397502),(1186,1004408280825692312),(1187,71032472549158379721228440),(1188,96718234826099056934559785),(1190,819747501359243321),(1192,13624737989),(1194,8744621485983115149468),(1196,122607761547410),(1198,65289853509026811628535944),(1200,116559507513384),(1202,15532464787827211018276),(1204,122605748281490),(1205,1008928925097934994),(1206,1080995317645312223),(1207,1612349146650714147),(1208,131957099831405),(1209,16913473660),(1210,195720318378052),(1212,107603031895715890569510980),(1214,195721459228740),(1215,633898146676441593120836821084),(1216,1603407919570575428),(1218,109411956125732189210689610),(1220,210022828949686),(1222,210019607330998),(1224,196819762864166),(1226,126458804101314),(1228,122609439637699),(1230,1058468521871622306),(1232,8892402629445491589264),(1234,23891640325),(1236,123875410563966681466545386598760192196612),(1237,1878054926186668085),(1238,96718677692073663306997785),(1240,113261912899742),(1242,15532644931812305838116),(1243,18776927656597554358921924727409786884),(1246,4169446090902021226537),(1248,1080990366486618164),(1252,210022426263665),(1254,13171484235866900537385),(1260,508965586328887337),(1273,136902084124858),(1308,25692699261632521009700884),(1320,563009331411722281),(1340,13134590733973505613865),(1358,972894630655205529),(1359,65288746528717261354745992),(1360,1071986469458452675),(1361,3121509),(1362,37783101309053563436679236),(1363,14462598659850004201478),(1364,1582191371073917402547305542893572),(1365,1711436585125814325),(1366,1711436585461358645),(1367,869299194237984922),(1368,139104127639708),(1369,195724143591522),(1370,8744810636617775857818),(1371,1541626551262151142884897198227460),(1372,115708633757849303062952939926953771712516),(1373,1342104577746755623),(1374,1541621601013594069809542570573828),(1375,14499483139698522718212),(1376,1582216129875072045039775274549252),(1377,1071985916615409820),(1378,1139541013624758459),(1379,3137877),(1380,10883876259756947587076),(1381,1896066026362380313),(1382,56631023542345),(1383,3481957),(1384,8781650092566125297735),(1385,122060489056403),(1386,986391685037809818),(1387,1531305793096949842),(1388,3481959),(1389,140754468577483),(1390,130306826412186),(1391,1067464723593920656),(1392,1630363545428901930),(1393,4612181473215237333045),(1394,1630371791967707210),(1395,1630365194897940522),(1396,1071985917487964323),(1397,2711877),(1398,14124629654013445671652665942165471236),(1399,8302034751047790223515),(1400,195720318345252),(1401,1603335349118509092),(1402,1121528812863496361),(1403,196819762864207),(1404,1153060608667033781),(1405,1582216135013560243774555336785924),(1406,188023401234511),(1407,188023401308239),(1408,9445854489604351598745),(1409,3137879),(1410,3514709),(1411,7600842277073078861864),(1412,1117005968963780754),(1413,195719982514212),(1414,229255087161380),(1415,13208364209366475857993),(1416,1711436584387829820),(1417,3383679),(1418,2924853),(1419,3416405),(1420,104466155413658),(1421,227806659927695040259314450457),(1422,3984960641266122113097),(1423,8892407134146174632096),(1424,3615944689499939045396),(1425,27716862014),(1426,3137845),(1427,3416445),(1428,118761551667395),(1429,1711436584052072507),(1430,1531270607113986073),(1431,22817710085),(1432,1724940787072729136),(1433,1139515171880214682),(1434,77380144655278989221634208),(1435,3383358),(1436,27716632655),(1437,72846562340409221231902864),(1438,35738087759913),(1439,118761551667401),(1440,1612350796187099209),(1441,230905831235613),(1442,1139543212781961360),(1443,1607825203843858440),(1444,25636249679),(1445,7261637491075828389910521844654178),(1446,113262516822174),(1447,3137889),(1448,196820165517350),(1449,196819494158374),(1450,196819964190790),(1451,196820165517382),(1452,3121493),(1453,76169411041232688092774554),(1454,23891599365),(1455,1139516820946329764),(1456,29621818896386251586568212),(1457,37782326334113491792052260),(1458,3137893),(1459,25636429903),(1460,140754468479157),(1461,1711436584387567645),(1462,1603418372716699653),(1463,6912909317),(1464,2924654),(1465,94905288805022433649508378),(1466,3129535),(1467,869297544769216676),(1468,495452589228892228),(1469,208915598811196),(1470,1612349146651181129),(1471,1612349146919657545),(1472,2941285),(1473,3383639),(1474,414377900465766420),(1475,3449175),(1476,56630352404550),(1477,5503500350),(1478,56630352355390),(1479,3137917),(1480,210564866211932),(1481,9445818463007429755055),(1482,76473450290568017609162921),(1483,3129583),(1484,1139516820946329748),(1485,77379554490082916455153817),(1486,68010047216050380687458440),(1487,9445818460806728736944),(1488,534980374957140320869804416960873074049028),(1489,139104395731088),(1490,136355617038435),(1491,57491281263333675548262985215131041796),(1492,25569009723),(1493,196271215050844),(1494,563009333626634308),(1495,93090424349585941761245209),(1496,1711436584052072501),(1497,1715922041267961876),(1498,208915598762076),(1499,188023401234505),(1500,117570471166459236979884036),(1501,3984938119419493163028),(1502,12544200348022960726041),(1503,1531274456545533977),(1504,11363460092572981239833),(1505,16118471665027722502496899308154044420),(1506,1603343596932317252),(1507,195720653922372),(1508,1067456478330593434),(1509,139104932995308),(1510,208915598762044),(1511,195720251088973),(1512,16980082797),(1513,1711436585126076501),(1514,145),(1515,139104396083425),(1516,1711436585058926652),(1517,14351940706808008589316),(1518,140754468823221),(1519,77378373745326066475860128),(1520,131403384914083),(1521,13577312604388260913200),(1522,1612476690469806153),(1523,25636511851),(1524,196271215042620),(1525,1630365194897940554),(1526,210563725279268),(1527,25636118587),(1528,195720250826797),(1529,23958790251),(1530,1585320400517324825),(1531,186923151433748),(1532,93090424349583742737989661),(1533,1612420071593664610),(1534,186923151433796),(1535,1531274456545771593),(1536,13577312605488510672937),(1537,136355146244207),(1538,1585320401322909721),(1539,7584178244),(1540,1603338096756564009),(1541,231454446207044),(1542,11363464596172608708628),(1543,53881573261362),(1544,9445818456959042003104),(1545,3449191),(1546,3137895),(1547,1585329197751697481),(1548,195728975347780),(1549,3440750),(1550,25636511847),(1551,1603340847884443689),(1552,118761551200325),(1553,11363577187812560371741),(1554,1558330689396105298),(1555,1612350796187099206),(1556,1008928922883293336),(1557,2271830445472209030954462866440196),(1558,563003285909766176),(1559,3121262),(1560,68726859595868),(1561,210564866080828),(1562,72544257098552911486075054),(1563,62129588412489),(1564,15975150614599996686372),(1565,2892119),(1566,14020381282763132608604),(1567,1711436584052023349),(1568,495452590436925510),(1569,495452590436925513),(1570,62129319854153),(1571,15385354707098933878834),(1572,1603343596931948585),(1573,196819964190793),(1574,3481969),(1575,62129319755838),(1576,62129319854130),(1577,1544791303614152742),(1578,12101573072443377524806),(1579,58337681405927365620793497),(1580,129758144053359),(1581,77380587629354282248519824),(1582,2809966),(1583,1116998264529788969),(1584,195724143591527),(1585,3615976216347537866788),(1586,11363464597822077575204),(1587,193132549882357634578994298886),(1588,210014305083454),(1589,9335137999112042094736),(1590,495455339551440964),(1591,128656686538949),(1592,32644797429120939409686569),(1593,279256166205636634),(1594,15705358435),(1595,102266795630643),(1596,7084401006900703273116),(1597,3615976216347537907748),(1598,1703910586891928834940339568640004),(1599,12986944727637813682245),(1600,128655075287149),(1601,923343489412317364),(1602,12988048112295902568480),(1603,131957302050973),(1604,105565330595899),(1605,1720480622986510395),(1606,22951903239),(1607,855785096551391255),(1608,196819964190758),(1609,72846562326919315621159088),(1610,119860995194963),(1611,126457663250629),(1612,104466155257899),(1613,7969898771128894758983),(1614,1736788),(1615,1630397080936497259),(1616,557140121141952939102823506070),(1617,123156108107928),(1618,77378373754335464955224224),(1619,1058450378654703779),(1620,25636462695),(1621,1603343596932210761),(1622,210564866211900),(1623,8560118009301033082917),(1624,1711436585126076507),(1625,202317723713553),(1626,855787295844130979),(1627,8560262138230790037575),(1628,60755311598650549368701076),(1629,959372835851509917),(1630,116560313409685),(1631,72846340934460285912662152),(1632,1153060608667033787),(1633,1058450378654703791),(1634,7859218298442515480729),(1635,3121495),(1636,77379480572492335677833375),(1637,633898146602654643770208157857),(1638,1008926177526521949),(1639,1878060424416108612),(1640,22951977030),(1641,11363613216609780801565),(1642,187473309876274),(1643,1062978718233223341),(1644,1711436584051974173),(1645,1711436584387518493),(1646,1067481766225600674),(1647,1071986469458534605),(1648,1058450378654703789),(1649,1085497818096042128),(1650,122608164495519),(1651,71938096872088344611627174),(1652,70125667467947571359850649),(1653,1062978720179642575),(1654,9445818460807802511536),(1655,4169450608246349348905),(1656,140754468479163),(1657,65289410679062857581273238),(1658,96717644530288698296016921),(1659,8633891473697612832933),(1660,8781708629464333967504),(1661,8560293671679284551816),(1662,1117015867520950365),(1663,3615944689499939160084),(1664,22951976982),(1665,120410080764061),(1666,1582171564033141253508066162376710),(1667,1117012560865632341),(1668,1715922041670615114),(1669,1531274456545771597),(1670,17181941869),(1671,1531277205324841037),(1672,9445872484759595606160),(1673,16711893082),(1674,1474612),(1675,53882177175602),(1676,3137857),(1677,851279295821291666),(1678,1139522868595826832),(1679,16711942240),(1680,210563054059570),(1681,16711483432),(1682,3578961118364319522841),(1683,197368914526258),(1684,16711843924),(1685,1153060608599924880),(1686,16711581748),(1687,235851754471504),(1688,10441154401987918348292),(1689,12212086874558538317828),(1690,4605253625684767295239061072528333671166427140),(1691,255037108223340089959562477572),(1692,75264524574546076341141640),(1693,3800470677032324612118),(1694,1585320401255899209),(1695,1022569604872308015416953847812),(1696,1878054926790713394),(1697,138554371817629),(1698,13577312604388932198473),(1699,14647124667723489001476),(1700,1531277205727518793),(1701,14351949740946371952644),(1702,118780540864369113610452996),(1703,959370087072440473),(1704,1603340845535633449),(1705,62129588052009),(1706,1121513417821560985),(1707,1657386792662081613),(1708,1008928924963709084),(1709,1376296),(1710,8892344072204908503200),(1711,113261375971486),(1712,193524851810396),(1713,231453775011890),(1714,209463542431794),(1715,22951927830),(1716,1071986469458256035),(1717,136902151184408),(1718,1035933474995691584),(1719,16711680064),(1720,94908868180439524536967218),(1721,14124589089193633536458116562071633924),(1722,1724175665335251888982071854546948),(1723,16712024170),(1724,136350716567589),(1725,1785946),(1726,16644915299),(1727,187473242849312),(1728,230905831325756),(1729,1751954682080706564),(1730,6789090951241090211863),(1731,1071986469458370735),(1732,3121214),(1733,210470662604424519479910858758),(1734,139103321989308),(1735,71938207566063035659657382),(1736,1835104),(1737,3969995480534465426223052429172059877222170628),(1738,1585320401322893343),(1739,1139516821349032106),(1740,115465181766875633651769426),(1741,117572131616617501670113286),(1742,22951452691),(1743,9187564034978299257016),(1744,2039910),(1745,1531292599292960836),(1746,5111781308807900498647422900568224),(1747,136354877792363),(1748,100066363891858),(1749,1076465876877099166),(1750,196271215050812),(1751,1058450378587496602),(1752,15384863813639971684378),(1753,14020088499304699224117),(1754,208915598368813),(1755,520014602124711450491054257581354672766980),(1756,1531292598890307604),(1757,1603350193733214249),(1758,14462598669197799194630),(1759,114859537981652103437107245),(1760,1711436583985127484),(1761,1139513522209980564),(1762,2031847),(1763,11806208974138999431207),(1764,11363464596172608692259),(1765,25635856415),(1766,98966449619093),(1767,1062978719642673354),(1768,12101392913613734617113),(1769,1062978719374237898),(1770,1085497268340744399),(1771,25703391254),(1772,8855310942778535420007),(1773,93091900048575592447320089),(1774,11363487114170745593876),(1775,10403119255),(1776,208915598417965),(1777,25692699261632521009700889),(1778,3136275286093304504345),(1779,7121298996997744017558),(1780,1387139475112747028),(1781,210019204644929),(1782,1139539913442074768),(1783,210014103412767),(1784,136902218104978),(1785,9187325324954648723604),(1786,13020446866),(1787,77378373754336014173970581),(1788,102266259726501),(1789,851282594758877330),(1790,981897982089142466),(1791,64382716206256697879199880),(1792,65592084932391524614971538),(1793,130305551278274),(1794,254446342055318571359233390206430778010831556865736708),(1795,1585320400853147677),(1796,1153060609002528912),(1797,470965917450381615364382445435432260993030),(1798,4650225343795194767512392835635963335654031364),(1799,3137883),(1800,38552155674843836081417338737705287824),(1801,1121498024188706953),(1802,112162871140533),(1803,7527113856371033145488),(1804,1062978718233223331),(1805,14020507397294648033377),(1806,1139515171880214698),(1807,9335119983614289748112),(1808,869298094457921684),(1809,1819479540909793314),(1810,193132550251360076095715147782),(1811,70126184012814281074090120),(1812,107605761446326966176481300),(1813,118761551470745),(1814,65288783480752204265234568),(1815,32644797429122588677054489),(1816,120410080764051),(1817,11364045560524539461652),(1818,495452590436950089),(1819,1711436585126027349),(1820,563012082741248068),(1821,14462751801482010001480),(1822,208915598639181),(1823,195721459228708),(1824,986391685037899923),(1825,1585320401322631193),(1826,129207516225731),(1827,64080005230588764028600466),(1828,563010433809129531),(1829,188021991530521),(1830,814595678383044593676158287876),(1831,1711436583582269469),(1832,1711436583582310429),(1833,210029672808479),(1834,837759151493054619),(1835,118478825850720236066701318),(1836,140754468872427),(1837,94569275646117),(1838,14021128878653820608619),(1839,6641602579141110317219),(1840,215509111078921),(1841,25636118559),(1842,116561924382917),(1843,563010432735363132),(1844,959372836119945369),(1845,188572821504050),(1846,163421989308510949497330778116),(1847,4612194979067860787268),(1848,6491123774564741343056225133461536),(1849,1071986469458370723),(1850,139104060137653),(1851,94569476980901),(1852,1711436585125765173),(1853,815244452293714068),(1854,37782916625420250870333460),(1855,810737553594581141),(1856,4698128406),(1857,229254349103172),(1858,959351393294139539),(1859,927847088032825408),(1860,1035941175671111782),(1861,131405465313438),(1862,70125113957525223174881433),(1863,70125113957525223174865049),(1864,70125667485961969869537416),(1865,574473699432992604957456220296),(1866,1135020367473262716),(1867,6936839124881640629020149732737028),(1868,9298023808193998979221),(1869,34156102471269691221917746),(1870,122060489261253),(1871,8560118005444689322021),(1872,1896059428487610436),(1873,102265051635863),(1874,1080966173539803194),(1875,837761893560393765),(1876,4612172461069388365874),(1877,594280740356706586833512300594),(1878,495455339551465540),(1879,495455339551563849),(1880,9445854494552758141129),(1881,68726725025851),(1882,486447590540886084),(1883,486447590540910660),(1884,1720563079647379487),(1885,68726859587676),(1886,495449840583950386),(1887,70126220762165797121712264),(1888,4612172466017526259780),(1889,5192893617573520432040601749684385),(1890,864788446912536744),(1891,1008908583193346100),(1892,75263602169766953224446100),(1893,101716705083529),(1894,948299853156998844339015778308),(1895,9445818464106940571729),(1896,65289669010057028514947225),(1897,77380144848943669944123561),(1898,14698406047),(1899,72845197051658138817970329),(1900,1053941276301123636),(1901,986391685037899933),(1902,8892398120349648748704),(1903,107212988154007),(1904,7637866384454172639403),(1905,24093007975),(1906,139104932946113),(1907,860289794953273506),(1908,8707921659766498492578),(1909,113261375930526),(1910,60480052248614),(1911,1013427027838517396),(1912,1139541563380416668),(1913,1711436585058967637),(1914,11363487116369768685587),(1915,103915929772194),(1916,2210970833029067331860461986643972)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2466517,get4 s2466517 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2466517 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e8a56fcbd515bd 0x2f541e94ba397aa 0x2d165ea8b4487a7 0x338a635cbd518d5) (w 0x2f543764ce397aa 0x565ea80148ddb 0x4a008cbd50021 0x2f544d0401397aa)) (q (w 0x33e65ea8cf89343 0x34aa59dcbd51675 0x2f5462d4d2b97aa 0x101e5ea840698b7) (w 0x8a268ecbd51a39 0x2f54688422997aa 0x2e5ea800a9a23 0x38226f6cbd51bd9))) (q (q (w 0x2f547084e0997aa 0x385e5ea8e169c23 0x387a709cbd51c25 0x341c5424bd597aa) (w 0x1c4c38a80109a0f 0x3bee13083909c3f 0xca277ec7a71c11 0x2b021b8c32306e2)) (q (w 0xf240344eff89ba 0x1a2781c3cb1e03 0x532782c3bf077a 0x18ea783c395031e) (w 0x9a40094f098e92 0x3c2e02784ce84d3 0x1e2c786c6e71a39 0x7b41914f0f8f1e)))) (q (q (q (w 0x1c0c3e889909e23 0x2c5658a89149e27 0x251632089450c6d 0x1e6278ac3c919c1) (w 0x13d40344f17924a 0x3c662f385e50282 0x3c6e1e783cd00d1 0x303a6cdc7091b35)) (q (w 0xb843aa4f1d8af2 0x7d41954f1f8e2a 0x3c8e2dc85a29e43 0x139a792cb271961) (w 0x208c3f04f278896 0x1d4414982ec9047 0x3c341114f298eb2 0xad43ab4f0d8f16))) (q (q (w 0x3cb606a86409e57 0x472797c3f70725 0x1062798c355011a 0x13f43594f33875e) (w 0x3cde16f823c9e6b 0xcda79cc62d0b3d 0x203c0994f3b8416 0x1afc4e64f3d8fba)) (q (w 0xf7c26849cd9892 0x26a609589a89e7f 0x2e6a7a0c1f10655 0x7b475f4b9b8ae2) (w 0x134428e84629d7f 0x338c4994f4388f6 0x31bc2f54f459342 0x19fc1224f47916a))))) (q (q (q (q (w 0xff42234f4985d6 0x3a6a7a6c2df1e97 0x1ecc3324e9b8c96 0x19403383e28ccb) (w 0x12cc445883e9e9f 0x22fa7a8c4970af2 0x3ca7a9c6bf0c8a 0x102a055c18d0156)) (q (w 0x385476d4f55857e 0x1ad436f8ce31db7 0x1a427a89a09eaf 0x59413d881a9eb3) (w 0x1ca43c187810aae 0x1ec584427b8e56 0x3d6e1e580688aaf 0x7ac14d823103ad))) (q (q (w 0x3d7e78187929ebb 0x2282552c6031549 0x301c5374f61966e 0x301c54a4f6394da) (w 0x75a7b3ca991ecb 0x180c5424f698ce6 0x3d842bc85931ed7 0x39d454b8f651ec6)) (q (w 0xf9c3418f6903f2 0x2a0c76687989ecb 0x3da64e38a8b12be 0xc8c194836101ad) (w 0x75c103876a9edb 0x48422c800e9edf 0x1dac7b083f70666 0x3dbc11a81ed01b2)))) (q (q (q (w 0x3d8c00b83e71ed2 0x3d943c98f670d1e 0x17ac30a838f0716 0x1982007ce190bca) (w 0xf043dd423592e2 0x3a7b0c7930f16 0x19403384c5098e 0x119424383df005e)) (q (w 0x31a4549400f8036 0x8d4634c8d31626 0x75c0ec8a9b152e 0x8d634686950412) (w 0x1e647b1cb650cb1 0x3da654886451ecb 0x249c6268c030e55 0x300e14d82c70f32))) (q (q (w 0x31a60ec8c690cc1 0x235c3304c039806 0x3dbe3cc8661924a 0x3da44b883e71805) (w 0x1a47b383e712e2 0x119470c82350902 0x1e4c0a0838f07ce 0x3e00788b50716)) (q (w 0xf9c3398c6903ad 0x8d654d8971152e 0x119411a8f5d0d1d 0x50403484fb0f26) (w 0xe3c1c5800f09da 0x2a94542400f916a 0x8d654b8a9314e2 0x2040eb8331042d)))))) (q (q (q (q (q (w 0x28c44b88f6e8663 0x7640fc8e750ece 0xf9c2f5838f0662 0x2fcc32c43319c32) (w 0x19ce54c8a950d7e 0x19c340868b0661 0x119424383df005e 0x75a198c00f0036)) (q (w 0xe3c552c767042e 0x125c5304c038bd6 0x3b8c5a04c699516 0xaa7aeca95151e) (w 0x10bc1fb82f11c5a 0x1fc14d82f30852 0x19844e442f38102 0x1d9c5188a2d12e2))) (q (q (w 0x168c179c2f303b2 0x1a426284c70d16 0x179427684fb0906 0xe3c00d801708ca) (w 0x22d41c587930282 0x198600783310eca 0x2a2c5488c691d69 0xd8c1914eb592e2)) (q (w 0x3ad47b189c89ed3 0x2a6275acc7512e2 0x3c427aeca651eba 0x3ad47ae4f6386c6) (w 0x168c17980689d6b 0x1314263868b0902 0x19842a18e191d6a 0x5041c7801708ca)))) (q (q (q (w 0x1d9445a838b0f26 0x1d5a007c00f0662 0x2a4a179c2ed0f72 0x1972198c8d71302) (w 0x369c549466191ae 0x25045b289809b4f 0x2d965498a8d1536 0x19f4232879307ce)) (q (w 0x179427684fb0906 0x3c45a838b0036 0x10b421487569ebb 0x2a4c4be8a9a8853) (w 0x1e4c2328e1912fb 0xf9c3cc892511ae 0x22d41c58f5d0a86 0x28540f289fe9ebb))) (q (q (w 0x31d47b7c65d1302 0x3c5c7b9c8d71ee3 0x1a1c0408c029eeb 0x31d43304c038cf6) (w 0x7647bbcf170cc3 0x147c70c8c031ef3 0x3d74342867b0906 0x3c00d83e708ca)) (q (w 0x300e1ef85ea801f 0x1947aec14b0bd5 0xf7c00b801b090e 0x28da7bdc00f00fe) (w 0xd1c1914f7d8af2 0x1e4a7c0cf1b1eff 0x15e45374f8387a6 0x284c16589e29f0b))))) (q (q (q (q (w 0xb2e53f8a3d149e 0x284c50a8b411419 0x39e46a889f09683 0x2f1c54a4d5192e2) (w 0x3e1e17b8b72978f 0x2a627c4c9710cb1 0x168a5e3cf89178e 0x52c45a4f89898a)) (q (w 0x6c00b848300ca 0x25027c5c07f001e 0x145224f8d9626 0x285c7718b409f1f) (w 0x5a40a54b419426 0x34c0f780689f23 0x11645204f939f02 0x3e5e0028a3d1f2b))) (q (q (w 0x3e442d14f8f9f1e 0x131403f8017116a 0x3e0078f7b1f16 0x17a27aec0171eb9) (w 0x3d747bdc197031e 0x3e2e59b88d29ebb 0x3d727ccc7b30ead 0x6c24383df00ca)) (q (w 0x3e6e02a8a189ebb 0x3e7616182bb0d69 0x2a2c54489d9149d 0x11644a08a909f3f) (w 0x3e7e7cf89fc9f43 0x19744698b131f42 0x2a547c68a8e9f43 0x31d432e8fa111a6)))) (q (q (q (w 0x2a4c4ec8a549f43 0x1a043418a971406 0x10045174fa38cfa 0x2a627d2c1970026) (w 0x3e9e4b88a950d7e 0x1e6449288d7178d 0x397a7d4cc75178f 0x1a2c3428fa91cea)) (q (w 0x99c1fc8fa31f4a 0x17940cb8013169a 0xf7c01780671c32 0x6c1f38465090e) (w 0x75a72fcf5d001e 0x3e8e15f8f5d84ce 0x2a4c54d88d71c7d 0x3e961f38799124a))) (q (q (w 0x120c032814b1e8d 0x3eae03e801b002e 0x13142d18f911e8d 0x1f472f80171f56) (w 0x26b668c89ac9f57 0x3b540098f9d1f55 0x7647d24fab801e 0x3e8c7a3838b0f26)) (q (w 0x3eac0078ed50026 0x1d5c29184829f47 0x7bc14d4fa58d0a 0x1a4424080691f5b) (w 0x6c3b68fa51ec6 0x3dd45184faf8eca 0x3d964b88f649eeb 0x31d47ba8687178d))))))) (q (q (q (q (q (q (w 0x3e8c3b28faf178f 0xaec16183e708ca 0x1e4c0a08401056a 0x3b540098f470716) (w 0x3e747d5800f1cbe 0x3e0078ed50026 0x397e25d845d005d 0x3e8e032806707c1)) (q (w 0x12227d5c5230ead 0x24b27d7c4c30a46 0x3ec601784890032 0x1e0a7d9c459152d) (w 0x2f1454c497192e2 0x10ac3204fb5952a 0x19f43428b648857 0x1f47d883e708ca))) (q (q (w 0x2a6c2bc82349f6f 0xcb4090423594e2 0x23c0a58ea30152 0x1edc30e864102ce) (w 0x131c26285e51f5e 0x10141ef85eb1f62 0x27ce03e808113e6 0x10aa7dcc0a91f21)) (q (w 0x354450c442b885a 0x249449188d7164e 0x3ee41f3890d0f32 0x3ec434184651ece) (w 0x18742158b6500fa 0x2047d783e708ca 0x10ae03e8fb1098a 0x10ac6a8c6811f51)))) (q (q (q (w 0xf9c2328fb713e6 0x3c2f58fb10bca 0x1872215c07d07be 0x2a5a4f9c7570f4e) (w 0x249446b8a93178a 0x3ede63a8bc58f32 0xf9c23289f30ed2 0xad416180811f5e)) (q (w 0xf7c21585e5080a 0x27ce202876700fa 0x1e4a7ddc7a90ead 0x10943204fbd884e) (w 0x3f063d587911f7f 0x10ac4f98fbd0f15 0x2a6c7798a848857 0x248c5938a711526))) (q (q (w 0x28da4f9c6150f32 0x24b42434fbd800a 0x17ac496c0150022 0x3d9c4868f969f87) (w 0xd4c34286810d16 0x24b42f2861513e6 0x10246018fb11f72 0x3dec1f38465081a)) (q (w 0x108c3c84f9787be 0x1e42211c7a91f76 0x2902210c42d0842 0x1d743af8a3f1ea6) (w 0x10b61f38bc5000a 0xf9c21686831f6d 0x3d4e3d2878a885b 0x108c2108b99085a))))) (q (q (q (q (w 0x13147e085e50a96 0x300c7d88fb9125a 0x11942158f970812 0xf7c7bd8faf001e) (w 0x108e7c5897c8843 0x2d92215c94d14a9 0x1db4211442d8cfe 0x35f45e2497d8eae)) (q (w 0x24940ec8660978b 0x1a445e387991ed2 0x19864be8bc50eca 0x2f124bec67d1eed) (w 0xa6c0ec897d1aa2 0x1194330847b00d2 0x50403c87931f5e 0x10042f581490716))) (q (q (w 0xf9c16182bb056a 0x198621083df001e 0x27cc4bec0111611 0xf7c7bd83e71d3a) (w 0xfdc1788f7493e7 0x7d43b6875705da 0x5403385e50a96 0x1a1c33d802f0912)) (q (w 0x3ebc1f384650d0a 0x19844f983df1ef6 0x3ea25e2c00f0842 0x11944f98bc50eca) (w 0x1e4a330c66107ce 0xf7c33085eb0716 0x148c2b944218842 0xd8419246618986)))) (q (q (q (w 0x2f163818a8e93e7 0x145214bc7952a 0x109c192842d1807 0x19843ab84290eee) (w 0x1792214c3e708ca 0x2fba216c08118de 0x18b43ab4661935a 0x3ee42d149ad8c56)) (q (w 0x3dd64d68d519e8e 0xad421680810c3a 0x108476a84090586 0x3e5e040861c9eef) (w 0x3d9c3b48c751ec9 0x16dc6a84f6588ca 0x10147bb8f649f53 0x25442f24f7787ce))) (q (q (w 0x3eee33d84229f6f 0x11947dd876716c9 0x3b546a84fbb87ce 0x35442ce84289aa3) (w 0x103404082c3056a 0x3ddc2108ed51f76 0x35463628eb68853 0x2a4c54d8a63151a)) (q (w 0x10a415a8f749d6f 0x3eec20682c3085a 0x284a214c4211daa 0xd1c6014ed99db2) (w 0x3d961f38f649eeb 0x108a753cea71411 0x10327bbc46507ce 0x3eee76a8f651f2e)))))) (q (q (q (q (q (w 0x3ea47e0c4650845 0x3d94206842d1f76 0x108476a83e70852 0x18b47cb84088853) (w 0x168c26289510bca 0x3d1c3c58fb9084e 0x108476a84290f26 0x31bc22f807a8813)) (q (w 0x10a63b38f76884f 0x10b63dc87570d19 0xa6c21187651ef1 0xad403c847f00d2) (w 0xf9c23284290816 0x1e4c0a0838f1daa 0x3c7a381490716 0x3ad2211c4210812))) (q (q (w 0x1a43b2876d04ea 0x152c29e847d08fe 0x10a6232861d12d6 0x26047448f8d11a5) (w 0x5474a88bd0eca 0xfe47e084290c2a 0x1e4c21385e50846 0x3d1c0a4838b0282)) (q (w 0x11942108ed50812 0x23f2204c00f07ce 0x305449a442185ee 0x2a344a084970847) (w 0x3742214ca9314c6 0xbdc1c148fd892e 0x2ff26e8ca431432 0x3e6c5014f6599aa)))) (q (q (q (w 0x80c50e4f779486 0x23f44f24f79940e 0x23f652f89ff1512 0x3e3600885431c61) (w 0x109e56984270bc9 0x1aca7cbcc151281 0xf7c7e14f9b8586 0x3ea44ce85e49f53)) (q (w 0x3e6e1ef8f7b1f36 0x3ea654d8fb31519 0x2fbc17b87271249 0x3ece5218a551432) (w 0x10227ddc7b11f7d 0x3ee47c44fbf9f3a 0x3f062f285e712a2 0x3ba2499c9330d65))) (q (q (w 0x25442f5814b00c6 0x1ec3b38b089f87 0x3b542068fc308fa 0x3efc00784091f36) (w 0x3ee47c489329f87 0x3f0c00888b50a96 0x10247cd8ed51f82 0x2312499cfbf001e)) (q (w 0x2a8403c4f9b8022 0x1a043904fc38586 0x1ec4628fc58d0a 0x1acc2a58015005e) (w 0x3dec71885e51f86 0x24cc204800f07be 0x1ec7e28b089f87 0x9944a886b500f2))))) (q (q (q (q (w 0x39145698f190bca 0x3b544998409001e 0x17ac1c786b89f8f 0x11647444fc992a2) (w 0x155c3428681003a 0x3f2423e807b11de 0x3efc7c68409001e 0x3f0c76a89331f8e)) (q (w 0xe2c02d8068801f 0x3c3c983c90796 0x3e9c5d6400f9266 0x2c145fe8a7080b7) (w 0x1ebc13a438b91b6 0x155e78d83248813 0x282a499c2c31e55 0x3e6a5d6c3a5073e))) (q (q (w 0xd2c1934f2b8026 0x3efe0eb80789f37 0x2a6a7e1c349064d 0xd2c06b4fc78f0a) (w 0x283a7e4c3290646 0x28627e5ca370406 0x17b27e6ca43187e 0x13ec3904fcf871e)) (q (w 0x3e7413286b50d72 0x3f4e0a488c49fa3 0xa6a7eac6890905 0x120a7ebc2bb056a) (w 0x18542a64fd98d0a 0x2a2c3818a909fb7 0x1bec37c8a889fbb 0x1fc6374fdd9fba)))) (q (q (q (w 0x52a7efc5e51f82 0x3f7c74e4fe18022 0x3f9617187569fc7 0x2d927f3c1e51435) (w 0x2d965218a5507d6 0x32044ba4fe988ca 0x130c31b4feb9456 0x36a40904fed898a)) (q (w 0x1a4a6d4c125121e 0x3ada7f7ca2f0ed2 0x3fbe2328fef0cfe 0x84c1798f75066d) (w 0x5c30e80810a96 0x19c03a8ea30322 0x121c1ef85eb00ca 0x34c03a8f469eeb))) (q (q (w 0x25a419b81d1064e 0x243e601890f12d6 0x290c5b283470009 0x243c7158c0292d3) (w 0x28bc2328f7512d2 0x1314261867d0d12 0x243e7f1800f1fde 0x3a8c7f0869d16c9)) (q (w 0x11943b486930bd6 0x28bc30a8c6f0c2e 0x3f8c487848300ca 0x26043818b70921f) (w 0x11945498a9b151a 0xcda487c90f0cfa 0x1a4c1a48fc3045e 0x2a4117ca2f0ed2)))))))) (q (q (q (q (q (q (q (w 0x2e8c03a8ea31906 0x120c2f580650f26 0x243c7f1800f12a2 0x2d960c88fb892d3) (w 0x14c25b8cf470b46 0x27a468ccbef1a32 0x4745218a8514aa 0x2e8c3c98d590732)) (q (w 0x20410983370672 0x5c0c88ea30c3a 0x121c03280750152 0x1dac5b883df0bd6) (w 0x19f434484c7001e 0x243c7f18969098a 0x281a487c90f17ae 0x35a403b496998ee))) (q (q (w 0x3f0438f80a91eeb 0x5c7744fc38bce 0x3fc62f580751fdf 0xf7c03280670bca) (w 0x1c443594ff3890e 0x17aa7fac9510d26 0x23127fbc5e516ca 0x34c06580691ad2)) (q (w 0x9bc06480789ff3 0x97c4be4ffb80d2 0x3ff635a82691ff6 0x3ff438a8e1f1611) (w 0x168c7fb84fb0902 0x243c7fa84c51fe6 0x185c7fc8c029c3f 0x1e6a7fecfc31ff3)))) (q (q (q (w 0x2a3452a8c91182a 0x7bc0eb81fb1486 0x2a403b8c031fff 0x12042f38fed0e3e) (w 0x34c7ff8068a003 0x185c60180cb12d6 0x1bd435887392002 0x168c7fb8e1f1ffa)) (q (w 0x19f42628ff30902 0x1a27fac90f1fea 0x4ee09d81451eea 0x19c28f8ff11f6d) (w 0x5167ea868900ca 0x2b27bac90f1fea 0x9a435a4ff1832a 0x3ff61d283869feb))) (q (q (w 0x51648781451c3d 0x4ec2f38ff90b45 0x131427a8fd507be 0x243c0a2817912a2) (w 0x1a47d680769c3f 0x3fe606980cb1e36 0x168a7ffc1b11ab9 0x1ac47ff8c031ff2)) (q (w 0x3f542628e1f0e7a 0x5e427a83df12a2 0x5167ba890f028a 0x31ba39ecdc50d1d) (w 0x2dc47ef490f8a8a 0x1cf60a2873c9c3f 0x1edc4a28355066d 0x3f843b5869d0416))))) (q (q (q (q (w 0x5e475182350c2a 0x131434185e50bd6 0xbc7d783df00ca 0x28b27bac465090e) (w 0x7c41914fd588b2 0x3fe66e2868c9fbf 0x1cf47ba8e1f098a 0x52a39ec145001e)) (q (w 0x3dd62f48639030a 0x1ae40bc82691dd1 0x33ac24383df00ce 0x168c3388fc2a003) (w 0x1a3c26290010902 0x400e39e81450d2a 0x19c44b58d6900d1 0x3ddc2d180cb01a6))) (q (q (w 0x131480084812006 0x1cf40a286950d1e 0x1c6c0c88fe0a007 0x3edc35985eb00ca) (w 0x1a0c67589510906 0x3f0c03e87209fc3 0x179427d85a31f82 0x4841b381be9f87)) (q (w 0x7ac0eb4dff9bfe 0x286c59689eaa00b 0x39e450c500794e6 0x3a240098dd8a013) (w 0x28b26ecc0111d2a 0x3ea2805ca290df6 0x51439e90031fc2 0x17947e083dea007)))) (q (q (q (w 0x97c7fd85a2a01b 0x3cac38d8ff50d6a 0x1a54262848104bf 0x18540a290011fc2) (w 0x1c6e39e9003201a 0x1cf635982bd0d71 0x1c6e0a2871b1f51 0x179c26284c315dd)) (q (w 0x400c38d86171f6e 0x3cae3018a7e8e37 0x28b27f0c6171ee9 0x11943b48a2b180e) (w 0x19a45464ffb828a 0x1e540fd89251826 0x1eec3b58de71fba 0x17ac7518c750f16))) (q (q (w 0x2dc424383df00ca 0x3fec346868f098a 0x1c6c7f18145001e 0x4741b9890c9ff7) (w 0x1da43d5863307b6 0x3a8c00b878b0f26 0x131426386830296 0x121c017806500ce)) (q (w 0x2dc4316878a86e7 0xf6c1a48f3a96e3 0x1e2c3c987ab0ed6 0x194033868f1d46) (w 0x2dc4243892d06e6 0x185463785eb1fee 0x5140078fe31ff6 0x18747e043738e36)))))) (q (q (q (q (q (w 0x24b61b98ceb2002 0x1eea053c0a70079 0x3fcc240878b1f06 0x1c6c0a2892d0d1a) (w 0x3fbc0a5492d86e6 0xf7c03280670bd6 0x97a0a5c373090e 0x168c7fb84f50c2a)) (q (w 0x24b47e0878b0c5a 0x97e38d814b06e6 0x3a2c11e83391f65 0xa2c12f868f1de2) (w 0x34742638291052a 0x5c427a895100d2 0x18542d180af1fee 0x3f046f683990c5a))) (q (q (w 0x24b40a587930f16 0x52e38d814506e6 0x1eec30b8aef0bcd 0xf4c26284c30f16) (w 0x31bc27a89510f26 0x5140a5807f02f2 0x208c0f441458e36 0x97e44189be8297)) (q (w 0x28a21b9c1711bed 0x28a238dca2110fe 0x1b32411ca21176e 0x156c38d46cd82d6) (w 0x96a38dca21144e 0x96e1c383830552 0x29a45088b2d13c1 0x3a2c7df87208553)))) (q (q (q (w 0x18542f243878d6a 0xa441f1487f89f6 0x2bbe1a48322925b 0x2dc67438bef0121) (w 0x373a6b6cd6d14a5 0x9a41c34dcf89f6 0xe1e27d8dd284d3 0x168a6e9c0cf1e45)) (q (w 0x402c3ca4df7819e 0x6540c685e89e77 0x28f41f58a4e831b 0x28ec3018a369f07) (w 0x80c50a4fb3948a 0x39e45094fbf947e 0x2a046d18a6c9fc7 0x192c71a4fef952a))) (q (q (w 0x2a4c5318a710e06 0x16e47154ff3951a 0x40063a684469ff7 0x35b65f78d6d0f29) (w 0x2eb45048bb11465 0x2ea459550038f0a 0xc8c1b280d69753 0x3cac547500b8652)) (q (w 0x2a643018a829e57 0x403e7958a6aa01b 0x27f452789091425 0x404e7fb8328a023) (w 0x30d639e83871869 0x31bc80ac07f1f71 0x287a80bcff71e8e 0x252651689ef1292))))) (q (q (q (q (w 0x1c7430a82c51bb1 0x5c35c8fe11eea 0x404c0fa81d303a2 0x19c0328fa30376) (w 0x1d27bac3df090e 0x3fdc2f5890d002e 0x1a2c1af87b11fda 0xf7c7d7800f1eea)) (q (w 0x1a14262848700ca 0x51401786810d16 0x16c6448fb29eeb 0x1ae463a8a311f42) (w 0x404c0ec81f503a6 0x16e0338fa30ece 0x3faa737c6431cdd 0x28c43c1891711ae))) (q (q (w 0x3e861cc8c351f4e 0xd7c7d08ff70649 0x11941ef805b0ece 0x1a2c34284871eea) (w 0x16e0a2802f0d02 0x1a147bac7671ef1 0x16c0a2802f0d16 0x3de63b6894480b7)) (q (w 0x168c0698e2b0986 0x130e0a2805b0b6e 0x1ec4220828f0645 0x1a4261835f1e36) (w 0x16dc2d1800f01a6 0x3dd402d8481028a 0x3fda261c1450d16 0x168c2618f7592a2)))) (q (q (q (w 0x130e0a2805b0b6e 0x168c26186851ee9 0x130e0a2805b0b6e 0x3f0c4b5896d1ad1) (w 0x34c03480cb0986 0x16c24084c50b46 0x131402d85a3202e 0x51434584c31f1e)) (q (w 0x1ec03b8dd88987 0x3fdc2d1407b80f2 0x3e3e4a887731eeb 0x130e0a2805b0986) (w 0x3e3a30dc0810c35 0x51402d84c30d0a 0x130e0c680ec80b7 0x16e0a2876500b5))) (q (q (w 0x16c7c7c76d0f15 0x1cf4390405b828a 0xb4472341458d66 0x3d7400942d18776) (w 0x391c1028dd89c8f 0x51c30b85e89ebb 0x1c747ed8f5c9f43 0x1a3c03d8e1903da)) (q (w 0x39d472f8faf1c62 0x3d7602d83df1f42 0x28ba7e1ce191189 0x23140098e47041e) (w 0x3e8471885e50c2a 0x2a3a7f0c05b07be 0x1e545498703179a 0x234c5678b131232))))))) (q (q (q (q (q (q (w 0x74c1c883990cba 0x404e63a81d903ea 0x3d743448fc31fc2 0x3c1ef8e3108ca) (w 0x19c02d8e75005e 0x386411a4f5d890e 0x38c42328fc3918a 0x3d7402d8e7507be)) (q (w 0x29c47b58a9a9fc3 0xbca1c5c65d0716 0x3dae03f807d0e46 0x4066009820f1c8d) (w 0x391c5f082b30ead 0x152c74e501b8026 0x1ee480d808105e6 0xb4473a8e191ed6))) (q (q (w 0x386403380652026 0x11947188487118a 0x2fa44c04e9d9cea 0x3f843448e9c97d3) (w 0xbc00783df1eba 0x1aca74ec05b1f5e 0xb127aec3df0ce2 0x4c10882670ce2)) (q (w 0x744ec88fe9ed7 0x18547b584ab117a 0x11940dd87b71fda 0xb423dbc6830cfa) (w 0xeec1c88e3103a6 0xb4403c827085a3 0x3d743db83bb0722 0x3c1ef8e311f42)))) (q (q (q (w 0x19c032805b1cea 0x3f0c0178e9d090e 0x39d42328e9d0cfa 0xbc02d83df1c62) (w 0x237c593897085a3 0x7ec10786691462 0x6ec7ee8f9f058a 0x99c1c883990776)) (q (w 0x31d438e8fdb1bb2 0x39d47d0807b1c32 0x39bc46841bb9c62 0x2404434801d11de) (w 0xe440e9900a841f 0x23fe37b8c008f6f 0x2a3c54c8a9514ae 0x246447a8971140a))) (q (q (w 0x3e9c32c8acf11aa 0x1edc1cc83bb18ea 0x1a040dd820f1c32 0x19c16886850d16) (w 0xbc7d78e5f00ca 0x38c473a8465090e 0x6ee02d800f07be 0x83e19481170645)) (q (w 0x1a41c8826100f5 0x1a3424082d19c2a 0x2312243c0cb01a6 0x3854034839104c2) (w 0x34c4ecc4810f6f 0x8f254ac5a30196 0x8141708391063e 0x397e0f6801304ce))))) (q (q (q (q (w 0x3edc0bc8615118a 0x2a544a886930096 0x168c0658e2b090e 0x22f4603801c890f) (w 0x1a41c8826504c2 0x34c23284811c2a 0x391a54ac5a30196 0x185446281ed0412)) (q (w 0x254434a8fb702f2 0x121c2d180cb152a 0x3c02d81bb1cea 0x1d2c17189448413) (w 0x231430a8f6b0026 0x120c7db81790a46 0x121c104867d12a2 0x38ac02d8e75001e))) (q (q (w 0x6ec2d180cb01a6 0x121e4ec868c8413 0x10b41188337145d 0x8c634983bb063e) (w 0x1fcc191823b0859 0x397c2a584c30462 0x5e4291848703da 0x328c240804b0d26)) (q (w 0x1edc28f85e50bd6 0x168c06980cb0412 0x6ec0078e751c56 0x168c06588c500b6) (w 0x8ba104cdc50376 0x38c40078ffb0986 0x131402d859d12a2 0x173a117c1bb0412)))) (q (q (q (w 0x2312118c6931cf6 0x8c6349823103da 0x1a52216c3bb1cd1 0x7b473d448785e6) (w 0x1874040842d090e 0x5e473a85cf0ce2 0x148c1178231118a 0x120c7db8e3100ce)) (q (w 0x824262859d12a2 0xb42104c05b0376 0x3de2117c4810d0a 0x4c13383910776) (w 0x7d417889448463 0x8c403d86870f5a 0x5e403385230c2a 0x8bc4a884831f6e))) (q (q (w 0x3c7fd805b1cea 0x16dc2d180cb01a6 0x8243b281bb0412 0x32c069822e8463) (w 0x3e9465282ec845f 0xb46343876d0eea 0x27944ff8e4d11f9 0x264c52f8a8912b6)) (q (w 0x152c1684487938a 0x19c0bc861d0102 0x3ad40698c290906 0x8bc7db89511c32) (w 0x8c4715800f0b46 0x119402d81bb1cea 0x8bc7db896b0412 0x16c1048e75001e)))))) (q (q (q (q (q (w 0x6ec2d180cb0462 0x8243b982090eca 0x82613683968377 0x29ba117c7df0d49) (w 0x8cc1624231a01a 0x130e7f38a0485a3 0x317c38189651835 0x1a04017467183ca)) (q (w 0x297c6228a90805f 0x391c10880128cfb 0x2f9c37c8b308423 0x1ede71888c48d2b) (w 0xe5a47ec3c90f25 0x50403449d9828e 0x2a562f285e70a3e 0x16c21380730f6d))) (q (q (w 0x2a4c5f48a9a9663 0x32961cc84651853 0x9841c883c91f51 0x3f743ca4e4d952a) (w 0x2444737cb131cbf 0x120430a82349cf7 0x98413380690026 0x39ec4b883990722)) (q (w 0x406274ec4651ece 0x4c3b5820505a2 0x1a3c1c68f610c2a 0x17ac0a08e9d0e3a) (w 0x1a34726807302f2 0x3c02d8dc51662 0x3d762bc87d485a3 0x50474e82d10f25)))) (q (q (q (w 0x393403985eb02f2 0x1a3402d8b31001e 0x1c0c57142d19b8a 0x2a4c54d8a55151a) (w 0xe441e483bd1432 0x179454a84d904c2 0x16c59881bb001e 0xe646144ae39b8a)) (q (w 0x2a147798a709853 0x130c19889171526 0x1a430a84810716 0x32d40f982611c8e) (w 0x11943498ca50722 0x37145988c75001e 0x1cc2f5814102f2 0x7ce0dd805b15c6))) (q (q (w 0x11940f986891d6d 0x2a320f9c2d11b8a 0x28645498a030ce2 0x1e4c23283990782) (w 0x7cc02d8dc50376 0xe2e10282c48663 0xfb41f78e251e25 0x2a4c52a8a8d0852)) (q (w 0x4c295899b1396 0xe3439c874b0716 0x1a243c98ba31a22 0x5e40f983310436) (w 0x3c57180730bd6 0x371459881c300b6 0x2f8400941f385a2 0x2b4c14a88c519f2))))) (q (q (q (q (w 0x179427d800f0722 0x3c6413285e7028e 0x1ae2168c1f300b6 0x3e32198c5eb071a) (w 0x1a40b888c51fe2 0x8241cb826504d6 0xe4a1c5c3310bc6 0x3c3db84298bc6)) (q (w 0x3d62338c2d100b6 0x329c33847b7972e 0x19c60f9805b001e 0x19c4198851f0715) (w 0x7cc02d800f05a2 0x19c03287b683e7 0x2c2c4698b131fb2 0x11940dd88b703ca))) (q (q (w 0x1a1c255867b10d2 0x16c34289511c62 0x3c02d8ca703e6 0x38c43b2807a85a3) (w 0x16c65381f30852 0x2542168c2d1001e 0x338478c438b9f8a 0x16c007879305a2)) (q (w 0x168c0b88b5a85a3 0xf7c4a88f05098a 0x16c0dd851f0bc6 0xb4402d8331001e) (w 0x1ad2214c1f31f1e 0xe2e27d80790716 0x16c1c5821104d1 0xa5428f8fd909f6)))) (q (q (q (w 0x179c78c8147071a 0xb442148ad30bca 0x37c2108c1f300b6 0x1c0c51542699c62) (w 0x24941c5c79505a3 0x1d9c5188a291ee6 0x10a623286870cf6 0x246447a8d4504f5)) (q (w 0x2b3c46a88b90b16 0x1ec4bc8681005e 0x23bc00e86f90d82 0x174445e801f00a2) (w 0x760398e3108ca 0x3dbc4698b131391 0x19cc73d87810462 0x3ad463a868b0902))) (q (q (w 0x4c30a87651f4e 0xe44130826700d2 0x5e42328429003a 0x7603985eb0282) (w 0x742138efb1529 0x16c0dd800f0f26 0x9a200ec21103e6 0x1ebc80d402f80e6)) (q (w 0x8c40408aa48463 0x19c29183e503f2 0x5e4343867b1fb2 0x1cc2f5838d0282) (w 0x6ec0f9801d005e 0x3ed2017c21100b6 0x248c46b8b2712e2 0x31d47ee8795124a))))))))) (q (q (q (q (q (q (q (q (w 0xe643b28465005e 0xbe0f9801d0422 0x2a447ee8ee316f9 0xba0ddca8914be) (w 0x2a92017c1f31f1e 0xa540408fb70d16 0x2a54637838d0eca 0xbc2f285e7084e)) (q (w 0x7cc02d8211003a 0xe1c39e8014803b 0x304c5be402f82f2 0xaf47d5806880b7) (w 0x152c3ab41f384ba 0x9741c842118a7a 0x9a614383908463 0xac41c8427b8422))) (q (q (w 0x7ce15881f2870f 0xe3600a82ed0421 0x2f12213c579176d 0xebc527442997d2) (w 0x12ae76c8703151e 0x29cc52c8d5114d5 0x234c47386a48bc7 0x2a344c086c50e06)) (q (w 0x31d42328a9b1526 0x19c600783910492 0x19c2339c20b0589 0xbc6e284651852) (w 0x25d2338c01d08be 0x1a065498a9717e6 0x50433888fd00d1 0x1b0600e845f0bd6)))) (q (q (q (w 0x1b0423d847f1fe5 0x1ede00e845f005e 0x21a63c9847f1e01 0x2a4c54b86bf0d01) (w 0x283c0f289f68d03 0x28646f289e8916f 0x10ac5318a711406 0x17243b480ab023a)) (q (w 0x3564046801901b2 0x1e4c77e81410782 0x21a473a87b70cfe 0x117c2f581410ce2) (w 0x3fe400e86c108f6 0x10ae00e86c108f6 0xbac21f834f145d 0xb8c00a45c98d26))) (q (q (w 0x19c63d98615088a 0xd1c4ba8b151431 0x2a4c5018a2f0d8a 0x172433f8a431536) (w 0x28ba2e4cda50672 0x17243448c03068e 0x3fa22e4c6711b4a 0x1d40b385c91b8a)) (q (w 0xbc2f580191bf6 0x74215845f02f2 0x1a022e4c465001e 0x117c01785c908ca) (w 0x37ec3c945c9803a 0x10ac2e485eb02f2 0x10ae00e845f0032 0x17922e4cf090c71))))) (q (q (q (q (w 0x10ae00e845f0856 0x8543a6873b19cd 0x11fc3b3864100d2 0x19ec343801b0b6e) (w 0x1dcc32046718f5a 0x543d686711f5e 0x17ac0a086170c2a 0x3c141c8467188be)) (q (w 0x28c47b98c1a8d83 0x1bd4360808f1ff6 0x1a416e825d0eae 0x1eb4232847f0ece) (w 0x22947b990068f6f 0x1d5c37a8795124a 0x1eb417181b905e2 0x22f61f2839090d3))) (q (q (w 0x165c4508b831045 0x24340578a230af2 0x23c45e876706ca 0x122403381f510d2) (w 0x119433886310f6e 0x19ec34386850036 0x5040f9800f0e7a 0x10ac3d6845f0bd6)) (q (w 0x7430b8615002a 0x178e2f18a6c83e7 0x17aa338c5b71ee9 0x185c34286711f62) (w 0x7421581f308be 0x7ce21587ad0f16 0x3c1417487750881 0x10a2338c0690f5e)))) (q (q (q (w 0x24943ca8a2b0956 0x9ea214ca311ee6 0x18742148e150eda 0x1194338867b0d0e) (w 0x5e401781f3001e 0x11fc034842b0ece 0x7422f85eb0282 0x1c0c7798a7e801f)) (q (w 0x3dbc46d8b051fde 0x245c49287950bc6 0xbc44b98c751ee6 0x122403381f508ca) (w 0xbc00786870036 0x19ec342801d08be 0xe3213dc1f30856 0x1a1c30e80810eda))) (q (q (w 0x117c0bc81f304f6 0x3c2448067003a 0x10ac5e5842b0d0a 0x1d63668074801f) (w 0x7ce24480651019 0x117c017800f1c3d 0x7cc2158773003a 0x3c21586850032)) (q (w 0x2792007c01d08be 0x27fc50a8a6d1bca 0xac422041f394be 0x3f54518427b8722) (w 0xeec1af827a871b 0x3e9c63a865884f7 0x119472f892511ae 0x180c51144298eca)))))) (q (q (q (q (q (w 0x10a421544ab944e 0x7422f800f005e 0x185430b8014801f 0x178e63a8c0a8853) (w 0x38aa338c5b70b91 0x3c2f2467b8b7e 0x7422f842b1f1e 0xba4782829a801f)) (q (w 0x10ae2b48fda803b 0x18ea366ce152015 0x28623b6c7730eda 0x28623b9ca55075e) (w 0x1dd65468a031812 0x1ede00a81470bd9 0x203654689351525 0xf92411c149155d))) (q (q (w 0x9d40344869852a 0xe5415d8270917b 0x1c0c62048db8726 0x169c06885ce91df) (w 0x1c546c3490d8b3e 0x18f4264863a92e3 0x169c700859e8993 0x504278806892f3)) (q (w 0x1e5a4e4c5e70bca 0x65c4be4a159722 0x3e345694a919f3a 0x29643018a5a952b) (w 0x2b8e6638bb0954b 0x2edc58ac5791445 0x2e465528a649663 0x2f162f586af0729)))) (q (q (q (w 0x3c147974be19e0a 0x300e1f38c8e97e7 0x12d425b85110ac1 0xe9417b83809813) (w 0x1e5c1248c589837 0x218643089250702 0x30a63e6889f1811 0x199a62cc0d30b4d)) (q (w 0x39c01e4c8f8c9a 0x2a762de8a9c994b 0x179a663c8ed124d 0x32c2d34ce18c2e) (w 0x28f43818a3e99cf 0x35160f28e3e9a23 0x11e26a8c3f70721 0x361e2268d5990fa))) (q (q (w 0x23e0c28167011d 0x169c3c980af1c65 0xc665dc83189bcb 0x39725cdc1b91735) (w 0x238a5dcc8d5164e 0x9fc0b285331a66 0x26045e68ae50a2e 0x249446b8ebb1c7e)) (q (w 0x1e5449187df164e 0x34ce3d38f0c9303 0x37ee23b86d90cb1 0x39da006ce510019) (w 0x30640074e018512 0x16d42cf4c1988ca 0x38963038e3c9c3f 0x14a2719c3b71c9d))))) (q (q (q (q (w 0x1e9c72c4e3d89ea 0xe401b866a9c9b 0x397636f8e3c9c9f 0x132273bc26500d1) (w 0x9d273dc069036e 0x15c43d98e7b0dc2 0x3a7628d865884eb 0x3ad60ff870d1921)) (q (w 0x397636f800f1cb9 0xe4c1c881411ced 0x22f275bce151cef 0xac435b4ef399c6) (w 0x330a77dc2f30eae 0x22642af4cc39e0a 0x3c265b58afa9e03 0x3c365b38afb0f31))) (q (q (w 0x3d6a7b3cd1d0f25 0x14a27adce771e2a 0x145432c4f6b8ada 0x1fa444c855f08ee) (w 0x3dbe31286231b96 0x3dae36e84f51ed5 0x39da583c011160d 0x4ec7c84f7387ce)) (q (w 0x179c7228ce70b4e 0x339e24085288277 0x1b7c27a8f798ada 0x3e3e7828e769f1b) (w 0x3e2662c80d31f11 0x3eb25f0c14117c1 0x51c584426384c6 0x13ec1368971072a)))) (q (q (q (w 0x2b4c72285e5118a 0x2a8c6f04b099c2a 0x2a8c5e94f919b76 0x3e7e36c8dfb1f3b) (w 0x2a427d0ce191fa5 0x397475b8b090c2a 0x6843134a918ae2 0x25f2584caa70abe)) (q (w 0x28bc7d2c4030802 0x2afc44f8b090a56 0x233c75a8e5100be 0x248c4948c13164e) (w 0x258c1f38799124a 0x3eae30189cb1336 0x30f277dc7b91df5 0x25f44918147164e))) (q (q (w 0x1bd438987150f2a 0x19c27a856d1df6 0x180c7cf8fab1d6e 0x12b43928a91150a) (w 0x2a6c52a8f910c86 0x126c3f84a919406 0xbfc17e87c508de 0x30f6321857910ea)) (q (w 0x13a4299870b0ccd 0x17c3f08897187a 0x2494491860d1826 0x3acc5f78ba90db2) (w 0x29547c88a911486 0x272c4cd89630ba2 0x1a5c54d86431406 0x2f7c5174a9194e2))))))) (q (q (q (q (q (q (w 0x1c544be81b1187b 0x39ec13a82e90e26 0x15c472e8f1b0f66 0x25f438a8fe484eb) (w 0x1ecc13a86170c2a 0xfec4be42758ae2 0x3bee6ea8e7b87f2 0x51c1358dd50029)) (q (w 0x2abc1c884f51f42 0x3e861dd8efb1d6e 0x3e766dd86db1f39 0x246c46b88cf1edd) (w 0x1e643868f09122e 0x272c4cd89630f2a 0x190c5428f9f0c06 0x12b43928ecd16ce))) (q (q (w 0x2a147ce89cb12c6 0x2a4413a8fa11486 0x2a34501869314e2 0x361c32c42759536) (w 0x1894289877f00be 0xd040d384190766 0x162c4e58963095a 0x387c5428a9d13d2)) (q (w 0x2a4477d8a549523 0x2e1c46787d71b76 0x2494494892b11ae 0x190c75b83e70f32) (w 0x84c19b4a919f1a 0x6f40c38f9300fa 0xd1c65d8da5064a 0x3c6c3cc83e7145e)))) (q (q (q (w 0x27a4542866114aa 0x2fd26c3ca031536 0x199a5facaa70abe 0x2fd26d2c70b093a) (w 0x2fd602f8abf113e 0x3ad45b58da51c4a 0x304c59388cf1b76 0x2494491892911ae)) (q (w 0x2a145488a431b0e 0x3e3454e8e1f13d2 0x1a4c256872504ea 0x280c4e5899b12c6) (w 0x2a6c0078a8d0c86 0x2a461f6800c84eb 0x361e48b8a9d9e2e 0x182c6fd8aa31f8d))) (q (q (w 0x11bc17d8ab89df7 0x25944588819063a 0x2d9c6c34ab98fd6 0x3bec3218ab9124a) (w 0x272c4cd89630af2 0x3e445388a9b0c86 0x2ae652a877318be 0x28640f28a9b151a)) (q (w 0x3dcc3cc4efb9406 0x3dbe2b88e5d1e0a 0x1dd417d8e331ae5 0x235c4588819164e) (w 0x266c4b189251246 0x286454686431396 0x3dbc0148a429ae7 0x37ec6b94f6f8f32))))) (q (q (q (q (w 0x3dbc49288d71b76 0x2a6c3218a030af2 0x2a3477d8a711432 0x189a6b9c2750d26) (w 0x2a9c2af8efb9b96 0x17c55f870d113e 0x249466d8b670f2a 0x34da7b9c8cb122e)) (q (w 0x15fc45887990302 0x15e47668d670b56 0x22945c38c131d6a 0x180c7cf8f9d1ee6) (w 0x1c945388d73150a 0x266c4b18693095a 0x2a343218a031396 0x35ce13a8a191536))) (q (q (w 0x1ada7b9c00f1c3d 0x25f427d87131f9e 0x23127d0c4030802 0x179a79accf91e6a) (w 0x1c4c38a897d028e 0x3eae7d08ad31e6a 0x84435b828705e5 0x1ee427d87130ace)) (q (w 0xf940b885a685e7 0x65c0a38ce51632 0x3eac30d82f30c3a 0x2cf45178a431ee6) (w 0x28646b9800f14aa 0xbce34982751406 0x3c1473b83f7145d 0xbcc3498d731f1a)))) (q (q (q (w 0x2bc3f5831a8acf 0x16d47b785a1124a 0x290c00283a505ee 0x7946b982f30ace) (w 0x280c34982751432 0x203213aca9b001e 0x2a8c55542f38916 0x1e5460a880c8acf)) (q (w 0x1c0c4e589631302 0x9d46b9ca8d1526 0x3d6a13ac5d11536 0x3c7b58a2f1f42) (w 0x25f27b7c2750d26 0x3d6c0cb84011baa 0x3c7b58f6f145e 0x28627b7c69304ea))) (q (q (w 0x3dbc5218b3d1ece 0x3c7b58a0314aa 0x9d45d1869304ea 0x2c2644d8b089ed7) (w 0x381c3118abf0a5e 0x1f742c883189edf 0x2fc42378e071ede 0x28643ba81e518be)) (q (w 0x295477e8a851cea 0x266c4b184ad0e4a 0x29c45e78a031396 0x1dd63d48cc08633) (w 0x304c467880d0632 0x249449488d70fd6 0x3c4c3ca81ff03fa 0x1c0c13a8a030d26)))))) (q (q (q (q (q (w 0xc665468f6b1526 0x317c3ca8b251bc9 0x2e8c73a8a1903ca 0x9d40078a030632) (w 0x2a347b58a930e06 0x165c5fa80be8633 0xbfc3e2846f0932 0x1f846a587fb0faa)) (q (w 0x2a1470387dd0f96 0x2cf40f18a191a66 0x272c4cd89630e4a 0x233c49288a5124e) (w 0x29c438187951252 0x12b45388bcf0daa 0x3c4c0fe81ff1486 0x304c40688d71406))) (q (q (w 0x2a343818795124a 0xd0429841ff9526 0xe642de8a8513d2 0x1e4c2cf8a551c3e) (w 0x24ac3eb81ff1746 0x1c0c18c8a430f2a 0x3c13a8f6b1526 0x7fe5018a8d0d26)) (q (w 0x2a6a13ace151789 0x2f8450c81e51572 0x2a34501814104ea 0x12660bd86268633) (w 0x2f8460f856714a9 0x1b7c18c8f891432 0x280c546869319c6 0x35cc54d81ff0d7a)))) (q (q (q (w 0x30f218cca9b0ba2 0xe947174567879e 0x170c4f485671432 0x280c54681b71aba) (w 0x20365218eb314aa 0x226c3138b670abd 0x246c55f8b13119e 0x180c7cf8f9d1222)) (q (w 0x29c255cc64317a6 0x159c0cd8ab91f12 0x29544068a85000a 0x1c9467181511d66) (w 0x272c4b18693095a 0x1d0435e8a03151a 0x290c54d81ff0e8a 0x174454d8d730632))) (q (q (w 0x286468e878e8633 0x1e5449288d7183e 0x1b743738a930e06 0x7fc35e87410632) (w 0xa6a0ffca8d1406 0xf0c173826503e2 0xc6676d80688537 0x159e18c84f50d71)) (q (w 0x38623a0c1410bd9 0x5bc31e474589ea 0x28f45958a4e901b 0xd9c0dc84489573) (w 0x28ec61f8a10964b 0x118c5fd89a09657 0x1c547fa4bc589fa 0x2fd60f68f6c97c3))))) (q (q (q (q (w 0x2f866ea8be10025 0x3db25fdc8530fb9 0x14842f24c3d83e2 0x37961e18fde9983) (w 0x214a14dc6e10535 0x3972717cbf11546 0x3c6c2204e5d8ade 0x3b6e175835b0f66)) (q (w 0x3b6a7b5cdb51e11 0xc3c2cb4edb9cba 0x3dce0ef825a9edf 0x3479a882314a9) (w 0x1e6437a870d07ce 0x272c4cd89630f2a 0x208e5c38426801b 0x1af40068f89924a))) (q (q (w 0x2bcc6fd86590502 0x125423a88d5164e 0x363448a630c86 0x347d0c8af084d) (w 0x3654d868914c6 0x3c2452a8edb1509 0x258c3cc8bef07ce 0x36d47c489cb1336)) (q (w 0x125446a8b271bf6 0x190c521868914c6 0x298c0068fa114e2 0x3654d8a710d12) (w 0xbec3e2849108b5 0x223c6a584e910ea 0x38cc0ef87dd0fc2 0x2c9c5798dfb10a6)))) (q (q (q (w 0x223e23a864311aa 0x352e538842714c5 0x15a411e820b1abd 0x1a4779804b052a) (w 0x11040db81b10372 0x1a2472e87b3088e 0x352a76dc34f05d6 0x3450c888f115e)) (q (w 0x2a6c5388643092a 0x266c4e58a8d14c6 0x7fc34485d112c6 0x9d4007400d8d2e) (w 0xc64034838f18b2 0x6dc77942759d6e 0x1ecc78284450c6a 0xa6c13a438f85d6))) (q (q (w 0x25446818ce284eb 0x125c25b4c59801e 0x2f12042c08b010a 0x26b26a5c4fd1a06) (w 0x1a409d8ef385ce 0x167c2d380d319c6 0x28245f78a0a8277 0x36c0fd8de69e13)) (q (w 0x3bcc0344fa196a6 0x183c35e81511f56 0x2c9c2a88bb11556 0x2a6c2c585d111aa) (w 0x1b6c498460f8c42 0x3ec07c87611ce2 0x22bc6048bb70b62 0x2114307886d110e)))))))) (q (q (q (q (q (q (w 0x1f3403888c1113e 0x28bc19e83ef0fc6 0xe3c4f48a550ee6 0x1c341f3859f0b72) (w 0x1c943ca87990dea 0x12544e5899b0436 0x125c3108a9b0c86 0x1abc4d640f99432)) (q (w 0x8ec5698e310dda 0x33e42cf8337118a 0x16c406d8a2f1f4a 0x2df46a581fb0dea) (w 0x24945c38c1316a6 0x190c62c827501f2 0x3424b887f1cba 0x7fc3448a63151a))) (q (q (w 0x295476d8a2e81f3 0x1e645f786f507ce 0xf9c19b40fb8f2a 0x334c0ac833916e6) (w 0x1d8406d881b145e 0x2edc2d88a191f9a 0x7ec37a8db50276 0x30642a88b5316fa)) (q (w 0x2e1c6098b2710be 0x249449188d70fd6 0x125c07c8a4301f6 0x162c2e886211cba) (w 0x190c4e58963001a 0x1a245318a9b151a 0x13f468140f983fe 0x33e479a88c519c6)))) (q (q (q (w 0x3a142e7859e81f7 0x186c54a8c59032a 0xf9c07d814915a6 0x1a243ca87990dea) (w 0x3ee07c800d03fe 0x231454a861b15a5 0x1f143f481c302ea 0x336c42987e10fba)) (q (w 0x5dc50c870d0b0a 0x352c4868be5176e 0x304c5938c190aa2 0x249449188d7170e) (w 0x266c4b1800d01f6 0x2a3432184951396 0x7fc3448a631536 0x3daa07dc0f9150a))) (q (q (w 0x4ee46a8b270aa2 0x22bc46f8fa10b61 0xf9c09d8a55145e 0x266c4b1879917de) (w 0x125c32184951396 0x2a9c0be8f868477 0x24343868abf1432 0x2f942d88db516d6)) (q (w 0x217c09d8c190aa2 0x235c5c38c13164e 0x125c11d89251246 0x3e454280fb1486) (w 0x298c54d8643092a 0x258c4cd89cb151a 0x360ff8689001a 0x1c0c3ca89810845))))) (q (q (q (q (w 0x3e64a589b914be 0x17440068d731535 0x28ec17b8a10801b 0x290c5f786d481f7) (w 0x9d636e8f5e8477 0x9d471e87490f15 0x8ec13ac6dd001e 0xe3e17b8d628477)) (q (w 0x3d9c5ee87491c79 0x3a12211c6dd001e 0x35a446289e9014e 0x2a140348bc50cda) (w 0x1ce43d38171024e 0x1e2c2d383eb0842 0x2e8c3c98a551906 0x108c50c838f14e2))) (q (q (w 0x24ac609885f0fae 0x290c11d89251246 0x3c546864304ea 0x2492006c00d0dba) (w 0x298c63a8ca900b6 0x2a3438181ff0d12 0x8f2006c00d1526 0x35a02dc35b03e2)) (q (w 0x163c43a41ff802e 0x111211dc8d5109a 0x3c2a13acf0507f2 0x15321c7c62f0372) (w 0x1c5476144238e62 0x108c294454d85c6 0xbdc3ec442389da 0x183e15d83928b1f)))) (q (q (q (w 0x17ac2a18e7b0725 0x20345a246d58282 0x74c2b347318e86 0x1b7c3a2456783ea) (w 0x1d262de8e2a8e8b 0x1e4422481b31689 0x27406047918f52 0xd3c1fb8336901b)) (q (w 0x24c6635878a90ff 0x2606537845914e5 0xc924d6c56b0c6d 0x75a5b9c16d02de) (w 0x230c3084bc584da 0x81479b461180be 0x302622c8a829187 0x2aaa62ccfdf00d1))) (q (q (w 0x347d44d03964e 0x27cc0668ab09a97 0x15ac71e49f38f26 0x2f7468e87891ae7) (w 0x3340da88e89c57 0x1e4a71ec5c306c2 0x38ae558800f1c56 0x9b430a86171dd5)) (q (w 0x3d6c18c8f190576 0x28ba73dc06500c6 0xc62742c3d915de 0x37d2427c141109e) (w 0x213c0638ff709fa 0x1e4c3718ab10dca 0x2d7c0f68b9907a2 0xbcc26740c786b6)))))) (q (q (q (q (q (w 0x234c2b5852711ba 0x7640f8865b00d2 0x234a179ca8d0c86 0x190c0ec865b1cde) (w 0x39be35e8a8d16bf 0x7647424ec38646 0x1e6c49288d70cb6 0x39ec7b38a430d7a)) (q (w 0x2f743dd8e2b00ca 0x190c6a5868d0d1e 0x2a340068a970df6 0x18b46604e2b94aa) (w 0x7c411b82f300d2 0x2a4c35f868d0d1e 0x1e4c643878f152e 0x1a3c577800d1a96))) (q (q (w 0x3fdc1934237801a 0x1a8c0ec84d905e7 0x248c46b87df0cb6 0xf1c521879b124a) (w 0x2a3437d8643046e 0x352c54986bf14aa 0x2a5c7158a2f0692 0xbca11bc00d0d1e)) (q (w 0xf1c68e85211cde 0x8dc3dd878f0f16 0x1a3c7158a2f0692 0x3b0a11bc00d1a96) (w 0xf441ad8793018e 0x352c006868f046e 0xe6c17b8860818f 0x2ac43c9423787d6)))) (q (q (q (w 0x1bec60c8b4a85e7 0x2186394854f0c86 0xe525a5c7931a95 0x185430b897d04d6) (w 0x218260cc1411e32 0x249c46b8c13189a 0x290c3cd8861924a 0x1af455886e51832)) (q (w 0x1346a585c31696 0x2a3437d868d0d1e 0x1e3a60cc00d152e 0x29546a58c190f76) (w 0x358c4924c19801a 0xbdc737c79b1c57 0x387c7818a711486 0x1bec321800f1ae6))) (q (q (w 0x4941aa8a2e9cf7 0x39ec55881b502e2 0x39b273dc04d0b86 0xe0405281c9054e) (w 0x2d445ab84551ba2 0x248c609881910be 0xfac17b879b124a 0x28644cd89631486)) (q (w 0x1e2a153c6fb0c86 0x39ec3dd82a7158a 0x286452a8c190732 0x86c3468a8d152e) (w 0x31c6a5800d0d1e 0x3066103823c88ab 0x170c73dc8611951 0x3f74346868f009a))))) (q (q (q (w 0x115454986bf151a 0x39ea742c00d152e 0x3f74346868f009a 0x115454986bf151a) (w 0x362a73dc00d152e 0x233c17d8af11c0e 0x249449487d511ae 0x29c43408e5f0af2)) (q (w 0x3a145428e7b0b7a 0x286452a8a930d7e 0x266c4e58a8d152e 0x31c006868d08aa) (w 0x38b47a6880088ab 0x2e7426486150c2e 0x1343d581b90b86 0x26ac1674e7b86ce))) (q (q (w 0x15e47b08a431d0b 0x1bec2cf8ec394e2 0x3b0a76dca8d152e 0x1bec0078edb0b7a) (w 0x352c73d8a8d152e 0x39ee006868f0d1a 0x1bec02688610f29 0x34347868d152e)) (q (w 0x2a343218e7b0d7a 0x3b0e22a80c71432 0x290c0a08bf3145d 0x16f453885791d0a) (w 0x39ec3718ab11d86 0x28643468d4b08aa 0x2a5c37d8643018e 0x73dca8d001a))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,123157383282747),(4,15089733908562725355524),(5,9445872513348911407301),(6,1117025214377279707),(7,129758010237125),(8,113261375897747),(9,113261375938718),(10,113262785314974),(14,596758433086051435240213528740),(15,106663500726277),(16,145140366901257),(20,1116927346164015145),(21,810733705035423890),(22,12080996517),(23,1062978719374196931),(24,106663500726279),(25,215509111209993),(29,131954281685163),(30,106663500767378),(31,106663836401810),(32,109414427410578),(35,14124386225482306836784080913900290052),(36,12396644407632502292552),(37,13423018121),(39,11275534473),(40,106663500726289),(41,126457663258823),(42,1080962870575276073),(45,58337349310489194053025928),(47,15089778950057228369924),(48,1342130966160039973),(52,13691617436),(56,14942214005766452543494),(57,128657827389637),(58,633892704849857214972859474066),(59,106663500832914),(60,106664373272722),(61,9298240003517040574610),(65,1139516821147672730),(66,180326819766289),(68,1947341606001797778061369744162820),(70,13423149193),(71,105563922063512),(72,927843789497942074),(73,1067476271016558792),(75,22951403539),(79,1270064574820999191),(83,106663500767381),(85,12215083159),(89,1612350796187099174),(95,10182836931263069331474),(96,10182981046451145187346),(99,1117020816129351861),(106,1080978823360118984),(107,954848893111279762),(108,954862087519248530),(113,1252017190694215698),(118,86871620378770),(119,100065759912082),(120,122607761555607),(121,100066162565266),(124,70730646850518364977840200),(125,1008908583192756275),(128,138665304511909035328179175432),(129,14056689230934203318292),(157,567611759199475821469655023380911005679620),(162,8855500134100697202890),(165,1541591888941272553707278082113540),(169,93090424327064095132295193),(173,102770500966292360578662429),(174,3925101312243605753475342567640764150993436676),(175,11806208975238511067165),(187,22951829571),(188,14698496159),(193,130869577573471436820176918),(198,120410080534679),(212,10625612834976808796184),(213,10625756967207516225564),(221,8855491124150649307234),(222,1008894837821505688),(223,1008911880453079196),(224,1008911880453062808),(234,102266125508775),(237,25569378366),(240,210563389628466),(241,15680214383551335211049),(244,10773132750418941878306),(249,579420018833505913784975048760),(250,94569275629730),(251,98967590576290),(252,98967590600869),(255,954852741670437013),(256,1324083581899038754),(257,131952670105653),(260,1058450378587398298),(263,977384485380456601),(264,9445818463006825767088),(265,1035923583082487970),(266,1035927981128999074),(267,1035927981531660455),(268,1035927981531652258),(271,927840490963058740),(272,1053954476615459010),(273,139104395993276),(274,2064508),(276,7859231815839809732789),(279,15385080012813586153514),(280,855787295844196525),(282,76171477301774766407581764),(283,15496328000625061617717),(285,126034132639500296744484900),(295,16712073328),(301,6369414459848786694579663816376346),(303,23624155153),(305,71335294173754012357468323),(308,855787295844212909),(314,77378779596215884910551200),(315,1342132618984276011),(317,77380439803184168775884975),(318,11363464596172608577555),(322,1769969080590188548),(333,8892389092256921264297),(335,1342104578082299938),(339,614074481177497526529132298280),(340,102766959763450588979527748),(341,210030746722351),(348,1459212463790161989),(356,810733705035440277),(357,6490940593293536096501609198829630),(359,3407982),(360,128655075172455),(363,11215908654132681343016),(364,11216124826914795126824),(365,11216124835161333678124),(374,864788446912544936),(375,1080961229026328744),(376,1121502422638174372),(377,139103993036956),(378,1080987069898670284),(384,163425616528745694349412581380),(396,8080592741425252499626),(408,8707921669113421209787),(430,869298094323507353),(440,614082641869839596455638401188),(441,9445602264932790018197),(444,22951927878),(451,855787295844212911),(453,210022425870439),(454,138554572718183),(455,4564094344950706227889576185495713),(464,4612100382032457539620),(476,1541621604640814286542195166150660),(489,139101912703165),(494,227806659927713056307292815380),(495,14228742341),(500,188023401308233),(506,193137991266184144307630505990),(514,105565935583414),(515,140754468716763),(516,75264524673640661775818925),(520,12986944727637276745789),(526,25636069407),(528,11584848046354197815322),(529,4888637661641823158758130237096132),(531,188023401259081),(532,1013432526403297454),(533,72846562295390820097409222),(534,959372836052836505),(550,22951796803),(552,2629694),(554,9150634525731650535577),(556,8389533799),(557,126034132625999394608021571),(565,31057935743269785079670584613980085083178251894788),(568,12544348966810664149065),(572,11953868503918762827842),(577,112163609419970),(578,126457260597442),(579,70730646850542007766302788),(580,116561924391109),(583,13577312605487772573765),(586,56631426146377),(588,12986944727638283378719),(591,1531270607449530393),(595,126457663250626),(596,1139547610761666747),(597,1008922876978372701),(600,1558296054712672282),(608,72846562344929316084162736),(609,1135006073419169829),(612,9445782428162425692320),(629,932357836096700611),(646,1558295504352813082),(649,193520556679200),(664,96717644530287598717304857),(666,68623667174746010257258095112324513798),(667,1657386792661819437),(668,131956429430987),(669,8560262141533687939208),(678,633898146565729629324275212449),(680,1603350193397932105),(681,68010047216058077268836488),(682,9445818456959444754633),(683,918840439205175444),(684,1585329197751640141),(686,9187383865151929393302),(687,12396716465226540220488),(688,12396716473473078771788),(691,584378731015118026148848926885),(697,1008921229322191048),(698,1153058407294771353),(699,1612347497383510054),(702,2892123),(703,1531274456545533971),(711,1860040527677186101),(717,1531292599292960773),(740,8892380105951139266720),(753,1896144101419352132),(768,927837191354384408),(775,846779546028302490),(776,2515256503451195987853398637674500),(780,15034212570),(781,15034212527),(803,195717969240100),(804,195720317820963),(808,4612122918174146912309),(809,15385147558010427162674),(816,4612122903329330503705),(818,8892344072205176938656),(822,11806353092076055732249),(824,75264524651116617264701600),(825,71938096854073946102120617),(829,136903493329049),(830,8855491107651666632786),(832,136355549888580),(842,62129655603248),(846,869295345141883030),(848,139104865886401),(864,918840439607877802),(869,209463475404832),(870,616558220159672806966648078482),(874,74961629050358317176021149),(875,1711436585461260333),(885,138554573168874),(886,1071985916682657962),(896,210014304690223),(903,1333096279584350225),(909,99140403719589778628157508),(910,131957436268774),(911,112161730027669),(915,15532428756830967447572),(919,17),(920,633901773564603450791548403901),(926,129758144315567),(928,999919527357014173),(930,8892389109850718036131),(932,117111478722713),(945,237501088940082),(950,1121524415421202592),(953,1116998272784769085),(954,1139543212715155643),(968,76473450290566917829034137),(973,210014103412795),(987,67103463590368790980288686),(990,14351864145614343290884),(991,3984938119419493122068),(992,14499438098204019703812),(993,118780098034396914232901636),(994,14647012050793696116740),(995,14794586003383372529668),(996,14942159955973048942596),(997,14794631044877875544068),(998,15089787958356128956422),(999,229254751617060),(1000,2941038),(1001,187473309761572),(1002,58830784970802),(1003,3547457),(1004,227055728476210),(1006,14315015698961427202052),(1007,3416427),(1008,14610163604140780027908),(1009,14794640053176776130566),(1010,14942204997467551956996),(1011,15827585656013958889494),(1012,14351918195407746891782),(1013,3449141),(1014,14610172612439680614406),(1015,14646976031894496624658),(1016,127243058445614023782727747),(1017,72844901930781155104465056),(1018,16711991398),(1019,7),(1020,3252501),(1022,3350805),(1023,3186967),(1024,113261375897751),(1025,12101528029849228484633),(1029,3449113),(1030,10182981076687983411221),(1031,3186971),(1032,1711436585461309493),(1035,233103042428978),(1036,231453774987314),(1037,1947341606001797778061369811271684),(1041,231454110556233),(1044,3252519),(1048,3449129),(1049,1751943139087859728),(1050,3186987),(1051,508963389251952713),(1053,229253677752355),(1055,235302065684530),(1059,3514711),(1060,3514715),(1062,3416373),(1063,586854611093765351191451369629),(1065,208915598319661),(1066,3547445),(1070,3383611),(1071,3416379),(1072,63641516641923524871937962412073648231),(1073,12765583798204147130397),(1074,5940414595020385378357),(1075,5),(1076,9298023808193998921884),(1079,14130498728526183071776),(1080,3383643),(1081,3416411),(1082,229254751731762),(1084,3219781),(1085,3252549),(1087,7121285486198861906070),(1088,1541626553982344917482255098626052),(1089,23623114769),(1092,3449161),(1093,3514697),(1095,4649875532691455649436140008236137135124561924),(1096,3219787),(1098,10441334570166161858626),(1105,3579082728198977789981),(1106,3449173),(1108,208919893876828),(1109,1932097572630560800),(1110,188572754477088),(1112,231452701007907),(1114,14698537114),(1115,954862088324022309),(1116,900826588974825544),(1118,633898146676459625116834734236),(1119,486442641329258546),(1121,58337459986447837324140680),(1122,136352462291090),(1126,3023201),(1127,3514721),(1128,1008912980031717472),(1130,3416421),(1131,3449189),(1132,1612350795918622793),(1133,8633923006041897058458),(1134,3383655),(1136,24092983358),(1137,12175256455500821782597),(1139,3383659),(1140,65289410679062857581273236),(1142,3481963),(1143,481941791554814022),(1144,16912932988),(1148,9445818464106941358256),(1149,106664843034770),(1150,139104060137645),(1151,111225344855154132972478505),(1152,954869784503271508),(1153,484580037162635844347011856612615077806084),(1154,130857655943341),(1155,1058466322244468931),(1156,1387144423317872681),(1157,8670956121723435049160),(1158,9150593983987880329397),(1159,131407344656581),(1161,1715924790516776992),(1162,11363757331797856657449),(1167,4169459615995359879209),(1168,1121498024120844312),(1174,9298010295745849467036),(1175,1720568578212331599),(1176,1153060609002545301),(1177,9445818463005819003055),(1178,196819762864198),(1180,1153060609472340074),(1181,1855518784564404265),(1182,1071986469458288813),(1184,210013902397502),(1186,77379554463061318086918296),(1187,71032472549158379721228440),(1188,792354167776189725485709090869),(1190,819747501359243321),(1192,13624737989),(1194,8744621485983115149468),(1196,122607761547410),(1198,65289853509026811628535944),(1200,116559507513384),(1202,15532464787827211018276),(1204,102266796671027),(1205,1008928925097934994),(1206,1080995317645312223),(1207,1612349146650714147),(1208,1085497268340482223),(1209,16913473660),(1210,195720318378052),(1212,7859218306689590853778),(1214,136353267695774),(1215,633898146676441593120836821084),(1216,1135039061720621140),(1218,109411956125732189210689610),(1220,210022828949686),(1222,210019607330998),(1224,196819762864166),(1226,126458804101314),(1228,122609439637699),(1230,1058468521871622306),(1232,1085498367852232860),(1234,23891640325),(1236,15121510078609214046209153087049875460),(1237,1878054926186668085),(1238,9445746397715736666313),(1240,113261912899742),(1242,15532644931812305838116),(1243,18776927656597554358921924727409786884),(1246,4169446090902021226537),(1248,1080990366486618164),(1252,999919526887252140),(1254,4169459615445604016169),(1260,986392784549527711),(1273,9335110950575706284185),(1290,563010433809350718),(1308,25692699261632521009700884),(1320,563009331411722281),(1340,13134590733973505613865),(1352,517249968631458561703352963798508599558148),(1354,986391134409572499),(1358,571737517292488075962427269303512040783876),(1359,65288746528717261354745992),(1360,1071986469458452675),(1361,3121509),(1362,8265096218102433816648),(1363,14462598659850004201478),(1364,1582191371073917402547305542893572),(1365,1711436585125814325),(1366,1711436585461358645),(1367,869299194237984922),(1368,139104127639708),(1369,195724143591522),(1370,8744810636617775857818),(1371,1541626551262151142884897198227460),(1372,114856439230457069416792156),(1373,1342104577746755623),(1374,1541621601013594069809542570573828),(1375,14499483139698522718212),(1376,1582216129875072045039775274549252),(1377,1071985916615409820),(1378,1139541013624758459),(1379,3137877),(1380,10883876259756947587076),(1381,1896066026362380313),(1382,56631023542345),(1383,3481957),(1384,8781650092566125297735),(1385,122060489056403),(1386,986391685037809818),(1387,1531305793096949842),(1388,3481959),(1389,140754468577483),(1390,130306826412186),(1391,130305752391836),(1392,1630363545428901930),(1393,1544803397839364149),(1394,1630371791967707210),(1395,1630365194897940522),(1396,1071985917487964323),(1397,2711877),(1398,14124629654013445671652665942165471236),(1399,846777347407683748),(1400,195720318345252),(1401,1603335349118509092),(1402,1121528812863496361),(1403,196819762864207),(1404,1153060608667033781),(1405,1582216135013560243774555336785924),(1406,188023401234511),(1407,188023401308239),(1408,9445854489604351598745),(1409,3137879),(1410,3514709),(1411,927837192025522216),(1412,4371425195095786379622477731792614476696649734),(1413,195719982514212),(1414,229255087161380),(1415,13208364209366475857993),(1416,1711436584387829820),(1417,3383679),(1418,14228570195),(1419,3416405),(1420,104466155413658),(1421,227806659927695040259314450457),(1422,3984960641266122113097),(1423,8892407134146174632096),(1424,3615944689499939045396),(1425,27716862014),(1426,77379554359467530467483801),(1427,3416445),(1428,118761551667395),(1429,114856217842503288603017308),(1430,1531270607113986073),(1431,22817710085),(1432,1540347633007910985),(1433,1139515171880214682),(1434,77380144655278989221634208),(1435,3383358),(1436,27716632655),(1437,8892402629444485013660),(1438,35738087759913),(1439,118761551667401),(1440,8855491124150649913396),(1441,230905831235613),(1442,139104396091548),(1443,1607825203843858440),(1444,25636249679),(1445,9150648038180538507452),(1446,113262516822174),(1447,3137889),(1448,196820165517350),(1449,196819494158374),(1450,196819964190790),(1451,196820165517382),(1452,3121493),(1453,76169411041232688092774554),(1454,23891599365),(1455,8855491124148300513383),(1456,29621818896386251586568212),(1457,37782326334113491792052260),(1458,122608030015637),(1459,25636429903),(1460,140754468479157),(1461,1711436584387567645),(1462,1603418372716699653),(1463,6912909317),(1464,14094240319402935697566),(1465,101167217778845),(1466,3129535),(1467,869297544769216676),(1468,495452589228892228),(1469,208915598811196),(1470,1612349146651181129),(1471,1612349146919657545),(1472,2941285),(1473,3383639),(1474,414377900465766420),(1475,3449175),(1476,56630352404550),(1477,5503500350),(1478,56630352355390),(1479,3137917),(1480,9298167936027800084552),(1481,9445818463007429755055),(1482,76473450290568017609162921),(1483,3129583),(1484,1139516820946329748),(1485,77380144799411770624581785),(1486,68010047216050380687458440),(1487,9445818460806728736944),(1488,534980374957140320869804416960873074049028),(1489,16980517057),(1490,136355617038435),(1491,57491281263333675548262985215131041796),(1492,68725651284027),(1493,196271215050844),(1494,864790092890742843),(1495,93090424349585941761245209),(1496,1711436584052072501),(1497,1715922041267961876),(1498,208915598762076),(1499,188023401234505),(1500,1878102211830980715),(1501,3984938119419493163028),(1502,12544200348022960726041),(1503,1531274456545533977),(1504,11363460092572981239833),(1505,16118471665027722502496899308154044420),(1506,1058448727910678691),(1507,1135035764393869423),(1508,1067456478330593434),(1509,139104932995308),(1510,208915598762044),(1511,195720251088973),(1512,16980082797),(1513,1711436585126076501),(1514,1139541013624791229),(1515,139104396083425),(1516,1711436585058926652),(1517,14351940706808008589316),(1518,140754468823221),(1519,77378373745326066475860128),(1520,8892393622247377756318),(1521,13577312604388260913200),(1522,1612476690469806153),(1523,25636511851),(1524,1035896640953155644),(1525,1630365194897940554),(1526,210563725279268),(1527,25636118587),(1528,195720250826797),(1529,918840439406518426),(1530,64080005230591513277464722),(1531,186923151433748),(1532,93090424349583742737989661),(1533,960756323050346804231322861572),(1534,186923151433796),(1535,1531274456545771593),(1536,13577312605488510672937),(1537,828762940978290711),(1538,1585320401322909721),(1539,7584178244),(1540,1080987064260681824),(1541,231454446207044),(1542,11363464596172608708628),(1543,53881573261362),(1544,9445818456959042003104),(1545,3449191),(1546,3137895),(1547,1585329197751697481),(1548,55617340003330373889319048),(1549,11585118262331840045098),(1550,25636511847),(1551,1603340847884443689),(1552,118761551200325),(1553,11363577187812560371741),(1554,1558330689396105298),(1555,1612350796187099206),(1556,446469076539516715548335977590522587971590),(1557,2271830445472209030954462866440196),(1558,563003285909766176),(1559,3121262),(1560,68726859595868),(1561,210564866080828),(1562,8855500134100697309386),(1563,62129588412489),(1564,15975150614599996686372),(1565,2892119),(1566,64080005230593712703373458),(1567,1711436584052023349),(1568,495452590436925510),(1569,495452590436925513),(1570,62129319854153),(1571,15385354707098933878834),(1572,1603343596931948585),(1573,196819964190793),(1574,3481969),(1575,62129319755838),(1576,62129319854130),(1577,1544791303614152742),(1578,12101573072443377524806),(1579,58337681405927365620793497),(1580,7527118359970660556956),(1581,9445872513348911407290),(1582,2809966),(1583,1116998264529788969),(1584,195724143591527),(1585,3615976216347537866788),(1586,11363464597822077575204),(1587,193132549882357634578994298886),(1588,1080990367828803655),(1589,1139543212782231701),(1590,495455339551440964),(1591,128656686538949),(1592,32644797429120939409686569),(1593,279256166205636634),(1594,15705358435),(1595,102266795630643),(1596,7084401006900703273116),(1597,3615976216347537907748),(1598,1703910586891928834940339568640004),(1599,12986944727637813682245),(1600,128655075287149),(1601,923343489412317364),(1602,12988048112295902568480),(1603,131957302050973),(1604,105565330595899),(1605,1720480622986510395),(1606,22951903239),(1607,1612349146650951747),(1608,196819964190758),(1609,72846562326919315621159088),(1610,119860995194963),(1611,126457663250629),(1612,104466155257899),(1613,7969898771128894758983),(1614,1736788),(1615,1630397080936497259),(1616,557140121141952939102823506070),(1617,123156108107928),(1618,873798943896707223),(1619,1058450378654703779),(1620,25636462695),(1621,1603343596932210761),(1622,210564866211900),(1623,8560118009301033082917),(1624,1711436585126076507),(1625,202317723713553),(1626,855787295844130979),(1627,8560262138230790037575),(1628,60755311598650549368701076),(1629,959372835851509917),(1630,116560313409685),(1631,72846340934460285912662152),(1632,130307027853517),(1633,8670888555083097137327),(1634,7859218298442515480729),(1635,3137899),(1636,77379480572492335677833375),(1637,633898146602654643770208157857),(1638,1008926177526521949),(1639,1878060424416108612),(1640,22951977030),(1641,11363613216609780801565),(1642,187473309876274),(1643,1062978718233223341),(1644,1711436584051974173),(1645,1711436584387518493),(1646,1067481766225600674),(1647,1071986469458534605),(1648,123709756268698),(1649,132507057873052),(1650,122608164495519),(1651,8707822583874506539209),(1652,70125667467947571359850649),(1653,1062978720179642575),(1654,9445818460807802511536),(1655,4169450608246349348905),(1656,140754468479163),(1657,65289410679062857581273238),(1658,96717644530288698296016921),(1659,8633891473697612832933),(1660,1071985916682657955),(1661,8560293671679284551816),(1662,1117015867520950365),(1663,3615944689499939160084),(1664,22951976982),(1665,1878069771338522677),(1666,1582171564033141253508066162376710),(1667,1117015867520688213),(1668,1715922041670615114),(1669,1531274456545771597),(1670,17181941869),(1671,1531277205324841037),(1672,1053968769125048378),(1673,16711893082),(1674,1474612),(1675,53882177175602),(1676,3578961117264740810777),(1677,851279295821291666),(1678,139101912670389),(1679,16711942240),(1680,210563054059570),(1681,16711483432),(1682,3578961118364319522841),(1683,197368914526258),(1684,16711843924),(1685,140754468823233),(1686,16711581748),(1687,235851754471504),(1688,10441154401987918348292),(1689,139104395993269),(1690,4605253625684767295239061072528333671166427140),(1691,255037108223340089959562477572),(1692,75264524574546076341141640),(1693,3800470677032324612118),(1694,1585320401255899209),(1695,1022569604872308015416953847812),(1696,1878054926790713394),(1697,138554371817629),(1698,1603350194001715241),(1699,14647124667723489001476),(1700,1531277205727518793),(1701,1135043461177458907),(1702,118780540864369113610452996),(1703,959370087072440473),(1704,869298094726373546),(1705,62129588052009),(1706,1121513417821560985),(1707,1657386792662081613),(1708,15052921508301967499330),(1709,1376296),(1710,8892344072204908503200),(1711,113261375971486),(1712,193524851810396),(1713,231453775011890),(1714,209463542431794),(1715,22951927830),(1716,1071986469458256035),(1717,136902151184408),(1718,1720507014487474235),(1719,16711680064),(1720,94908868180439524536967218),(1721,71335294340408091237490884),(1722,1724175665335251888982071854546948),(1723,16712024170),(1724,136350716567589),(1725,1785946),(1726,16644915299),(1727,187473242849312),(1728,230905831325756),(1729,1751954682080706564),(1730,6789090951241090211863),(1731,69787005290381923322447853442847260676),(1732,3121214),(1733,210470662604424519479910858758),(1734,139103321989308),(1735,71938207566063035659657382),(1736,1835104),(1737,3969995480534465426223052429172059877222170628),(1738,1585320401322893343),(1739,1139516821349032106),(1740,115465181766875633651769426),(1741,14352066847730554765318),(1742,22951452691),(1743,9187564034978299257016),(1744,2039910),(1745,1531292599292960836),(1746,196819494387791),(1747,136355147202671),(1748,4381527892462799515929387417632904),(1749,1076465876877099166),(1750,196271215050812),(1751,1058450378587496602),(1752,15384863813639971684378),(1753,14020088499304699224117),(1754,208915598368813),(1755,520014602124711450491054257581354672766980),(1756,1531292598890307604),(1757,1603350193733214249),(1758,14462598669197799194630),(1759,114859537981652103437107245),(1760,1711436583985127484),(1761,1139513522209980564),(1762,2031847),(1763,11806208974138999431207),(1764,11363464596172608692259),(1765,25635856415),(1766,98966449619093),(1767,1062978719642771663),(1768,94909827262577441050689562),(1769,123709353599129),(1770,1085497268340744399),(1771,25703391254),(1772,76171182108818195604684958),(1773,93091900048575592447320089),(1774,11363487114170745593876),(1775,10403119255),(1776,208915598417965),(1777,25692699261632521009700889),(1778,842274297536159913),(1779,7121298996997744017558),(1780,1387139475112747028),(1781,210019204644929),(1782,139103993340097),(1783,210014103412767),(1784,136902218104978),(1785,9187325324954648723604),(1786,13020446866),(1787,118761551274137),(1788,102266259726501),(1789,1603350193397997645),(1790,981897982089142466),(1791,304928894237698004548296326711805285138568),(1792,11476992165),(1793,130305551278274),(1794,254446342055318571359233390206430778010831556865736708),(1795,1585320400853147677),(1796,140754468872379),(1797,470965917450381615364382445435432260993030),(1798,4650225343795194767512392835635963335654031364),(1799,3137883),(1800,4706073690776835459157389982630040),(1801,136901614280841),(1802,112162871140533),(1803,918837140670292132),(1804,1062978718233223331),(1805,14020507397294648033377),(1806,1139515171880214698),(1807,123709353959620),(1808,869298094457921684),(1809,1819479540909793314),(1810,208915598680141),(1811,70126184012814281074090120),(1812,107605761446326966176481300),(1813,210563054084146),(1814,65288783480752204265234568),(1815,68726657818669),(1816,120410080764051),(1817,1711436583582212125),(1818,495452590436950089),(1819,1711436585126027349),(1820,563012082741248068),(1821,14462751801482010001480),(1822,8301940156211544694937),(1823,195721459228708),(1824,986391685037899923),(1825,1585320401322631193),(1826,129207516225731),(1827,7600900822769125843102),(1828,563010433809129531),(1829,188021991530521),(1830,139104396075233),(1831,196819494387719),(1832,1711436583582310429),(1833,210029672808479),(1834,837759151493054619),(1835,118478825850720236066701318),(1836,140754468872427),(1837,94569275646117),(1838,8892389117548641870029),(1839,210022828949734),(1840,215509111078921),(1841,25636118559),(1842,116561924382917),(1843,563010432735363132),(1844,959372836119945369),(1845,188572821504050),(1846,163421989308510949497330778116),(1847,4058725095713190404146),(1848,6491123774564741343056225133461536),(1849,1071986469458370723),(1850,139104060137653),(1851,8670956115124821655739),(1852,1711436585125765173),(1853,9150643534580911136921),(1854,37782916625420250870333460),(1855,810737553594581141),(1856,4698128406),(1857,229254349103172),(1858,495449840583925813),(1859,927847088032825408),(1860,1035941175671111782),(1861,131405465313438),(1862,70125113957525223174881433),(1863,70125113957525223174865049),(1864,70125667485961969869537416),(1865,574473699432992604957456220296),(1866,1135020367473262716),(1867,6936839124881640629020149732737028),(1868,9298023808193998979221),(1869,4169446102448839639090),(1870,1603335349655412804),(1871,8560118005444689322021),(1872,1896059428487610436),(1873,102265051635863),(1874,1080966173539803194),(1875,837768498012176421),(1876,4612172461069388365874),(1877,594280740356706586833512300594),(1878,495455339551465540),(1879,495455339551563849),(1880,9445854494552758141129),(1881,68726725025851),(1882,196819493969961),(1883,8670956115124821647541),(1884,1720563079647379487),(1885,68726859587676),(1886,495449840583950386),(1887,70126220762172394527023240),(1888,4612172466017526259780),(1890,864788446912536744),(1891,1008908583193346100),(1892,75263602169766953224446100),(1893,101716705083529),(1894,948299853156998844339015778308),(1895,9445818464106940571729),(1896,65289669010057028514947225),(1897,77380144848943669944123561),(1898,14698406047),(1899,72845197051658138817970329),(1900,1053968768722395188),(1902,8892398120349648748704),(1903,107212988154007),(1904,7637866384454172639403),(1905,24093007975),(1906,139104932946113),(1907,860289794953273506),(1908,8707921659766498492578),(1910,60480052248614),(1911,1013427027838517396),(1912,1139541563380416668),(1914,11363487116369768685587),(1915,103915929772194),(1916,2210970833029067331860461986643972),(1917,14094897792715420467231),(1918,139104395993275),(1919,145655974592827369775372087065332959723524),(1920,14315177848892333588552),(1921,139101912670395),(1922,112163139592379),(1923,65893504672012992762839186),(1924,1720480623255519284),(1926,7748135507214798376936909098237956),(1927,140754468872373),(1928,846777897163497635),(1929,7181492262),(1930,1139539911093215405),(1931,3440702),(1932,1058467972921122988),(1933,112163139592373),(1934,53881774587954),(1935,72846488553457668425375913),(1936,56826302738952798155849876),(1937,123709353566356),(1938,1878069771338784859),(1939,12175729348854992699467),(1940,633898146676441610717519790248),(1941,9298194964216057405525),(1942,633897843965299302451033735328),(1943,869298094726373530),(1944,534850550088384564190698979476),(1945,96718677547956825762471968),(1948,1157548814259364036),(1949,210022828916918),(1950,1541606744221375002852857072451588),(1951,70125519893996081396629640),(1952,6936804533563641110676),(1953,8560212598639050645640),(1954,8892402629445357707420),(1955,128657558904986),(1956,72846303896839356083912840),(1957,77378373727311667630825632),(1959,1135019818724311220),(1960,31133455799765102011908146),(1961,139104932954305),(1962,864796144030769310),(1963,72846562340426815028764842),(1964,8892402629446632571036),(1966,58830784995378),(1967,139104060276923),(1969,1121499673456353443),(1970,3615976216347537866802),(1971,139104060276917),(1972,1121499673456353444),(1973,63140865341167904900768945786106986500),(1974,64080005230591513344573586),(1975,102761830983068566870712357),(1976,107603032057855374236033092),(1977,52178243255081260602010120081843200026),(1978,986407079945781434),(1979,1117024661466939560),(1980,8892393610151810646217),(1981,120410080796831),(1982,116560715472954),(1983,869298094457921700),(1984,918840439138066596),(1985,1035933479894564927),(1986,131955623329875),(1987,11585118262331840045082),(1988,210563389628489),(1989,2924606),(1990,8892389109851255054537),(1991,8670956115125022998715),(1992,563006582632587305),(1993,64382827035356422594650261),(1994,1080966173539754042),(1995,197369518678078),(1996,72846562344933714600403120),(1997,824258248618221716),(1998,4612149942521025634345),(1999,563003836001329229),(2001,1135019818925662394),(2003,138554573144173),(2004,138555110064358),(2007,128107333427397),(2009,9298167936026860560442),(2011,122060489162949),(2012,102265185853589),(2013,75263934278735717098578109),(2014,8265096210409544024148),(2015,8855491099960051826794),(2016,70428120333326306072019102),(2020,64080005239605309669081234),(2021,8855392020768249675860),(2022,14020642490993509113948),(2024,594282554151345458040014332077),(2026,131953610170471),(2027,8707723493685574607012),(2030,131957100691567),(2033,114856439176380337642848315),(2037,1603410122419183684),(2043,120410080755861),(2045,123709353795737),(2046,94905288791508336031121434),(2047,8892344072204908503199),(2048,633898146491870578942523408544),(2049,14020390289414376366172),(2050,779216205366214819),(2052,14020642487691283103803),(2053,75263454537274165730443410),(2055,9298194964223439454301),(2056,93095774477390448622878779),(2058,113811936993429),(2059,1053962722549907605)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2466517 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb1c46b8c610479 0x3c4c34a892503f6 0x2a4c630c6bf1cbe 0xd9c5468a971cf6) (w 0x1a34347804d08aa 0x13d461a4455801a 0x3b0e6e68f469cf7 0x3b6e2da85a31c3e)) (q (w 0x3b0e2d18ec30b3d 0xe6478182a714a9 0x3c6b987931bda 0x31c347821b0d1a) (w 0x352c546800d152e 0xa9e1cd82a69ae7 0x21345df8ddd0c21 0x3bae19e80bb162e))) (q (q (w 0xb4c3ee8da50fd1 0x392c5a8872b0542 0x3bac45788df11ea 0x15e43df84770df6) (w 0x2952775c0bb0c86 0x17445388eeb1bda 0x272c4cd89630efa 0x54435e862113d2)) (q (w 0xf9c1044eeb9562 0x21843cd879d1486 0x131c23e8a55118a 0x387c6f68dcd0192) (w 0x2ac477585b50b46 0x352c3468d730d7a 0x1bec0638a1908aa 0x131e546800d152e)))) (q (q (q (w 0x1e2a430c5791d09 0x346a58d738f76 0x39ec1e94eeb898e 0x3bac6a5800d1696) (w 0x2bc46c586589697 0x3bae562878e9cf7 0x295477582a71485 0xa9e50c8a970f76)) (q (w 0x3c6273dc6431cf5 0x355c44046d58daa 0x249c46b8c4d15e2 0x1e542c28583124a) (w 0x2f5436a8a431d0a 0x2ac43728151054e 0x131c5428b4b0d7a 0x258c6a5868f0436))) (q (q (w 0x31c50c89cb1336 0x3454b86fb0c86 0xbec73642a7951a 0x1a543ea82a105f2) (w 0x1efc23785791e26 0x266c4b184c78af2 0x2a4c35f8a8d0c86 0x27a470f8a710176)) (q (w 0x362c3b08bf88dab 0x333c5788bbd0afe 0xcf446a8b17109a 0x3c36a8d728f7f) (w 0x2a5c0638a19054e 0x1a3c10d8d4b08aa 0x210a440c00d0d1a 0x2fc432482d71742))))) (q (q (q (q (w 0x249415088d7114a 0x258c7898ca90d2a 0x2a1435f89cb1336 0x10cc2658c6085af) (w 0x29c43c9859f0f16 0x1b54440840f05ae 0x1a34347821b001e 0x31c50c8a8d1a96)) (q (w 0xa9c549845513d2 0x2502265c00d152e 0x86c26346d590de 0x190c4cd89630d1e) (w 0x2a5c54986bf151a 0x29c405d800d054e 0x11544f480c71432 0x31c006868d1db6))) (q (q (w 0xca263c2a708aa 0x202c3df81051a9a 0x1a54492892305a6 0x266c4b180bb1952) (w 0x69c19e86bf1396 0x38c44bc4033950a 0x1a41ed84650a42 0x29c43c782990d02)) (q (w 0x86c3dd8a550066 0x131c6438a93151a 0x11544f482a70996 0x352c54b80c71432) (w 0x34347868d095a 0x2fac26c85ea8067 0x248c2d387df1b9a 0x29c43408ca908ca)))) (q (q (q (w 0x131c019840f05ae 0x27a437d82a71526 0x11545468a971432 0x34347821b018e) (w 0x14847fb85a6801b 0x1e2c1e38d1d0a4e 0xa8439540338f1e 0x2b6462686fd1922)) (q (w 0xbe27e802e818f 0x3f042f38fb90b4d 0xa9e5d68782820b 0x296216bc5910cb9) (w 0x163a22aca6b1896 0x131e52c8a0d0af2 0x2164e180851371 0x3ee2265cce31ba9))) (q (q (w 0xb9421f4185830a 0x155e1ad85568d03 0xf86561828b07c1 0x2612346c4fb1209) (w 0x6d431c47bf8c96 0x22060f88aee90df 0x3a72482c6431425 0x13d435949858a2e)) (q (w 0x2ef44ea4b4b9ece 0x1a25d0ca23140e 0x1e4a5dec29502d6 0xbdc74d4bd5990e) (w 0x18460b1861097f3 0x333e6098b7d1441 0x297a6a5c70314d9 0x23845be4d738e06)))))) (q (q (q (q (q (w 0x165a736cc751c3f 0x11d451146118c22 0x2df446f88d51fd6 0x31d41688a211462) (w 0x168a76dc7671d3b 0x179c2db8671030a 0x61476d87f4830b 0x3dc2338c00d0d0a)) (q (w 0x1a1474e4edb88ea 0x18445fe4ef3801a 0x1d9c7794611962e 0x4ec7364ef3801a) (w 0x352c3ca84951246 0x253c4dd898714b2 0x4ee63a8a69146e 0x2a3c36284751d81))) (q (q (w 0x29fc5448a6b14ba 0x19c400686851de6 0x39b63e88b7c9a97 0x39b2760c70318ea) (w 0x31d407c8ef38e06 0x3c2e2e8800d0d0a 0x16c475a80df0fd1 0x1f744928b871826)) (q (w 0x36ec7b58b6b0f32 0x34fc23988d31222 0x264c4ad89e5090e 0x19ec24b89ff138a) (w 0x28fc5408495000a 0x31d42e880f91e16 0x1a1434386711a96 0x1fd40068973001a)))) (q (q (q (w 0x261c6db40f9801a 0x12dc25a808b08ea 0x1c2c560408b96d6 0x121e7278667135e) (w 0x2c5c51184ab17fd 0x207c0d48624896b 0x249c042841d0f96 0x239456c888b119e)) (q (w 0x125c24341a996d6 0x27bc243c6431d6a 0x2e1c5984671883a 0x19c63388925103f) (w 0x12ac5b58db50352 0x1a1c46a8b6d0aa2 0x2cc20d4c6850c86 0x6a60d4895b915e))) (q (q (w 0x6a440fc81f122d 0x22c01c8db68353 0x21402284ab16d6 0x233c4938b6d12c2) (w 0x235459384b51116 0x1a1446f88e515b2 0x19c2042c687144e 0x36d446a8b6d0aa2)) (q (w 0x1a1c3218a2716d6 0x6a4042881f12b6 0x2163428a21144e 0x28dc51a8fb31599) (w 0x103c3b380848117 0x21600686850116 0x6a652486031599 0x6a425ac3eb1719))))) (q (q (q (q (w 0x291c5528ba88353 0x289c58a81a88ce3 0x22c04286710ece 0xfa042c00d0d0a) (w 0x7645b0408b83a2 0x11d41928323015e 0x2c543218a230353 0x38b40c984428ce3)) (q (w 0x207e0dc85c50246 0x3c6c3b386711441 0x17142e4495b86be 0x34fc42545c98372) (w 0x27741d2833f18ca 0x261c4fb8a0f116e 0x2bca45bc94f1376 0xbdc0f287d911a6))) (q (q (w 0x2eda4b0c9d313a2 0x15e440188851706 0xbdc66a8b2c930f 0x15e44b0898713da) (w 0x1a1c24b88b708ea 0x40022e4c5c90c86 0x48c31f8e2d0326 0x2341b581b90b8a)) (q (w 0x264e3d686850d0e 0x261c4508b2d13d9 0x11d42bc89610fb2 0x258632186871446) (w 0x79461f82d70635 0x244442582f7074a 0x29642638a0d11a6 0x1a1c4ad85c913ea)))) (q (q (q (w 0x190c00686851cba 0xd7c78d81a885af 0x6e42e281228b93 0x16bc4eb80db1ad6) (w 0x223c44388af1006 0x125c5c485c91412 0x28dc7be897b146a 0xb5c4a189b313e2)) (q (w 0x1a5c343808d0ba2 0x190c00686851cba 0xf840da863a85af 0x19c61b285c50ce2) (w 0x15440ad8eb9090d 0x2e0c3eb894d1f22 0x235458b8b1311ba 0x2214446893f143e))) (q (q (w 0x190c4ea8803110e 0x56e4f784971912 0x2c5470f86f50ce2 0x322432187ad1446) (w 0x1a143b382d71442 0x3434380f9010a 0x121e0068767143a 0x27dc5078b3d1491)) (q (w 0x17142a786368ce3 0x1d9c4b489611ea2 0x19c432187ad08ea 0x24ec50646718d0e) (w 0x19c44fa8a47098e 0x131e32186870d0a 0x2e244b2860b1b0d 0x3e4419d83af18c6))))))) (q (q (q (q (q (q (w 0x2824753849708ea 0x3df44bd8a351466 0x250c4d989f1146e 0x190c16b8487098e) (w 0x1a1407c80850d0e 0x8a42214085801a 0x1794651818f09ea 0xd7c33d85e7020a)) (q (w 0x2140c28687000a 0x3e600687af01f2 0x3e4082c7671439 0x1d9c51040f9801a) (w 0xd942df8da88453 0x198451342d781a2 0xb5c4f789d5143e 0x41404680050ece))) (q (q (w 0x61407c86870d0a 0x32042c00d010a 0x21604280f992e6 0x2140c2c7f50019) (w 0xb5e3b38fd4810b 0x1792042c00d010a 0x1d9c006448789ea 0x1b4c3688610898f)) (q (w 0x11d46258ead11be 0x21407c46118af2 0x304c5c38be4810b 0x6ec3ae867c81f3) (w 0x19c65b984428377 0x28c233dc5b70b3d 0x1bec54c467d88b2 0x223615f82189007)))) (q (q (q (w 0x1e7a447c4591f09 0x36946118a7915f6 0x237c491885511a6 0x15e44d587630fb2) (w 0x130c40182f70c86 0x273c54c8a73140a 0x130e5228967133e 0x61242ac33f13a9)) (q (w 0x1e847874085810a 0x2847038ab6830b 0x2e1c40c88cf1ace 0x249449481fd0936) (w 0x1e6c2bc8eed1882 0x26bc4bb86fb1912 0x1b443218a23127e 0x1bec48f493b8da6))) (q (q (w 0x287c4f7893b129b 0x33ba49dca1d144e 0x1afc60049618d7e 0x261e3d28b6892cf) (w 0x17043c789ad1a39 0x28b44c3893b0f46 0x2140c28691098e 0x3b8c625499f801a)) (q (w 0x27163d18406935b 0x1c6a4e7c1851459 0x1154510888908ea 0x1bec64589251826) (w 0x1c6c4d68a348e37 0x3b943d1871b8df6 0x34724e8c9cf17ba 0x1e8c3c7878b1982))))) (q (q (q (q (w 0x344e7808493a7 0x267c51449cf898e 0x261c38d499f898e 0x2bc0218d8493cb) (w 0x28a24fbcd670c52 0x273c4cf868b13ca 0x21400689d3098e 0x125c6888c40933f)) (q (w 0x147be8a351cb2 0x1a443d0899f0c86 0x1e2a4e7c00d010a 0x1e844e782230e62) (w 0x273e042800d0d22 0x242435e8f5314a5 0x1f64469884b183e 0x28047c2864305ee))) (q (q (w 0x273c3428a41142e 0x274e4cf8085001a 0x27c24ffcc691e39 0x3b1c0028fbf1aa6) (w 0x1451e4aa58e4a 0x11567718454962b 0x3abc598c8611469 0x184452d4b618c86)) (q (w 0x1152308c953137e 0x1af45a08fdd16c2 0x1c947a987a51a56 0x2d8641b8a0c9683) (w 0x2cc423a855b16f1 0x1bec22a861116c2 0x27dc25c44558c86 0x22245c388cf0b2e)))) (q (q (q (w 0x2cf45274611914a 0x2e8c51e89fd1426 0x267c0428691139e 0x273e4e98a8a8d23) (w 0x2c545528ee51275 0x343488685139e 0x1a46263899f010a 0x2a2c537864313fd)) (q (w 0x24ec5a0871a9277 0x1a2c3438a2912d2 0x267c042800d0d22 0x2b6c2f244c7898e) (w 0x352348c78f07a6 0x17a431e84fb0992 0xf6c377816b02de 0x1cc414c86911906))) (q (q (w 0x131c3d1878f0f16 0x3560068085133e 0x192c66789251311 0x3d920ddcfdd0376) (w 0x2ac480b44c788ea 0x179c2cf8169001e 0x35462d87770b46 0x2c6a042c00d010a)) (q (w 0x282475389d710aa 0x3ef40028f7d13e2 0x1d9c3bd85c712d2 0x3a9c58d89d68993) (w 0x3ef40028f7d1412 0x2b34510471b92d2 0x29cc5d48a488e63 0x131e32184c68eef)))))) (q (q (q (q (q (w 0x26bc50f8ecd1bd5 0x1ddc51b4989927e 0x22c42bf8e968eef 0x1c341f788a5170e) (w 0x400c3ca8799122e 0x29147be8a331d9a 0x267e3bb89431366 0x273e3b08ad70649)) (q (w 0x4447dc818f0885 0x5a406b49d3864a 0xadc39140a98152 0x35e27687510eb6) (w 0x3c6c27a85210ada 0x172e2e580a9064a 0x13d4290851d01ad 0x17942e589d31e36))) (q (q (w 0x2141af877b0bce 0xf9c59140d78f5e 0x25fc22389110dea 0x3ef41d282eb0f0a) (w 0x1d622e5ca73146e 0x13ec2b9875b0d56 0x3ef409d82eb09ea 0xf9c639413b8c06)) (q (w 0xe947de82eb088e 0x274e7d982f70c06 0x28dc50788650b95 0x8fa2e5ca310e62) (w 0x63c1f18b4d052a 0x2e7c224844702d6 0x13242e382eb1946 0x13263d7877b0b96)))) (q (q (q (w 0x283a09dc13b1461 0x328c518860313a6 0x49c264813b0b8e 0x35c3b385e70bca) (w 0x4ee04287af0ef6 0x194c4bf8923172d 0x2c5417b857905d6 0x2a3c535900f1426)) (q (w 0x1ebc06b813b147a 0x1bd4767413b810a 0x11d46258f510cb2 0x15e43218817159e) (w 0x20740d580fe8993 0x91c55f80dd0086 0x7640f38d8b05d6 0x392c0a9831b13f6))) (q (q (w 0x171c4f082a90176 0x183430584c91722 0x245c450884b1656 0x1f6440488af11be) (w 0x190c2bc89ab1032 0x29fc50880fb074a 0x262c4df8a691476 0x1dec09d8a8712a6)) (q (w 0x35c3d7840f010a 0x28c4301871a81f7 0xd4c1b58a271f7a 0x35c07d833906d2) (w 0x1ddc3b3898881af 0x12aa07dc0d70e4a 0x3ee4b980fb0ece 0xc941938fa31779))))) (q (q (q (q (w 0x362455c413b8152 0x3ec547900f1f06 0x26ac49140d781ae 0x15e40d5cbef01f7) (w 0x35e06b8d1e8553 0x2ec2e5c7271e2d 0x35c16b471b867a 0x29fa06bc7f512e6)) (q (w 0xe0a16bca871812 0x1c6a044cdbf0112 0x2eb44ea8a1f1912 0x1dec2e28969140e) (w 0x4ec2f3471b8f5a 0x1eb43bd85c50e36 0x4ee06b80851446 0x4ea38dcd270991))) (q (q (w 0x1324510413b8ece 0x15e443a88df0993 0x18d422347278c86 0x86416082bf0eb2) (w 0xbac122824703a2 0x25a4243895a8c6b 0x170474e8a230e4e 0x21406b87ad0ef6)) (q (w 0xa5c66544879452 0x74477b81f70892 0x7de1758245048e 0x1dde52c8497116d) (w 0x39e4404c6570635 0x2284488884b165a 0xe9417b85790fb2 0x1d9c243481d8176)))) (q (q (q (w 0xcfc6f1413b8276 0x4ec08244878af2 0x21961a98a228277 0x25a41b1815b1441) (w 0x17142bc815b8e4e 0x34a404287ad0b82 0x18da45bc0d70276 0x56c4a9c7ad0ae2)) (q (w 0x56e2bc87ad010a 0x21d446f89530991 0x15e40ad836512d2 0x190c69487ad010a) (w 0x28a406b813b116e 0x29720adc767143a 0x284c4fe89e3090e 0xdac4b487270993))) (q (q (w 0xd4c758835f06d2 0x1eb409d8d2902b6 0x129a06bc0d7010a 0xf7c26684610a82) (w 0x1d9c06b8fd48277 0x171458040d79b42 0x17044a9415b8f62 0x15e4321871a899b)) (q (w 0x35e06b89728a83 0x27741f584510cd9 0x11465348a49141e 0x1c6e39e8df90d71) (w 0x1dea393c36d0ef5 0x1c9a39ec5c506ca 0x1f5451f47278b8a 0x256e2e38ec8916f)))))))) (q (q (q (q (q (q (q (w 0x278c61f8b59177d 0x1bec07c4989a01e 0x26fe2c28bda9317 0x274e06b87a1080d) (w 0x24ea203c40701ad 0x287a49dca4105ee 0x289c31289d5034e 0x27866458929119e)) (q (w 0x22da4fbc5210ddd 0x2a9a45bca3d1efa 0x1f0472586bf018e 0xbf417f89d51456) (w 0x15e424e849b1032 0xe446b8b5d170e 0x31346598c1316ae 0x322c49289271452))) (q (q (w 0x3f7450e8a23145a 0x101c63a87a513a6 0x4ea4fdc76701ae 0x4ee2e385e50a72) (w 0x101c3d189fb0376 0x28a404280d713a6 0x294c25a8a608377 0x6ea203ca411f0a)) (q (w 0x190c16541bb8ece 0x24ac2bc88190fae 0x32242288799124a 0x11463b38969143a) (w 0x321424d87c11c75 0x16ac17e82ff0c52 0x2e1c40c88cf1a1e 0x2fbc4928929114a)))) (q (q (q (w 0x294c4f38643034e 0x265c5458a6f1f0a 0x12d65418a4112be 0x31c3f082830835) (w 0xbf469b87c5059a 0x392c06e86431032 0x219c24d89d5034e 0x156430288830b56)) (q (w 0x2e1c2bc8c8d1ace 0x249c4f08a1f144e 0x1f5c49488cf124a 0x288c37d8c8b1256) (w 0x279e51489e19912 0x274c25a8767143a 0x35c0dd84ad1dca 0x2164e980850276))) (q (q (w 0x11a25ac93b142d 0x22c42cb84b902ee 0x24944528889170e 0x1543cc855b08ea) (w 0x284c7c18a5d0af2 0x255c4c78a6b14fe 0x3d425a8455147a 0x101c545404788a2)) (q (w 0x1543b389e680ab 0x35c0dd8ee5010a 0x1d9c4e8440793a6 0x2142e8877d008e) (w 0x274c06b81bb1dca 0x2494308892888a3 0x15e43cc847506ca 0x3e0c52e84070ab6))))) (q (q (q (q (w 0x114451e8a6b14fe 0x1744042804700aa 0x6ec77289d30efa 0x19b44ed404781ae) (w 0x15652d8a47141a 0x11e06b89c5008d 0x34c2042c09904b5 0x3744703809f1b3a)) (q (w 0x233c6b3864d0c9e 0x24a45c3881910be 0xfac5f789251246 0x29542bc82f70736) (w 0x2a345388a851432 0x1e7206bc9631336 0x19a20ddc3ed0e1a 0x1892203c6fd1b8e))) (q (q (w 0x68474b44518342 0x11c2e880d688ab 0x12e61b38e8e896b 0x199c2d780df1cad) (w 0x12e424d89e90cd6 0x2afc3ee82eb0f7a 0x77c0f281e71406 0x272c4cd896303b2)) (q (w 0x359461f461195fa 0x2a5a327c2f70c06 0x15e43278a9b1746 0x248c20e4669950a) (w 0x117e22f8dfc8dfb 0x3b82471c50b11c5 0xbdc7fe493b8102 0x27463318fdc938b)))) (q (q (q (w 0x39f202dc2e500b5 0x17bc31149d385ee 0x47e798811e93cf 0x9ea00ec0670039) (w 0x18cc2a6427b87f2 0x18ce30288a28a9b 0x3762451c7af1d61 0x264c0ad49fb802a)) (q (w 0xe3e318838e9327 0x3c624ffc49d1711 0x16f46ff4a1180c6 0x213e4278068947f) (w 0x240a0fbc7b303ed 0x220c0ae4903934a 0x21e043845482bb 0x383222acb2f1b25))) (q (q (w 0xcf47024a538046 0x2ae64418db6954b 0x335a4e8c72513a1 0xf3c1ae4ad78dca) (w 0x28fe0268a3e86bb 0x12d2529c57b14a5 0x12d60238a430606 0x2c0636981e715e1)) (q (w 0x1bf457e8701154d 0x266c4e588af1246 0x2f42ca46fd8af2 0x343c5808abf1a9a) (w 0x2bf637d8e848e03 0x19a44d587010df9 0x258c2c788d31142 0x2a142bc8a8d1396)))))) (q (q (q (q (q (w 0x2f430285948cd3 0x290c33484b48dfb 0x2a34321804714e2 0xaa453844b5808e) (w 0x27a334c0471486 0x19a452a4b1b902a 0x15c46744669808e 0x190c3344b238b86)) (q (w 0x3fa334c047151a 0x374123819b0086 0x76430882eb0c7a 0x280c23b860d0672) (w 0x2cb45df83170636 0x15c44f480bb02a6 0x1ecc2a08a631736 0x1f64403884b1142))) (q (q (w 0x21d4457881715b2 0xe947d48a710af2 0x3fe17b8a8d1536 0x1a420a9c8ed102d) (w 0x290c06a80ff0f56 0x35633484b5008e 0x35207fc43b0eb5 0x3560238a8d0c86)) (q (w 0x12d62c1849b181d 0x1872308c6870ea5 0x203c2a1813502ea 0x36fc09387dd0bd6) (w 0x2c9c42f85851f0e 0x182449289231032 0x2fbc75983eb0a36 0x26ec534894f1752)))) (q (q (q (w 0x19a617b85d11492 0x193c4928bef1499 0xbdc33485791032 0x28ec7d9899e8d23) (w 0x1df418187250d22 0x201e29282f48d23 0x1f6454189111559 0x3aac2bc82f70c9e)) (q (w 0x19a6348866905ee 0x235c452857f1cf5 0x25ec7528785122e 0x3ecc31983af1366) (w 0x19a451b8a3b1466 0x2632334c77d0d22 0x1a4617b87671c56 0x34a2154c2a914ad))) (q (q (w 0x1d9c4b446918d22 0xc0c72c88b7101f 0x343432c499f8f42 0x267c5224a3b91aa) (w 0x19a606a86690d22 0x2752348c0131201 0x28ec4574901867a 0x267e5308475084e)) (q (w 0x4400a80131171 0x3ee07d8d6c9173 0x18740ca818b0ab9 0x171c026868b19f6) (w 0x34a42bc80fa8abb 0x1a42334c1050cd2 0x193a348c011002a 0x289c5188a3b8af2))))) (q (q (q (q (w 0x29365d18d290ece 0x295e1b585c71b3d 0x3a7a526ca4d0209 0x2d4434a868b06d2) (w 0x29b435e8fcb0cb6 0x235c1818ee51ea6 0x1bec3ca89251826 0x262c52c898114de)) (q (w 0x29bc37d8795124a 0x200c430498b949a 0x28ec57e8a829007 0x3a12401c5791006) (w 0x3b943b38a2d13a2 0x262c52685791006 0x21867ca8a449007 0x3b943b38c77116d))) (q (q (w 0x19a4526880310c2 0x200e4918bee8cd3 0x15e451e81ab149d 0x2f9c545486194d6) (w 0x22de7728ba31512 0x22dc7958ab9151d 0x248c48b8b050dfa 0x26ac40c883f1192)) (q (w 0x28f42bc82f710c2 0x263c53f8a6b12ae 0x24c3a946698cd2 0x3b9463a40938eb2) (w 0x18740cb8cc890c3 0x1ebc1b482eb19da 0x368c25785aa916f 0x245c52e88a5170e)))) (q (q (q (w 0x26243288c3f0aba 0xc0c7958a8f162a 0x29ac53f8a3d0eba 0x73c69846518c86) (w 0xe0422b8d9d013e 0x217c6b385ab0706 0x18cc4928923170e 0x293c1cd8f8317de)) (q (w 0x255c51e865110c2 0x190c4c78a7f14d6 0x1744334875d0ebe 0x217c04441cf81aa) (w 0x2fbc28d8923164e 0xe6c5d483eb1d66 0x29244dd894f14e6 0xb84308408985ee))) (q (q (w 0x18465f78a4688af 0x1eb434285711725 0x1af430880fb0ca3 0x248c21382a716e2) (w 0x1f6443a88471222 0xbdc18182a9107e 0x18842e880890af2 0x1704432877a81f7)) (q (w 0x2bd2154c7b10d0a 0x1a1c0fbc36903ee 0x38b2308c04b0eee 0x1a1c223808d07fa) (w 0x56c0dc836b0b8a 0xb8c3d882a90c22 0xaa63488a731302 0x15c46ae80ff1b3d))))))) (q (q (q (q (q (q (w 0x3c3207fc7b10b82 0x3fc4dc894b1306 0x39e4429860b0d7a 0x24444918c3f1c66) (w 0x15e42a087d910ea 0x276a07fc7b105ee 0x15e4607881d092e 0x3fe07f868505ee)) (q (w 0x36417183fd06e5 0x49409180e71002 0x295c343808d1c5a 0x56c0dc836b0b8a) (w 0x13c71343738f62 0x15062e0857115ea 0x3ec154837301fd 0x271c78640ff8606))) (q (q (w 0x182c367899712be 0x30fc7198e7910a6 0x1f6443a89111246 0xaa407f82f7111e) (w 0xc0c30b861501f6 0xdcc342854081ff 0x1a2c58084c28c23 0x2a6451883530ef6)) (q (w 0x109c53285c10c22 0x20fc3ec884711a6 0x1ec415480ff0af2 0x185430b830301f6) (w 0x3ee17b80d5039e 0x1e6a07fc5c11821 0x248c2138a471ae6 0x15e441f8875108e)))) (q (q (q (w 0x130e2f189248553 0x1b7469480ff0551 0xa641ed816f05ee 0x1e8c3c783030f16) (w 0x28b437d879e8553 0x1d9c1b746699912 0x1d9c334436f8ef6 0x15e417b88751246)) (q (w 0x1d2154c2a91a52 0xe3c2f584a70032 0x3eec218877b0d16 0x1d630a85c10c82) (w 0x9241f381fb1b1d 0x2b9c3cf8b5113ea 0x109c52f88b9137a 0x211c56c88ed1246))) (q (q (w 0x20fc40b887513a2 0x34a403a8579133e 0x1c744fb85270a4a 0xaa47728ba307a6) (w 0x1e8c3c5878f0532 0x185430b82f701f6 0x34fa07dc0d5039e 0xfbc4eb89f11a6e)) (q (w 0xbec3cc835906ae 0x206458982f912d2 0x1dec55589171222 0x1eb432886850d7a) (w 0x26cc4a1897b0606 0x17045198a45053a 0x116a154ca451f2a 0x225c3e084e908ce))))) (q (q (q (q (w 0x32a41f787cd154e 0x2c5c49284710f32 0x22bc5c382f905f6 0x125c2138f1d13fe) (w 0x25ec52282a9146a 0x28cc14e89b31286 0x36946f78aec8553 0x304c58986591602)) (q (w 0x1ca447b88f311ae 0x1904520854f0df6 0x250c4bd85c101fe 0xd5e35e87a31366) (w 0x28dc36e8d111d5d 0x236452043598d7a 0x109c4598ad906b2 0x5440b78357146a))) (q (q (w 0x1e2c3c7829907b6 0x174451982a90f46 0xaa614e8a370606 0x291418186111f29) (w 0x125c4078f1c86af 0x28dc1818357146a 0x149403a8a3486af 0xf4c75789f70a4e)) (q (w 0x363468886bd0532 0xd5c7728f531746 0x28dc04882a90f62 0x185430b80fb1efa) (w 0x293a048c0d5039e 0x1bfc57d40fb97de 0x38cc36b87990a36 0x2a2c73c8e850f0a)))) (q (q (q (w 0x248c4e18957131e 0xbdc3ec89111356 0x2972154ca3d074a 0xdcc30889e3093e) (w 0x20fc58283030552 0x29ac2bc8a3d05ee 0x149403a8a5c8553 0xf4c65589f70a4e)) (q (w 0x36345448a8b0532 0x2a3c7728f531746 0x234c07d87b10552 0xbdc4d587d91246) (w 0x2445358a3d0af2 0x3540e786150c2e 0x1f9441e827680eb 0x2c9c42f8dbf1836))) (q (q (w 0x1e64305860d1246 0xa747c18ba91d66 0x270c7448a4f151e 0x1744044864312ae) (w 0x1d7c30a86170c42 0x24672c8c748113 0x278c2e285751e59 0x80c49287eb175e)) (q (w 0x190c5358a4f1ada 0x320c1ed816f0122 0x1e3c3c583990532 0x185418180890f46) (w 0x153422340898ebe 0x28a41a983fd18ea 0x24674487b105c6 0x359c51480db0d39)))))) (q (q (q (q (q (w 0x80c5bd8917170e 0x2a3c1d280911516 0x21843218a6b1d12 0x22630a86170112) (w 0x1d404486431479 0x35a03ac0d5039e 0x1d452185d10606 0x2a143278a9a8113)) (q (w 0x35e57e8a968123 0x2a3404480910d42 0x1d45218a710af2 0x22603a8a8d0c86) (w 0x2a3432181ab14a9 0x1d45218a710af2 0x9446d28afa8123 0x1e1c352860b0c1a))) (q (q (w 0x1c5435e879f1526 0x15c4649875b0dea 0x272c4b187b305c6 0x298c49188df1336) (w 0x15e44d588af084e 0x15e454d80d7074a 0x35e30b861512fa 0x3ee5f58bcf09c9)) (q (w 0x224407d8ded1525 0x36943cf849b1b7a 0x2e8c54b86fb16ae 0x23ac48b88d301ae) (w 0x358c3ec88df1246 0x266c4e585d11356 0x3417b8579151a 0x290c04480910c86)))) (q (q (q (w 0x35403a8a71151a 0x287c2558ba88113 0x3563b380919462 0x24943b389691031) (w 0x614784857901af 0x22a44e740d581aa 0x3ee58b8b2710ea 0x348478441ab915e)) (q (w 0x27820e7c57912d2 0x24451689e50aba 0x11c69480d5039e 0x258451542038112) (w 0x253435e8b4a8553 0x28b450f89ef0552 0x73c0488c8912da 0x2240238d2901aa))) (q (q (w 0x1fd408287670406 0x22da048c7f50c86 0x1e5206ac0050d0e 0x35450b86fb01ae) (w 0x11c5048a0f0af2 0x189407b89d481ab 0x2e1c4678bf71ace 0x1e1448b891b114a)) (q (w 0x2eca07bca270c06 0x180c08d8785015e 0x3dc52b8a27011a 0xe6451882eb0af2) (w 0x62c3b38443088e 0xd7c0238197032a 0x73e69487af130e 0x149c1cc867100d1))))) (q (q (q (q (w 0x3a7207bce1101ee 0x3dc52b835d0996 0x1dec676875105d2 0x1ebc4c3835f116e) (w 0x18742a5853d0a8e 0x73c023861b081a 0x180c39840f79a52 0x3dc3428a27039f)) (q (w 0x1d9c4c38a311a52 0x1d9c4c38a311faa 0x22432187f501aa 0x862048c7f50122) (w 0x35612382430566 0x92c20d81a11a6d 0xe7404f838504e6 0x1ef43e287dd1026))) (q (q (w 0x343c43a82ff05fa 0x15e44cd89cb12c6 0x174424d885f14e2 0x381c49587d7114a) (w 0x2a146b38929119e 0x248c4928b870b56 0x29c42bc83eb17de 0x2a343218a55151a)) (q (w 0x3daa04fc0911486 0x3de58b8b271a1e 0x23243118f9f0abd 0x1c343f4889901ee) (w 0x3b343ca841d0f32 0x258c3018459159a 0x27fc542899b1396 0x2f4457840f78af2)))) (q (q (q (w 0x80e3ca892511ae 0x2a5c19186fb03b2 0x3dc54d8ba307a2 0x29c45468a2f068e) (w 0x290c0448a19013e 0x24454686430122 0x24944118a0c8113 0x1af450b8f090ca2)) (q (w 0x2465058eb308b2 0x27e76c8e591381 0x1e8c04f80d70f3d 0x87c50980911436) (w 0x283c2bc86170c2a 0x2414505804707d6 0x1af43288a208123 0x28c45c38eb3084e))) (q (q (w 0x1e644928a1f1362 0x185430b87671912 0x12204fcd29008e 0xe3206bc72d0da2) (w 0x27e04f80f78ece 0x122c4f78ed11289 0x2884627891f0b82 0x28b42138c89143e)) (q (w 0x32243cf8925170e 0x149c2928fdd0ece 0x2f7435e8c871a3a 0x6143d1878b0f1e) (w 0x1fd40488d29013e 0x1dec7098e268123 0x27e3d685c10ae2 0x244082424b8d0a))))))))) (q (q (q (q (q (q (q (q (w 0xaa62e28e2c8123 0x1bd47f58ce31f31 0x38d446a80650ade 0x109c23a88af0b92) (w 0x28c44d88a2105c6 0x261c30b86430af2 0x34a402386150496 0x11e3b38a290ece)) (q (w 0x11c51489870719 0x1f0c58440478ece 0x368c5978c8d1106 0x22945c388cf1a1e) (w 0x15e45d889171236 0x1d04265424b8c06 0x2e3c5e642b389f6 0x6ec043862486a7))) (q (q (w 0x2c4c467859b0afe 0x246c4528b871162 0x15e45d889171222 0x33e2043cd6f0c06) (w 0x1e643ca83e70dea 0x21e0438d1e86af 0x1e6423a83ed0495 0x2c4c59c8da30afe)) (q (w 0x245c48888a51162 0x29fc527900f1762 0x34a42bc8725010e 0x2cda043cd2d12e6) (w 0x1e84704424b87ce 0x1f72043c089010e 0x6ec6f787e90a6e 0x232c47b89250ab2)))) (q (q (q (w 0x190c2bc8c41093a 0xd7627e87b686b3 0xe401a80371a75 0x202c3f58aa4806f) (w 0x157409d4039914a 0x21c127413b8d16 0xe601c89d4871f 0xe444188cd1965)) (q (w 0x190c10d80370ece 0x2d7409d86fb0af2 0xd6201cc4ad11ae 0x1bec319825f10ce) (w 0xdc04380391196 0x190c6948579071e 0x8a424b8c548073 0x252c1ac40879112))) (q (q (w 0x1bec319883704be 0xdc01c80871196 0x190c6948579071e 0x8ac05d8e608073) (w 0x1fac53c84550e02 0xdc46b88a51062 0xb540f286430af2 0x1c3a043cd230676)) (q (w 0x2d7404389a70676 0xd62043c8d71062 0x20dc04388cb04be 0xe45b786fb0c66) (w 0x190c6948579006e 0x18a201bcd1f071e 0xdc6d040398342 0x21e0d18624806f))))) (q (q (q (q (w 0xdc6b7413b8c0a 0x5041cb40379a5a 0x97e24d8c8e8453 0x236a19dcb1904e1) (w 0xe3e70a80690282 0x7c473a86e3109d 0xa5c7e88f14873b 0xc8a1cec39d03ea)) (q (w 0x2f741ce84318ee2 0x13f461a439d878e 0x119e4cc861c88ab 0x1bcc2938e4502f2) (w 0x1bca22ac4fd08aa 0x13d470a447195ba 0x373c30e814519ca 0x1ec0a484711e32))) (q (q (w 0x127e04481f108aa 0xa5c14a8fd10721 0x22424f81f51c02 0x17b46e78144893f) (w 0x115403d814908e2 0x1ee70a83c309ea 0xe4c1358ed50815 0xca41b280a9072a)) (q (w 0xe7424f807b0646 0x1ee04480370ece 0x2ac48058fd10acd 0x38747b183950282) (w 0xe761368017078e 0xe645188c2f0f05 0x17a40a38dab194e 0x148457486f512da)))) (q (q (q (w 0x1d9c2b383190d7a 0xe7413681ed03de 0xe76044803700f6 0x3c6222ac98114d5) (w 0xf0c1e28ac312da 0x1bb21e1c0891ed2 0x1d9c10b82bf0582 0x9b41ce81d70786)) (q (w 0x1ee044803700f6 0x38040fa82951c81 0x2b407885ec873b 0x52470a831f09ea) (w 0x132c0328eb68787 0x2240bc80150816 0x11c627e803700f6 0x127e38a826b1ead))) (q (q (w 0x127c3b3847111f5 0x11c6044803700f6 0x12ae06180e50159 0x52405680f115a5) (w 0xc846728f1881e3 0x3c60a484ab01e2 0x385c36f84f50661 0x11c454a80f11ed2)) (q (w 0x127c3b383630536 0x3c6044803700f6 0x38c214dc5791709 0x2b5229bce1709ea) (w 0xe7425585370786 0x3c42388149152a 0x1ec0448767093e 0x1d1470a40f1806e)))))) (q (q (q (q (q (w 0x1c4c0098147072a 0xe76136849f1eae 0x22401b807b01e2 0x1794233896a80f7) (w 0x39d42938521028e 0x3da40f8838f11b6 0x1b32078c089078e 0xe5403380631c02)) (q (w 0x3f743ce438f91b6 0x7d414b8e748787 0x3c41c781412016 0x22401b83c700f6) (w 0xa24218878c81e3 0x52472088db156a 0xdc1e3807b01e2 0x2c4c79d40f18112))) (q (q (w 0x28c430187811222 0x3e9c16b84550ece 0x3c603d80f105af 0x38741f38bed0785) (w 0x321c80581d903a6 0x5c63a8e750d7a 0xdc04483c700f6 0x3c603d82d701e2)) (q (w 0x1e044888b130715 0x28c451386031902 0x61403d87671452 0x248a1c7c03701e2) (w 0x288c654834d1772 0xe3c5358a6d14e6 0xdc03d80f1030a 0x1ee6eb8ca8806f)))) (q (q (q (w 0x3c63cc8ac717ed 0x3dc54741858c06 0x1d9c7ea8a2881ef 0xdc77280f781ee) (w 0xe3e3d28cf0869b 0xd3416b80370112 0x1bd4766879c85af 0x1d4c1f38051003e)) (q (w 0xef40a38e7717c2 0x3c642f380670dc2 0x1a1c45b8ad31c8a 0xd363d7872505d6) (w 0x1e5449288a51741 0x2ec4d18ecc8787 0xf9c0c287990046 0xba47ac80651f1e))) (q (q (w 0x1c941e186f512fe 0x1a1450386030af2 0x28c43d781cf14ae 0x1d9c01b8ba30112) (w 0x1b8400e443185ae 0x234478c826d03d6 0x1a1c45b8ad31c8a 0x1d9c2188a26803b)) (q (w 0x6f20f5c7671446 0x11246af85731dae 0xef40a389710eb6 0x179c03380630dc2) (w 0xda445b82b31e32 0xace3d782eb0d0e 0x7ae3b381eb1451 0x73c52b82d10785))))) (q (q (q (q (w 0x289c51886030af2 0xb5c5d187671446 0x73e6d081eb006e 0x38020d4c6430351) (w 0x295c05483950566 0xd7c1dd832505e2 0x6a60d48a6483d7 0x3804450824b0721)) (q (w 0x6a4301834d17ee 0x2bc1788ba303d6 0x15e41af83bb064a 0xace67b8e008497) (w 0xf9c52b81850351 0xacc1ca83910152 0x9ec1788ba30496 0xc9405782d70f5e))) (q (q (w 0xdc1af80890776 0x17220d4c579039e 0x7ac0fa8a5b00ce 0xbc416b839d003a) (w 0x2242bc8037039e 0x3abc52b8a5a803b 0xe5438186c50152 0x190c00e82b31502)) (q (w 0xbc45d181a9150e 0xc9416b87af04f6 0xdc1af80890776 0x110a00ecc9d039e) (w 0x2c5c1f388c91ac2 0x2a3c8078bf7030a 0x1ebc00e8a6b14fe 0xc9405782d71746)))) (q (q (q (w 0xdc1af80890776 0x40c3c2401d839e 0x226775878a806f 0x28a2081c29907c9) (w 0x2d3c65441858716 0x1afc51641a98c52 0x14a478141cf9456 0x27344f741eb8f26)) (q (w 0x281c5158a1f145a 0x2a2c4b389fc8497 0x92e7ee824a84f7 0x2a22159cf971269) (w 0x31345aa8a4f04f6 0x61449289271826 0x148c17a427b9fba 0x2642168c4d509a6))) (q (q (w 0xadc17642d79702 0xe5215bc75b0ea2 0x82c12242f58c1e 0x9121c5c2e1069b) (w 0x1fc1ae439d8432 0x82403b435d80fa 0x8261ae814715a6 0x33821aec38d1451)) (q (w 0x12c12343bd828e 0x2a242138a5e8787 0x1e8c04443e594da 0x1d9c00e835d0863) (w 0x28b46558a2088ab 0x119e51188d71456 0x119c238c9250309 0x207a22ac4550ece))))))) (q (q (q (q (q (q (w 0xaa2233c7b106d6 0xf92154c36b0372 0x11c69643e5970e 0x1154023c0750122) (w 0x272403c4075803a 0x2b4c133825d0123 0x18f404785e684bb 0x99e15a8758811f)) (q (w 0x3c5c24b84751d41 0x11565118a291442 0xe42255c3bd0039 0x15a404745378206) (w 0x1c9c3b384ab1362 0x7403a87ad0d0e 0x9040a088688957 0xaf474583970722))) (q (q (w 0x8c22a6c07d0102 0x8c60a080690206 0x153422b88f90bce 0x12c77e82e10d0e) (w 0x743d686870e4e 0x1bc22b3c0750956 0x23e412082971e32 0x159c6d58f5508ae)) (q (w 0x1c9c02587671dfa 0x1f400e87ad0d0e 0x90603a84ab05c2 0x8140f88ad30121) (w 0x9041b18245048e 0x1c9c02584ab05c2 0x7403a87ad0d0e 0xe5c1358d428123)))) (q (q (q (w 0x115c47c823116b6 0x1eb417086870a9a 0x153c22a42059dfa 0xf9c6d587590463) (w 0x26c4170804b040a 0x1c9c04886150c2e 0x743d687670d0e 0xb043ac420580ea)) (q (w 0xd8c3bd82450c56 0x185c4d882e1040a 0x1c9c02580910c2a 0x743d686870ece) (w 0x824391409180ea 0x121c10f420580fe 0x180458388b90d22 0x281424389ea843f))) (q (q (w 0x9065398a651436 0x22bc5c38b271539 0x2b3421384950c16 0x7c01880510c86) (w 0x22e43488e891f22 0x3a545838e870026 0x185430b84290022 0xc65088ce2803f)) (q (w 0x4c028c4850855 0x109e66e8adf0036 0x23e04785c50c6d 0x23a214c2970d99) (w 0xef44d8408f8f5a 0x3bf400f808f0ad2 0x7403a80910ece 0x33e44838078803f))))) (q (q (q (q (w 0x40c65a8214877b 0x1a416e8753058a 0x1eb412e85e70282 0x23c2b787671dfa) (w 0x7e47234103803a 0x20448386e100f2 0x3b643cb407980fa 0x7e649289171556)) (q (w 0x153c08183e708a9 0x1d400e8767011e 0x3b6a081c01f0122 0x14042f242dd91ae) (w 0x97416282150036 0x3ebc1de87670102 0x2b4c047874d0ade 0x14c0488075003a))) (q (q (w 0x23e081801f0102 0x288c16e81f9143d 0x24cc35e80311442 0x28c4118840107ce) (w 0x1eb404783e70802 0x24403a801d1dfa 0x8a4671408f803e 0x7e66a185368207)) (q (w 0x40e13581030d69 0x288c0c282dd1249 0x40c3b38a311442 0x24403a801d1dfa) (w 0x5c417a4215803e 0x256408e8cbd01b2 0x8a6656879881b3 0x36472082318732)))) (q (q (q (w 0x18c431586bd06de 0x2343d687590ea6 0x36600e8efd1462 0x1e672e848900f1) (w 0x1e45108edb1445 0x1af43c183991c82 0x288203cc08100a6 0x288c35a82dd85ba)) (q (w 0x248c46b8b2700f2 0x28c406c8799124a 0x100415a82bf0576 0x3bf4047821507ce) (w 0x7c0488075003a 0x28a46408eae80f3 0x1d9c5188a211446 0x3bf403c86f50e2a))) (q (q (w 0x1e600f8075003a 0x5040a48e012015 0x38d2047c3930722 0x29cc5478a65178e) (w 0x2fa41f2892481b3 0x28845118475030a 0x40c63a80d981b2 0x10a2047c08f0732)) (q (w 0x385418c8e4100c6 0x11c20c2c8f90ea6 0x288451184750bc6 0x23c24f89330d7a) (w 0x1e404887ad0ece 0x1d400e8efd003e 0x288c7c58af2842b 0x3f5c0ec8c751442)))))) (q (q (q (q (q (w 0x15bc3a18e150632 0xaec0c2849f042a 0x3bf404783e7056a 0x24403c8767003e) (w 0x1e600e80750f5a 0x31d41c8839901b1 0x1e438a82bd0586 0x7477e801f0ece)) (q (w 0x18d457a401f80ea 0x12a03cc7ad06d2 0x1eb434381f70e4e 0x185430b821e811f) (w 0x15a401887508123 0x3660488209043e 0x1464e484ed00a1 0x1d643a882e90de2))) (q (q (w 0x3bc650821f0ad2 0x1d9c0488ad301b2 0x23c77e87ad02b6 0x39747c740d9803a) (w 0x264c30b82a8830b 0x6dc211806883ef 0x3c4e4863d090a 0x8562b487ad0812)) (q (w 0x109c360806700a1 0x328410f82151a86 0x7dc0488ad301de 0x23406c8767030a) (w 0x7477e801f011e 0x15142f2405180ea 0x7dc0488205043e 0x7c0478767011a)))) (q (q (q (w 0x14603a801d00a2 0xb7447586c50d49 0x9741c840d998ea 0x15bc78282750c62) (w 0x2a22077c2e31f32 0xb746c041859d5e 0x132416b8eda840b 0x8120c2ca21030a)) (q (w 0x1322102c6bd0732 0x924162425d8e06 0x9740c280d903f6 0x814220833903e6) (w 0x1eb408180ef0d7a 0x1d9c511824105c6 0x20403e83731dfa 0x7c028801d011e))) (q (q (w 0x23745be40d980ea 0x28842648edb11a6 0x1bd438a80ef98ea 0x9043b38a2301b2) (w 0x20403e8373011e 0x7477e801f00a2 0x10bc31e405180ea 0x3662b486150eb2)) (q (w 0x3be077825d1455 0x1c4c018821501b1 0x87c0488a2301de 0x23c0468a3103ee) (w 0x1441fd83f707f2 0x1d400e8efd0f5a 0x6e40544031803e 0x1461dd8aaf0886))))) (q (q (q (q (w 0x56c23386870119 0x38043438078811f 0x23c02580a9072a 0xd7c192805107ee) (w 0x7c01882f10776 0x11c00e80750f5a 0x185c104401f803a 0x3c0c2b589448063)) (q (w 0x17043d1878f0796 0x2242ba824a80a3 0x1d9c00e801f0f46 0xd7203ac76706ba) (w 0x743b3807500a2 0x192c3524051803e 0x1e61e3878e80eb 0x1443b3835d0f46))) (q (q (w 0x1c543ac4051803a 0x23e34282391362 0x2461b7811901fd 0x133430a8e27011e) (w 0x1d9c3bd85710062 0x170402886850f5a 0x102a018c01d003e 0x185c047cdab04ce)) (q (w 0x1d9c2b88031099a 0x7c02886850f5a 0xaf40fc4031803a 0x8e44d887590eb6) (w 0x185c71380910d0a 0x3bf42b884cd0c2a 0x1a143d687670ef6 0x7400f85c100a2)))) (q (q (q (w 0x62431f40318062 0x254a047c08f0c2e 0x23c018809f0c2a 0x1eb434285710ece) (w 0x7400f85c100a2 0xc41c780f68063 0x150430a88a280a3 0xc40288a570d0a)) (q (w 0x74023801d003e 0x1eb43438726803f 0x11e78284428063 0x146345836d1d19) (w 0x23e3518cc70f2d 0x24637c86bf0c8a 0x1ad204fc2610729 0x7a06cc2650dc2))) (q (q (w 0xcec1cb40ef8eca 0x40e619879481ef 0x169a0c2cadb1c61 0xcc3c7800b1a36) (w 0x2e005859e8067 0x1aea0f9d0111479 0x5b42d141f792a2 0x10620dfce2d037e)) (q (w 0x1b1454d41f9834a 0x6b462b42059526 0x85664389548413 0x87e221892d088d) (w 0x91a11cc1a1136d 0x1d52120c2e703e2 0x120c35b85230562 0x1d841c1424b92a2)))))))) (q (q (q (q (q (q (w 0x99e32684b484bb 0x3c6213ac6e511f9 0x10e471642b581b2 0x16f42d042bd8866) (w 0x1942408978858b 0xb76251846285af 0xbc628b85110c45 0xc6615c8aeb11c5)) (q (w 0x2a3a19dc36719e5 0x134713436f96aa 0xb86170867286e7 0xef61aa804d0715) (w 0xf96222810f0881 0x1e2a143c2870d6d 0x18a210ac78f042a 0x156c2498be30472))) (q (q (w 0xa640b783e28473 0x11042238f051e36 0xd601a8c6687c7 0x35c2204c5391e7d) (w 0x11d45314423873e 0x10a612c86a6884f 0x10ae16986c30e55 0x862217c28904e1)) (q (w 0x115625c843383a2 0x1d222bc0490e51 0x24f43a944678492 0x109c53844718dc2) (w 0x121637c8bea88eb 0x121e52189d31431 0x12263c787330f25 0x385c069829700d1)))) (q (q (q (w 0x1e8c3c54493864a 0x12ae1af8cba893f 0x12d629f854b0c7d 0x21d43f08d471035) (w 0x2f344c2830b076e 0x2fc45938645176a 0x132646a8e3f03be 0x8d2266c4a31e85)) (q (w 0xcd4517450188ca 0xd9c026895b0236 0x129c00c80f28a23 0x20416088f905a2) (w 0x1352160c3350432 0x83433b8d5f0ac6 0x42e026810b0582 0x23e42b1850109a1))) (q (q (w 0x19d433b8d5f1586 0xf341dd81d5041a 0xf3c51f8b990aea 0x6b419284390216) (w 0xc9c0f6822d0372 0x75602683670aae 0x149c774875b0469 0x3ea211ac46507be)) (q (w 0x8d4268854911f2 0x1daa11acd5f0ac6 0x28fc0ea82350416 0x6b421c85750216) (w 0x155c5cc804d0372 0xc941e783cd0776 0xd9c193822d03da 0x1c64280410b8a22))))) (q (q (q (q (w 0x12942b1867909a2 0x394266803c83ab 0x155c5cc81d51002 0xb7c175832703da) (w 0x46c66284370aea 0x91421a88e90b86 0xd9c192804d0216 0x8d6074876a83ab)) (q (w 0x39c01e84a11e85 0x75411a88010ed6 0x10dc21a85750236 0x7b4085824505be) (w 0x13419283270aae 0x81c121410b86ce 0x8d607981d583da 0xb0678d8f4100d1))) (q (q (w 0x135426981b30a46 0xcd61b3804d11d2 0xb7c1228b4d087d 0x8621e6c08100fa) (w 0xf34122843f065e 0x33342f78a7c865f 0x3ea4344810a879f 0x4242e383671732)) (q (w 0x10e61b38b98886f 0x1e12084c1090215 0x340453d44cd999a 0x13362668917170e) (w 0x42621b86830211 0x134221bc4cd1535 0x140625284cd8ac6 0x83610682df0489)))) (q (q (q (w 0x144678d868100d1 0x33426a84d30a46 0x6b403b88e90946 0x3afc08480e50326) (w 0x1de3418367009a 0xcd4061876901e5 0x83403b8801094a 0x4241b3804d0d06)) (q (w 0x1a4172832e80ef 0xcbe053847b1e36 0x200407982df0699 0x29c19784d30942) (w 0x30c0668107046a 0x1dc0848367009a 0x1e4c1ae40f38216 0xc8403487f30a4a))) (q (q (w 0x389c0c980d503e2 0x1dc074804d00fe 0x3cc0d688e9019a 0x3a4a11ac10906ce) (w 0x6b466282350036 0x42402680f300fe 0xf447b640f380ee 0x15ac31c423583da)) (q (w 0x2fd41cc8436865f 0x8d406d83df031a 0x340461d89e6866b 0x16521a6ca7114f6) (w 0x2a121e7c579079e 0x14e41a6c18d069a 0xcbc19a84cf0a9e 0x654345868901b6)))))) (q (q (q (w 0xd32197c1930a22 0x133c2a7856b0a3a 0x36c19780a708f6 0xcbe0c985110d16) (w 0xf4421f82331ed9 0x245c70d836e866b 0xd3645088a511ba 0x1bd41a683cf14e1)) (q (w 0x1bac557826f0d76 0x14a435e8335150a 0x1f40558639031a 0x64c2888067032a) (w 0x12f425384610036 0x334197848b0976 0x3940d688e9015e 0x4241b3804d00fe))) (w 0x3cc345868900ee 0x157 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,123157383282747),(4,15089733908562725355524),(5,9445872513348911431893),(6,136355080093915),(7,129758010237125),(8,113261375897747),(9,113261375938718),(10,113262785314974),(14,1121522766086627540),(15,136904634491092),(16,145140366901257),(20,1116927346164015145),(21,810733705035423890),(22,12080996517),(23,129758144454851),(24,1121528813467279513),(25,77380587629354282248241298),(26,23575750718061234689818640),(27,37782326334113491792052244),(28,1585320400517603359),(29,131954281685163),(30,106663500767378),(31,106663836401810),(32,109414427410578),(35,77378779596217534916264096),(36,12396644407632502292552),(37,13423018121),(39,11275534473),(40,9187383869000824176793),(41,126457663258823),(42,792349332368104214747746467899),(45,7121258459103539544200),(47,15089778950057228369924),(48,1342130966160039973),(52,13691617436),(56,14942214005766452543494),(57,128657827389637),(58,13355938164705535516714),(59,69822882543156711306502295),(60,140754468430005),(61,58830784995350),(65,1139516821147672730),(66,52178243255081260601996605983754985491),(67,1585320401322614809),(68,140754468823227),(69,106663836426386),(70,13423149193),(71,4058770143806306730046),(72,62129588224062),(73,633898146676441619514552549552),(75,22951403539),(79,846779545894019226),(83,106663500767381),(84,116558635663509),(85,4300368546207333079240466635104407),(89,1612350796187099174),(95,10182836931263069331474),(96,10182981046451145187346),(99,1914091971288031279),(106,574473698252265855907775398024),(107,7464758664006427670311952148135984),(108,1085498367852109997),(113,1252017190694215698),(118,86871620378770),(119,16711901396),(120,50583239639060),(121,70125113998060368600178839),(123,8633932013241286017178),(124,231454580465737),(125,1032497610029993780726429556818),(127,9445854494552757969056),(128,138665304511909035328179175432),(129,68726859464764),(130,16711630906),(132,65591642174505509195030679),(133,70125113998060368600178836),(143,65289373781066162262687892),(157,1585320400852852761),(162,8855500134100697202890),(165,1541591888941272553707278082113540),(169,199567937781810),(173,1121523865665151129),(174,479138343779737030453533028276460467568644),(175,11806208975238511067165),(187,22951829571),(188,14698496159),(193,130869577573471436820176918),(194,9445872496855297253523),(212,481941791487688736),(213,849282484215757500041359171666),(221,210013633650735),(222,1008894837821505688),(223,4543794605697329732208646329409672),(224,1008911880453062808),(231,131957100298349),(234,70124486763725866201800840),(237,25569378366),(240,210563389628466),(241,15680214383551335211049),(244,10773132750418941878306),(245,9335115465171859439803),(249,93095774477393747963609190),(250,94569275629730),(251,1071985917353828522),(252,96717644530288698296041501),(255,954852741670437013),(256,1324083581899038754),(257,1139514067200565284),(258,138555110015085),(260,58337681405927365620785305),(262,70126220802706440843501704),(263,977384485380456601),(264,9445818463006825767088),(265,1035923583082487970),(266,77380587588830130530107572),(267,1035927981531660455),(268,1035927981531652258),(271,5192920838652308857113610638590108),(272,1053954476615459010),(273,139104395993276),(274,2064508),(276,68726725001276),(279,15385080012813586153514),(280,103912238317630),(282,626461740068100451349329838226),(283,15496328000625061617717),(284,33618462743591284902146863794319366817671769276420),(285,126034132639500296744484900),(288,72846340749793457857699976),(293,4888650045274046785104982274752687),(295,16712073328),(301,6369414459848786694579663816376346),(302,11584929111147557642266),(303,196819964190787),(305,71335294173754012357468323),(307,6912761906),(308,855787295844212909),(314,139103993028781),(315,1342132618984276011),(317,72544183289037726179196998),(318,11363464596172608577555),(322,1769969080590188548),(323,8781713157803979710637),(333,50583239704596),(335,1342104578082299938),(339,14020390286112150356027),(340,75263934175138629668774024),(341,210030746722351),(345,58830784872510),(346,8892402629446834282683),(347,633898146602654634422681567400),(348,1459212463790161989),(350,636366469308239144121206513800),(352,61662338072320388378099860),(354,959377234703098004),(356,810733705035440277),(357,6490940593293536096501609198829630),(359,3407982),(360,594281344819634416248291901576),(363,959379434062119058),(364,11216124826914795126824),(365,11216124835161333678124),(366,1040442578087477443),(368,72846562137745039782396073),(374,864788446912544936),(375,1080961229026328744),(376,193520556679237),(377,139103993036956),(378,103366643802266),(384,163425616528745694349412581380),(396,3320792278522405650501),(408,8707921669113421209787),(413,65289410719595254227607702),(425,210564866203708),(427,210022493020323),(428,571693154003937181924538006627582042226692),(430,138554573111478),(440,614082641869839596455638401188),(441,574473699432974590558946533529),(444,22951927878),(451,855787295844212911),(453,72846340749794557503545480),(454,138554572718183),(455,139104932602043),(462,4706088536082561923127191480320136),(464,4612100382032457539620),(476,1541621604640814286542195166150660),(478,72846340826355751168843929),(481,70125077064037075755761816),(486,574462515836017383675710931080),(487,841875397305817554864799653908),(489,139101912703165),(494,227806659927713056307292815380),(495,14228742341),(496,76171108344352201986490524),(497,633901471185425953764293410992),(498,77378373754336014173937813),(500,188023401308233),(506,193137991266184144307630505990),(514,105565935583414),(515,7261894953888395529930011390181423),(516,594281344819616400200514977928),(520,12986944727637276745789),(526,25636069407),(528,11584848046354197815322),(529,777493448134444314532340260914),(531,136352864313413),(532,60153611234756722313895573175625154594),(533,13577312605488443564077),(534,959372836052836505),(535,1053937981793280162),(536,1139547610694820027),(537,1035927981531652261),(540,9334921795542260588692),(550,22951796803),(552,1585320401322909727),(554,38552277329681633377334761016601665689),(555,7464758664006427665808352520798280),(556,8389533799),(557,126034132625999394608021571),(559,119860593516741),(563,13356212885382383886439),(565,31057935743269785079670584613980085083178251894788),(568,9445818464107142906029),(570,136353670561861),(572,11953868503918762827842),(577,112163609419970),(578,199019188805706),(579,74960263815619088436625428),(580,139104396107964),(583,13577312605487772573765),(585,71636714043979869497786549),(586,56631426146377),(588,12986944727638283378719),(591,139104932954337),(596,1139547610761666747),(597,1121513418157105309),(600,1558296054712672282),(602,9445809449759787311264),(604,70125113998057619821199513),(608,72846562344929316084162736),(609,1725007315579273284),(611,3800443657084633423922),(612,8458074322074875739739718055673860),(613,1085496717511090332),(614,70125335413043445706031240),(629,932357836096700611),(640,70126220865768382243831944),(646,1558295504352813082),(648,505137873709823067874733064348),(649,193520556679200),(664,96717644530287598717304857),(666,68623667174746010257258095112324513798),(669,8560262141533687939208),(680,1603350193397932105),(681,68010047216058077268836488),(682,9445818456959444754633),(684,1585329197751640141),(686,9187487477632924459161),(687,12396716465226540220488),(688,12396716473473078771788),(698,1153058407294771353),(699,1612347497383510054),(702,2892123),(703,1531274456545533971),(711,1860040527677186101),(717,1531292599292960773),(741,2287666511907509387284),(780,15034212570),(781,15034212527),(793,436895897461628957),(803,195717969240100),(804,195720317820963),(807,37782547861691507384213557),(809,15385147558010427162674),(816,4612122903329330503705),(818,8892344072205176938656),(822,11806353092076055732249),(829,136904298897604),(830,138550679838823),(838,1071985918628978861),(842,62129655603248),(846,869295345141883030),(869,209463475404832),(874,32342565996738579257557024),(894,12544222866021097578525),(909,1062978718233215141),(911,112161730027669),(919,17),(926,9445854489604955480217),(932,117111478722713),(945,237501088940082),(950,1121524415421202592),(953,1116998272784769085),(954,1139543212715155643),(968,76473450290566917829034137),(973,210014103412795),(990,14351864145614343290884),(991,13355951675504417628234),(992,14499438098204019703812),(994,14647012050793696116740),(995,14794586003383372529668),(996,14942159955973048942596),(997,14794631044877875544068),(998,15089787958356128956422),(999,229254751617060),(1000,2941038),(1001,187473309761572),(1002,58830784970802),(1003,3547457),(1004,227055728476210),(1006,14315015698961427202052),(1007,3416427),(1008,14610163604140780027908),(1009,14794640053176776130566),(1010,14942204997467551956996),(1011,15827585656013958889494),(1013,3449141),(1014,14610172612439680614406),(1015,14646976031894496624658),(1016,127243058445614023782727747),(1017,72844901930781155104465056),(1019,7),(1020,3252501),(1022,3350805),(1023,3186967),(1025,27917819963),(1027,1080994217730908366),(1028,93091309811315878329204756),(1030,10182981076687983411221),(1032,1711436585461309493),(1035,233103042428978),(1036,231453774987314),(1037,1947341606001797778061369811271684),(1044,3252519),(1048,3449129),(1049,1751943139087859728),(1050,3186987),(1053,229253677752355),(1055,235302065684530),(1060,3514715),(1062,3416373),(1065,208915598319661),(1066,819738698890780713),(1070,3383611),(1071,3416379),(1073,12765583798204147130397),(1075,5),(1079,8302034751047790207129),(1080,3383643),(1081,3416411),(1082,229254751731762),(1084,3219781),(1085,3252549),(1087,7121285486198861906070),(1088,846777347407716521),(1093,3514697),(1094,1035932929870848162),(1096,3219787),(1098,10441334570166161858626),(1106,3449173),(1109,1932097572630560800),(1110,188572754477088),(1112,231452701007907),(1114,14698537114),(1118,633898146676459625116834734236),(1119,486442641329258546),(1121,58337459986447837324140680),(1122,136352462291090),(1127,3514721),(1130,3416421),(1131,3449189),(1133,8633923006041897058458),(1134,3383655),(1136,24092983358),(1137,1486237360290619461),(1139,3383659),(1140,65289410679062857581273236),(1142,3481963),(1143,481941791554814022),(1144,16912932988),(1151,111225344855154132972478505),(1152,819738699427684405),(1153,59152836567704570843141095777907113990),(1156,1387144423317872681),(1157,8670956121723435049160),(1158,9150593983987880329397),(1159,131407344656581),(1161,1715924790516776992),(1162,11363757331797856657449),(1168,1121498024120844312),(1175,1720568578212331599),(1176,1153060609002545301),(1178,196819762864198),(1180,1153060609472340074),(1181,932356736383549611),(1184,210013902397502),(1186,77379554463061318086918296),(1187,71032472549158379721228440),(1188,792354167776189725485709090869),(1192,13624737989),(1198,65289853509026811628535944),(1200,508965586127536169),(1202,15532464787827211018276),(1203,13577312605488443564073),(1204,102266796671027),(1207,1612349146650714147),(1210,195720318378052),(1214,136353267695774),(1218,195719647174733),(1222,210019607330998),(1224,196819762864166),(1226,126458804101314),(1228,122609439637699),(1230,1058468521871622306),(1232,1085498367852232860),(1234,23891640325),(1236,15121510078609214046209153087049875460),(1237,1878054926186668085),(1238,62129789788233),(1240,113261912899742),(1242,15532644931812305838116),(1246,4169446090902021226537),(1247,1751945887061426180),(1250,11585118260682169860122),(1260,986392784549527711),(1273,9335110950575706284185),(1275,1080994218401947820),(1277,9298240003517845979294),(1279,6912884815),(1290,563010433809350718),(1308,25692699261632521009700884),(1320,563009331411722281),(1321,69293757435607832186108712034486059014),(1323,1121528811856863385),(1352,517249968631458561703352963798508599558148),(1359,65288746528717261354745992),(1360,1071986469458452675),(1361,3121509),(1363,14462598659850004201478),(1364,1582191371073917402547305542893572),(1365,1711436585125814325),(1366,1711436585461358645),(1367,869299194237984922),(1368,139104127639708),(1369,195724143591522),(1370,8744810636617775857818),(1371,1541626551262151142884897198227460),(1372,63478344985926690733771271677411377156),(1373,1342104577746755623),(1374,1541621601013594069809542570573828),(1375,14499483139698522718212),(1376,1582216129875072045039775274549252),(1377,1071985916615409820),(1378,1139541013624758459),(1380,10883876259756947587076),(1381,1896066026362380313),(1382,56631023542345),(1383,3481957),(1384,8781650092566125297735),(1385,122060489056403),(1386,986391685037809818),(1387,1139539911898521773),(1388,3481959),(1389,140754468577483),(1392,1630363545428901930),(1393,1544803397839364149),(1394,1630371791967707210),(1395,1630365194897940522),(1399,846777347407683748),(1400,195720318345252),(1401,1603335349118509092),(1402,1121528812863496361),(1403,196819762864207),(1404,1153060608667033781),(1405,1582216135013560243774555336785924),(1407,188023401308239),(1408,1603343596663513133),(1409,3137879),(1413,195719982514212),(1414,229255087161380),(1415,13208364209366475857993),(1416,1711436584387829820),(1417,3383679),(1419,3416405),(1420,104466155413658),(1421,1801489330850717719),(1422,3984960641266122113097),(1423,8892407134146174632096),(1424,3615944689499939045396),(1425,72846340934452039373889689),(1426,77379554359467530467483801),(1427,3416445),(1428,118761551667395),(1430,1531270607113986073),(1433,1139515171880214682),(1434,77380144655278989221634208),(1436,27716632655),(1437,8892402629444485013660),(1439,118761551667401),(1441,230905831235613),(1442,139104396091548),(1443,1607825203843858440),(1444,25636249679),(1446,113262516822174),(1448,196820165517350),(1449,196819494158374),(1450,196819964190790),(1451,196820165517382),(1452,3121493),(1455,8855491124148300513383),(1457,37782326334113491792052260),(1458,122608030015637),(1459,25636429903),(1460,140754468479157),(1461,1711436584387567645),(1465,101167217778845),(1466,3129535),(1467,869297544769216676),(1470,1612349146651181129),(1471,1612349146919657545),(1473,3383639),(1475,3449175),(1477,5503500350),(1478,56630352355390),(1479,3137917),(1482,76473450290568017609162921),(1484,1139516820946329748),(1486,68010047216050380687458440),(1489,16980517057),(1490,136355617038435),(1491,57491281263333675548262985215131041796),(1492,68725651284027),(1493,196271215050844),(1495,93090424349585941761245209),(1496,1711436584052072501),(1497,1715922041267961876),(1499,188023401234505),(1500,1878102211830980715),(1501,3984938119419493163028),(1504,11363460092572981239833),(1505,16118471665027722502496899308154044420),(1506,1058448727910678691),(1508,1067456478330593434),(1509,139104932995308),(1510,208915598762044),(1511,195720251088973),(1513,1711436585126076501),(1514,1139542662825083037),(1515,139104396083425),(1516,1711436585058926652),(1518,140754468823221),(1519,77378373745326066475860128),(1523,25636511851),(1527,25636118587),(1529,918840439406518426),(1532,34156102471260894323499061),(1533,960756323050346804231322861572),(1534,186923151433796),(1536,13577312605488510672937),(1537,828762940978290711),(1538,1585320401322909721),(1539,7584178244),(1541,231454446207044),(1542,11363464596172608708628),(1543,53881573261362),(1545,3449191),(1546,3137895),(1547,1585329197751697481),(1548,55617340003330373889319048),(1549,11585118262331840045098),(1550,25636511847),(1551,1603340847884443689),(1552,118761551200325),(1554,1558330689396105298),(1555,1612350796187099206),(1556,446469076539516715548335977590522587971590),(1557,2271830445472209030954462866440196),(1558,563003285909766176),(1560,68726859595868),(1562,8855500134100697309386),(1563,62129588412489),(1564,15975150614599996686372),(1565,2892119),(1566,64080005230593712703373458),(1568,495452590436925510),(1569,495452590436925513),(1570,62129319854153),(1571,15385354707098933878834),(1572,1603343596931948585),(1573,196819964190793),(1574,3481969),(1575,62129319755838),(1576,62129319854130),(1577,1544791303614152742),(1580,7527118359970660556956),(1581,9445872513348911407290),(1582,2809966),(1583,1116998264529788969),(1584,4868357730334810250559407159861351),(1589,1139543212782231701),(1590,495455339551440964),(1591,128656686538949),(1592,32644797429120939409686569),(1594,15705358435),(1596,7084401006900703273116),(1597,3615976216347537907748),(1598,1703910586891928834940339568640004),(1599,12986944727637813682245),(1600,128655075287149),(1602,12988048112295902568480),(1603,131957302050973),(1604,105565330595899),(1605,1720480622986510395),(1608,196819964190758),(1609,72846562326919315621159088),(1610,119860995194963),(1611,126457663250629),(1612,104466155257899),(1613,7969898771128894758983),(1614,1736788),(1615,1630397080936497259),(1617,123156108107928),(1618,873798943896707223),(1619,1058450378654703779),(1620,25636462695),(1623,8560118009301033082917),(1624,1711436585126076507),(1625,202317723713553),(1627,8560262138230790037575),(1628,60755311598650549368701076),(1629,959372835851509917),(1631,72846340934460285912662152),(1633,8670888555083097137327),(1635,3137899),(1638,1008926177526521949),(1640,22951977030),(1641,11363613216609780801565),(1644,1711436584051974173),(1645,1711436584387518493),(1647,1071986469458534605),(1649,132507057873052),(1650,122608164495519),(1651,8707822583874506539209),(1653,1062978720179642575),(1654,9445818460807802511536),(1656,140754468479163),(1658,96717644530288698296016921),(1660,1071985916682657955),(1661,8560293671679284551816),(1662,1117015867520950365),(1663,3615944689499939160084),(1664,22951976982),(1665,1878069771338522677),(1666,1582171564033141253508066162376710),(1667,1117015867520688213),(1668,1715922041670615114),(1669,1531274456545771597),(1671,1531277205324841037),(1673,16711893082),(1674,1474612),(1675,53882177175602),(1676,3578961117264740810777),(1677,851279295821291666),(1678,139101912670389),(1679,16711942240),(1682,3578961118364319522841),(1687,235851754471504),(1689,139104395993269),(1690,4605253625684767295239061072528333671166427140),(1691,255037108223340089959562477572),(1692,75264524574546076341141640),(1694,1585320401255899209),(1695,1022569604872308015416953847812),(1696,1878054926790713394),(1698,1603350194001715241),(1699,14647124667723489001476),(1700,1531277205727518793),(1703,959370087072440473),(1704,869298094726373546),(1705,62129588052009),(1706,1121513417821560985),(1707,1657386792662081613),(1708,15052921508301967499330),(1709,1376296),(1710,8892344072204908503200),(1711,113261375971486),(1713,231453775011890),(1716,1071986469458256035),(1719,16711680064),(1722,1724175665335251888982071854546948),(1723,16712024170),(1724,136350716567589),(1725,1785946),(1726,16644915299),(1727,187473242849312),(1728,230905831325756),(1729,1751954682080706564),(1731,69787005290381923322447853442847260676),(1734,139103321989308),(1736,1835104),(1738,1585320401322893343),(1739,1139516821349032106),(1740,115465181766875633651769426),(1741,14352066847730554765318),(1742,22951452691),(1743,9187564034978299257016),(1744,2039910),(1745,1531292599292960836),(1746,196819494387791),(1747,136355147202671),(1750,196271215050812),(1751,1058450378587496602),(1752,15384863813639971684378),(1753,14020088499304699224117),(1754,208915598368813),(1756,1531292598890307604),(1757,1603350193733214249),(1758,14462598669197799194630),(1759,114859537981652103437107245),(1760,1711436583985127484),(1761,1139513522209980564),(1762,2031847),(1763,11806208974138999431207),(1764,11363464596172608692259),(1765,25635856415),(1766,98966449619093),(1768,94909827262577441050689562),(1769,123709353599129),(1770,1085497268340744399),(1771,25703391254),(1773,93091900048575592447320089),(1774,11363487114170745593876),(1775,10403119255),(1776,208915598417965),(1778,842274297536159913),(1779,7121298996997744017558),(1780,1387139475112747028),(1782,139103993340097),(1784,136902218104978),(1785,9187325324954648723604),(1786,13020446866),(1787,118761551274137),(1789,1603350193397997645),(1792,11476992165),(1793,130305551278274),(1795,1585320400853147677),(1796,140754468872379),(1797,470965917450381615364382445435432260993030),(1799,3137883),(1802,112162871140533),(1804,1062978718233223331),(1806,1139515171880214698),(1808,869298094457921684),(1809,1819479540909793314),(1810,208915598680141),(1811,70126184012814281074090120),(1812,107605761446326966176481300),(1814,65288783480752204265234568),(1815,68726657818669),(1817,1711436583582212125),(1819,1711436585126027349),(1820,563012082741248068),(1821,14462751801482010001480),(1822,8301940156211544694937),(1825,1585320401322631193),(1828,563010433809129531),(1829,188021991530521),(1830,139104396075233),(1831,196819494387719),(1832,1711436583582310429),(1833,210029672808479),(1834,837759151493054619),(1836,140754468872427),(1837,94569275646117),(1839,210022828949734),(1841,25636118559),(1842,116561924382917),(1843,563010432735363132),(1844,959372836119945369),(1845,188572821504050),(1846,60480052543561),(1847,4058725095713190404146),(1848,6491123774564741343056225133461536),(1849,1071986469458370723),(1850,139104060137653),(1852,1711436585125765173),(1853,7220805245081456353340006162628614),(1855,810737553594581141),(1856,4698128406),(1857,229254349103172),(1858,495449840583925813),(1861,131405465313438),(1864,70125667485961969869537416),(1868,9298023808193998979221),(1869,4169446102448839639090),(1873,102265051635863),(1876,4612172461069388365874),(1878,495455339551465540),(1879,495455339551563849),(1881,68726725025851),(1882,196819493969961),(1883,8670956115124821647541),(1884,1720563079647379487),(1885,68726859587676),(1886,495449840583950386),(1887,70126220762172394527023240),(1888,1053968763823382601),(1889,8634062633576015757464),(1890,864788446912536744),(1893,101716705083529),(1894,948299853156998844339015778308),(1897,77380144848943669944123561),(1898,14698406047),(1899,72845197051658138817970329),(1902,8892398120349648748704),(1903,107212988154007),(1905,24093007975),(1906,139104932946113),(1907,860289794953273506),(1908,8707921659766498492578),(1910,60480052248614),(1911,1013427027838517396),(1912,1139541563380416668),(1913,58830785101897),(1914,11363487116369768685587),(1915,103915929772194),(1916,2210970833029067331860461986643972),(1917,14094897792715420467231),(1918,139104395993275),(1919,145655974592827369775372087065332959723524),(1920,14315177848892333588552),(1921,139101912670395),(1922,112163139592379),(1923,65893504672012992762839186),(1927,140754468872373),(1928,846777897163497635),(1929,7181492262),(1930,1139539911093215405),(1933,112163139592373),(1935,72846488553457668425375913),(1936,56826302738952798155849876),(1937,123709353566356),(1938,1878069771338784859),(1939,12175729348854992699467),(1940,633898146676441610717519790248),(1943,869298094726373530),(1945,96718677547956825762471968),(1948,1157548814259364036),(1949,210022828916918),(1950,1541606744221375002852857072451588),(1953,8560212598639050645640),(1954,8892402629445357707420),(1956,72846303896839356083912840),(1957,77378373727311667630825632),(1959,1135019818724311220),(1966,58830784995378),(1967,139104060276923),(1969,1121499673456353443),(1970,3615976216347537866802),(1971,139104060276917),(1973,63140865341167904900768945786106986500),(1975,102761830983068566870712357),(1977,52178243255081260602010120081843200026),(1978,986407079945781434),(1979,1117024661466939560),(1980,8892393610151810646217),(1981,120410080796831),(1983,869298094457921700),(1984,918840439138066596),(1987,11585118262331840045082),(1988,210563389628489),(1990,8892389109851255054537),(1992,563006582632587305),(1993,64382827035356422594650261),(1996,72846562344933714600403120),(1997,824258248618221716),(1998,4612149942521025634345),(2004,138555110064358),(2011,122060489162949),(2012,102265185853589),(2020,64080005239605309669081234),(2022,14020642490993509113948),(2030,131957100691567),(2033,114856439176380337642848315),(2045,123709353795737),(2047,8892344072204908503199),(2050,779216205366214819),(2052,14020642487691283103803),(2058,113811936993429),(2059,1053962722549907605)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2466517 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29ec68388ad1a01 0x66c0dc8a71150a 0x1340558e2d01cb 0x3408480db06ce) (w 0x1d2403b80f30d16 0xd9c07288e88157 0x1a2c006810901b6 0x3963a4807701e6)) (q (w 0x3f241198333087d 0x1dc7d4410987a2 0x41c084868b0d12 0x39c3a480e5019a) (w 0x1de1b380f30156 0x2a5c54680b31525 0x2ce0d988e88157 0x1e4a072c367019a))) (q (q (w 0x133c3448563100e 0x1a2073c47b09a6 0xf445ce80e7187a 0x34407282351bea) (w 0xd9c03b81210186 0x1e943b540e7809a 0xb7c25183d107ca 0x6b425080150d3a)) (q (w 0x34407282351bea 0x1341b381210186 0x2a32079c0770676 0x2d340288a97189e) (w 0x128c24580f307ce 0x6b4250801505be 0x39411a8df50676 0xd9c09080c301a2)))) (q (q (q (w 0x2e52028c077009a 0xb7c0288ed7057e 0x6b407384a1002a 0x8d46fa83d10676) (w 0x48406180d101ca 0x146026836700ee 0x4e0f688c30025 0x6b40268b9d0c39)) (q (w 0x38e2073c0770676 0x2a5c5388a9b1a0e 0x342678465151a 0x14f434486830d16) (w 0x2e740738cfb0a8e 0x1341b3812101a2 0xf3a073c05100ee 0x2a145388d071afe))) (q (q (w 0x3440578b9d01e7 0x66c02683670242 0x41e02880770676 0xaf421e8f630739) (w 0x41c34587670aea 0xcec0d68367009a 0x12e2083c08100ee 0x1a4084c1f105ca)) (q (w 0x1a0c25284d50ac6 0x1a20c6c0e5009a 0xfc0f884a11e86 0x39412284b903a2) (w 0x34400e800d0186 0x1345ce83670242 0x17920c9c18d00ee 0x64c172806909da))))) (q (q (q (q (w 0x63407380e5020e 0x1a42b6835c820f 0x1a7471380d503e2 0x4c02084a3002a) (w 0x3940288107035a 0x1341b381210186 0x3ca06ac0770676 0x179406a818d8d16)) (q (w 0x2bc5ce804108c2 0x4c028819b01a2 0x39c19d81ad020e 0x1341b381210186) (w 0x904034404180ee 0x389c26982d10a46 0x3a42073c18d01ab 0x344341820d002a))) (q (q (w 0x6b402683670242 0x10408380770676 0x7400680d4831b 0x41c020818d01ce) (w 0x2bc068819b00a2 0x4845ce80e50676 0x7603b8367009a 0x3b5c268847b007d)) (q (w 0xd9c02682eb0ada 0xfc20485e4807f 0x16f42e3804d001a 0xb0407985c30c3a) (w 0x16f42e185c70222 0x1341b38013003a 0x90401f80688083 0x3ca01fc367009a)))) (q (q (q (w 0x742de85c30b8e 0xf3419084b880a3 0x1341b3811b05be 0x3401f89fb00ee) (w 0x742e3804100a2 0x4e02683670026 0x15b43aa852709a1 0x1061228e8b1f52)) (q (w 0x104028c00d01e5 0x30c00882c105be 0x171c1b3804d0026 0x4600e85bd0b86) (w 0xd9c02684550489 0x1061758fa88027 0xc8406ac3ff0411 0x14402084b90026))) (q (q (w 0x742de85c30b8e 0xd9c0d6811b00fa 0x32e2072c077009a 0x1dc1b380cd0366) (w 0x171c028810a81cf 0x3ce00e85bd0b86 0xc8401f87b517bd 0x91400984b903a2)) (q (w 0xd9c02680510082 0x2042de85c30b8e 0x30c07380e50022 0x4600e80f30222) (w 0x4e11680d50431 0x2a6c54286030535 0x44245804194e2 0x742de85c30b8e)))))) (q (q (q (q (q (w 0x170c2e380408023 0x22a020c01d0b7a 0x3b5c01f84b90036 0x39c1b382eb0d12) (w 0x171c020848b1f52 0x66c08d80c3003a 0x1dc02683670022 0x5425084cc8023)) (q (w 0x1b2c658404188f6 0x29ec54d86cf1a0e 0x345428a9714e2 0x32e40cd810b0d12) (w 0x1dc1b38011015e 0x742e385bd0b86 0xd9c17587908023 0x4c020405187a2))) (q (q (w 0x30c088808b079a 0x91400883d1003a 0x1a40f68367009a 0x2e6407384b903e2) (w 0xcda009c01106ce 0x83c116876b07fe 0x30c11a8df50082 0xb9416f80690872)) (q (w 0x1dc1b3804d0026 0x39c00e85bd0b8e 0x52009c01107a2 0x8cc21f83ff09d6) (w 0x27cc46d40159f92 0x8cc21f83d1081a 0xf441b3814d041e 0x30c11a811100ce)))) (q (q (q (w 0x2a5c6308a8c8083 0x13cc35940d59526 0x1fc39080d51562 0xf441b380150082) (w 0x8d46fa8111001a 0x3bc406a40158186 0xb7c21f82c30576 0xf441b38111002a)) (q (w 0x223200ac3671732 0x16c11a851115de 0x1a4061811103e2 0x131425f80150582) (w 0x441e880510026 0x16f42e38367009a 0x422008c0e7003a 0xb72009c0110d06))) (q (q (w 0x1a0c2de85c30812 0x231400e804d0022 0x1a0c75f801d0b8e 0x560088367009a) (w 0x2312020c47b1189 0x171c02080150946 0x1343418ebf003a 0x4c034801106ce)) (q (w 0x30c085401581ce 0x560088683002a 0x140438b85270ea9 0x128c045401d8ada) (w 0x6b408d80c3007e 0x3d2425c801d1abe 0x4c034801505d6 0x44341820d1d7e))))) (q (q (q (q (w 0xd9c026807701ce 0x4e0ca861c8023 0x29ca00ac4810b51 0x333453e8a870bde) (w 0x9e410e814a803b 0xfe578872b0c92 0x2872020c5f5010d 0x281c4ea8a1f0cda)) (q (w 0x3a641c94051944e 0x15e464a405b9632 0x21e6408a3080ef 0xde2045cc891439) (w 0x289206ac7991606 0x3a0c45740e58be6 0x3ce1cc810281cf 0x48a083c9b51b01))) (q (q (w 0x1bec4d64109832a 0x46e69789288217 0x21d204dc09b0ca5 0x26c05f830d1b06) (w 0x14643ee87cb0ff6 0x1e042c9828302c2 0x2c9c58b857b1b82 0x138438286a28137)) (q (w 0x389c67d8636831b 0x56c0dc876c8327 0x11bc529879482b7 0x6ce05c85948337) (w 0xb6016803b0479 0x3b5c01dc433048d 0x1fc03e8e270e9e 0x1342ba836d037e)))) (q (q (q (w 0x15ac4ae41bf8b7e 0x17043428cbe83e3 0x8363b389b08413 0x83e3428765037d) (w 0x340210cc5811889 0x8344be421d98ba 0xbac3448c92841b 0x15c434484d4845b)) (q (w 0x8d60228c288467 0x90658988711b31 0x168a13ccf071c39 0x2ac473a428381a6) (w 0x9e61e38278857b 0x53417a840b0725 0x1f415e8270857f 0xa243d28767057e))) (q (q (w 0x30c13c832303a6 0xc940668d4f01de 0xf1c3c783c706ca 0x168c293871e84e3) (w 0x1dbc2cf42798b3e 0xf1c3b884930a4e 0x167a144c0791cea 0x1dc403c42bd8a4e)) (q (w 0x28942f780f0857f 0xf9c0778a271446 0x2bc05483930ece 0xf1c14482bf064a) (w 0x1e603c87a304e2 0x1e4a078c47d0b3d 0x28b2138c069057a 0x3f744938c4d0e52))))))) (q (q (q (q (q (q (w 0x9ec65b8663131a 0x1e4c3bc86bd0dca 0xc8c1af86630f1e 0x37c47b1804f03de) (w 0x32c6aa807901e2 0x9c62d180d304e2 0x9ee525890913f1 0xa261af87b10ef5)) (q (w 0x1e6215fc3671669 0x31f2160c795055e 0xc6f4831502c2 0x2c0c68042c383be) (w 0x13411942d18f32 0xf4c22142338b86 0x36f43cf42dd8f56 0x18ec2b885cc85bf))) (q (q (w 0xec122432f8c7a 0x1a1c2df87670096 0x3c141fd84448077 0x1b7c2b787508667) (w 0xcee29385a6866b 0xd6c65d8f1b18b1 0xdbe3b28dc4869b 0x2a5a1cec5811715)) (q (w 0x17bc51343cd8df2 0xfec10643cf944a 0xaee77382bb07cb 0x18e2204c3fb0721) (w 0x19346a0440d830e 0x17cc6848cb08867 0x10e61368394886f 0x36e20decb730379)))) (q (q (q (w 0xe4a21ece3716b2 0x3246fa44459e0a 0x4cc29688948193 0x176c2ac84510c46) (w 0x2ff42bf844d0962 0x22945c38873119e 0x18cc49289231252 0xe440c7840a889b)) (q (w 0x101c1004455872a 0x101e0e5814b060e 0xfe58086d3007d 0x19740a5830b080d) (w 0xfc3f08d751052 0x72c32185f70bf6 0x2b9c5d3829e8297 0x224c27386bf0d2a))) (q (q (w 0x28c29987c51072 0x313425885db1966 0x248c49388730fbe 0x206472787950396) (w 0x15ec5a886fb16ae 0x11bc23b80271826 0x10046d744078c86 0x1ad42a286b888f7)) (q (w 0x28c40728e668927 0x1e0a072c3e7144e 0x392250ca9b03b6 0x1d9c25040e58732) (w 0xe647bd8b1f01ca 0x65c37a86bd07ce 0x34c66640e58312 0x28540b98f7b163e))))) (q (q (q (q (w 0x63c37a86bd07ce 0xa9a250c189032e 0xf9c2508797171e 0x23c41ff86f50d7a) (w 0x28246818922854f 0xf9c51984a10f2e 0x100c1ff86f50d7a 0x1012153c8f1054e)) (q (w 0x1af47f14405872a 0xd7c54644a1947a 0xfec22481db0942 0x1ccc37a83e7080a) (w 0x12860c4818f0e6e 0x3dec58f80d30039 0x6240cb818f02e6 0x1bd435e83e7142a))) (q (q (w 0x281c1d28c70803b 0x1af473c89ec82e7 0x40220b9c6bd02e6 0xce435e817306d2) (w 0x744b48a1d03b6 0x1bd41f383fb0892 0x10140c487370e66 0xa9c0c786ad0942)) (q (w 0x1c54389820d01ca 0x1c4436e8ce30d56 0x83407282a71462 0x1b7438a87130d56) (w 0x11b455f401d99c6 0x34243c040e58f82 0x1c4c38a820c82e7 0x76e2a5861c8313)))) (q (q (q (w 0x334153c34b0649 0xfee70785da819b 0x2f9a202ce0f0bb9 0x46c5f7446d9bae) (w 0x6e42e186408943 0x2bcc18985968947 0x12963ec88d31142 0xbba253c2e31e95)) (q (w 0x9a621f8269070e 0x30044798b1317cd 0x1c6c19342ef8d7e 0x28ac3818da0864f) (w 0xf21c3c7670f3e 0x2b46fa403d81d6 0x20644928386815b 0x31d4045801f00ee))) (q (q (w 0x3ae3b389690eca 0x169c23284c3070d 0x1d943b3808b01d6 0x3c3c70486dd0d7a) (w 0x1e843c78c6b07aa 0x168a075cbcb168a 0x28921c3c78f1262 0x314c5db43d58b02)) (q (w 0x144f844b9892e 0x12f62708efe8977 0xca25fc139072d 0x1e3c2df8f03030a) (w 0x3da019c0ef0016 0x22d430d861d1daa 0x301a0c2c14915a6 0x13162cf84c388ca)))))) (q (q (q (q (q (w 0xae0158d1b17a9 0x169c01580170309 0x3ac26285bf0986 0xae01987a300f2) (w 0x280426c855d0bc9 0x1e4c35e8c1f0d46 0x312c53082d71e06 0x248c46b8c130fbe)) (q (w 0x397c5458fdd124a 0x285c01987a30eca 0xac075864500f2 0xae2df85a3018a) (w 0x1e4015876f1d85 0x168a015cd770066 0xac62d90170ede 0xa5419083da8067))) (q (q (w 0x1dbc62d418582e2 0x3bc019859f0056 0x1946438f668057 0xec04080928067) (w 0x2bd43d782eb0b76 0x218a049c68706d2 0x1ef402f829f0b12 0xb5e43b887d106a)) (q (w 0xac2d180cf05e5 0x113c55b44c38b7e 0x13162ee85db02aa 0x30c2266c12f1581) (w 0x3447cd44d18be6 0xaa4084815a89a7 0x192c47741098372 0x4220adc4970b02)))) (q (q (q (w 0x3e243cc410986d6 0xdae1278a968553 0x13ae2f0850d09cd 0xe5c1ca83e70461) (w 0x37d2118c6bd0d5e 0x13454f413f827e 0x14062f78450872f 0x27744ef8dc113d5)) (q (w 0x3b600b80ec8a1b 0x53200bc0170299 0x2546fa40198032 0x5260a48df4812b) (w 0x37d2061c0c31be9 0x50c6fa40c5818a 0x4de09b8df48287 0x37d209ec13d1be9))) (q (q (w 0x3b9401540cb8196 0x144638889a0829b 0x92a0c6c64b0319 0xc4107424b8e2a) (w 0x116622c8ecc841f 0xfa0dfca57037d 0x8c262403f80ba 0x145e32184b8898b)) (q (w 0xf601e81370159 0x196c32c81df01c9 0x1d8411d40e5850a 0x26c6dc41378eba) (w 0xd44223409b962e 0x4dc41d423b8372 0x1344a8413783be 0xf6c0078291048e))))) (q (q (q (q (w 0x168c7ba8ab1030a 0xdb401584c30b3e 0x164a142c5bf1bee 0x307449288a5080e) (w 0x2da2148c5ef0af6 0x23408444c38f46 0x14762db8af514ae 0x16bc57f80df1851)) (q (w 0x125c2c08887115e 0x17cc45683e88a47 0x6060c087988a4b 0xafe0dc87b3057d) (w 0x197229bc70b161d 0x414521453983be 0x189428a8bc28a83 0xba4034454d8c46))) (q (q (w 0x3c6c2218441036e 0x1d9c04345578f66 0xffc1064087840a 0x170c6ae43fd87fa) (w 0x26e2fc809a8ab3 0x16042f98ae30b55 0x159e2ff8cd88abb 0x1ecc17585711da5)) (q (w 0x15d661586288ae7 0x8d22c4c0c50241 0x8d6445892716ce 0x353a2d4c00f0cf5) (w 0xab433345ab8696 0x329409045c78cd6 0x2c8c26b845d0186 0x1340ea85710b86)))) (q (q (q (w 0x107c16387568187 0x7562c08e4a8243 0x1d6c3bd8ecb0325 0x117634285710b82) (w 0x28a22e4c77d010d 0x191451087651de6 0x24822e6c7671456 0xdb44f7836514a2)) (q (w 0x248c654436d81ea 0x281c5dc8da10bc7 0xdb410789ef14a2 0x28ac2e68a57143e) (w 0x1dea107c5c90ece 0x281a1b6c7ad0b6e 0x248c5938bb91556 0x17243b28a291952))) (q (q (w 0x10a22e6ca1f1456 0x1ef4072844f1782 0x210442182a3106a 0x77c67a8e71083e) (w 0x23b43eb86591dea 0x247446b87eb136a 0x38bc55589171232 0xa8e1d78645034e)) (q (w 0x28a438184c9059d 0xd8c50382a30eca 0x1c942c585c90436 0x25dc49f89af1456) (w 0xce450f820f13aa 0x82451042a38b9a 0x1c0c49a8b7f0916 0x2b644938ca8859f)))))))) (q (q (q (q (q (q (q (w 0x13c3b28a29059e 0x16143818c42859f 0x1e0423486091206 0x235459386590aa2) (w 0x289c3228977135e 0x167a2e6c5e30853 0x178c46a865908ca 0x28a42e68a210b76)) (q (w 0xa8c4f782cf0eca 0x28ac322820f0b92 0x178c46a8d448547 0x16ec6cf835f140e) (w 0xb3c2148a20859f 0xb3e51485e31452 0x16ec37a8e6d1441 0xb3c4f78af50126))) (q (q (w 0xb3e3b28a290c8a 0x1c0c75684650cf5 0x10a616787651452 0x34e4245846518d9) (w 0x10a451085710412 0x28a457a804f0e06 0xa8c16787650b6e 0x83e10785c91456)) (q (w 0x2d42151c855140d 0x212167cc1d182a 0x16a042c0c10006 0x51c56a44299b9a) (w 0x17ac2a1820c8b9b 0x17362e682f50bce 0x16822f6c7110d69 0x1d947ee4601819e)))) (q (q (q (w 0x60e06f81828c1f 0x18461f7819d1e65 0x18ae7318b031c95 0x6ae2fc81ab1a01) (w 0x2aa2073c0e706f1 0x3472318c0df01ba 0x19ec3c7849f0a4e 0x1d940c946358f46)) (q (w 0x1eb434285c1009e 0x152479441938ae2 0x187a2a4cc970102 0x3c8a324c08100fa) (w 0x15c42a482090226 0x1d940c985c10ef6 0x34e22a4c7ad0d0a 0x15c42a485a50226))) (q (q (w 0x170434287ad0ef6 0x46432041138326 0x1a143bd81931a72 0x15263d685710b82) (w 0x3fc08c8e650411 0x170434287ad0ef6 0x44e2a481130326 0x44c0338527056d)) (q (w 0x1a143d685710a92 0x100c200820c8227 0x7a0c9c3910233 0x17e4081400b8016) (w 0xade0d883328413 0x148a199cb471615 0x21444268ad90b8e 0x15bc4a24523892e))))) (q (q (q (q (w 0x9f46e487c48a93 0x1f9442282db075e 0xa8436c86db0fc2 0xa863a4801e84fb) (w 0xa222d2cb8f1c6d 0x2eac6fd45c18b82 0xfb4470464d8db2 0xcc2328ceb50e1a)) (q (w 0x1792198c4f50dc6 0x96a329c1790c3a 0x19fc00643a38746 0x19a62ea88748cc7) (w 0xf0a336cb271021 0xda417585bf0b76 0x93a1e1caf50d0e 0x1432338cb27155a))) (q (q (w 0x1df413d8a750062 0x9ee4268b27074a 0x370413d85ed003d 0xbdc2c58db3175e) (w 0x103c4268b27074a 0x1436480831684f7 0x167c2d385bf015e 0x1ad435c871308be)) (q (w 0x172442683a50ece 0xfac60d82490ce2 0x2c9c55586bd10be 0x312c165467385ee) (w 0xdd42dd85bf00aa 0x2bc0df850c80ab 0x1f5c02a85a31216 0x624609892b0c2e)))) (q (q (q (w 0x1ad411b8bef0dea 0xe9417b83030ece 0x213434383eb081e 0x306c12486710bda) (w 0x3e1c09385eb0d7a 0x172433982f70846 0xfac42f8b271556 0x206c31084ba80ab)) (q (w 0x19cc2e88055126e 0x36fc397830306ea 0x24247c381590a36 0x19c42e4827b109a) (w 0x217c1f58c1b0492 0x2c9c5d88aab0d7a 0x19a4533405585ee 0x154535801f0c86))) (q (q (w 0x19c42e4827b0bda 0x1af460d8f870492 0xbdc55583eb1762 0x21d202ac85f164e) (w 0x6fe17b864300ee 0x6fc5358dc114ed 0x3bc3b28b27074a 0x6fe035813481df)) (q (w 0x93e5938811049d 0x9ee50f83c313dd 0x1540ec81e50ece 0x9bc0fb42cb81de) (w 0x17ac0bc854b1caa 0x3edc03280670ca6 0x16ec24189510496 0x2bc2d385a3001e)))))) (q (q (q (q (q (w 0xdd401782cb0636 0x93c077884d05ee 0x39e42e483a50d7a 0xe945888d13164e) (w 0x27ba007cd1f164e 0x27ba033c3030546 0x2bd428e8067122a 0x3bc2db884d0ece)) (q (w 0x3e02a8d6f001e 0x3c3be876506b9 0x4ac266400f8ece 0x217c60d8f8704aa) (w 0x3c4b1899b0e5e 0x266c4b18aa880ab 0x11047a783e281df 0x92e0308c1a82f3))) (q (q (w 0x306c7c381bf04ed 0x2d443a813502fe 0x39e442f82f70b1a 0x2c9c71983a50f0a) (w 0x20f4042825b0bf2 0x1f2c3f288150ff6 0x217c17b88531076 0x39e428d80230e5e)) (q (w 0x2c9c1d2878502c6 0x1a5c42683a50636 0xbdc5938e790b92 0x266c6c18bfa810b) (w 0x1cbc43a80850162 0x39e428d8023001e 0xc6c593878502c6 0x21642682f7074a)))) (q (q (q (w 0x5d42f388b50c39 0x206c09a8a7b0c42 0x1f2c40a81270baa 0x2494609866e837f) (w 0x1c2c3ae8b67093a 0x271412d8afb0392 0x2a3441e81bf0706 0x28bc42987690fca)) (q (w 0x2142c6809d1336 0x1cbc42f85c90d2e 0x39e428d8023001e 0xc6c593878502c6) (w 0x8e42682f7074a 0x15cc106804b0715 0xff422381790362 0x1c4c2e4408585d6))) (q (q (w 0x2c9c73c86bd0ea2 0x172204ec5690f66 0x3635e800d19d6 0x7943ab82eb1405) (w 0x2bec02a8a930312 0xa040068a7b0bfe 0x39e43c286bd0a36 0x943978b27074a)) (q (w 0x266c295807f0046 0x1ecc2b4809d001e 0x1563318d78801b 0x2f6204ec1e50045) (w 0x20e43f0825b0bfe 0x21d42a88d471352 0x79c0ef84330c86 0x1a2433f8a63151a))))) (q (q (q (q (w 0x15453d809d1406 0x23541d282f71336 0x3c397885f164e 0x21204ec023004a) (w 0x280c51787b3069e 0x343be830306ea 0x8c0f2800f013a 0x96c04a81be801b)) (q (w 0x8140ef8bcd005e 0x28bc1a7823f040e 0x280c32a82eb10ea 0x336c3f2883d03ca) (w 0x33f454280551b66 0x764397885f05ee 0x8c14086bd004a 0x39e41d287850a36))) (q (q (w 0x2c9c007877d001a 0x36336800f152e 0x4d4035817f0495 0xbdc5e6825b014a) (w 0x20f43e5881510be 0x146c39780250fca 0x39e414083a50f0a 0x87a02ac023164e)) (q (w 0xce43d981b907ce 0x5646698a850706 0xc0c1ba81510c12 0x21341d2877d05ee) (w 0x3c3368a9710be 0x21d42c6880c810b 0x79432a8345062e 0x3d4207884d05ee)))) (q (q (q (w 0x2143e5885b0ff6 0x146c140872f001a 0x2c9c73c83a50f0a 0x152006c023004a) (w 0x56432a88750baa 0xfac60d8f87038e 0x8c42f82f714aa 0x3473c83a50f0a)) (q (w 0x3572006cb27001e 0x22462d40238b6a 0x1560a085cc804b 0x1a2042cb3f00d1) (w 0x1b643f2409d85ca 0x2963c287810766 0x2942ff85fd0fc9 0x4d61ad8b76814b))) (q (q (w 0x3dfa0b1c7a317b9 0xa3413c417987a2 0x81609e8068837f 0x15a4106421f8726) (w 0x15a467686368497 0x9de3058d0a849f 0x1f403f819308a9 0x4e427980688503)) (q (w 0xa3613682650286 0x1c0c1598453011d 0xace09f80ac8547 0x113c44886c509cd) (w 0x16dc3d1800a8597 0x1c4c67c400b803e 0xc5e0dc855885cb 0x18fa180c7f70601))))))) (q (q (q (q (q (q (w 0x1cf4091873b032a 0x6bc3d685c506ca 0x288462581f286bb 0x1e7c49287eb1826) (w 0x64408e805b0116 0x4240d78197032a 0x18ec3b585c5011a 0x3ac37a81af06ba)) (q (w 0x22e2e2808d0f5a 0x42625a861f0c75 0x288c2fc8acd1b41 0x1d9c3b2801f144a) (w 0x2b2c48b8ab8823b 0x37c020862507ea 0x6ac3cc82c11192 0x27fc321845901f6))) (q (q (w 0x17041af89d5144e 0x24fc6d0840f14ae 0x289451185f900ee 0x28843428765003e) (w 0x1cbc3fb8767023a 0x212448d8a908357 0x139c0b985db0db6 0x190c2fc849b0c9a)) (q (w 0x22ba0f9c72f0fee 0xa6c1bc80e70336 0x398c3e6889703e6 0x17e43cc8ca90582) (w 0x66e39787f713fe 0x3ec51383630225 0x24fc0cd892308b2 0x288c51285f900ee)))) (q (q (q (w 0x1d9400f811d1442 0x190c3b381ab143e 0x44a07dc72f1b42 0x1172018c03114ae) (w 0x275405d843d0d7a 0x7c51287ad0062 0x30ec6ca41139446 0x66c1fa81ab9ca6)) (q (w 0x116432787990582 0x190c4ff8113144e 0x24fc6d080fb140e 0x289451185f900ee) (w 0x1d9400f811d1442 0xe3439787f70ece 0x1de3be87671b42 0x1df43b3867d1b41))) (q (q (w 0x239456c823481f7 0x1bd40c48b5502ea 0x1a4328849708e2 0x11742a489ef1442) (w 0xdb41448363143e 0x27543108da10eca 0x83c67187ad1ff6 0x28b403b85b70506)) (q (w 0x1cbc3fb876701f6 0x4767a2867a8227 0x28841ea8c430dea 0x338c08986850b52) (w 0x3684141820f0c86 0x3ec51680770b6e 0x9f411541138ece 0xbec469882d1206))))) (q (q (q (q (w 0x34fc6ed847308d2 0x148c1998517181e 0x24fc03389d5008a 0x125c32189ef03ca) (w 0x622033c72f0fee 0x22e3b387650116 0x19c0458dd30239 0x83c5108a2507aa)) (q (w 0x368434386850b52 0x3ec516862100ee 0x19e3b38113140e 0xe4c08481970c75) (w 0x6c0178aa11dd2 0x25440b8816902da 0x18c2cf85a30906 0x2d52017c5b700ca))) (q (q (w 0x368424b86f50fa2 0xcd423880688117 0x1dc107802f0116 0x19c07d8a2d0f5a) (w 0x1172017c7671442 0x1eb43b2802f0062 0xbe3b380fb145a 0x6c3248ce504dd)) (q (w 0x380c4a3861f03ee 0x190407f85690e6a 0x33c0b8816d1dba 0x338c370859f0b46) (w 0x1eb403b85b7041e 0x44c3b380fb145a 0xb9410f402f805e 0x3dac1cc810501b2)))) (q (q (q (w 0x246c3cc878507ce 0x21cc42486d91246 0x13e427785db02e6 0x1c4c295893f09b2) (w 0x1dc07d8a2d041e 0x289c51285f307aa 0x1fdc3978767005e 0x28c0bf8d048063)) (q (w 0x1e6416085dd06fa 0x3aa44888b1310e2 0x1acc0a886bd0f02 0xf542f980311342) (w 0x190c0178a27144a 0x83c389852b1b42 0x1d9c03b80fb145a 0x380a018c72f0fee))) (q (q (w 0x169c4ce85bb0036 0x179438f814104f2 0x1a3427d86df0bd6 0x1c4c0188dd50996) (w 0x1dc07d8a2d041e 0x12ac00240318ece 0x1d947598a1f0126 0xbc07d8a2d00ee)) (q (w 0x50411840678ece 0x194c3558067020a 0x83c01786bd19c6 0x1d9c03b80fb145a) (w 0x324159408b8062 0x3fe15a826d0026 0x9bc09f861b0bcd 0x16ec4a8410980c6)))))) (q (q (q (q (q (w 0x9ea089c5a70b46 0x1440c821b046e 0x44c0698a0712d2 0x4240e181d3137e) (w 0x19c36c86db0fba 0x24fc0a880ff020a 0xc46d08643005e 0x22c35984fd0d6a)) (q (w 0x1dc07d8a2d041e 0x19e39787f70ece 0x3c049886d00a1 0x32c0628a07000a) (w 0x35a41328113020a 0x13d427e806700d2 0xbc3b286b50d66 0x1dc07d8a2d041e))) (q (q (w 0x15d2007c08b0ece 0x127413d81a70a26 0x7ec10b866f0436 0x1a44ea81ef03ae) (w 0x281c06580d30542 0x1d940068db516d6 0x2c9c38a8643127e 0x3e3449488cf1246)) (q (w 0x24946098c4b1442 0x36840178a270f2a 0x3c35884fd0dea 0x1d9c07d8a2d041e) (w 0x19e39780770226 0x3b5403389d90209 0x28b410781890d62 0x1dc3b3800f01f6)))) (q (q (q (w 0x3e018802f0ca6 0x268419186f501e5 0x1470084ab06be 0x1c542dd803a80cf) (w 0x24c57a836905d6 0x12ac67186b88077 0x287c01d800500ce 0x28b410787651752)) (q (w 0x28942f9807701f6 0x1d9c0178a27001e 0x7425f81888077 0x7635c86bb19c6) (w 0x28840b885bb0b45 0x2c4c43883e91b32 0x368448b8911170e 0x28942f983d500ee))) (q (q (w 0x1d9c0178a27001e 0x281c0698df280cf 0xe4c15d8a1f075e 0x4e403387850732) (w 0x289c0078a250be6 0x8341368265005e 0xec082801d04d6 0x1dc07d8a2d041e)) (q (w 0x3cf2033c0310ece 0x177436d80a302ae 0x206459388731962 0x1e5408189251246) (w 0x268403486f50a0e 0x9ac106817500ce 0xec082801d04ca 0x3ec516820f127e))))) (q (q (q (q (w 0xc46d0864300ee 0x3c51285f307aa 0x1cbc3b3802f144e 0x28842dd859e803b) (w 0x176c45d8b8707d2 0x17cc00e84d908be 0xc40078a2507aa 0x368403b802f144e)) (q (w 0xfec60e400f8ece 0x1a200eca2507aa 0x7401584f504ea 0x3ac5168da109b2) (w 0xbe3b3800f1462 0x1d940158ab11869 0x339c511403181d6 0x287c29f8a21089a))) (q (q (w 0x12a40a28069182e 0x2ac456b8a270d66 0xdd43b286970862 0x24a44678079140e) (w 0x36840758a2d183a 0xbc01883d5144a 0xee3b3800f1462 0x1af403a829f0d29)) (q (w 0x802033ca2d0df6 0x73c16782ef018e 0x28b460e89270df6 0x12a450f80779456) (w 0x1f0441c882700ce 0x138c17d82f90f8a 0x1f7c01d8a2b0faa 0xf5400e8c1d1246)))) (q (q (q (w 0x36840178031144a 0xdd40758a2d127e 0x3c5188079140e 0x2b2200ec7f70ece) (w 0xbec17c807704be 0x192c49288191826 0xac51583d50f2a 0x3ac51686fb127e)) (q (w 0x287c03c8a071b42 0x1d9c0078a31071e 0xfa4510402f8fee 0x24942cf8b870902) (w 0x28941e78c1d1446 0x224781876f0662 0x74017843105e6 0x28c40758a2d1b42))) (q (q (w 0x1bba00ec767001e 0xbe075849f0862 0x97c17d8d57156d 0x20644588c4d1602) (w 0x249449388d71826 0x1fdc32186fb183a 0xf2c02a40318e5e 0x28b449f80308077)) (q (w 0xbc51383d50063 0x281c0a8806500c6 0x3ac00e803b00f2 0x36843b3800f1462) (w 0xbe2dd8270803b 0xbc2dd8b3f1a39 0x3c51880eb1b42 0xa44511402f8ece))))))))) (q (q (q (q (q (q (q (q (w 0x28840188a07005e 0x28b46d083e910c6 0x21cc4928b8707aa 0x740828f3b1246) (w 0x28c40758a250eca 0x52a018c767001e 0x301c4b0840705fe 0x288c50f8c890faa)) (q (w 0x58c31a84c31456 0x235c1ea86fb127e 0x249c62689251826 0x41479d892b0fae) (w 0x1d940188a27003a 0x28b46d08a25059e 0x1d9c0078a3101d6 0x281a018c72f0fee))) (q (q (w 0x368432180311356 0x41479d892307aa 0x28c40758765003a 0x2522018c767001e) (w 0x3ac5038051050a 0xee082814d1912 0x1f5c01d802f1215 0x322c3b7892b1eea)) (q (w 0x534015800b004a 0x740828031003e 0x28c40758a2d0df6 0x1d9c3b28da1001e) (w 0x1fdc3978ba68017 0x7639787dc801f 0x1f8200fc72f157d 0x1cbc02f40258e5e)))) (q (q (q (w 0xbe39787e48057 0x1c2018c72f0f95 0x1f8a01dc7f70e5e 0x1f32028c7f70e5e) (w 0x20ca02ac7f70e5e 0x1cbc3f6405f8e5e 0x1cbc55340678fee 0x1fdc3de40718fee)) (q (w 0x1e63fb87c480ef 0x1f1a045c7f70f81 0x1fdc00440938fee 0x3ae3fb87c88013) (w 0x11aa079c7f71571 0x206a07dc7f70e5e 0x1fdc57d40ff8e5e 0x1cbc6de41058e5e))) (q (q (w 0x1cbc69b41098fee 0x4763fb815c8227 0x4e639787f71a7d 0x34d209fc7f71a8d) (w 0x382a0a5c7f70e5e 0x14d20a6c7f70e5e 0x3be20abc7f70e5e 0x1cbc22c415d8e5e)) (q (w 0x1fdc3978d9a82c7 0x1fdc39789a882db 0x1fdc3978a90832f 0x1fdc3978d86839f) (w 0x7ce39783b883af 0x7de39787f71cf5 0x83e39787f71ed5 0x85e3fb872f06b1))))) (q (q (q (q (w 0x26fa10fc72f1579 0x1cbc01a42318fee 0x1cbc3fb8238806b 0x1cbc3fb84c8846b) (w 0x1fdc3978d74846f 0x1cbc3fb82de8473 0x9c639782c284df 0x131201fc72f007d)) (q (w 0xfd213ac7f70e5e 0x39213dc7f70e5e 0x12f2072c72f0fee 0xb5a13ec72f0fee) (w 0x1532142c7f70e5e 0x18c2144c7f70e5e 0x148a14dc7f70e5e 0x26a150c72f0fee))) (q (q (w 0x3ba04dc7f70e5e 0x1cbc05240ef8e5e 0xace7828440814b 0x7215ac05f0039) (w 0xeb40fc42bb80ee 0xb0e049881483f3 0x177c09f85f50049 0xf3454942d78bc2)) (q (w 0xb962e4878085bf 0xbd2177c40301ed 0x7b409a43319c2a 0xbbe177820c8667) (w 0x1efa16fc60f05bd 0x304c3ef86670a66 0x1bec3ca89251246 0x14b425b43358c96)))) (q (q (q (w 0x1b9c7bc43598a66 0xd7e1e88d8c86bb 0x168a1b1cdf71561 0x37c3f343658196) (w 0x7c094819d07de 0x12444c889b00be 0x31c39482d30a12 0x14cc62686fb0e56)) (q (w 0x249c4948c1316ae 0x4a637d8795124a 0x9f612a825104f9 0x106431857d0081) (w 0xb4e03388290401 0x15a42b782b70419 0x1a2406142b79f32 0x18740c581228187))) (q (q (w 0x135a1b4ccfb0026 0x9121b6c4810ac6 0x1622121c243051e 0x11f41218207194a) (w 0xd541b680690a76 0x3a41cb4245809a 0x82c1218084851f 0x1341aa8245041a)) (q (w 0x1cac14282b88487 0x1bdc3df80751aae 0x2ce1b380b286db 0xbec32e80091ab1) (w 0x2ca1b3c75f05f2 0x142a040b3819e 0x3b940858a628717 0x2e8c1b58ee5151a)))))) (q (q (q (q (q (w 0x7460e88212871b 0x84e024802b113d 0x17c780438f82be 0x5b400e43ad9692) (w 0xee61038bc482db 0xf0e73182c100e1 0x17ec2ca81550bb9 0x248c4398925114a)) (q (w 0x11dc2fb8bfc879b 0x137412882ba879f 0x1a8c35282fd09c6 0x412128c8e70fb2) (w 0x69c04d43d58752 0x554099409b8c4a 0x49c79743e38132 0x17740bf827a87eb))) (q (q (w 0x21c43cc82c116ce 0x166c04d43fb9626 0x248c49488a5119e 0x48a04dc603124a) (w 0x1d5a091c1af01d2 0x224a203c6b51d8a 0xfbc36a442380f2 0xbec0994431833a)) (q (w 0x11360d28c2c887b 0x2be2227c2eb1649 0xff42ab44538f52 0x11561a3856f0ad2) (w 0x116612283bd0419 0x9a222ec00b1519 0xeec1fb84430f66 0x572134c1b90696)))) (q (q (q (w 0x1e043c280f30a2a 0x245c4928b430c46 0x9d418e40f39196 0xbec3f5896510e2) (w 0x10c64d415d85f2 0x8ac5ab872d08ca 0x20c46098c4d0cba 0x1bec492892711ae)) (q (w 0x2c408040438c86 0xb4a080c2fb01ba 0x8ae3218b530b8e 0x1a218ec00b145d) (w 0x167c2d184810192 0x6560ca840c8193 0xcae21a843b0655 0x87e395848f043d))) (q (q (w 0x1e0a0b0c16103e5 0xa3a0f9c65b0622 0x1a2422c41ad835a 0x6b4121428f8b7a) (w 0x39a2059c5bd0166 0x6e42dc86651e36 0xff415e8210835b 0x8461a682eb0882)) (q (w 0xcda121cb2906c9 0x1094121820701da 0x199431b81b10422 0xd3422a81ad0f66) (w 0xcdc3b481d08423 0x10fc0de818700fa 0x7a0c3c34707fa 0xd6c22041d18db2))))) (q (q (q (q (w 0xfe41f242bd85d6 0x11040db809c8623 0x2763d583d305ba 0x834277893b0409) (w 0x8161358265051a 0x161443a428d8d66 0xd96078836485bb 0x16f4064c0f10191)) (q (w 0xf9617d807881e3 0x11e21fcc42309c9 0xbec16e440d85e2 0x7c71d42dd8226) (w 0x141c0d2801c884b 0x10ee1cc8f03083e 0x10fe27184dd0575 0x106222cc0c10635))) (q (q (w 0xf0a20cc1a107de 0x337c03443c396ce 0x11ae18c865e88bf 0x169a239cab315dd) (w 0x39ac2d644838a3e 0x4440de448f8b02 0x6f60e9842e8223 0x4720e9c4970739)) (q (w 0x9745db411d9c86 0x3fc5c3885f02b2 0x1b6436d89251246 0x1a9413e86a284bb) (w 0xb5c2f885de84fb 0x37c475827c85af 0x10be2c0848f1032 0x23cc32d842b03d1)))) (q (q (q (w 0x3ac128882511a6 0x160421782fd05fe 0x10be006880284a3 0x303a24fc19705ad) (w 0x10fa254c4970b02 0x290c54981310256 0xb82098c00b12c6 0x1d42170c26b0802)) (q (w 0xa3435a440199c6 0x10fe17d843e851b 0xd54344804d06d1 0x1342e18e2686d3) (w 0x1a241b944ab8d12 0x126c049880486e7 0x21242ee409381c6 0x16040508d9d107e))) (q (q (w 0x142431144b59a02 0x1b6479284371192 0x11361d9844c886f 0x26c2bc89630335) (w 0x10443c2419b8016 0x66c0ab8911118e 0x1c9404d8e630f32 0x26e2bc86030d2e)) (q (w 0x188c257852f0849 0x22944678da305e2 0x1e6406a89251252 0x1dcc1d88eb707ce) (w 0x2c3018963081e 0xbc616080348337 0x2ce42ca85ad012e 0x6844528b871626))))))) (q (q (q (q (q (q (w 0x30b448b8911034e 0x25e2bc86030f0a 0x104673182c100bd 0x144454689ff02c6) (w 0x19428384f5003a 0x35ec04b83b10336 0x11345d485410136 0x180c4b187250af2)) (q (w 0x2c5428a9b14e2 0x66e00586928137 0x1daa257c00b0d1d 0x2c4f444b78016) (w 0x12f600585ce8977 0x1ee225fc00b14c5 0x2c54944c38016 0x132600587ba898b))) (q (q (w 0x2e92265c00b14a9 0x2c49c44cd8016 0xa6005802889bb 0x3dda272c00b18bd) (w 0x2c1b844f98016 0x14260058fcc86e3 0x3ea2286c00b1ba1 0x2c486451d8016)) (q (w 0x14be00587728a47 0x11d2213c00b084d 0x2c24344758016 0x2ae00580aa890f) (w 0x35f2197c00b065d 0x2c07745358016 0x2e0058da681df 0x13146548cc715cd)))) (q (q (q (w 0x14ee7ee836b08ba 0x35ea29fc5e91af5 0x5ec13d45498bca 0x15360758e2282f7) (w 0xef2102c26d0409 0x16d40f8426d8d12 0x9e013823883e3 0xa6a061c34b0185)) (q (w 0x1024140423990ce 0xa6e28c82ca8503 0xe1a042c5b50109 0xcf430842cb8f4e) (w 0x9162de82448697 0xf52108c35b0421 0x15ec1e6435b874e 0xef62f98ba8870f))) (q (q (w 0x392107ce25041d 0x413840e5934a 0xfe02b803e8003 0x85a02bc607086d) (w 0x9cc14242178df6 0xa1627a8d7a84e3 0x35ea1e6c4fd1af5 0x13ec6bd43d589da)) (q (w 0x10de30a8d7a8813 0x35ea276c6171af5 0x51c6bd44f189e2 0x5060a08d7a828f) (w 0x35ea27ac4f71af5 0x179c6bd41498292 0x13ee2f58d7a89ef 0x53a27ec5d10c31))))) (q (q (q (q (w 0x1744282414f8ba2 0x13fe2e884fe8a0b 0x62281c5d10a05 0x174400b40198ba2) (w 0x14662e8861e802f 0x60a146ce730519 0x18242264183833a 0x15663b085da889b)) (q (w 0xfa000c2f90001 0x3c0c0c9403f80b2 0x133c2b58565005a 0x2d5a02cc5c3009a) (w 0x16e416544cf9dc6 0x1cac28a872c8597 0xae40e382708a2b 0x2b9c6ab872b09c6))) (q (q (w 0x1f7c47b865b0d46 0x237c60988d510e6 0xdaa138cc2718da 0x39a2b1c4c50d7e) (w 0x4c2073c49b08de 0x65a098c54105fa 0x108400782570b0e 0xbdc42f88730702)) (q (w 0x15022bac3eb1006 0x3af22bec4cb1006 0xe04210869b0baa 0xbdc2ba857d10be) (w 0x1b1c32288671a2a 0x132c2a083eb0d92 0x11a424687f08843 0x4bc0cb813f00e2)))) (q (q (q (w 0xe0c34f825504ae 0x9400f86450702 0xad21c0c6c70d92 0x177c097812b8256) (w 0x123638387090d32 0x176c12b8587093d 0x17641c445758d52 0x4c475e457d8ec2)) (q (w 0x1d841c441318bba 0x7c038812f0bc2 0x1a6c34c848d0bea 0x21cc42f87070e12) (w 0x12fc282835c8713 0x10841c0852b1a3a 0x4bc1bf837b00e2 0xb5c3c9801f0896))) (q (q (w 0x95412b85f5093e 0x191435e86a90aea 0x217c1ba80870ac6 0x1e7449287df10e6) (w 0x131436386c90712 0x132c1f58d9110ce 0x1e4c1cc838486f7 0x1a7c2be81310bae)) (q (w 0x217c439838906f6 0x1b1c32288670d7a 0x364404384c50d92 0x200c26583eb06ea) (w 0xdbc00541318996 0x106c27282d886f7 0x1c41f781a10832 0x7c1cc8d15108a)))))) (q (q (q (q (q (w 0x17d43c98e75005e 0xad21bfc4cb10ce 0xa220d0c1a50342 0x24ac46787d706fe) (w 0xdbc22e8ca91252 0x1b1c35f88670d7a 0x132c04384c50d92 0x327409885411b22)) (q (w 0x21cc2c085da834b 0x131427087951246 0xc6c19e80c0856b 0xc17c81c7062a) (w 0x34543fd883d04b2 0x39d4018802f0732 0x1aa415a85f50f26 0x249449187eb0fbe))) (q (q (w 0x1af40d284e10f2a 0x1b24363864510ce 0x15046c884cb098a 0xdec0438c9d0262) (w 0xb5c21e88188007 0x1ac3548253027e 0x69621f881880d7 0x191403585d31162)) (q (w 0x9468a88150bea 0x219c2fa8e750062 0x21cc4928541098a 0xfb43ce89230fbe) (w 0x132c6028d9084a7 0xb5e1e385aa856b 0x205409f81a500d5 0x40fc8031004a)))) (q (q (q (w 0x1e4a000c7eb0c8a 0x312c25f828f0796 0x13946ad876908ba 0xc7416b8d150002) (w 0x219c03f82b50976 0x24946098541193a 0x1f5c49488cf0fbe 0x1e7449188731256)) (q (w 0x1ae6c884cb07da 0x81c2c08c2505dd 0xce427283371ab6 0xb5c0748d150002) (w 0x327426288670232 0xa7410685410996 0x1f7c492831d0976 0x21cc129892b0fae))) (q (q (w 0x132c1f6879d1246 0x233c129806b180a 0xc1f6879d1252 0x364435e813106f6) (w 0x13142b186c90d8e 0x62658087193a 0xe68a8d251b21 0x169c3548dcd1931)) (q (w 0x1f7c1ae848109b2 0x32a46258923097e 0x1314322845d0016 0x3dc30d84f680d7) (w 0x304c3b4806a8233 0x1da422e406b81ea 0x6962628ca90263 0xc740d2806b1249))))) (q (q (q (q (w 0xe265800307ce 0x1172035c5bd167d 0xdbc0d2c4c51d82 0x1ac147c4bf04a7) (w 0x39d478180030976 0x31e2001c7930732 0x13dc7b384c102d6 0x1cc28f8951121e)) (q (w 0x31bc80a84f685df 0x2d9427d407380e6 0x44c2bb43158a92 0xbfc18f833703f6) (w 0x14340ba818f063a 0x49c7dc8ea30706 0x5c42a0839910ce 0x356c3448754831f))) (q (q (w 0x6a41a082c70a9e 0x12ec0d385310836 0x69439184bf0b7a 0x24ac3eb8d910c36) (w 0xfac262845d1282 0x95c0c784f70a86 0x1cc354859f04aa 0xe64322831509b2)) (q (w 0x217c4928c130016 0x11744a089230fbe 0x132c2a083eb098a 0x12040d284be831f) (w 0x13ec093850d1a3a 0x63c2d385a305de 0x11744a0892310be 0xc2a083eb06de)))) (q (q (q (w 0x132c00087930732 0x327426285630d7a 0x158c0438ba3010e 0x381c24d82ba8003) (w 0x11746c8886701aa 0x6ca001c4cb07d6 0x233c00141b38c0a 0xbfc265879b1252)) (q (w 0xdbc229800b05fa 0x1172001c2f71a2a 0x1b1c2b180031eba 0x131436480010d7a) (w 0x1ea43c54003810e 0xe1b780028577 0x398c703816d0f29 0x232c49282bb0996))) (q (q (w 0x219c35e85791032 0x1b2436386451b22 0x42628563010e 0xca41a48e0082db) (w 0x387459980a9064a 0x137c57042bb878e 0x7441e807704b2 0x22943ef86fd005e)) (q (w 0x1c1c3ca89251246 0x2c5c4648e0684b3 0x96402f801d0dfa 0xbe417d83ef07da) (w 0x132c3b08d9110ce 0x96473a8d1484b3 0xa0212cc541098a 0x39d203ec07d037a)))))))) (q (q (q (q (q (q (w 0xc2a080870d7a 0xdbc22e41bd9a2a 0x165a18fc94105df 0x36442ca8605004e) (w 0x2f4013896486ff 0xdfc186830f0612 0xbec18f8925114a 0x1af412c81bd05f2)) (q (w 0x131404386c90d8e 0x5b43b080030002 0x158c00185410eea 0x1e52000c6bd010e) (w 0x1522001c761080a 0xbc42d6416d89b2 0x2ce420841bd8ec2 0x1e4c11242599626))) (q (q (w 0x12fa178c399075e 0x1184110431f8952 0x15a421b863c8443 0x51c27684f686ff) (w 0x1af45eb80868703 0x5dc25f40878002 0xe0e0a484f682ef 0x1da1c2c0791139)) (q (w 0x21c2b143898936 0xebe0a084fa810f 0x1522202c2850a91 0x10f62048421886e) (w 0x7ca21fc3d50a91 0x238a0f9c8d5164e 0x190c22e44238846 0x336c304891288a7)))) (q (q (q (w 0x1236204831088c3 0x127e7128aa30aa1 0x12a636d81e70cb5 0x522260c3cd0d65) (w 0x13060a084c11676 0x12a26fcf110195 0x12e11e823f0d12 0xc7211ec4cd0d69)) (q (w 0x10242a4423f87ee 0x184c01888c0899b 0x9f42fd800e8a0b 0x23b445d83f30d4a) (w 0x219c40b88191d7a 0x32742bd8697010e 0x1d841be85dc801f 0x168c0b8879284fb))) (q (q (w 0x15221bec6ef00d2 0x168c2d3862d0a3e 0xba438f8bf28a3f 0x8ec2dc85530cca) (w 0x19922a9c3f70372 0x11722b1c1b90b72 0x94a2bac00b1896 0x64431681db0d66)) (q (w 0x149c27d85490f16 0x168c2d38d1d12a2 0x76e25f8339064a 0x13ec6f282791ce9) (w 0x12f42918951062a 0x3ce42a4425381a2 0x137c034852108fe 0xf1c6f28e750f1e))))) (q (q (q (q (w 0xa1468e427981a6 0x136404884c505e6 0x9e42a0831507d6 0x356c1298d3306d6) (w 0x34c06884bb0682 0x76e265833903b6 0x5a43b482f30015 0x15041e38393064a)) (q (w 0x87416883e707d6 0xc7419c81db02d3 0xf5c440421d8996 0x169c2408d1c84a7) (w 0xf1c18a42d1864a 0x63a26cc78f15b6 0xd743c98e75050a 0x5a426c84c90dce))) (q (q (w 0xb44069808500d2 0xc7419c82530ed2 0x34720b4c21d0996 0x3442d585bd002a) (w 0x5a46ad83410976 0x56265831d043a 0x1da422e81d303b5 0x132c1f584bf063a)) (q (w 0x32c279872282d3 0x1d5410582070a8a 0x1e2c26486890096 0x106c2a782c70a52) (w 0x24ac46787d70c52 0x2146c887991252 0x94c07e816907d6 0xd046ad80150ed2)))) (q (q (q (w 0xce418e84cb0976 0x15040c2839900ca 0x10409440fd878e 0x12b42c082a304a2) (w 0x1bdc0b483eb0122 0x2ac41b58315098a 0xc0c35e8c6b0a42 0x1da422e864310ce)) (q (w 0xc7426584bb0682 0x1061e3854100ca 0x10407e848102d1 0x1502020c3c70a82) (w 0x56c13c409182d2 0x2d14048878f0992 0x117419c84bf0f26 0x356c17984c50ed2))) (q (q (w 0xc7426584bb0682 0x4a6264878e81fb 0x2143c98065168a 0x356c129804101fa) (w 0xc7426584bb0682 0xf1c048404180ca 0xce4020832505a2 0x1a406983248083)) (q (w 0x356c12980411a3a 0xc7419c84bb0682 0x53c0ed40418996 0x25405680e302ea) (w 0x169c42b847f0ffe 0x86c3a481ed0686 0x3d400a80db0606 0x134c1ec8d1d05ae)))))) (q (q (q (q (w 0x104068831d0b56 0x76c0e984be8123 0x1da41f3806b08ba 0x34740488e5b066e) (w 0x10426985ab052a 0xc7419c801501b6 0x10624082c4802b 0x12f43c982831689)) (q (w 0xfac36a82ee8123 0x2441cc83c70a82 0x132c25d81a7002a 0xe72048c4c51b22) (w 0xf9c28184fd15a2 0x64c1ca8e1d0282 0x10941188c84812b 0x233c2898629003a))) (q (q (w 0x249c4948b8703c6 0x252071cbef124a 0x150470484890e8e 0x380400d81c301c6) (w 0xc941a48d5b03ea 0x1b9c0a880d30652 0x219c3c986e9168a 0x12ec0d384c5063a)) (q (w 0x12b43928d910996 0x34642a040918122 0x540488399078e 0x24625d8d910996) (w 0x2c4c3cd40958252 0xe6416f853110d6 0x5404a83c70a82 0x24425d8d910996)))) (q (q (q (w 0x356c46b84728123 0x1041474095924a 0x24406885ab1a3a 0x38e6998091863a) (w 0x236c03e801904f1 0x2bbc0f6832509be 0x387200cc34904a6 0x23d41f387df193e)) (q (w 0x356c4b3896101fb 0x13141b580330032 0x258404a401985be 0x642a083eb0f36) (w 0xb7c1b58087098a 0x1da42ba40198a6a 0xb7c3cd89251826 0xf1c2a084bf0996))) (q (q (w 0xc7404880e30032 0xf5c1ec80850996 0xc7426580e30032 0x1b743c940198122) (w 0x2462648bdc8067 0xd240fa801b1ddd 0x1b8c0698329064a 0x2443c982f30dca)) (q (w 0xce18e80190066 0x3442d389510e35 0x1f5c29884bb09a6 0xfac6c887991256) (w 0xc5428f40918a82 0x1da422e8219050a 0x244726836b097e 0x9197ba))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15705309293),(1,495446542652956698),(2,123157383282747),(4,1842008533760098308),(5,15705358447),(6,229256563482677),(7,64077127205210604666576946),(8,905329640121639065),(9,123160269275287),(10,1139527816599478329),(11,734173611150237787),(12,1139539362880946357),(14,1747438439814627332),(15,1769956437951479812),(16,145140366901257),(17,8892344070555641061536),(18,1783467236833591300),(19,3136257265096450080786),(20,34638576132137),(21,1842014031989407748),(22,594269254085536595229594140808),(23,1823999633479925764),(24,1805985234970443780),(25,1139527816599535797),(26,2877899257575834312722),(27,37782326334113491792052244),(28,1585320400517603359),(29,222656339492894),(30,7158160948402228273300),(31,111234309995293603218694183),(32,959379434061897876),(33,7768697729048252920347879218159652),(35,77378779596217534916264096),(36,12396644407632502292552),(37,72844569826326987182211224),(39,11275534473),(40,220457316237342),(41,126457663258823),(42,224855362748446),(43,563003285842837581),(44,189339001126963258716273835095102778988166230624747673),(45,76169411041232688092758165),(47,213860246470686),(48,1342130966160039973),(51,217708537167902),(52,13691617436),(53,117111747322009),(56,215509513912350),(57,8633990565534805172314),(58,13355938164705535516714),(59,1751936541212688388),(60,1787965338231652356),(61,58830784995350),(62,1053945679448416415),(65,1139516821147672730),(66,1013427027637010588),(67,1917037),(68,140754468823227),(69,1769950939722170372),(70,13423149193),(71,4058770143806306730046),(72,2821365533218890230357128620468764309260304440),(73,255037107780600214493824434180),(75,563003285440045116),(77,9298244509867460689985),(78,76472860044298904206246057),(79,846779545894019226),(82,122417759324477208761040900),(83,106663500767381),(84,116558635663509),(85,1612420623699329062),(86,873787398487720084),(89,70125556755953532657803417),(95,10182836931263069331474),(96,10182981046451145187346),(97,72846082571938719637774489),(98,959373384130699413),(99,1914091971288031279),(100,972894630990676130),(101,959373385405841557),(102,846777347407585433),(106,5704826942),(107,7464758664006427670311952148135984),(108,1085498367852109997),(114,118790096345335697382801426),(115,56631023542339),(117,1823994135250616324),(118,89620802109591),(119,2877989338365145890834),(120,959377233092559001),(121,126941823182454236417261572),(123,8633932013241286017178),(124,231454580465737),(125,462799306858625785703518757432402448105476),(126,913676220450598765400570028095),(127,237712598388891330329757057028),(128,2066274046828607594504),(129,68726859464764),(130,23576857671343687828996100),(131,4612172440176251281444),(132,215509514051643),(133,7584145481),(136,67707852614109071773253781),(137,31132459499919444575141892),(140,70730425444587573009924186),(141,210562987032656),(142,58488567355924930475284793490778824708),(143,65289373781066162262687892),(144,53174312725014208473401163096372215840),(145,68010047175525681025196168),(148,1139542662154027196),(149,1845892415550198023570510305255428),(152,1499238),(154,869297544567791780),(155,1878047777616207907),(156,15237474514131367436292),(157,1585320400852852761),(158,873801142919995547),(159,1787979085415464964),(160,102814874558554),(161,873801142920011931),(162,8855500134100697202890),(163,102815008776282),(164,873801142919979098),(165,68623626614880074489698724039321149444),(166,7017939052736485233372188291481618),(169,199567937781810),(171,1022572326283842478055627571230),(173,58830785044553),(174,4694869026048817415480513278882880373720973348),(175,11806208975238511067165),(176,188186231035255650212670251012),(177,14130768967046296936452),(182,14898905163),(185,4612172457770786373706),(187,22952869955),(188,1139516820879220900),(189,2877980340513350729761),(192,25635840023),(193,15975290231136649994265),(195,37222562536257678115416183782436544664),(196,132507192090782),(198,13355929156956256428111),(201,927844889882189994),(202,1013428677374107799),(203,225328059175747842285173432324),(205,128108541313192),(208,240183944479044117070688296964),(210,15705358409),(212,481941791487688736),(213,14093749372060990693407),(214,8892344070555104092313),(217,12544222866021097381913),(221,210013633650735),(222,115465033697452314012614674),(223,1067471873238196379),(224,1008911880453062808),(231,7707625160090007807364358958579716),(232,14499703851815465615364),(234,188022595510297),(235,1039907415067880203164336881668),(240,210563389628466),(244,10773132750418941878306),(245,9335115465171859439803),(248,8301994212603360493704),(249,15385147566807392395317),(251,107598382906339412232339474),(252,96717644530288698027581469),(255,954852741670437013),(256,1324083581899038754),(257,1139514067200565284),(258,1058457525413044379),(260,563010432668442684),(262,13825851550),(263,114852564986300248021753860),(264,596755108982859428070765797545),(265,237708971168674597677161480196),(266,77380587588830130530107572),(267,1039903788954589719271078854660),(271,4103490942438558604689069193465547951641427972),(272,128656552321223),(273,139104395993276),(274,2064508),(276,68726725001276),(277,108202661236107751830339614),(278,8892402623947866644649),(279,15385080012813586153514),(280,213860581916676),(281,8892344063958369771673),(282,500954132431615664096874949251403910184964),(283,126035128862781461175377924),(284,2877989338365145849879),(285,77379554359468630448930969),(286,1085497268340342883),(287,12953575611),(288,15237857384424547246162),(289,972894631259185314),(290,574468561166168297214259200153),(293,1085491219281592478),(295,77380144830938618290364592),(300,227075257155649),(301,6369414459848786694579663816376346),(302,34986089388563624503763558529230795222228740300804),(303,196819964190787),(305,71335294173754012357468323),(307,6912761906),(308,68009198638809090744451225),(310,8892235967670164725913),(311,1765621068032753723),(312,1260141845905173836389917334615779166837587972),(314,57490977024711020390225840203643396114),(315,1531292598487629901),(317,2877980340513350729758),(318,12765561280204735209523),(320,103366643761311),(321,118761551470749),(322,129206375243866),(323,8781713157803979710637),(324,7139678080733797880010188656050180),(326,1071986469458370715),(327,1917128),(328,508963389252001877),(333,14499703851817747701829),(335,1342104578082299938),(336,6267541897230621935492023277789192),(337,3984978661712817840190),(339,846777347407552660),(340,56630553681982),(341,210030746722351),(345,77378779596217534916264112),(346,1585390227022381081),(347,5192893617573557325512256091717806),(348,1459212463790161989),(349,76472380365899293970047128),(350,77380144655278989490167977),(351,8892344059559786389657),(352,3129391),(353,1274554980711415812),(356,810733705035440277),(357,1139543211977121945),(359,7584145446),(361,2877899263074399174686),(364,11216124826914795126824),(365,11216124835161333678124),(366,8458019849992141612055585842511876),(367,16108044399),(368,72846562340409222574235817),(370,208922913775708),(374,864788446912544936),(375,102),(376,129746734653493),(377,139103993036956),(378,103366643802266),(384,19949416080169152142262276),(392,113262651236539),(394,111063157874778),(395,1085491218744877209),(396,3320792278522405650501),(398,182),(399,900776556900343858),(403,71335294236807156456661140),(405,7121258461302227214484),(407,77380144799411771362508952),(408,918837140468916378),(409,869297544567791779),(410,508966138702258255),(413,130306423758996),(421,11806479192865219272729),(422,959378883769442473),(425,210564866203708),(427,210022493020323),(428,1477224113520582664),(429,37781809897340870790176772),(431,139103321989301),(433,9335119983615833448601),(434,972894630990749858),(435,7220745815798841815902688892977156),(436,596754807009672456642334367897),(437,1966192),(438,18482006821439823091943128905371548684303678125344743550631940),(439,231),(440,64382384290980105672786084),(441,596756620140111435507130769561),(444,22951927878),(445,1917039),(446,76473413581741750241296556),(447,9445818456958437687386),(448,123707608784986),(449,999905782454829146),(450,1517749360589422596),(451,210562584322077),(452,14352030799142594953220),(453,123157786034344),(454,1139539913777676481),(455,3568249913653813016475691937403954669386301444),(459,65289410674559257953902742),(462,6107480126),(464,4612100382032457539620),(465,52178243255080958149180773441946755098),(470,115456548208702953215082526),(471,111063225049178),(476,8670811988390464225443),(478,563003285842698299),(481,215529915473985),(486,129206240960602),(487,186923084324941),(489,139101912703165),(490,113813212455002),(494,227806659927713056307292815380),(495,14228742341),(496,76171108344352201986490524),(497,1270046982769172501),(498,14647012061241271402500),(500,188023401308233),(506,869298094726373403),(508,222852783929093840212819329028),(509,124825391318870845456646202),(510,113262651236535),(512,77380144857965714686476444),(514,129207516110938),(515,5192893617573557370556499038159016),(516,129206509461594),(518,106397426053142479339298882),(520,213880647827521),(524,11806353092076122865695),(526,25636069407),(528,123708951314522),(529,222852783892173330467636002820),(530,277323052425806766473933455364),(531,13422469189),(532,76169411041232688092741781),(533,13577312605488443564077),(534,959372836052836505),(535,68723839295541),(536,32342565996737479477288985),(537,1878057675569782834),(539,123710025097306),(540,1058449279075770522),(541,528171407713045519509657062118060819054596),(542,129207717453914),(543,122059683897434),(546,918840439607877786),(550,68725986828317),(551,77380144799395826833367193),(552,1585320401322909727),(553,1884259),(554,8892344068356080853173),(555,7464758664006427665808352520798280),(556,51180875990761931410651758470491209746),(557,126034132625999394608021571),(558,1884262),(559,8781713157804315213980),(560,4612122911575264985117),(563,13356212885382383886439),(565,7220805243570483685901536854605860),(566,62129588314134),(568,9445818464107142906029),(570,14228717637),(572,11953868503918762827842),(573,1058448729051619482),(577,117111747338388),(578,199019188805706),(579,6862999512079604842516),(582,8670884051483536875610),(583,53882177077270),(585,129758144356522),(586,56631426146377),(588,12986944727638283378719),(591,563003836001263689),(592,436899746759057467),(593,9445746390018148540569),(594,242661940399196172998576349234),(595,77380144655275690619691168),(596,1603350193397735469),(597,596756620472152828833902698649),(599,131957033582760),(600,1558296054712672282),(602,1540284954805231635),(603,1884342),(604,463924643192447014),(605,1245208),(606,123159866572952),(607,1638472),(608,72846562344939210748944474),(609,141304157438144),(610,1917034),(611,3800443657084633423922),(612,141303352131776),(613,1572928),(614,129207516127322),(615,7584145478),(616,563010433809391707),(617,959367338091905177),(622,140754468479082),(623,64382458077957500022628501),(626,105556941905961),(629,856754247476720973414834651162),(630,123710024704090),(632,112713566543962),(634,113813078171738),(635,14899429466),(636,131953879056552),(637,13557252186),(638,15034212443),(639,927853687049044059),(640,12986944727088863125535),(642,307037240588872625724108013572),(644,1711470125062791260),(646,11585393046780497068058),(648,1085496718316355740),(649,193520556679200),(650,1657386792661917744),(651,56630352355366),(652,122609372217435),(654,16913400038),(657,1008923427942727861),(658,4612149942521428516896),(663,105565196886077),(666,1917027),(667,1612345298024783945),(668,1603335347977494563),(669,131957100691498),(671,122059347935322),(672,1523770),(676,14899822682),(678,19948973304261590514810884),(680,1603350193397932105),(681,5192893613643699717418833755185288),(682,9445818456959444754633),(683,72846082585455016682127541),(684,1558296054712582195),(686,4612122917623720058933),(687,12396716465226540220488),(688,12396716473473078771788),(689,8892344070555909496985),(691,1711436583984865309),(697,8892393616748611903657),(698,196828286730313),(703,1531274456545533971),(711,1860040527677186101),(722,1724947384008138837),(725,959370087005331609),(740,15704498285),(741,2287666511907509387284),(753,27918164071),(768,972894630655008921),(789,45084339068953),(793,436895897461628957),(803,195717969240100),(806,563003835665784909),(807,37782547861691507384213557),(808,56629211291689),(816,4612122903329330503705),(842,62129655603248),(846,869295345141883030),(909,1062978718233215141),(932,117111478722713),(945,237501088940082),(973,210014103412795),(999,229254751617060),(1001,187473309761572),(1002,58830784970802),(1003,3547457),(1004,227055728476210),(1007,3416427),(1011,15827585656013958889494),(1013,3449141),(1015,14646976031894496624658),(1017,72844901930781155104465056),(1020,3252501),(1022,3350805),(1028,93091309811315878329204756),(1030,10182981076687983411221),(1035,233103042428978),(1036,231453774987314),(1050,3186987),(1053,229253677752355),(1055,235302065684530),(1060,3514715),(1062,3416373),(1065,208915598319661),(1070,3383611),(1071,3416379),(1075,5),(1079,8302034751047790207129),(1080,3383643),(1081,3416411),(1082,229254751731762),(1084,3219781),(1085,3252549),(1087,7121285486198861906070),(1088,846777347407716521),(1093,3514697),(1096,3219787),(1106,3449173),(1109,1932097572630560800),(1112,231452701007907),(1118,633898146676459625116834734236),(1119,486442641329258546),(1127,3514721),(1130,3416421),(1131,3449189),(1134,3383655),(1136,24092983358),(1137,1486237360290619461),(1139,3383659),(1142,3481963),(1151,111225344855154132972478505),(1175,1720568578212331599),(1184,210013902397502),(1186,77379554463061318086918296),(1192,13624737989),(1200,508965586127536169),(1202,15532464787827211018276),(1207,1612349146650714147),(1210,195720318378052),(1218,195719647174733),(1224,196819762864166),(1226,126458804101314),(1228,122609439637699),(1232,1085498367852232860),(1237,1878054926186668085),(1246,4169446090902021226537),(1250,11585118260682169860122),(1275,1080994218401947820),(1279,6912884815),(1308,25692699261632521009700884),(1320,563009331411722281),(1365,1711436585125814325),(1367,869299194237984922),(1368,139104127639708),(1370,8744810636617775857818),(1373,1342104577746755623),(1377,1071985916615409820),(1378,1139541013624758459),(1381,1896066026362380313),(1382,56631023542345),(1383,3481957),(1388,3481959),(1394,1630371791967707210),(1395,1630365194897940522),(1400,195720318345252),(1401,1603335349118509092),(1403,196819762864207),(1408,1603343596663513133),(1413,195719982514212),(1414,229255087161380),(1416,1711436584387829820),(1417,3383679),(1419,3416405),(1420,104466155413658),(1421,1801489330850717719),(1422,3984960641266122113097),(1424,3615944689499939045396),(1427,3416445),(1430,1531270607113986073),(1442,139104396091548),(1448,196820165517350),(1449,196819494158374),(1450,196819964190790),(1455,8855491124148300513383),(1457,37782326334113491792052260),(1459,25636429903),(1461,1711436584387567645),(1466,3129535),(1470,1612349146651181129),(1473,3383639),(1475,3449175),(1478,56630352355390),(1489,16980517057),(1492,68725651284027),(1496,1711436584052072501),(1497,1715922041267961876),(1499,188023401234505),(1500,1878102211830980715),(1501,3984938119419493163028),(1506,1058448727910678691),(1508,1067456478330593434),(1511,195720251088973),(1513,1711436585126076501),(1515,139104396083425),(1518,140754468823221),(1523,25636511851),(1527,25636118587),(1529,918840439406518426),(1532,34156102471260894323499061),(1534,186923151433796),(1537,828762940978290711),(1539,7584178244),(1541,231454446207044),(1542,11363464596172608708628),(1543,53881573261362),(1545,3449191),(1548,55617340003330373889319048),(1550,25636511847),(1551,1603340847884443689),(1552,118761551200325),(1558,563003285909766176),(1563,62129588412489),(1564,15975150614599996686372),(1568,495452590436925510),(1569,495452590436925513),(1571,15385354707098933878834),(1572,1603343596931948585),(1573,196819964190793),(1574,3481969),(1576,62129319854130),(1592,32644797429120939409686569),(1594,15705358435),(1596,7084401006900703273116),(1597,3615976216347537907748),(1599,12986944727637813682245),(1603,131957302050973),(1608,196819964190758),(1614,1736788),(1617,123156108107928),(1619,1058450378654703779),(1620,25636462695),(1623,8560118009301033082917),(1624,1711436585126076507),(1629,959372835851509917),(1633,8670888555083097137327),(1640,22951977030),(1641,11363613216609780801565),(1645,1711436584387518493),(1649,132507057873052),(1650,122608164495519),(1656,140754468479163),(1658,96717644530288698296016921),(1661,8560293671679284551816),(1663,3615944689499939160084),(1664,22951976982),(1671,1531277205324841037),(1674,1474612),(1675,53882177175602),(1676,3578961117264740810777),(1678,139101912670389),(1682,3578961118364319522841),(1687,235851754471504),(1689,139104395993269),(1694,1585320401255899209),(1700,1531277205727518793),(1704,869298094726373546),(1705,62129588052009),(1707,1657386792662081613),(1709,1376296),(1713,231453775011890),(1736,1835104),(1739,1139516821349032106),(1746,196819494387791),(1750,196271215050812),(1752,15384863813639971684378),(1756,1531292598890307604),(1757,1603350193733214249),(1760,1711436583985127484),(1761,1139513522209980564),(1763,11806208974138999431207),(1765,25635856415),(1766,98966449619093),(1773,93091900048575592447320089),(1774,11363487114170745593876),(1775,10403119255),(1776,208915598417965),(1779,7121298996997744017558),(1782,139103993340097),(1789,1603350193397997645),(1792,11476992165),(1795,1585320400853147677),(1802,112162871140533),(1804,1062978718233223331),(1808,869298094457921684),(1810,208915598680141),(1811,70126184012814281074090120),(1812,107605761446326966176481300),(1815,68726657818669),(1817,1711436583582212125),(1819,1711436585126027349),(1822,8301940156211544694937),(1828,563010433809129531),(1829,188021991530521),(1830,139104396075233),(1832,1711436583582310429),(1833,210029672808479),(1834,837759151493054619),(1836,140754468872427),(1841,25636118559),(1843,563010432735363132),(1844,959372836119945369),(1846,60480052543561),(1847,4058725095713190404146),(1849,1071986469458370723),(1850,139104060137653),(1852,1711436585125765173),(1855,810737553594581141),(1856,4698128406),(1858,495449840583925813),(1861,131405465313438),(1869,4169446102448839639090),(1876,4612172461069388365874),(1878,495455339551465540),(1879,495455339551563849),(1881,68726725025851),(1882,196819493969961),(1884,1720563079647379487),(1885,68726859587676),(1886,495449840583950386),(1903,107212988154007),(1910,60480052248614),(1915,103915929772194),(1917,14094897792715420467231),(1918,139104395993275),(1921,139101912670395),(1922,112163139592379),(1929,7181492262),(1930,1139539911093215405),(1933,112163139592373),(1935,72846488553457668425375913),(1936,56826302738952798155849876),(1938,1878069771338784859),(1939,12175729348854992699467),(1943,869298094726373530),(1966,58830784995378),(1967,139104060276923),(1970,3615976216347537866802),(1971,139104060276917),(1975,102761830983068566870712357),(1977,52178243255081260602010120081843200026),(1983,869298094457921700),(1984,918840439138066596),(1992,563006582632587305),(1993,64382827035356422594650261),(1996,72846562344933714600403120),(1998,4612149942521025634345),(2030,131957100691567),(2045,123709353795737),(2047,8892344072204908503199),(2050,779216205366214819)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2466517 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3642020c0d10081 0xf5c1cc8d19010a 0x12ec1e3854107b2 0x1e240488d1d0082) (w 0xcc1cc83c71a3a 0x132c18e801917ba 0x13d42104015802a 0xc54039859e8033)) (q (w 0x4a45a287928067 0x27c140801680e7 0xcc2d1401784c2 0x10e403180c88067) (w 0x39fc064406385e6 0x373403181710792 0xdf45e4879280c7 0x5bc11140919e06))) (q (q (w 0x2562b889450c82 0x3d7a04fc9510d71 0x662071c06b06c6 0x7ac277820d0806) (w 0x37342ce82c908f6 0x4a63c983cb1e06 0x53e2d3895109f5 0x64a0b4c17102d6)) (q (w 0x11720b8c793037e 0xdac25f87690216 0x37340484185863a 0x18e2cf848100c6) (w 0x43426a8c19095d 0x152431c8221021e 0xa5c1498565086e 0x2441be8171002e)))) (q (q (q (w 0x38c06780c50ed2 0x168c781879300c6 0x16d42cf847d0902 0x12ec19e85ca802f) (w 0x4012031cd15015e 0xd540428207005a 0x18c06780c5009a 0x345417b839b07d6)) (q (w 0x5c2a084f90996 0x542d1859f08fa 0x5e18e81850b6a 0x2f5c0b586e907b5) (w 0x3bf400a84fb0446 0x18c68b85a712a2 0x14d417b839b07d6 0x39342658d150a82))) (q (q (w 0x18e00a80171dfa 0x18c3d385b50129 0x5e00b82cb002e 0xdac2628c371b21) (w 0x5c2648089097e 0x24600a821480c7 0x313446785f10469 0xe7449389290942)) (q (w 0x36441f58bef0ab6 0x132c25f836b0a82 0x2ac40a8816910ce 0x2443c7878b0d7a) (w 0x18e03180170992 0x24626081470311 0x303204ac28509f6 0x72c169884d09ca))))) (q (q (q (q (w 0xc7c45783ef07da 0x2e3432189ff0a2e 0xc743b4845d07d2 0x5468a84bf0996) (w 0xc3c58640c58b02 0xfa4321831f115e 0x11944a8851108ba 0x345406280af0b4e)) (q (w 0x3c0c1e58095097e 0xa3c36e87930732 0xe2a062c063002a 0x45c5618739048e) (w 0x169c2cf84bd022a 0x31e41458295013e 0x1b743c9816907b6 0x18c00b80151cb2))) (q (q (w 0x8f204fc28f018a 0x2fbc68b8923188e 0x150417b839b07d6 0xa3c36e84cb1a2a) (w 0x27c0628063002a 0x1894289850480c7 0x3161bd8794813f 0x3c0a071c9510629)) (q (w 0x132436e8793012a 0x5041c9410d8112 0x39fc08c410f80e6 0x120403585a71b9a) (w 0x540878f030796 0x33c039410f821a 0x16f403585a31e06 0x1ce1d5809e80d7)))) (q (q (q (w 0x15b40e081290b4d 0x7e4039409f8902 0x69c08783e719ea 0x1df403584bb067a) (w 0x345426588670b16 0x233c00b8d91002a 0x1ce49587d71252 0x197c1858307082d)) (q (w 0x20e443b829f0572 0x1a8c271807900ee 0x162c3b4800b0d4a 0x21c4338375095a) (w 0x1f5c49187df11ae 0x132c18e88b11256 0x1cc2c0881905f6 0x34540628925098a))) (q (q (w 0x1c1c351410f802a 0x13840774115829a 0xfb41f7811509c6 0x22c440c82fb021e) (w 0x21cc3ef80730b02 0x14d406289251246 0xdd40318087098a 0x1ce00a8d150996)) (q (w 0xf2c078809f0191 0xc743c98f151e06 0x543cc835707ce 0x5c04484c90dba) (w 0x33441f682dc813f 0xbc425d81d519ea 0x1da422e864300d6 0x2e1c45887d7063a)))))) (q (q (q (q (q (w 0x27c49289231256 0x132427e85810dba 0x18c0398089021a 0x5468a84cb10ce) (w 0xc72035c0171b22 0x1874009818b072e 0xcc27d84f70812 0x190c17740138b7a)) (q (w 0x143409380131a2e 0x349449184bb10be 0x3644031800517de 0xe6c1f582f7002e) (w 0x3454265806b0a82 0xe8c0124013802a 0xbdc09f81971072 0x5e17c83e4802b))) (q (q (w 0xce0ff80a91569 0x13141b58475180d 0x392c25d40638026 0xe0c0a0843880d7) (w 0xa141e68f0300d2 0x51c27b40738a92 0x84c3964089841a 0x4f479385e0813f)) (q (w 0x2ac45628393024e 0x13b4106410d8d2e 0x45623d820c821f 0xf1c15d80cd05e5) (w 0xdbc154845c819b 0x45e0098c9d097e 0x2c5c43a8f6f15e5 0x312c46f811991aa)))) (q (q (q (w 0x1da422e86fb0c86 0xfac2a080cd1a2a 0x15e408b83e7063a 0xdac25f84cb00c6) (w 0x18e0098c9d084e 0x370c19183610065 0xce6438b5f078e 0x3364b080fd11fd)) (q (w 0x3346ad80331ce9 0x13141b582df08ba 0x4c1b784cb010e 0x25d423780168067) (w 0x1e52066c8d510ea 0x227422b40fd85be 0x235c0668c4d179e 0x3f44928923124e))) (q (q (w 0x117468a83350af2 0x13141b58c9d05be 0x12b41b78c7510ce 0x4c3108063010e) (w 0xbe416940338066 0xbf417f854c819b 0x304c6b180c70156 0x25841518925124e)) (q (w 0x11742a083eb0f36 0x21c262836b193a 0x31d47ee88670996 0xce019801306de) (w 0xbd467284370419 0xbcc372814100e6 0xe3a039c3c71cea 0x80208bc72d0a2a))))) (q (q (q (q (w 0x1bec17741298396 0x2244275414d86d6 0x5a608980710146 0x72c18080a11a01) (w 0x11745a8825f18a2 0x24945c38c1306de 0xcc18180730f2a 0x15e41b5886706ea)) (q (w 0x1ce0a68013193a 0x116c32c850f09d1 0x21d416e801708de 0x190c2bc88d51076) (w 0x5ae038889100ce 0x1cac3698515013d 0x27e1f682cd02be 0x2cb406e8ddd004d))) (q (q (w 0x12ec68083870176 0x2e1c3f588a5193a 0xb5408b40dd924a 0xbec04588270402) (w 0x20ec0b58d6307de 0x2d4446b8b010af2 0x190c6d2809f04be 0x45e4338c1308ba)) (q (w 0x1ae64e857900d5 0x1a5c2568621022d 0x34541b58013193a 0x1af435c41178996) (w 0xb423283df0cb2 0x12ec6ad804d00b2 0x4c19c833d09ca 0x10a016cd150996)))) (q (q (q (w 0x209c10082d503ca 0x37417d85c30116 0x27c08b883b1ac6 0x122c0fd831d005a) (w 0x2d545a8825f1b4a 0x1f5c1b7845d0c86 0x24ac46b8c13189a 0x1e544928923124e)) (q (w 0x15e40a680731a2a 0x219c265836b193a 0x18c25686210026 0xb3406b402d8066) (w 0x20ac0f4820115e2 0x1dc07588211132 0x21d44d582fd05fe 0x2d4412f803f1b4a))) (q (q (w 0x86c3b4845d0c86 0x235c4918867095a 0x249c62689251826 0xe12019c36b0f36) (w 0x369443a804905fe 0x1174321825f12de 0xb5439685150ed2 0x313418e80331ab6)) (q (w 0x249449189271826 0x15042bc814d0f36 0x219c265836b193a 0x12b43108013005a) (w 0x14cc2ed402d80c6 0x10e77e802c8067 0xbec0138f6f0cb9 0x11743258e6e8093))))))) (q (q (q (q (q (q (w 0x2c6998d1505ee 0x10c2a0836f098a 0xb40098c9d0996 0x9a016c02d1c9a) (w 0x11b470388750142 0x71c64e8d910af2 0x1a944ba865b0856 0x235c62688cf0fbe)) (q (w 0x249449189271252 0xdac265853501fa 0x131416f80870026 0x5c6284043805a) (w 0x22945808d0f004a 0x3454319821711ae 0x15e46208bdd0936 0x132c43380430992))) (q (q (w 0x32741b5802d1b22 0x1174321814d0026 0xf8c258404386de 0xfe202cc8730b2a) (w 0x1d4351849b039a 0x2e1c3ef8d0f06f2 0x2844928923114a 0x3d7403d8ca913fe)) (q (w 0x3274031cd9110ce 0x131401680130002 0xdbc005845d0a6a 0x1cc3b08f5c80e7) (w 0x4c1b7845d193a 0x9340774073898a 0x188c2378425039a 0x164c0c680750a02)))) (q (q (q (w 0x22943ef88cf1a1e 0x248c49483870146 0x1f5458e8003124a 0x219c22e800b1952) (w 0xdbc2f7857b098a 0x10c00084cb0e4a 0x36440098c9d00e6 0x2c5c02c4001805a)) (q (w 0x233c28040038af6 0x1a420483ae80b3 0xe542018265041a 0x25423d8f030726) (w 0x3d9a039c6dd0122 0x1d602180010dba 0x16b417f82fd0125 0x219c6b1857901aa))) (q (q (w 0x24945c3845d193a 0xe431481a70f32 0x126c004889f0abe 0x2e344ff82ff05fa) (w 0x219c6b1857901aa 0x249422e8c9d1b22 0xfac3cc8929119e 0x117432180750a0e)) (q (w 0x1c9401680130ed2 0xc7403985410996 0x1e62004c0430002 0xbdc3b4845d03c2) (w 0x15041f580091a2a 0x132c64e831d00e6 0x2600080430026 0x12ea01cc03d0c39))))) (q (q (q (q (w 0x165415a80af054e 0xf1c12088a1118e 0xb46c885ef063a 0x240098c9d0af6) (w 0x2fc3fe8896807b 0x11bc04c852d09ce 0x343c25885db056a 0x21cc46785950b26)) (q (w 0x248c4948387114a 0x15045f784a1124a 0xc0c0008697007a 0xb46c885ef0996) (w 0x240098c9d0af6 0x20ec1618002807b 0x2c5c2bd859308de 0x190c0f38af280e7))) (q (q (w 0x189469e81570342 0x232473182c1125e 0x229c58b8b13159e 0x17bc2bd8d491142) (w 0x2c5c2bf807280eb 0x904209843a80e7 0xeb402e83cf1142 0x18943118411082a)) (q (w 0x1cc43688c9125e 0x15ec73182c10f32 0x1ca02ec3750bde 0x174491892900b2) (w 0x21d202cc5ef06ea 0xbdc3b4892308a6 0x1d402c854117de 0x364443386970e4a)))) (q (q (q (w 0x132c64e857b1a2a 0x4004831d007a 0x6009802d0086 0xcea004c1530d49) (w 0xa644fb83d3062a 0x33c46f6878b0f1e 0x2009c0010f56 0x37b4000402d86be)) (q (w 0x15ac1fe809c807b 0x10e000834f0aca 0x365a02cc0e30b45 0xebc20486af0622) (w 0x41e0879305e6 0x1ce266808880bb 0x1d62bd85ef0481 0x169c1c6847d0279))) (q (q (w 0xf04653876905e6 0x3734000808307ee 0x152c202407b8106 0x83455880690d66) (w 0x9ac10281470282 0xfdc0418f151b2e 0xfdc6cb40838002 0x1ec00040898002)) (q (w 0x24e3ef848480f7 0x2660d883ff088d 0x204ecba30001 0xa44031409f871a) (w 0x4ec01240a19b22 0x12ec6878c91007e 0x304c62688cf00f2 0xbf400888d7114a)))))) (q (q (q (q (q (w 0x2494493892905fe 0x3a143ca8c511a2a 0x310402e849b0a82 0x27c01e8d910522) (w 0x1bec32188670002 0x15e41b5836f08ba 0xb4c055403d993a 0x95c12a806b00bb)) (q (w 0x2445788df093a 0x345417b89ab17f2 0x33c42a0802d0946 0x190c10d87ab0086) (w 0x13142bc8001063a 0xf40438eaf097e 0xdac1b7845d0df6 0x21c26280a1193a))) (q (q (w 0x190c64e8579007a 0xdac1b7845d0df6 0x2f140868792807b 0x76444983c107ee) (w 0xbdc1b380170a82 0x10e2c588670002 0x34541e88cbb05e5 0x1604000834f0086)) (q (w 0x21cc6268d5710ea 0x7ec24e849b11ae 0x133c4928923124e 0x190c2c08c1d059e) (w 0xdac22e86fb063a 0x36441b7809f095a 0x10e000803d1bda 0x1204294853d0289)))) (q (q (q (w 0x1e4c1e98285080a 0x87c32c40a18002 0x31c0a88643007e 0x324405086bd1562) (w 0x249c46b8c13189a 0x36440218795124a 0x4207809f1bda 0x117437d88670436)) (q (w 0xfe01e836b06de 0xcd449183190125 0xdac0858be7180e 0x31341b640438b16) (w 0x9cc24d88730fbe 0x1a5449189270392 0x3c4c29d8271180e 0x219c6c88ca90216))) (q (q (w 0xdac22e86fb0c86 0x172049c4c5010e 0x127412b825507e6 0x3a6c0048ebd11be) (w 0x117437d82f71356 0x26262808706d6 0x32ec0ad8085097d 0x2468a83d11102)) (q (w 0x24c3d58cf10a82 0x190c10d80430b02 0xc741a7836f08ba 0x21c01e858b0002) (w 0x2604e803f098a 0xa4464e80f100f5 0xf041fb8ca71e2a 0xdac09880830002))))) (q (q (q (q (w 0xf600484f91b22 0xf601e8769013d 0xdac01e8d530989 0xf668a80091ab6) (w 0x1bec00083d10405 0x7641b5876908ba 0x27401e800102f2 0x2c325800e807b)) (q (w 0xf418e400f88ba 0x3e00784c4807b 0x163c18e80890a81 0x246ad8c4911a6) (w 0xb7c57382490af2 0x131462488d311ce 0x14d41b580091ab6 0x37b404e8c9d1a2a))) (q (q (w 0x26f201fc001007a 0x2741b580130b02 0x345426e854105ee 0x2401f8cf11ab6) (w 0xb4000803d0f56 0xf341c14001807a 0x92c7cc40098a92 0x26402581890416)) (q (w 0x4e3d982eb069e 0xb60a08ce30121 0x158423484910965 0xac00e889f00ee) (w 0x214c7198048807b 0x2c5c593813710ea 0x1f4c596403f91aa 0x8ac237803503ca)))) (q (q (q (w 0xbec08980ef0b5e 0x15e4321886705f2 0x38cc6fd801c806b 0x1f6448b88d310a6) (w 0xaac02f80351ac6 0x22bc46f89231ca6 0x89443389ff007e 0x42bc845d0c86)) (q (w 0x183405e83dc806b 0x18345d9403f876e 0x79c08340439c66 0x182c3264049876a) (w 0x327401a8d1480bb 0x10c112403586de 0x10e00087610612 0x9c36d8dad03ed))) (q (q (w 0x32741128b210086 0xbec17c87610c86 0x41828309060e 0xb6c113404388ba) (w 0x2ec41a28eb503fa 0x21642c880270042 0x7c32e87db1086 0x2f405d80b50626)) (q (w 0x4321822510ce 0x196c6578c908043 0x8b417586bd0dea 0xcfc6ad86890ae6) (w 0xce432183170976 0x14bc4048782804f 0x1c940108cff004e 0x237c41784ad1a2a)))))))) (q (q (q (q (q (q (q (w 0x212c48888d310ea 0x190c3ec88a104ee 0x12a40008225193a 0x345411287d911a6) (w 0x10c2bc80010c86 0x117464e8d15006a 0x214c01e402186de 0x31ec4b2860b122e)) (q (w 0x188405e830f061a 0x190c64e822510ce 0x417d82f90ec2 0xfdc15f8012804f) (w 0x22940ec81d70996 0x1af404386db0db2 0x2eec2cb8b211ab6 0x219c39280271472))) (q (q (w 0xc7417b8541044a 0x46446f8537110e 0x43218c9d0ec2 0xc1c1848b208027) (w 0x190c64e80130ec2 0x2bcc0ef803c8027 0x234c36d80b50a6e 0x33fc44388df0c16)) (q (w 0x131c01f87d9117e 0x8942bc86430232 0x4392862110ce 0x15e4252402788ba) (w 0x12fc23a8013004e 0x190c64e8d150042 0x892009c36f08ba 0x14bc0008d91012e)))) (q (q (q (w 0x132c0098225193a 0x6ac13d40218002 0x27fc32787990582 0x180c433857902c6) (w 0x432182251b22 0x4c2078c9d1a2a 0x4e010836f08ba 0x4009836f0a39)) (q (w 0x86171820c8027 0x196c4c2827f01fd 0xac4176402782ca 0xd635a84710ea6) (w 0x161404581090f31 0x15a4010403f8b06 0x1ecc0c487510ea6 0x113c2b18f048043))) (q (q (w 0x9fc32d40438f66 0x330a03dc6db0f06 0x20e7cc82b70ade 0xb8200ac5870029) (w 0x17cc1fd40898312 0x24e36f80948123 0x177a04ac02d088a 0x25e2c385f309ce)) (q (w 0x276049802d17e5 0xb404a848d09f5 0x20e3d98082813f 0xbdc30480b7006d) (w 0x1b6c0e840a1874a 0x79c46b80e48157 0x121c08389170162 0x219c05080ab0f06))))) (q (q (q (q (w 0x89468a8541074a 0x5547b940a18002 0x244401b8b6310ba 0x1b6c0558cdb0c12) (w 0x203201bc3a505ee 0x206442e89c502aa 0x41c48b891100c2 0x28401b8783090e)) (q (w 0xec03887f9107a 0x2d9c155841d00ce 0x341d288df1246 0x894433854105ee) (w 0xde00086431a2a 0xc3418582b91c51 0x21cc42688d50ab2 0x11e429c813e80c3))) (q (q (w 0x2354030843310ea 0x1c2030c87b0c86 0x2863cc84250932 0x237c4918b670556) (w 0x18601280611192 0x1c40bf809707f5 0x17cc01580ab112e 0x1e6443886d90db6)) (q (w 0x77c16940979626 0x2d9c4c882ab083a 0x31c446f8923020e 0x2be17b800d074a) (w 0x3c4c4918abb045d 0x2d641e80b19952 0x389466d802f805e 0x89205dce2f0c86)))) (q (q (q (w 0x426140bd8002 0x31e000851c817f 0x16a06ac00107c1 0x4214405b8002) (w 0x6000809a81af 0x11a409f80171031 0x196c32c802503be 0x28204dc8d70aa2)) (q (w 0x232c4928b670582 0x1c44638efa8143 0x2d9c1608425012e 0x2ac2f986d90db6) (w 0x67c2128626812f 0x1b14057406d80da 0x345405e8541006e 0x2542928096806f))) (q (q (w 0x2d9c160805f1b96 0x1b141ba8725081e 0x25e36c86db003a 0x17cc1f480610f09) (w 0x25c4928b87013a 0x1b6c392858b07ee 0xc7466d80ab0db2 0x18605e808710ce)) (q (w 0x1824057c58107f5 0x1e641f38097012a 0x21c03089111626 0xdd420780bd10ce) (w 0x25e658809e80c3 0xf9c04a85f3015d 0x25c4888b130f32 0x2ea04ac375081e)))))) (q (q (q (q (q (w 0x2c6548923164e 0xdd40308095098a 0x219c2c5845d006e 0x4c1b78d15017a) (w 0xdbc06340379b22 0x7a01bc03700c3 0x25e4298e2519b6 0x24742a787d70241)) (q (w 0x1bd400e809708c2 0x1e5420881a100e2 0x1af47318b670376 0x3aa2057c6d90db6) (w 0x68400b85850c0e 0x8ac20f849b0226 0x77c16c8c130fae 0x210448b891d03ce))) (q (q (w 0x19c5288aab020e 0x398c16080af0822 0x2be321872516ce 0xfb43868dc71dd9) (w 0x369404b841900e2 0x24ac6098b270fae 0x190c05789251246 0x364468a886705de)) (q (w 0x2fc05e852f0996 0x102401c4037806e 0x1a403984fb079a 0x24c016805b1632) (w 0xde01b80608073 0x77c40c885d0029 0xbdc1d089171222 0x2f443385410a12)))) (q (q (q (w 0xfcc07740159a2a 0x14342c185850392 0x212c42e87d9138a 0x219c07f8cd302b2) (w 0x34542a083a505ee 0x195c25940af817a 0x3e642a780af0742 0x312c24b86f50cd6)) (q (w 0x162c1758573097e 0x1b6436d86bd0c42 0xaac3218da5110e 0x150400688df1246) (w 0x34540098037013e 0xa43cc40af817a 0x3449180af1ab6 0x2f468a809f0a82))) (q (q (w 0x345c38581048053 0x5417b8e850bfe 0x345405e88670a82 0x303a00ac5810c86) (w 0x125c62182ad0252 0x86c2b984bf0972 0x22f2057c5810c86 0x6dc0c4804f03e2)) (q (w 0x8c7ff8317132a 0x1ecc2da85550ae2 0x234c09c84ba8047 0x12fc04686470aa6) (w 0x219c225849b0046 0x8e6ad845d0f66 0x8c00b8c390ec5 0x2bc6ad81e5063a))))) (q (q (q (q (w 0x17fc0558025104e 0x117432188670efe 0x2f436c86db0d7a 0xfdc04140af8b02) (w 0x12fc62186f5063a 0x190c01b82eb0ae6 0x9d460640bb8b02 0x24443f5896510e2)) (q (w 0x941db8567122e 0xbec18e8023002e 0x160405e886705f2 0x1772011cd5b03ca) (w 0x212418e839907ea 0x794011883f16c6 0x5405780bb1ab6 0x1b6c36c80290b02))) (q (q (w 0x345405e80130d7a 0x11743218697006e 0x77c01f8818802b 0x248c08389171b4a) (w 0x341d28e7911be 0x2f4321886705ee 0xa61a7831c8047 0x338c0db83bf0892)) (q (w 0x150404f82eb0176 0x1ecc22e80150046 0x3ae201fc0371a2a 0xaac00b827b0936) (w 0x1f64012879916ce 0xedc58988dd1706 0x79460f810711a6 0x103c433803f1ab6)))) (q (q (q (w 0x160405e80490c86 0x540118541013e 0x302a01fcd1508ba 0x1e040b989170a16) (w 0x27c2c0803f0bfa 0x190c00a80230a82 0xdbc68a80bd08ba 0x248c062401580c2)) (q (w 0x188405e84c5046e 0x4c2c58d1510ce 0x3bda00ac015006e 0x110404c802381da) (w 0xff411d804b066e 0x52201fc2eb069e 0x81c10680f70032 0x12a04fc3810416))) (q (q (w 0x110404f887f0046 0xe0417583f7069e 0xf2011c0130086 0xbe46ed8dbb0aa2) (w 0x40438588d3110a 0x310c09c8c0f0542 0x2f443384bb008a 0x125c2c081e50c86)) (q (w 0xd44023403d897e 0x10e1fb81b90ac6 0xe04016843d0229 0x131411b85e2808f) (w 0x345443380130b16 0x117405e80370c42 0x15542a38372813f 0x2682057c5710466))))))) (q (q (q (q (q (q (w 0x190431b81b50a86 0x2ee0c4820d0ad2 0x47c31d819100b5 0x2fe20180e9035e) (w 0x2bc05f80890175 0x1d4435e8228815f 0x62c1c9818907ce 0x2514320816702de)) (q (w 0x2ee2b886890aaa 0x303c1ce82af0199 0x1254621862b0972 0x12ec05d84bf092e) (w 0x14bc2658d15015e 0x11c2c0845d017a 0x1c3406640af8436 0x310c25c8c0f0177))) (q (q (w 0x12ec25f862b092e 0x3162dc85b513fe 0x132c68a821b015e 0x2be023858108ba) (w 0x2042a1828705d9 0x6bc0c485190eae 0x2062b885550c82 0x66c05f81890069)) (q (w 0xd600980470102 0x62c23d8189080d 0x15544a2864102ce 0x188401a803d0ae2) (w 0x356c52886bd008e 0x1174321809f015e 0xdc392842f0a82 0x345405e84cb0026)))) (q (q (q (w 0x5744884035802a 0x2063c28b63122e 0xd42dc85b50079 0x190c31080af1ab6) (w 0x150404f804708ba 0x542658725085e 0x4c01b80bd1a2a 0x91467d886e806b)) (q (w 0x15c4344804d06e6 0x2fe06c845e807b 0x1acc05f89510c01 0x2260c48089041a) (w 0x644146873f0c71 0x3a40d7811f00b6 0x16e00980890806 0x1240a8809b122d))) (q (q (w 0x16c35e8ce31556 0x1174321803d097e 0x10bc2a0809f008e 0x219c05e8d150996) (w 0x322024c013006e 0x624739875505ce 0x22634485710d7a 0x13fc70c81430159)) (q (w 0x35c2d0847d0902 0x22403f8403032a 0x2262b880470d7a 0x235c06b8c210cb1) (w 0x2aac114891707ce 0x12e431580ba8137 0x125c24a8c43181e 0x12ec04d8089097e))))) (q (q (q (q (w 0x160422e86430092 0x10bc2a0809f008e 0x2f468a84cb0a5e 0x31410d8013006e) (w 0x160422e86430436 0x10bc2a0809f008e 0xdc05e8d150996 0xd2c03840498026)) (q (w 0x30346d282fb0182 0x1fac60988190fae 0xf0c3fc89251256 0x2042ff80ab004a) (w 0x29443288f910db2 0xd40248d5b03ca 0x4c2c580470b02 0x11743218541006e))) (q (q (w 0x132c297842f013e 0x5443380bd1a2a 0x18418e8769063a 0xd6745803e802b) (w 0x1ecc1bf83fd088d 0x1262b884aa806f 0x1863ef816d0d45 0x2ca040c5a50f29)) (q (w 0xc1440c40898d12 0x336c04b87850142 0x24436c86db1222 0x27404a85f30b02) (w 0x24620786430e4a 0x21c26281f30bc5 0x14048c5410122 0x2f400a831d0112)))) (q (q (q (w 0x4c6c88d1510ce 0xeb2044c4ad0c86 0x5c2ed862709b6 0x246c40c8871119e) (w 0x17cc2c089171222 0xf9c2098039012e 0x2d9c1ab807100ce 0x1c9473181bb0f32)) (q (w 0x5e3218015063a 0x2c9c5d885f300e5 0x32a200bc0171246 0x150400b84c506a6) (w 0x356c1368369085e 0x22427284cb0a5e 0x5418e84ad0b7a 0x364468a8867017a))) (q (q (w 0x6042d840178026 0x245c4888b871626 0x215c42c805f012e 0x14940bd839c80bf) (w 0x86c0028541013a 0x5418e840f068a 0x1624b8d91017a 0x1e641ab83e70071)) (q (w 0x1fec22c4039863a 0x1d842c28231038a 0x2edc5a98031003a 0x2e1c6098b2700f6) (w 0x249449188d70fd6 0x11342a082e10072 0x14bc6ad855d085e 0x17c00284e50996)))))) (q (q (q (q (q (w 0x125473686f50e1a 0x12fc24b849f034a 0x4c2c58643002e 0x219c05e8015063a) (w 0x3d46c8845d1a2a 0xc6c05b80aa800b 0x161404581df0cbe 0x103446b87eb1032)) (q (w 0x4241078879122e 0x2324491879916ce 0xbdc00683a504ce 0x219c05e80910c86) (w 0x190c2c5833d0996 0x7ec1f38de6802f 0x16c45a9879901b6 0xe645788df1246))) (q (q (w 0x1c404e819f0a49 0x2c9c00680970a82 0x39b424a870d0072 0x190c00b8497034a) (w 0x219c05e831d0026 0x132c19f8d5b08ba 0x12ec68a8015067a 0x1902002cd91000a)) (q (w 0xff42b480130b72 0x1ecc18e82bf0372 0x17e1fb82b2802f 0x338a01ec5b90079) (w 0x48c0928021019e 0x12fc046819b0aea 0x150400688df062e 0xce400985b90086)))) (q (q (q (w 0x345405e8015063a 0x140dc80170f66 0x22c41698b52802f 0x245c46f83ed07de) (w 0x1af455581f30452 0x11c2c0849500b6 0x132c2178541015e 0x190c2dc80bd0a5e)) (q (w 0x4c01e84bf092e 0x345400b84e51ab6 0x117400a831d000a 0x15d411b88de8043) (w 0xf425f8021098a 0x188418e80130b16 0x356c43380bd000a 0x345400a801709ca))) (q (q (w 0xbac04c8034802f 0x5419c87b3063a 0x8b42da8689049e 0x1ecc19f8d5b05d6) (w 0x5425d833d0996 0xfa009c0131a2a 0xfa45a981fb087a 0x1ecc18e88af11be)) (q (w 0x1b7c0414021892e 0x342a083f700be 0x345405e81890042 0x1ecc18e82eb0132) (w 0x1502010c0150672 0x56c46f8023001a 0x12fc01084c50aea 0x117405e831d0026))))) (q (q (q (q (w 0x132c3d9833f1ab6 0x5400b84bb067a 0x161b780051a2a 0x361c0843d0419) (w 0x31a009c83504b5 0x65c0094005800a 0x4e2fe85ff003a 0x1618e87690009)) (q (w 0x17cc07940158606 0x860558070802f 0x1af42e481890ead 0x11543d983470132) (w 0x5846dc4023800a 0xc9a01ac0151b82 0xf60028285062a 0xd1c65d8ce30aae))) (q (q (w 0xfe002843d07fa 0xd92021c5b50421 0x352023c0050b6a 0x98c4a28e270e72) (w 0x11c2b885b5010a 0x1da02dc0051ff6 0x5400b405f85fe 0x155c1bf83fc802f)) (q (w 0x1ecc1a38065036e 0x395429f4065800a 0x1e1a039c07f086e 0x3fec002407b8752) (w 0x6c4276832e80ff 0x10403440838f66 0x17c0094041800a 0x4e2ff85fd003a)))) (q (q (q (w 0x1202fce690009 0x17fc03d4089869a 0x2360188b1a80f7 0xc5201ecce30079) (w 0x169c26f809189e2 0x256002834d0902 0x12c10380910195 0x12042d380950642)) (q (w 0x246002834d05d6 0x24425e80590a45 0x13d418a4059800a 0xba40f781870196) (w 0x3c6c7c08069064a 0x43a04ac0051976 0x129c31e8097886e 0x1422a87b30372))) (q (q (w 0x168c2408f928137 0x142da80470b3e 0x1cc0548f20813b 0x10d410683d50a7e) (w 0x25c034832f0106 0x1943d982e305d2 0x3882039c0050136 0x26540f88f1b1f26)) (q (w 0x1ecc2aa80470036 0x10c002401b800a 0xbfc17e84228087 0x1f7c43a86590d46) (w 0x300c3cf409f91aa 0x237c49185ad1922 0x127424d809f115e 0x14fa04fc6431882))))))))) (q (q (q (q (q (q (q (w 0x377c76f80a70906 0x10fc10640a181da 0xdc31780a10d3a 0x84417587b30132) (w 0x1d5a01bc005069a 0x12a050c18919c6 0x81c0f6808505ce 0x3fec2da83650506)) (q (w 0x25c27b404b800a 0x140f683b8810b 0x341428330814f 0x1d24002400d89f6) (w 0x2be2968424815b 0x36002802d0019 0x16ac14a83c50081 0x12020c00509a6))) (q (q (w 0xeec00240b38692 0x2ee1928004816f 0x12060c3230009 0x34400240c5955e) (w 0x32e06980048193 0x12066c3470009 0x32ec00240cf8fe6 0x34e00a87ee81a3)) (q (w 0x1206ace150009 0x3e0400240d79e36 0x36e1b8800481b3 0x1206ec42d0009) (w 0x2ee400240e38a46 0x3a671e800481cb 0x12008c0110009 0x134c00240eb8506)))) (q (q (q (w 0x30e061800481db 0x12078c5ab0009 0x4d400240f59efe 0x3f600a830081ef) (w 0x1207fc8810009 0x6b400241018666 0x42e1348004820f 0x12086c4550009)) (q (w 0x54079410f830e 0x3ce15e8004802b 0x12089c2430009 0x44400241158656) (w 0x1626f80048223 0x14a08bcca3019d 0x2664231861d008e 0x3394034847f09e6))) (q (q (w 0x2ec00480cb000a 0x1605980a701fe 0x2dc6a88e0101e9 0x36c19680c08013) (w 0x3541ca83931c02 0x12da029c093005a 0x2a405d40c18012 0x36e47186a28197)) (q (w 0xc42042c2f50109 0x40407981490032 0x1f6200cc0b7010a 0x242042c1dd027e) (w 0xe2048c0cd0022 0x76424b84650f9e 0x12fc32180ed01c6 0xe6066809100b2))))) (q (q (q (q (w 0x16605e80e50bc5 0x38041748493021d 0xf406b80d900d2 0x2b402c84c519c6) (w 0x69202cc0cd01a2 0x34402f80d7007a 0xf404a405f819a 0x16425f805f034a)) (q (w 0x33422e80d10072 0x2b2c1bb8c2c8073 0x58c00a88190f32 0x190c00884bb0af2) (w 0x3274301840f08ba 0x4643380bd1b22 0x11740088acd097d 0xe464e86030a82))) (q (q (w 0x6f2008c0bd1b22 0xbfc17e80fb0366 0x107416088a5170e 0x58c00a881913fe) (w 0x446ad8f9d0af2 0x190c01c8c9d0c06 0x15046c8840f08ba 0x4618e80bd10ce)) (q (w 0xfdc79781170011 0x11aa00ac0dd016e 0x14ac49288d701f2 0xf9c1888799011e) (w 0x2c03e8111019e 0x24c08984c5010e 0x3dc04480bb03b2 0x117432180290202)))) (q (q (q (w 0x304008858b016e 0x119c1c840398022 0x250448c83e711da 0x1314043800b05ca) (w 0x31201ec0bd08ba 0x2dc01e802d16ea 0xe464e860302c6 0x2f422e8d910022)) (q (w 0x249c137401190ce 0x2b941ac88e31122 0x239456c87df1116 0x2c2ba8ead11be) (w 0x11401f84c5010e 0xdc04e8d5b097e 0x41c25d845d019a 0x4425b80bd0a82))) (q (q (w 0x64004831c806f 0x2600887b3006e 0x20c05082eb00e5 0x26c08680650f66) (w 0x15e404f4019819a 0x6426280870016 0x3274008845d019a 0xc7443385410012)) (q (w 0x3cbc04d80ca8033 0x6418e80b7019a 0x1e62004c0110012 0x2264084855f0236) (w 0xbf424d80770116 0x206466884b5176e 0x160400b89ff170e 0x219c6c885f30c86)))))) (q (q (q (q (q (w 0x2c75d4011817a 0x4200bc0bd098a 0x103c39280890a0e 0x66004845d0a82) (w 0x41448d81a31155 0x10743cc83ad041e 0x2f443386d90db6 0x2dac0368020806f)) (q (w 0x248c4948b27119e 0x219c36d86d9006e 0x2140334021817a 0x10743cc8af104fa) (w 0x244449188d710e2 0x190c6588f25122e 0x219c386870b0be6 0x68c6164037817a))) (q (q (w 0x219c05e810506b6 0x233c08e8b108073 0x1e644918929164e 0x1b6c36c80210072) (w 0x17cc385870d006e 0xde43380bd0a82 0xcc5858c7f0041 0x25bc33381d9027e)) (q (w 0x233c07a80251d6a 0xea446b8c1310e6 0x249449189290732 0x1e5408186db0db2) (w 0x17cc321803709a2 0x8605e88670a82 0x2c4c438827d0f31 0x2c4448b89111032)))) (q (q (q (w 0x12ec07883990b02 0x17cc22e86430042 0x2f46ad85411b22 0x243928019063a) (w 0x1c9402b80108033 0x103c6c88c9d0af6 0x11742a08019017a 0x5418e40118012)) (q (w 0x389436d8034802b 0x1d4450891117a6 0xdd405b8015193a 0x242078d910022) (w 0x1312008c0bd10ce 0x34425f80a102b6 0x1ecc08680990086 0x117418e82eb0052))) (q (q (w 0x2a00ac0090022 0x66c62186f50802 0x434068801b097e 0x13c3d98643019a) (w 0x5418e845d020e 0x5600880090b02 0x1e1c03d83a70049 0x2284488807904ee)) (q (w 0x3c0a582ff05fa 0x1bd40c480e7098a 0x12fc0118099045a 0xa41758acd063a) (w 0x443d9845d0c86 0x32742bd85f90a82 0x219c05e8009002a 0x22bc43984b0801f))))) (q (q (q (q (w 0x8e40778d01025e 0x2f42fc82ff05fa 0x12c46dd812a8033 0x22ec46980df08ee) (w 0x358c3ec848f1eca 0x190c385870d0032 0x11742fc80e70af6 0x3ad200dc0bd10ce)) (q (w 0x8e2010c3f111c2 0x205c2478ad912de 0x310424e80210032 0x190c25d80e70036) (w 0x117464e857b0bf2 0x2b3425f8317017a 0x32742fc800f1ab6 0x2422e8541002a))) (q (q (w 0x3ca004c0bd0022 0x3e05b87b3047e 0x110c70080a90229 0x42c6a88f2f0882) (w 0xc7405b80cd07ee 0x1ecc004800f002a 0x2346d840098022 0x248c74087610db6)) (q (w 0x125c5c68eb3089a 0x2b425f849f0f32 0xef41f5839f0c86 0x219c2a084cb1b22) (w 0x39b42af400f817a 0x106c16c806f054a 0x1f5c421889b0c52 0x146c36d801f119e)))) (q (q (q (w 0x2ea422689291256 0x12ec0d387991d66 0xe7c3218725001e 0x15042658d9107d6) (w 0x3e43380bd0436 0x2f4043800b1c91 0x254438d80ec8023 0x1af405685a7063a)) (q (w 0x150400880c91d66 0x198425d4015817a 0x40078d5b002a 0x1504008845d1b22) (w 0x3e05e80090996 0x2fbc759825d1751 0x2f443383eb073e 0x562c58621097e))) (q (q (w 0x5425b80b30095 0x132c2a0800f08ba 0x5dc00940198012 0x2cc5c3885f0096) (w 0xbf449289230db6 0x1e647598ba9063a 0x117432180191a2e 0x4434b83eb073e)) (q (w 0x3c00484cb0a82 0x1522009c867017a 0x1a2402684d707be 0xbf41c440198ae2) (w 0x358c00e837905fe 0x1b6c36c860d170e 0x2fbc7598ba9124a 0x2f4433845d0c86))))))) (q (q (q (q (q (q (w 0x327400dc4cb0a82 0x4e00480130043 0x3c004807f0041 0x25143a5805a8043) (w 0x16d471380eb19c6 0x327400a843d0ae2 0x1504008845d0036 0x13c00780090996)) (q (w 0x1c2007c0130042 0x304c0c1801f1b4a 0x249449586d90bfe 0x3c3cc8eb31752) (w 0x3e4432880210976 0x15041f580131ab6 0x24265845d0c86 0x248a007c0bd10ce))) (q (q (w 0xba008c94100c2 0x2f443386090c0e 0x131422e8643002e 0x176a009c00b010e) (w 0x21c405c85990536 0x245c48880ab114a 0x17e42bd81cf00e2 0x5643380bd07de)) (q (w 0x304c43980330ccd 0x2d9c38589251246 0x12fc01681a48037 0x8606480ad029e) (w 0x1604980d50009 0x1f7c6f080af0d45 0x32a40d48923164e 0x1314043800b034a)))) (q (q (q (w 0x190c3928607000a 0x8e05e886708ba 0xc740118005002d 0x132c6c881a7089a) (w 0x2400780210976 0x39446f4005817a 0x2cc02584bf1896 0x1314005831d017a)) (q (w 0x3c22e8005001a 0x304c57b803a800b 0x32a40588925107a 0x235c01380168047) (w 0x32a401189250862 0x1314043800b0026 0x14c7c886510682 0x8425d80051ab6))) (q (q (w 0x132c22e86430b16 0x219c00783750012 0x340004005817a 0x15e43218062801b) (w 0x10dc00c4013993a 0x131400980490b86 0x32740058eaf097e 0x3c002800d010e)) (q (w 0x6622e80090996 0xa741f680970021 0x24445898ca88023 0x2f426284cb1bc2) (w 0x182c306801e8043 0x2ff2011c0bd10ce 0x246445288ed01b6 0x8401182e5122e))))) (q (q (q (q (w 0x21c26286431122 0x2f464e857913fe 0x8400880708043 0x6425d862b13fe) (w 0x4c64e85790c86 0x3426280870016 0x2400284cb001e 0x1834017401188ba)) (q (w 0x17400b80bd10ce 0x2c0088d5b1f22 0x327400684c5010e 0x132c22e8643000a) (w 0x2f400783750012 0x7412c88c6800b 0x2f443386db0512 0x11441d68622801b))) (q (q (w 0x22bc464892307d2 0x17cc02b800d1e4a 0x3605e858113fe 0x24a41d884251a5d) (w 0x1c340dd8e67171a 0x27fc226800d07da 0x16046c880570be6 0x1c2008c0bd10ce)) (q (w 0x12ec05580138c56 0x4a00cc0bd10ce 0x12fa009c4bb0b02 0x2c4c1ab804707d2) (w 0x7648b8911170e 0x17fc2fe801f0025 0x62009c0bd10ce 0x4c3c087850766)))) (q (q (q (w 0x37842c0870b0e1a 0xc72009c0bd003a 0x312c25f8047014e 0x4c3ca89251826) (w 0x132c392801100fe 0x2f4226800c8023 0x132c6ad86511b22 0x132c03f8012801b)) (q (w 0x363928011001a 0xfbc25d819d0fcd 0x5a4020812d01c2 0x199c6d284bf01fa) (w 0x21cc5be896f04be 0x24a418e8c131032 0x343ca89251246 0x1a5c0088d5b0ca2))) (q (q (w 0x16041ba84cb0c86 0x29405a400d90ce 0x32a44918b271bc2 0x3426280870016) (w 0x24265845d0c86 0x219c002800f06ea 0x338c05f400b817a 0x4007804901d2)) (q (w 0x12fc00484cb002e 0x2c64e85f9159a 0x3605e800508ba 0x1e640b986db0029) (w 0xc02e892309ce 0x14402a8815112e 0x3425d862b01ce 0x190c37a870b0e1a)))))) (q (q (q (q (w 0x3c1ba84cb08ba 0x17e400b86970b02 0x24002800b193a 0x30c2054003817a) (w 0xe4c099817500d6 0x205425881270146 0x2e1c6b188731e3e 0x248c35e86d90062)) (q (w 0xe641d883b3124a 0xc10487950102 0x3c1ba86430d12 0x117456684bf0ae2) (w 0x32742fc80170002 0x24265800b000a 0x34a000c0bd10ce 0x176c05184e7000e))) (q (q (w 0x24446b188710962 0x19c0e78891122e 0x117473187990786 0x2f443385f90b02) (w 0x139c24d85b28007 0xac038889702fa 0x394425885db0156 0x2e1c59388731c6e)) (q (w 0x6c00189251246 0x356c7c8865100ba 0x17e400b86970002 0x142c0800b193a) (w 0x24265800f06ea 0x2f4433845d0c86 0xdbc063831d0ed2 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h43 h44 h47 h50 h52 h58 h59 h61 h63 h64 h110 h114 h123 h125 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466517 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3424,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z919 u27 27),Z4044,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1571,Z2340⟩,⟨⟨(R u71 Z313 71),Z3645,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1076 6),Z4142,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1730,Z2681⟩,⟨⟨(R Z551 u44 44),Z3837,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1237 u27 27),(R Z1901 u69 69),(R u63 Z2815 63)⟩,⟨⟨(R u7 Z703 7),Z3954,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1450 u61 61),(R u57 (R u43 Z2076 43) 57),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3488,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z956,(R Z4065 u27 27),Z956,Z956⟩,Z1614,Z2435⟩,⟨⟨(R u1 Z382 1),Z3707,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1116 7),Z1773,Z2713⟩,⟨⟨Z577,Z3881,Z577,Z577⟩,Z1312,(R u70 Z1941 70),(R Z2857 u127 127)⟩,⟨⟨Z749,Z3976,Z749,Z749⟩,Z1486,(R (R Z2165 u105 105) u110 110),Z3301⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3545,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1000,Z4086,Z1000,Z1000⟩,Z1635,(R Z2487 u110 110)⟩,⟨⟨Z443,Z3746,Z443,Z443⟩,(R u71 Z1155 71),Z1836,Z2755⟩,⟨⟨Z616,(R Z3910 u27 27),Z616,Z616⟩,Z1392,(R u71 Z1997 71),Z2896⟩,⟨⟨Z791,Z4000,Z791,Z791⟩,Z1511,Z2266,Z3319⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3593,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1035,Z4109,Z1035,Z1035⟩,(R u65 Z1679 65),(R (R (R u50 Z2567 50) u52 52) u58 58)⟩,⟨⟨(R u43 Z487 43),Z3787,(R u43 Z487 43),(R u43 Z487 43)⟩,Z1196,Z1866,Z2783⟩,⟨⟨(R u6 Z650 6),Z3932,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1415,Z2035,(R u57 Z2928 57)⟩,⟨⟨Z856,Z4024,Z856,Z856⟩,Z1531,(R (R Z2302 u47 47) u61 61),Z3375⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3433,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z928,Z4049,Z928,Z928⟩,(R Z1584 u127 127),Z2345⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3654,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1089 70),Z4153,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1745 u114 114),Z2692⟩,⟨⟨Z557,Z3854,Z557,Z557⟩,Z1272,(R u6 Z1909 6),(R u63 Z2821 63)⟩,⟨⟨(R u71 Z720 71),Z3958,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1454 u61 61),(R u57 Z2083 57),Z3199⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3501,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z975 u52 52),(R Z4071 u27 27),(R Z975 u52 52),(R Z975 u52 52)⟩,Z1618,(R (R (R Z2460 u44 44) u47 47) u64 64)⟩,⟨⟨(R u65 Z399 65),Z3713,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1124 7),(R Z1797 u107 107),(R Z2726 u61 61)⟩,⟨⟨Z584,Z3885,Z584,Z584⟩,(R (R Z1320 u89 89) u122 122),(R Z1952 u110 110),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z760,Z3982,Z760,Z760⟩,Z1491,(R (R Z2169 u110 110) u122 122),Z3305⟩⟩,⟨⟨⟨Z163,Z3559,Z163,Z163⟩,⟨Z1004,Z4091,Z1004,Z1004⟩,Z1639,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z454,Z3759,Z454,Z454⟩,Z1168,Z1842,(R u50 Z2760 50)⟩,⟨⟨Z625,Z3914,Z625,Z625⟩,Z1403,(R u71 Z2003 71),Z2902⟩,⟨⟨(R u1 Z804 1),Z4008,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1516,(R Z2270 u107 107),Z3325⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3613,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1043,Z4115,Z1043,Z1043⟩,(R u50 Z1696 50),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z506,Z3803,Z506,Z506⟩,Z1204,(R Z1876 u5 5),Z2794⟩,⟨⟨(R u70 Z664 70),Z3936,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1419,Z2045,(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z866,(R Z4029 u60 60),Z866,Z866⟩,Z1537,(R (R Z2326 u110 110) u125 125),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3443,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z937,Z4055,Z937,Z937⟩,Z1590,Z2353⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3663,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1097 70),Z4158,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1749,(R Z2696 u114 114)⟩,⟨⟨Z566,Z3873,Z566,Z566⟩,Z1280,(R u6 Z1918 6),Z2833⟩,⟨⟨(R u71 Z727 71),Z3968,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1476 u89 89) u125 125),Z2135,(R (R Z3208 u110 110) u125 125)⟩⟩,⟨⟨⟨Z88,Z3510,Z88,Z88⟩,⟨Z984,(R Z4075 u27 27),Z984,Z984⟩,Z1625,Z2470⟩,⟨⟨Z424,Z3719,Z424,Z424⟩,(R u71 Z1139 71),Z1812,Z2742⟩,⟨⟨Z599,Z3901,Z599,Z599⟩,(R u123 Z1366 123),(R u7 Z1968 7),Z2886⟩,⟨⟨Z775,(R Z3986 u27 27),Z775,Z775⟩,Z1496,(R (R (R (R u43 Z2195 43) u44 44) u47 47) u59 59),Z3309⟩⟩,⟨⟨⟨Z189,Z3568,Z189,Z189⟩,⟨Z1013,Z4097,Z1013,Z1013⟩,(R u1 Z1650 1),(R u57 Z2505 57)⟩,⟨⟨Z463,Z3763,Z463,Z463⟩,Z1176,Z1848,(R u50 Z2765 50)⟩,⟨⟨Z633,Z3918,Z633,Z633⟩,Z1407,Z2016,Z2906⟩,⟨⟨(R u65 Z821 65),Z4015,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1520,Z2276,Z3333⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3620,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1053 u69 69),(R Z4120 u60 60),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1704,(R u123 Z2625 123)⟩,⟨⟨(R Z525 u107 107),Z3824,(R Z525 u107 107),(R Z525 u107 107)⟩,Z1213,Z1883,(R Z2804 u114 114)⟩,⟨⟨(R u70 Z676 70),Z3946,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1423,Z2054,(R u123 Z3085 123)⟩,⟨⟨Z882,Z4034,Z882,Z882⟩,(R u63 Z1549 63),Z2331,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3467,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z950,(R Z4060 u60 60),Z950,Z950⟩,(R Z1610 u64 64),(R (R Z2429 u107 107) u127 127)⟩,⟨⟨(R u1 Z373 1),Z3689,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1103 70),Z4163,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1758,Z2703⟩,⟨⟨Z570,Z3877,Z570,Z570⟩,(R Z1293 u58 58),(R u6 Z1924 6),Z2844⟩,⟨⟨Z735,Z3972,Z735,Z735⟩,Z1481,(R Z2142 u58 58),(R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3521,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z994,Z4081,Z994,Z994⟩,Z1629,(R Z2483 u110 110)⟩,⟨⟨Z434,Z3735,Z434,Z434⟩,(R u71 Z1148 71),(R (R Z1825 u44 44) u52 52),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z609,Z3906,Z609,Z609⟩,Z1375,(R u71 Z1988 71),Z2890⟩,⟨⟨Z784,Z3991,Z784,Z784⟩,Z1502,Z2262,(R Z3313 u127 127)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3582,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1025 u5 5),Z4102,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1659 1),(R (R (R u50 Z2562 50) u52 52) u58 58)⟩,⟨⟨Z472,Z3780,Z472,Z472⟩,Z1186,Z1852,(R u50 Z2770 50)⟩,⟨⟨(R u6 Z642 6),Z3928,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1411,Z2025,Z2910⟩,⟨⟨Z845,Z4019,Z845,Z845⟩,Z1526,Z2294,Z3341⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3633,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1069 6),Z4136,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1715,(R Z2643 u113 113)⟩,⟨⟨Z529,Z3829,Z529,Z529⟩,(R u57 Z1225 57),Z1890,(R u63 Z2808 63)⟩,⟨⟨(R u7 Z691 7),(R Z3950 u27 27),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1431,(R u57 (R u43 Z2067 43) 57),Z3096⟩,⟨⟨(R Z897 u114 114),Z4039,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1562,Z2335,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3425,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z924 u27 27),(R Z4045 u60 60),(R Z924 u27 27),(R Z924 u27 27)⟩,Z1572,Z2341⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3651,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1077 6),Z4143,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1742 u114 114),Z2683⟩,⟨⟨(R Z552 u44 44),Z3839,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1269,(R Z1903 u69 69),(R u63 Z2817 63)⟩,⟨⟨(R Z709 u47 47),Z3955,(R Z709 u47 47),(R Z709 u47 47)⟩,(R Z1451 u61 61),(R u57 (R u43 Z2078 43) 57),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3491,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z962,(R Z4066 u27 27),Z962,Z962⟩,Z1615,(R (R (R Z2456 u44 44) u47 47) u64 64)⟩,⟨⟨(R u1 Z385 1),Z3708,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1118 7),Z1775,(R Z2721 u61 61)⟩,⟨⟨Z578,Z3882,Z578,Z578⟩,(R (R Z1317 u89 89) u122 122),(R u70 Z1944 70),(R Z2858 u127 127)⟩,⟨⟨Z752,Z3979,Z752,Z752⟩,Z1487,(R (R (R Z2166 u105 105) u110 110) u122 122),Z3302⟩⟩,⟨⟨⟨Z141,Z3546,Z141,Z141⟩,⟨Z1001,(R Z4087 u60 60),Z1001,Z1001⟩,Z1636,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨Z450,Z3749,Z450,Z450⟩,(R u71 Z1156 71),Z1837,Z2757⟩,⟨⟨Z618,Z3911,Z618,Z618⟩,(R (R Z1399 u27 27) u60 60),(R u71 Z1999 71),Z2897⟩,⟨⟨Z792,Z4003,Z792,Z792⟩,Z1512,Z2267,Z3320⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3596,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1037,(R Z4110 u60 60),Z1037,Z1037⟩,(R (R Z1687 u105 105) u113 113),Z2594⟩,⟨⟨(R Z495 u27 27),Z3789,(R Z495 u27 27),(R Z495 u27 27)⟩,Z1198,Z1869,Z2787⟩,⟨⟨(R u6 Z651 6),(R Z3933 u60 60),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1416,Z2038,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u50 Z858 50),Z4026,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1532,Z2317,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3434,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z929,Z4050,Z929,Z929⟩,(R Z1585 u127 127),Z2346⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3658,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1091 70),Z4154,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1746,Z2693⟩,⟨⟨Z560,Z3861,Z560,Z560⟩,Z1274,(R u6 Z1912 6),(R u63 Z2823 63)⟩,⟨⟨(R u71 Z721 71),Z3963,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1457,Z2117,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3505,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z977 u52 52),(R Z4072 u27 27),(R Z977 u52 52),(R Z977 u52 52)⟩,Z1619,Z2466⟩,⟨⟨(R u65 Z405 65),Z3715,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1127 7),(R Z1798 u107 107),Z2729⟩,⟨⟨Z590,Z3886,Z590,Z590⟩,(R Z1321 u122 122),Z1958,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z763,Z3983,Z763,Z763⟩,Z1492,(R (R (R (R u43 Z2191 43) u44 44) u47 47) u59 59),Z3306⟩⟩,⟨⟨⟨Z164,Z3563,Z164,Z164⟩,⟨Z1006,Z4093,Z1006,Z1006⟩,Z1640,(R u57 Z2499 57)⟩,⟨⟨Z457,Z3760,Z457,Z457⟩,Z1170,Z1845,Z2761⟩,⟨⟨(R Z627 u69 69),Z3915,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1404,(R u71 Z2004 71),Z2903⟩,⟨⟨(R u1 Z806 1),(R Z4009 u60 60),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1517,(R Z2271 u107 107),Z3327⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3614,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1045,Z4117,Z1045,Z1045⟩,Z1698,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z512,Z3805,Z512,Z512⟩,Z1207,Z1879,(R Z2800 u114 114)⟩,⟨⟨(R u70 Z667 70),Z3941,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1420,Z2048,(R (R u123 (R Z3050 u107 107) 123) u127 127)⟩,⟨⟨Z872,Z4030,Z872,Z872⟩,(R u63 Z1538 63),(R (R (R Z2327 u105 105) u110 110) u125 125),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3445,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z947,Z4057,Z947,Z947⟩,Z1593,Z2354⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3665,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1099 70),(R Z4159 u60 60),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u43 Z1751 43),(R Z2697 u114 114)⟩,⟨⟨Z567,Z3874,Z567,Z567⟩,Z1283,(R u6 Z1920 6),Z2835⟩,⟨⟨(R u71 Z729 71),Z3969,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2138 u44 44) u58 58),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3512,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z990,Z4077,Z990,Z990⟩,Z1626,Z2471⟩,⟨⟨Z427,Z3721,Z427,Z427⟩,(R u71 Z1142 71),(R (R Z1820 u44 44) u52 52),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z601 u5 5),Z3903,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u123 Z1367 123),(R u7 Z1971 7),Z2887⟩,⟨⟨Z777,Z3987,Z777,Z777⟩,Z1497,(R (R (R u43 Z2196 43) u47 47) u59 59),Z3310⟩⟩,⟨⟨⟨Z190,Z3569,Z190,Z190⟩,⟨Z1017,Z4098,Z1017,Z1017⟩,(R u1 Z1653 1),(R u50 Z2547 50)⟩,⟨⟨Z466,Z3775,Z466,Z466⟩,Z1178,Z1849,(R u50 Z2766 50)⟩,⟨⟨(R u6 Z635 6),Z3923,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1408,Z2019,Z2907⟩,⟨⟨(R u65 Z824 65),Z4016,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1522,Z2281,Z3335⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3623,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1060 6),Z4121,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u50 Z1705 50),(R u123 Z2629 123)⟩,⟨⟨(R Z526 u107 107),Z3826,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1214,Z1884,(R Z2805 u114 114)⟩,⟨⟨(R Z682 u110 110),Z3947,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1426,Z2059,(R u123 Z3086 123)⟩,⟨⟨Z892,Z4035,Z892,Z892⟩,(R u63 Z1550 63),Z2332,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3469,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z951,Z4061,Z951,Z951⟩,(R Z1611 u64 64),(R (R Z2431 u107 107) u127 127)⟩,⟨⟨(R u1 Z376 1),Z3690,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1105,(R Z4165 u60 60),Z1105,Z1105⟩,(R u43 Z1760 43),Z2704⟩,⟨⟨Z574,Z3878,Z574,Z574⟩,(R Z1294 u58 58),(R u6 Z1925 6),Z2845⟩,⟨⟨Z739,(R Z3973 u60 60),Z739,Z739⟩,Z1482,(R (R Z2143 u44 44) u58 58),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3522,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z995,Z4082,Z995,Z995⟩,Z1630,(R Z2484 u110 110)⟩,⟨⟨Z437,Z3737,Z437,Z437⟩,(R u71 Z1150 71),Z1828,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z610,Z3907,Z610,Z610⟩,Z1386,(R u71 Z1991 71),Z2891⟩,⟨⟨Z786,Z3993,Z786,Z786⟩,Z1508,Z2263,(R Z3315 u127 127)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3585,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1027 u5 5),Z4105,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1661,(R (R (R u50 Z2563 50) u52 52) u58 58)⟩,⟨⟨Z474,Z3782,Z474,Z474⟩,Z1187,Z1857,(R u50 Z2771 50)⟩,⟨⟨(R u6 Z644 6),Z3929,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1412,Z2028,Z2911⟩,⟨⟨Z847,Z4020,Z847,Z847⟩,Z1528,(R (R Z2297 u47 47) u61 61),Z3352⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3635,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1071 6),(R Z4137 u60 60),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1720,Z2678⟩,⟨⟨Z532,Z3830,Z532,Z532⟩,(R u57 Z1226 57),Z1892,(R u63 Z2811 63)⟩,⟨⟨(R u7 Z694 7),Z3951,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1436,(R u57 Z2070 57),(R Z3104 u122 122)⟩,⟨⟨Z898,Z4040,Z898,Z898⟩,Z1563,Z2336,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3427,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z925,Z4046,Z925,Z925⟩,(R Z1582 u127 127),Z2342⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3652,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1079,(R Z4144 u60 60),Z1079,Z1079⟩,(R Z1743 u114 114),Z2690⟩,⟨⟨(R Z553 u44 44),Z3840,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1270,(R Z1904 u69 69),Z2818⟩,⟨⟨(R u71 Z714 71),Z3956,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1452 u61 61),(R u57 (R u43 Z2080 43) 57),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3495,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z973 u52 52),(R Z4068 u27 27),(R Z973 u52 52),(R Z973 u52 52)⟩,Z1616,(R (R (R Z2458 u44 44) u47 47) u64 64)⟩,⟨⟨(R u1 Z386 1),Z3710,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1120 7),Z1778,(R Z2722 u61 61)⟩,⟨⟨Z579,Z3883,Z579,Z579⟩,(R (R Z1318 u89 89) u122 122),(R u70 Z1947 70),Z2859⟩,⟨⟨Z755,Z3980,Z755,Z755⟩,Z1488,(R (R Z2167 u105 105) u122 122),Z3303⟩⟩,⟨⟨⟨Z161,Z3550,Z161,Z161⟩,⟨Z1002,Z4088,Z1002,Z1002⟩,Z1637,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z451,Z3756,Z451,Z451⟩,Z1158,Z1839,(R u50 Z2758 50)⟩,⟨⟨Z619,Z3912,Z619,Z619⟩,(R (R Z1400 u27 27) u60 60),(R u71 Z2000 71),Z2898⟩,⟨⟨(R u1 Z795 1),Z4005,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1513,Z2268,Z3321⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3602,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1039,Z4111,Z1039,Z1039⟩,Z1693,Z2606⟩,⟨⟨Z501,Z3791,Z501,Z501⟩,Z1200,(R Z1874 u5 5),Z2788⟩,⟨⟨(R u6 Z653 6),(R Z3934 u60 60),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1417,Z2042,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u50 Z860 50),Z4027,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1533,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3437,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z931,Z4051,Z931,Z931⟩,(R Z1586 u127 127),Z2348⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3660,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1093 70),(R Z4155 u60 60),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1747,(R Z2694 u114 114)⟩,⟨⟨Z564,Z3866,Z564,Z564⟩,Z1275,(R u6 Z1914 6),(R u63 Z2824 63)⟩,⟨⟨(R u71 Z723 71),Z3964,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1462,Z2124,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3508,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z978,(R Z4073 u27 27),Z978,Z978⟩,Z1620,Z2467⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3716,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u7 Z1129 7),Z1799,Z2730⟩,⟨⟨Z593,Z3896,Z593,Z593⟩,(R u123 Z1355 123),(R u7 Z1962 7),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z771,Z3984,Z771,Z771⟩,Z1493,(R (R (R (R u43 Z2193 43) u44 44) u47 47) u59 59),Z3307⟩⟩,⟨⟨⟨Z187,Z3564,Z187,Z187⟩,⟨Z1008,Z4094,Z1008,Z1008⟩,(R u1 Z1644 1),(R u57 Z2502 57)⟩,⟨⟨Z459,Z3761,Z459,Z459⟩,Z1172,Z1846,Z2762⟩,⟨⟨(R Z628 u69 69),Z3916,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1405,Z2005,Z2904⟩,⟨⟨(R u1 Z809 1),(R Z4010 u60 60),(R u1 Z809 1),(R u1 Z809 1)⟩,Z1518,(R Z2273 u107 107),Z3328⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3615,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1048,Z4118,Z1048,Z1048⟩,(R u50 Z1699 50),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R Z522 u107 107),Z3806,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1210,Z1880,(R Z2801 u114 114)⟩,⟨⟨(R u70 Z670 70),Z3944,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1421,Z2049,(R u123 Z3083 123)⟩,⟨⟨Z873,Z4032,Z873,Z873⟩,(R u63 Z1543 63),(R (R Z2328 u105 105) u125 125),Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3446,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z948,Z4058,Z948,Z948⟩,Z1595,Z2410⟩,⟨⟨Z368,Z3666,Z368,Z368⟩,⟨(R u70 Z1100 70),Z4160,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1752,(R Z2699 u114 114)⟩,⟨⟨Z568,Z3875,Z568,Z568⟩,(R Z1291 u58 58),(R u6 Z1921 6),Z2836⟩,⟨⟨(R u71 Z730 71),Z3970,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2140 u44 44) u58 58),(R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3517,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z992,Z4078,Z992,Z992⟩,Z1627,Z2479⟩,⟨⟨Z431,Z3722,Z431,Z431⟩,(R u71 Z1144 71),(R (R Z1823 u44 44) u52 52),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z602 u5 5),Z3904,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u123 Z1368 123),(R u7 Z1974 7),Z2888⟩,⟨⟨Z778,Z3989,Z778,Z778⟩,Z1499,Z2260,(R Z3311 u127 127)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3570,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1019,(R Z4099 u60 60),Z1019,Z1019⟩,(R u1 Z1655 1),(R u50 Z2548 50)⟩,⟨⟨Z468,Z3776,Z468,Z468⟩,Z1181,Z1850,Z2767⟩,⟨⟨(R u6 Z638 6),Z3924,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1409,Z2022,Z2908⟩,⟨⟨(R u65 Z830 65),(R Z4017 u27 27),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1523,Z2283,Z3337⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3625,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1063 6),Z4132,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u50 Z1707 50),(R u123 Z2638 123)⟩,⟨⟨Z527,Z3827,Z527,Z527⟩,Z1215,Z1886,Z2806⟩,⟨⟨Z686,Z3948,Z686,Z686⟩,Z1428,Z2060,(R u123 Z3087 123)⟩,⟨⟨(R Z894 u114 114),Z4036,(R Z894 u114 114),(R Z894 u114 114)⟩,(R Z1555 u27 27),Z2333,Z3412⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3470,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z952,(R Z4063 u27 27),Z952,Z952⟩,(R Z1612 u64 64),(R (R Z2433 u107 107) u127 127)⟩,⟨⟨(R u1 Z377 1),Z3691,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1110,(R u43 Z1763 43),Z2707⟩,⟨⟨Z575,Z3879,Z575,Z575⟩,(R Z1295 u58 58),(R u70 Z1935 70),(R Z2853 u127 127)⟩,⟨⟨Z745,(R Z3974 u60 60),Z745,Z745⟩,Z1483,Z2158,(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3524,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z998,Z4084,Z998,Z998⟩,Z1633,(R Z2485 u110 110)⟩,⟨⟨Z440,Z3739,Z440,Z440⟩,(R u71 Z1152 71),Z1831,Z2753⟩,⟨⟨Z612,Z3908,Z612,Z612⟩,Z1387,(R u71 Z1993 71),Z2892⟩,⟨⟨Z787,Z3994,Z787,Z787⟩,Z1509,Z2264,Z3317⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3589,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1032,Z4107,Z1032,Z1032⟩,(R u65 Z1670 65),(R (R (R u50 Z2565 50) u52 52) u58 58)⟩,⟨⟨(R u43 Z478 43),Z3784,(R u43 Z478 43),(R u43 Z478 43)⟩,Z1193,Z1860,Z2781⟩,⟨⟨(R u6 Z647 6),Z3930,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1413,Z2033,(R u57 Z2926 57)⟩,⟨⟨(R u50 Z849 50),Z4021,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1529,(R (R Z2299 u47 47) u61 61),Z3372⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3641,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1073 6),Z4138,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1721,Z2679⟩,⟨⟨Z533,Z3833,Z533,Z533⟩,(R u57 Z1234 57),Z1895,Z2813⟩,⟨⟨(R u7 Z697 7),Z3952,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1440,(R u57 Z2072 57),Z3158⟩,⟨⟨Z902,Z4042,Z902,Z902⟩,Z1565,Z2337,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3432,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z926,(R Z4048 u27 27),Z926,Z926⟩,(R Z1583 u127 127),Z2343⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3653,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1086 70),Z4145,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1744 u114 114),Z2691⟩,⟨⟨Z554,Z3841,Z554,Z554⟩,Z1271,Z1905,(R u63 Z2820 63)⟩,⟨⟨(R u71 Z717 71),Z3957,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1453 u61 61),(R u57 Z2081 57),(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3500,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z974 u52 52),(R Z4069 u27 27),(R Z974 u52 52),(R Z974 u52 52)⟩,Z1617,(R (R Z2459 u47 47) u64 64)⟩,⟨⟨(R u65 Z396 65),Z3712,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1122 7),(R Z1796 u107 107),(R Z2725 u61 61)⟩,⟨⟨Z580,Z3884,Z580,Z580⟩,(R (R Z1319 u89 89) u122 122),(R u70 Z1950 70),Z2862⟩,⟨⟨Z758,Z3981,Z758,Z758⟩,Z1490,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3304⟩⟩,⟨⟨⟨Z162,Z3557,Z162,Z162⟩,⟨Z1003,Z4090,Z1003,Z1003⟩,Z1638,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨Z453,Z3758,Z453,Z453⟩,Z1163,Z1841,(R u50 Z2759 50)⟩,⟨⟨Z622,Z3913,Z622,Z622⟩,Z1402,(R u71 Z2002 71),Z2899⟩,⟨⟨(R u1 Z798 1),Z4007,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1514,Z2269,Z3323⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3610,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1041,Z4114,Z1041,Z1041⟩,Z1695,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z503,Z3801,Z503,Z503⟩,Z1202,(R Z1875 u5 5),Z2793⟩,⟨⟨(R u70 Z661 70),Z3935,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1418,Z2043,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨(R u50 Z863 50),Z4028,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1534,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3441,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z935,Z4052,Z935,Z935⟩,Z1587,Z2351⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3661,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1095 70),Z4156,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u43 Z1748 43),(R Z2695 u114 114)⟩,⟨⟨Z565,Z3868,Z565,Z565⟩,Z1277,(R u6 Z1915 6),Z2829⟩,⟨⟨(R u71 Z726 71),Z3967,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1468,Z2126,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3509,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z981,(R (R Z4074 u27 27) u60 60),Z981,Z981⟩,Z1621,Z2468⟩,⟨⟨Z421,Z3718,Z421,Z421⟩,(R u7 Z1130 7),Z1800,Z2736⟩,⟨⟨Z596,Z3897,Z596,Z596⟩,Z1365,(R u7 Z1965 7),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z772,(R Z3985 u27 27),Z772,Z772⟩,Z1494,(R (R (R u43 Z2194 43) u44 44) u59 59),Z3308⟩⟩,⟨⟨⟨Z188,Z3566,Z188,Z188⟩,⟨Z1009,Z4096,Z1009,Z1009⟩,(R u1 Z1647 1),(R u57 Z2503 57)⟩,⟨⟨Z460,Z3762,Z460,Z460⟩,Z1174,Z1847,(R u50 Z2764 50)⟩,⟨⟨(R Z630 u69 69),Z3917,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1406,Z2011,Z2905⟩,⟨⟨(R u1 Z811 1),Z4011,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1519,(R Z2274 u107 107),Z3331⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3619,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1051 u69 69),Z4119,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u50 Z1701 50),(R Z2620 u59 59)⟩,⟨⟨(R Z524 u107 107),Z3823,(R Z524 u107 107),(R Z524 u107 107)⟩,Z1212,Z1881,(R Z2802 u114 114)⟩,⟨⟨(R u70 Z673 70),Z3945,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1422,Z2051,(R u123 Z3084 123)⟩,⟨⟨Z876,(R Z4033 u27 27),Z876,Z876⟩,(R u63 Z1544 63),Z2330,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3465,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z949,Z4059,Z949,Z949⟩,(R Z1609 u64 64),Z2412⟩,⟨⟨(R u1 Z370 1),Z3670,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1102 70),(R Z4162 u60 60),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u43 Z1754 43),Z2700⟩,⟨⟨Z569,Z3876,Z569,Z569⟩,(R Z1292 u58 58),(R u6 Z1923 6),Z2838⟩,⟨⟨(R u71 Z732 71),Z3971,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2141 u44 44) u58 58),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3519,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z993,Z4079,Z993,Z993⟩,Z1628,(R Z2482 u110 110)⟩,⟨⟨Z433,Z3733,Z433,Z433⟩,(R u71 Z1146 71),(R (R Z1824 u44 44) u52 52),(R Z2750 u125 125)⟩,⟨⟨Z607,Z3905,Z607,Z607⟩,(R Z1369 u89 89),(R u7 Z1977 7),Z2889⟩,⟨⟨Z781,Z3990,Z781,Z781⟩,Z1500,Z2261,(R Z3312 u127 127)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3581,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1022,Z4100,Z1022,Z1022⟩,(R u1 Z1656 1),(R u50 Z2560 50)⟩,⟨⟨Z469,Z3778,Z469,Z469⟩,Z1184,Z1851,Z2768⟩,⟨⟨(R u6 Z641 6),Z3927,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1410,Z2023,Z2909⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4018,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1525,Z2285,Z3339⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3632,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1067 6),Z4134,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u50 Z1710 50),(R u123 Z2640 123)⟩,⟨⟨Z528,Z3828,Z528,Z528⟩,(R u57 Z1223 57),Z1889,Z2807⟩,⟨⟨(R u7 Z688 7),(R Z3949 u27 27),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1429,Z2061,Z3095⟩,⟨⟨(R Z896 u114 114),Z4037,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1561,Z2334,Z3413⟩⟩⟩,⟨⟨⟨⟨Z35,Z3472,Z35,Z35⟩,⟨Z953,(R Z4064 u27 27),Z953,Z953⟩,(R Z1613 u64 64),(R (R Z2434 u107 107) u127 127)⟩,⟨⟨(R u1 Z379 1),Z3696,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1113 7),Z1769,Z2710⟩,⟨⟨Z576,Z3880,Z576,Z576⟩,Z1307,(R u70 Z1938 70),(R Z2854 u127 127)⟩,⟨⟨Z746,Z3975,Z746,Z746⟩,Z1485,(R (R (R Z2164 u105 105) u110 110) u122 122),(R u63 (R (R (R Z3237 u47 47) u59 59) u61 61) 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3531,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z999,Z4085,Z999,Z999⟩,Z1634,Z2486⟩,⟨⟨Z442,Z3741,Z442,Z442⟩,(R u71 Z1153 71),Z1833,(R u50 Z2754 50)⟩,⟨⟨Z613,(R Z3909 u27 27),Z613,Z613⟩,Z1389,(R u71 Z1994 71),Z2893⟩,⟨⟨Z789,Z3999,Z789,Z789⟩,Z1510,Z2265,Z3318⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3591,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1034,Z4108,Z1034,Z1034⟩,(R u65 Z1673 65),(R (R u50 Z2566 50) u58 58)⟩,⟨⟨(R u43 Z481 43),Z3786,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1194,Z1864,Z2782⟩,⟨⟨(R u6 Z648 6),Z3931,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1414,Z2034,(R u57 Z2927 57)⟩,⟨⟨(R u50 Z854 50),Z4023,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1530,(R (R Z2300 u47 47) u61 61),Z3373⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3644,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1074 6),Z4141,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1724,Z2680⟩,⟨⟨(R Z549 u44 44),Z3835,(R Z549 u44 44),(R Z549 u44 44)⟩,(R u57 Z1235 57),(R Z1900 u69 69),(R u63 Z2814 63)⟩,⟨⟨(R u7 Z700 7),Z3953,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1445,(R u57 Z2074 57),Z3178⟩,⟨⟨Z905,Z4043,Z905,Z905⟩,Z1566,Z2339,Z3422⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
