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
private def s2451806 : Store4 := (node (node (node (node (node (lf 286739) (lf 33538661834789) (lf 123709622493385) (lf 3227941)) (node (lf 47832447049751) (lf 103916399583387) (lf 140202699579599) (lf 3359079)) (node (lf 10805829787) (lf 116561655931074) (lf 129758144315562) (lf 123157382692916)) (node (lf 128104447402149) (lf 14832738501) (lf 68726792364093) (lf 128657893703776))) (node (node (lf 630813) (lf 1499191) (lf 14967070875) (lf 3359031)) (node (lf 6789122479188201341064) (lf 103916399665309) (lf 811075) (lf 3252619)) (node (lf 123705863954589) (lf 127007486173379) (lf 16980484301) (lf 139650191573046)) (node (lf 129205167022243) (lf 16040714443) (lf 2089213) (lf 129205167022243))) (node (node (lf 3422724115) (lf 66524279136309) (lf 68725987057693) (lf 3162443)) (node (lf 120409073868947) (lf 69823216672799) (lf 1612349146651181094) (lf 3383707)) (node (lf 2751766563) (lf 7969930299079227113608) (lf 16040911055) (lf 1884262)) (node (lf 12684992677) (lf 1745091) (lf 3350935) (lf 12684992677))) (node (node (lf 46732801187861) (lf 136901614280857) (lf 53332690001951) (lf 3359067)) (node (lf 12684894365) (lf 11880144576919061954627) (lf 16712016041) (lf 139648178307096)) (node (lf 56628540153895) (lf 1053955576194228418) (lf 1941681) (lf 128657088397396)) (node (lf 16040583343) (lf 14832804037) (lf 3211535) (lf 16040583343)))) (node (node (node (lf 1335443) (lf 11363464596172608782372) (lf 119311307448473) (lf 3408169)) (node (lf 100615985504407) (lf 103366643761306) (lf 9371950412022486253726) (lf 3359083)) (node (lf 10671579287) (lf 47833655337027) (lf 7315742797) (lf 138550545711156)) (node (lf 8560118005452542083208) (lf 5436465223) (lf 1711436585126035516) (lf 128658296356966))) (node (node (lf 1679533) (lf 11437233557518980268054) (lf 53332555817045) (lf 3391803)) (node (lf 7969822190145161576584) (lf 139100905971885) (lf 7181459523) (lf 3449251)) (node (lf 123156108116120) (lf 1035945575462789314) (lf 69826438324327) (lf 117660227125306)) (node (lf 1417261) (lf 8781650092566125297862) (lf 2089185) (lf 1417261))) (node (node (lf 10403094675) (lf 31339638497305) (lf 123709890977997) (lf 3342673)) (node (lf 2214830107) (lf 140200551866551) (lf 130857454854342) (lf 3506559)) (node (lf 3557105701) (lf 1663051) (lf 140203773485287) (lf 2080894)) (node (lf 1433647) (lf 1761427) (lf 3514795) (lf 1433647))) (node (node (lf 117110136283283) (lf 34638710399027) (lf 52232909938719) (lf 3318163)) (node (lf 8117414157133615939732) (lf 13624729795) (lf 1925227) (lf 1376296)) (node (lf 100617059377319) (lf 5436448837) (lf 24831082546) (lf 119861129461846)) (node (lf 11879686313) (lf 1761367) (lf 3326223) (lf 11879686313)))) (node (node (node (lf 40134926082057) (lf 11363464596172608667668) (lf 9150593986187843240088) (lf 3195179)) (node (lf 118209782210711) (lf 33539064504349) (lf 12986944728738600452128) (lf 3285391)) (node (lf 14966579351) (lf 56630687899719) (lf 8389501005) (lf 109963377180726)) (node (lf 58827831894059) (lf 6375989323) (lf 69826438225983) (lf 138554169589866))) (node (node (lf 148439304618014) (lf 104465954168998) (lf 51133398294605) (lf 3309887)) (node (lf 50031738707987) (lf 1135011022429913244) (lf 195720318304324) (lf 3219847)) (node (lf 2886000675) (lf 1477220814650114056) (lf 69826438291503) (lf 136351925076026)) (node (lf 7315234853) (lf 1513254010252525640) (lf 2040033) (lf 7315234853))) (node (node (lf 1220629) (lf 101717107974313) (lf 139103053717709) (lf 3473749)) (node (lf 2214830101) (lf 140200551833759) (lf 130857387475110) (lf 102264782405656)) (node (lf 99517413499043) (lf 12175328513094859710530) (lf 140203773485231) (lf 126457259802696)) (node (lf 4228243495) (lf 1744981) (lf 3211529) (lf 4228243495))) (node (node (lf 117110136348821) (lf 34638576115739) (lf 69825364418591) (lf 3440993)) (node (lf 4228128799) (lf 46734412128323) (lf 13355938164705535475786) (lf 138549740404776)) (node (lf 127005875298467) (lf 7315497029) (lf 25233924152) (lf 136353804124246)) (node (lf 3557187619) (lf 1540282755446259734) (lf 3277079) (lf 3557187619)))) (node (node (node (lf 11275534473) (lf 103366442524820) (lf 1558297154291458074) (lf 3391797)) (node (lf 1253401) (lf 68723570810925) (lf 15101304993) (lf 3391859)) (node (lf 53328528793625) (lf 12027736546106405347394) (lf 15906726093) (lf 126456051843126)) (node (lf 129205167038635) (lf 7449862223) (lf 1720444884026638398) (lf 139654889193596))) (node (node (lf 13825851550) (lf 104465886920854) (lf 53332555767885) (lf 3342663)) (node (lf 120409073885339) (lf 69823216705591) (lf 1892455) (lf 3441021)) (node (lf 11476983971) (lf 128107132035269) (lf 17114718443) (lf 1736788)) (node (lf 12684992683) (lf 15101206733) (lf 3195139) (lf 12684992683))) (node (node (lf 46732801122323) (lf 136901614297257) (lf 53332690034775) (lf 3408215)) (node (lf 6241624093) (lf 4765294659) (lf 136904835915977) (lf 123155503644696)) (node (lf 98967590600869) (lf 129207314784459) (lf 1958097) (lf 117661971955796)) (node (lf 12819226795) (lf 186922681532436) (lf 3260685) (lf 12819226795))) (node (node (lf 47830433718291) (lf 11584825526706189451290) (lf 123710025162911) (lf 3391845)) (node (lf 6375596059) (lf 5704884293) (lf 13355938164155175485482) (lf 1474612)) (node (lf 1035927981531660455) (lf 14832738507) (lf 16712016057) (lf 136354072559706)) (node (lf 3691405331) (lf 136903762043093) (lf 3277083) (lf 3691405331))))) (node (node (node (node (lf 548883) (lf 33538661834773) (lf 136904298930389) (lf 3309861)) (node (lf 10256632915856673923090) (lf 105015911211163) (lf 140202699579551) (lf 3408231)) (node (lf 10805829783) (lf 116561924366530) (lf 130857655943338) (lf 126455917625396)) (node (lf 101716705222823) (lf 15906480325) (lf 208915598770268) (lf 136354475212896))) (node (node (lf 147339658756124) (lf 34638307680279) (lf 14698504347) (lf 3408183)) (node (lf 7969714099905612644488) (lf 139100906021045) (lf 811043) (lf 3375481)) (node (lf 123705863954585) (lf 127008023044291) (lf 16980484269) (lf 1523770)) (node (lf 837765199746654370) (lf 14966972615) (lf 17114833121) (lf 837765199746654370))) (node (node (lf 3422740499) (lf 31339772715033) (lf 68725718556749) (lf 3195211)) (node (lf 837756402579759250) (lf 11732412989545260630046) (lf 1612345298024710182) (lf 3408255)) (node (lf 29140078338083) (lf 8560226109437932765320) (lf 16040911023) (lf 1917034)) (node (lf 15906218149) (lf 1745043) (lf 3416479) (lf 15906218149))) (node (node (lf 10182836931263069331474) (lf 136901614182553) (lf 69825498701903) (lf 3391835)) (node (lf 12684861589) (lf 13356277955) (lf 15638012073) (lf 98967321215016)) (node (lf 10846928735012546469922) (lf 1679437) (lf 1908945) (lf 136353669906516)) (node (lf 8781505959783715651750) (lf 14832803989) (lf 3244303) (lf 8781505959783715651750)))) (node (node (node (lf 1597587) (lf 11363464596172608782356) (lf 136903762026649) (lf 3424553)) (node (lf 118208171548823) (lf 104466155389082) (lf 1843297) (lf 3391851)) (node (lf 12819095707) (lf 56629748359235) (lf 7315742765) (lf 139650057355316)) (node (lf 8560118009301034123400) (lf 6376005711) (lf 16980353213) (lf 136354877866086))) (node (node (lf 13691617436) (lf 11437260579666835849238) (lf 53332555817037) (lf 3440955)) (node (lf 7969822190145161560200) (lf 139100905971869) (lf 7315677253) (lf 3473785)) (node (lf 1335331) (lf 1035945575865442498) (lf 69826438324303) (lf 123157785346106)) (node (lf 3020251173) (lf 1712209) (lf 2072825) (lf 3020251173))) (node (node (lf 10403111059) (lf 66524279119913) (lf 123709890977949) (lf 3375445)) (node (lf 1946378261) (lf 140200551866543) (lf 130857454854310) (lf 92369177608216)) (node (lf 10773132750418941878306) (lf 58829979623499) (lf 131407411994831) (lf 116561655005256)) (node (lf 3154468903) (lf 1794243) (lf 3547567) (lf 3154468903))) (node (node (lf 99516339658901) (lf 34638710399003) (lf 69825364451407) (lf 3342687)) (node (lf 1302559) (lf 1663171) (lf 59930565173291) (lf 126455112319016)) (node (lf 127005875314855) (lf 6241787981) (lf 2039929) (lf 123159664394326)) (node (lf 97318457409704) (lf 188022797295686) (lf 3227925) (lf 97318457409704)))) (node (node (node (lf 145138219417609) (lf 103916265447589) (lf 9150562459341049888920) (lf 3309867)) (node (lf 963857191877664914) (lf 68723570860085) (lf 1585320401457250336) (lf 3309935)) (node (lf 14966841503) (lf 56630687883331) (lf 8389500973) (lf 116560447045686)) (node (lf 10994520702001000833058) (lf 7449731147) (lf 210015244632158) (lf 139653681234026))) (node (node (lf 1433759) (lf 104465954168982) (lf 68725718605909) (lf 3350935)) (node (lf 10404224882845128286226) (lf 1135011022429847708) (lf 195720318304292) (lf 3375485)) (node (lf 6644129827) (lf 1477224663142154248) (lf 13503516619794991923246) (lf 138550948364346)) (node (lf 7315365933) (lf 1513262256791076940) (lf 139654890193120) (lf 7315365933))) (node (node (lf 29138736029715) (lf 101717107974297) (lf 139103053717661) (lf 3490133)) (node (lf 4093911069) (lf 860289795624386718) (lf 16712016103) (lf 1245208)) (node (lf 99517413531813) (lf 12175328519692063703115) (lf 140203773452463) (lf 128656283091016)) (node (lf 7449468967) (lf 51132995510293) (lf 3178765) (lf 7449468967))) (node (node (lf 954848893111279762) (lf 11584834534455804051498) (lf 105784551419033653416149022) (lf 3490145)) (node (lf 6375612447) (lf 5704818755) (lf 13355938164705535475754) (lf 139649252048936)) (node (lf 127005875364007) (lf 7315628109) (lf 25233924152) (lf 138552827412566)) (node (lf 3557187603) (lf 1540282755446259734) (lf 3424537) (lf 3557187603)))) (node (node (node (lf 13423018121) (lf 101167217803412) (lf 1558296054712582170) (lf 3424565)) (node (lf 18143619768341) (lf 68723570810909) (lf 8302034753247350751392) (lf 3424627)) (node (lf 53328528777241) (lf 127007083520195) (lf 15906726061) (lf 128655075131446)) (node (lf 102816082649251) (lf 14027448519) (lf 17114587327) (lf 102816082649251))) (node (node (lf 1204243) (lf 1515577) (lf 68725987057749) (lf 3408201)) (node (lf 102815008776339) (lf 69823216705583) (lf 61029808365639) (lf 3506557)) (node (lf 93469629776035) (lf 128107668906181) (lf 16040943823) (lf 1753174)) (node (lf 15906218155) (lf 15101206729) (lf 3219847) (lf 15906218155))) (node (node (lf 29139004497941) (lf 136901614297241) (lf 69825498701915) (lf 3424599)) (node (lf 10537361557) (lf 5033730115) (lf 136904835915945) (lf 126454038577176)) (node (lf 1368103) (lf 129207314800843) (lf 1958065) (lf 119860995244116)) (node (lf 16040452267) (lf 1531274456545656852) (lf 3293453) (lf 16040452267))) (node (node (lf 47830836387863) (lf 11584834533905444192282) (lf 140202699612375) (lf 3424613)) (node (lf 4228112407) (lf 117111478853827) (lf 130307900137643) (lf 109963242962996)) (node (lf 1384489) (lf 15906480331) (lf 16711884985) (lf 138553095848026)) (node (lf 3959840803) (lf 123709622509769) (lf 3178785) (lf 3959840803))))) (node (node (node (node (lf 548899) (lf 29140480991253) (lf 123709622493337) (lf 3227943)) (node (lf 87421443301523) (lf 104466222637226) (lf 8265145767599913156766) (lf 3424615)) (node (lf 12819112095) (lf 116561924391109) (lf 1941613) (lf 128654940913716)) (node (lf 128105521160359) (lf 15906611405) (lf 208915598770236) (lf 138553498501216))) (node (node (lf 1417373) (lf 11437260579666835947558) (lf 999920078253801626) (lf 3424567)) (node (lf 7969822190145161576596) (lf 139100906021037) (lf 7181492323) (lf 3408249)) (node (lf 123705863938201) (lf 127008023109831) (lf 1135037413930401964) (lf 109963645616186)) (node (lf 1053937981860438178) (lf 16040714439) (lf 2089209) (lf 1053937981860438178))) (node (node (lf 3422773267) (lf 66524279136297) (lf 68725718556701) (lf 3178833)) (node (lf 981871590655615122) (lf 105015911309487) (lf 1612349146650951718) (lf 3441023)) (node (lf 29140078370853) (lf 8560262142083443769480) (lf 17114718415) (lf 2031736)) (node (lf 15906349229) (lf 1794263) (lf 3449251) (lf 15906349229))) (node (node (lf 10182981046451145187346) (lf 1116994424628641944) (lf 69825498701855) (lf 3440987)) (node (lf 14832345237) (lf 13624713411) (lf 136904835670185) (lf 100066832859176)) (node (lf 100616656707747) (lf 6241755211) (lf 1071986469257216176) (lf 138552693194836)) (node (lf 167129056133164) (lf 14295802005) (lf 3260687) (lf 167129056133164)))) (node (node (node (lf 1597603) (lf 11363446580124630417428) (lf 123709622395033) (lf 3457321)) (node (lf 118209782161559) (lf 1548349) (lf 1585320401457348688) (lf 3342701)) (node (lf 14966579355) (lf 47834058006599) (lf 68726792478797) (lf 102266795671606)) (node (lf 8560118009301034107016) (lf 7449747535) (lf 139104060407996) (lf 138553901154406))) (node (node (lf 385055) (lf 11437260579116744491030) (lf 68725987057755) (lf 3277117)) (node (lf 1269787) (lf 851282596235411612) (lf 7315677221) (lf 3506553)) (node (lf 2885984291) (lf 1646665) (lf 69826438324271) (lf 126456320278586)) (node (lf 7315234859) (lf 53331750412361) (lf 16980582625) (lf 7315234859))) (node (node (lf 1237139) (lf 66524279119897) (lf 123709890928845) (lf 3391829)) (node (lf 4093878299) (lf 140200551866527) (lf 127558852591782) (lf 98966247473176)) (node (lf 95119098552483) (lf 50033081278531) (lf 131407411994799) (lf 117661166649416)) (node (lf 4228243499) (lf 1794195) (lf 3383707) (lf 4228243499))) (node (node (lf 117108525703317) (lf 33539064487979) (lf 69825364451359) (lf 3375457)) (node (lf 2214846491) (lf 1613893) (lf 61030076801099) (lf 128654135607336)) (node (lf 100617059360931) (lf 7315529805) (lf 3080313) (lf 126458199326806)) (node (lf 3691421747) (lf 188022797295638) (lf 3277077) (lf 3691421747)))) (node (node (node (lf 145140366901257) (lf 103916265447573) (lf 1794139) (lf 3178801)) (node (lf 963870386017198226) (lf 68723570860077) (lf 1585320401323032608) (lf 3482023)) (node (lf 8191210140627843104918) (lf 56630687948871) (lf 13429788191944845393964) (lf 117659958689846)) (node (lf 10994736874783114616866) (lf 6375989319) (lf 210015244632126) (lf 138555109113976))) (node (node (lf 1695903) (lf 101167352037526) (lf 68725718605901) (lf 3490115)) (node (lf 10404368998033204142098) (lf 1135011022027194524) (lf 195719646969892) (lf 3391869)) (node (lf 11208532131) (lf 1477224663142137864) (lf 13503584176538449985582) (lf 139650460008506)) (node (lf 11879686315) (lf 14027448521) (lf 3162371) (lf 11879686315))) (node (node (lf 46730922074131) (lf 136901614297269) (lf 9298167940976408625308) (lf 3539285)) (node (lf 4093878293) (lf 1144019321196232862) (lf 15638257865) (lf 109961363914776)) (node (lf 94569275629730) (lf 120410416455883) (lf 1958125) (lf 138551887888456)) (node (lf 7449600047) (lf 186923151433796) (lf 3195149) (lf 7449600047))) (node (node (lf 954862087519248530) (lf 11584834534455804051482) (lf 123710025195727) (lf 3514795)) (node (lf 2080595991) (lf 46734412161093) (lf 13355938164705535279146) (lf 100067638165556)) (node (lf 819750800968704162) (lf 14027432139) (lf 25233924152) (lf 139652339056726)) (node (lf 3959873587) (lf 14967038103) (lf 3162395) (lf 3959873587)))) (node (node (node (lf 13423149193) (lf 103366241058964) (lf 1558297154224209946) (lf 3473717)) (node (lf 31338296188951) (lf 11658617006051033448476) (lf 843875) (lf 3473779)) (node (lf 1297054836638056472) (lf 127007486189767) (lf 139104127639757) (lf 136351656640566)) (node (lf 129204361715875) (lf 14966989007) (lf 140203706269886) (lf 129204361715875))) (node (node (lf 1543675923) (lf 31339772813353) (lf 53332555767837) (lf 3424585)) (node (lf 120407194820755) (lf 69823216705567) (lf 61029808136231) (lf 3539325)) (node (lf 1351717) (lf 128106595131529) (lf 16040943791) (lf 1785946)) (node (lf 11879686309) (lf 1761493) (lf 3227907) (lf 11879686309))) (node (node (lf 46731190542357) (lf 101716973658265) (lf 53332690001999) (lf 3473751)) (node (lf 12684861595) (lf 5033746499) (lf 128108608430249) (lf 128653061865496)) (node (lf 56627600613411) (lf 129207314768067) (lf 1941737) (lf 123159530176596)) (node (lf 12819226791) (lf 1531274456545656852) (lf 3326221) (lf 12819226791))) (node (node (lf 47832447000599) (lf 105016045559979) (lf 140202699612367) (lf 3457381)) (node (lf 6375596055) (lf 117111747322053) (lf 130857723322570) (lf 116560312827956)) (node (lf 10920724719606218145828) (lf 14027432133) (lf 136904768684216) (lf 139652607492186)) (node (lf 3959840787) (lf 136903762043081) (lf 3211553) (lf 3959840787))))) (node (node (node (node (lf 141841429446674) (lf 33538661720085) (lf 136903762026697) (lf 3309863)) (node (lf 100615582834835) (lf 104466222637210) (lf 9371954918370892693662) (lf 3457383)) (node (lf 14966595743) (lf 1630279) (lf 8389501035) (lf 136351522422836)) (node (lf 128104447385737) (lf 8707854109071898132676) (lf 208915598639164) (lf 139653010145376))) (node (node (lf 1679517) (lf 11437260579666835947542) (lf 1810525) (lf 3359035)) (node (lf 7969822186296669536392) (lf 139100906021021) (lf 6913024035) (lf 3424633)) (node (lf 123156108132508) (lf 963883583378350274) (lf 1957999) (lf 116560715481146)) (node (lf 1053944579064430763) (lf 16040845519) (lf 17114800353) (lf 1053944579064430763))) (node (node (lf 10134659219) (lf 66524279136281) (lf 105180088500219139439820828) (lf 3211601)) (node (lf 1286173) (lf 105015911309471) (lf 131407143297191) (lf 3473791)) (node (lf 3020234789) (lf 8560262142083443753096) (lf 17114718383) (lf 2064508)) (node (lf 8707709976289488486564) (lf 1761475) (lf 3482023) (lf 8707709976289488486564))) (node (node (lf 99516071190675) (lf 1531963) (lf 69825364451415) (lf 3277149)) (node (lf 14832607389) (lf 1614019) (lf 1117020816129196200) (lf 102265856147496)) (node (lf 127004935774371) (lf 7315497035) (lf 811059) (lf 139652204838996)) (node (lf 11879702697) (lf 990910679573102740) (lf 3293455) (lf 11879702697)))) (node (node (node (lf 13020446866) (lf 11363464594523139899412) (lf 136903761928345) (lf 3162411)) (node (lf 118209782145171) (lf 33539064504365) (lf 1585320401457348640) (lf 3162479)) (node (lf 12819095703) (lf 56630151028807) (lf 68726792478765) (lf 1490998)) (node (lf 1400875) (lf 5302214727) (lf 2089087) (lf 136355146301546))) (node (node (lf 647199) (lf 101717107859607) (lf 53332555816989) (lf 3277119)) (node (lf 50031738724379) (lf 1135011022429913260) (lf 6644342821) (lf 3187075)) (node (lf 3422855203) (lf 1477224663142154308) (lf 69826438291535) (lf 128655343566906)) (node (lf 4094009381) (lf 53331750395977) (lf 2072801) (lf 4094009381))) (node (node (lf 1269907) (lf 66524279021593) (lf 123709890928797) (lf 3424597)) (node (lf 6241361947) (lf 140200551833775) (lf 1071984270166769830) (lf 100065759117336)) (node (lf 99517145063587) (lf 12175256455500821782594) (lf 140203773485263) (lf 123158724870216)) (node (lf 7449468971) (lf 981902380739608722) (lf 3178761) (lf 7449468971))) (node (node (lf 117110136316053) (lf 33539064487963) (lf 69825364418639) (lf 3408225)) (node (lf 2214846487) (lf 4899512387) (lf 61030076801067) (lf 136350717116456)) (node (lf 127005338427555) (lf 6241755205) (lf 25233924152) (lf 128657222615126)) (node (lf 3959857203) (lf 188022327394326) (lf 3227927) (lf 3959857203)))) (node (node (node (lf 110512261243017) (lf 103366442524836) (lf 1558297154291458122) (lf 3375413)) (node (lf 963870386419851410) (lf 68723570860061) (lf 15101321437) (lf 3359091)) (node (lf 1318945) (lf 12027664488512367419458) (lf 16980484331) (lf 123157516910646)) (node (lf 129204227498147) (lf 7449731143) (lf 210015244501054) (lf 139654620758136))) (node (node (lf 1695919) (lf 855785096552431766) (lf 68725718605853) (lf 3227975)) (node (lf 120407194837147) (lf 1564735) (lf 195720318058532) (lf 3416479)) (node (lf 11476967587) (lf 128106595147973) (lf 16040943847) (lf 1638472)) (node (lf 11611234469) (lf 14027432137) (lf 3187075) (lf 11611234469))) (node (node (lf 46731190509587) (lf 101717107875993) (lf 1826911) (lf 3359063)) (node (lf 6241361941) (lf 1144019320927797406) (lf 15638257833) (lf 116558433779736)) (node (lf 98967590576290) (lf 129206375243971) (lf 1958121) (lf 139651399532616)) (node (lf 11745452199) (lf 186923151433748) (lf 3244301) (lf 11745452199))) (node (node (lf 1237015) (lf 11584834534455803985946) (lf 123710025195679) (lf 3375461)) (node (lf 4228112411) (lf 5704851525) (lf 13355929156955920744490) (lf 102266661453876)) (node (lf 1035923583082487970) (lf 13758980293) (lf 16712016089) (lf 123159932829786)) (node (lf 3691405347) (lf 999917878962077846) (lf 3195163) (lf 3691405347)))) (node (node (node (lf 368669) (lf 846777897163456660) (lf 14832853195) (lf 3522869)) (node (lf 10330428900450345598984) (lf 103916399665325) (lf 876643) (lf 3506547)) (node (lf 88521357631641) (lf 127008023060679) (lf 139104127639725) (lf 138550679928886)) (node (lf 129205167055019) (lf 13893198023) (lf 17114833145) (lf 129205167055019))) (node (node (lf 1812111379) (lf 31339772813337) (lf 68725987057741) (lf 3457353)) (node (lf 120409073901723) (lf 69823216672815) (lf 1612349146651181126) (lf 3359103)) (node (lf 29139809902627) (lf 8560262142083443769540) (lf 17114718439) (lf 1835104)) (node (lf 12685025453) (lf 1794261) (lf 3326211) (lf 12685025453))) (node (node (lf 46732801155093) (lf 136901614280873) (lf 69825498701911) (lf 3490135)) (node (lf 10805813397) (lf 6644392003) (lf 16712016073) (lf 138548666662936)) (node (lf 56628003282983) (lf 981897982156300482) (lf 1941713) (lf 126458065109076)) (node (lf 16040452263) (lf 14564368533) (lf 3162383) (lf 16040452263))) (node (node (lf 47832446984211) (lf 105016045559963) (lf 140202699612319) (lf 3506533)) (node (lf 6375858207) (lf 112163609419970) (lf 130857723322538) (lf 117659824472116)) (node (lf 10920724715757726105608) (lf 15906513101) (lf 2072701) (lf 126458870415456)) (node (lf 1482805) (lf 136903762043033) (lf 3277089) (lf 1482805))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e6e38782410df1 0x13323cec14f0435 0xf24007479f82ce 0x95c05443c7878e) (w 0x1a5c36086a28793 0x1ae23d0c5690ade 0x1e962c187a38b8a 0x17823d3c5e10061)) (q (w 0x1c01885b90d62 0x1eae15c85948f53 0x147628f851d0055 0x15b228fc6af0c89) (w 0x195c3d6c5cd0d46 0x147e28f85de8f5f 0x18823d8c13d0965 0x1ed635187b38d82))) (q (q (w 0x174a3dbc573044a 0x1c01185b50d5e 0x1eee02c80610f73 0x1a3dec35d0a01) (w 0x16ec2ea45b58b6a 0x1f062f087bf8046 0xaa3e1c13d0275 0x13fc28181c506f6)) (q (w 0x1f1e153851c8f8b 0xe23e4c5cd0c95 0x195a3e5c47f08fa 0x171c33e47c98f92) (w 0xf5a3e7c4b10f9b 0x1a5434347d180a2 0x1f5635b86a48fa7 0xb2c01c47d78cf2)))) (q (q (q (w 0x66c14547d9859a 0x1f760f080388fb7 0x1a2635986c10d11 0x13c624f850709e1) (w 0x140a3efc5370a05 0xe943ee47e18342 0x16e425080068fc7 0x127425945bb8b76)) (q (w 0x1f9e17b84b48fcb 0x8223f4c6c10d01 0x8d23f5c1ef0526 0x1f5430c47ed84aa) (w 0x18da3f7c5730fab 0x1aa436246378d42 0x12fa3f9c65b0fe3 0x1fd618a83eb0732))) (q (q (w 0x1fde2e686a30ae9 0x9cc313c5cd0c4d 0x181635086048ff3 0x1afa3fdc42d0b0d) (w 0x1ffe35187fd8d82 0x15f2400c7cd0c39 0x1adc326480384be 0x194231dc63b100b)) (q (w 0x19461ec867d0d2a 0x8d233ec5c90ca5 0x1ffc2b8480784a2 0x202635285708fff) (w 0x187a405c64d0b86 0x116c2cb45cb8b96 0x170c35a85868c3f 0x203e35b86b4901b))))) (q (q (q (q (w 0x15d42c388118d4a 0x173435f85929027 0x171e2e3860c902b 0x164a306c2550465) (w 0x17da40bc3eb072e 0x2d42f085f78d62 0xe642ca48198062 0x1394401481b8b2e)) (q (w 0x1714353856e903b 0x17d635785f4903f 0xfda410c5c50d4d 0x1fc42ca43f7863e) (w 0x148e291802a8fe3 0x164a411c6b70cf1 0x1adc30c48258ffe 0x172435685708c33))) (q (q (w 0x209e1c685928b93 0xe2414c4630926 0x5ac403482b83ba 0x1afe3d686be900f) (w 0x165a3d6c31f0991 0xb24143482d88be 0x20c60b584ca905f 0x12fa419c49d0985)) (q (w 0x1e8c3274835893a 0x20e63d1861a906f 0x5fa290c5210a45 0x1ff433b452382b6) (w 0x182e354860a9077 0x15f241ec52f0b25 0xa4c13a483f84aa 0xc42e085e89083)))) (q (q (q (w 0x209a2f4c66b0b83 0x1a44317438b8716 0x19ae01882c30bca 0x195a3f4c7e90ced) (w 0x1aa432d48278d82 0x210e3f983ea8cb7 0x2116188845f105a 0x160c423c7fd0d65)) (q (w 0x212e40286a49093 0x18fa426c2b91059 0x1afc2cb463f8d2a 0x170c352856c909f) (w 0x214e1ec864d10a3 0x15b242ac1650469 0xc7426448578fae 0x173434b856890b3))) (q (q (w 0xc0a42ec6b310b7 0x5bc26543818702 0x8bc10d485f8a86 0x94157422f826a) (w 0xddc18142af8562 0x1abc32042b185ca 0x179c33486928c83 0x1ad2349c0310a66)) (q (w 0x21862c1885190a2 0x12c4431c7a50cf5 0x17c105486585ee 0x21a6283858290cf) (w 0x16d2435c31107d5 0x194425845b58b6e 0x194642b84b08b6f 0xf5a436c2f70961)))))) (q (q (q (q (q (w 0x1e94353486f80be 0x1e9632c83ee8d4f 0x8a438c24d0ae1 0x17c1ec48738ba6) (w 0x21de02d820a90eb 0x13e42798367069d 0x21e603e83ee89f3 0xc243dc30707dd)) (q (w 0x1ac42dc47c18f82 0x8943f886248b73 0x21f60fa85688fe3 0x12c243fc5070b09) (w 0x142624f850905f2 0xcc2440c43b0b05 0x1302441c2ef0612 0x95410b48858a52))) (q (q (w 0x1e8e3d1867a910f 0x117c2c9488990fe 0x223629484be9117 0x1a942e186790965) (w 0x5c426646798ae2 0x22460b884d0911f 0x174a449c8570965 0x174e011834f0c82)) (q (w 0x1f9a44ac1190925 0xbdc1ea485790ae 0x173432b83ec912f 0xfb42e4865e9133) (w 0x197e03e83ec8b93 0x1a8a44dc80b07ad 0x524106489d904e 0x1734336848e913f)))) (q (q (q (w 0xa342c345cd8cae 0xfac3e483d49143 0x229618888a385ee 0x229e32c86b70d31) (w 0x1a12454c05f1135 0x22b636288ab8d52 0x1b14312c6a90c49 0x22c602f820c915f)) (q (w 0x19362e1864d112d 0x1714459c6c50b25 0x1afc2c945c58d0a 0x22de0a487e4916b) (w 0x15ba40fc81f0d71 0x211c2c946a78d4e 0x161a45dc5831173 0x1ad42c148bd908e))) (q (q (w 0xa4c2c345c38b86 0x230603b83f0917f 0x19ca344c68909e5 0x17fc08e46738cea) (w 0x230e01885e50d22 0x1a1e34a8687097d 0xc234ac31107dd 0x193435245e38bc6)) (q (w 0x341e7464d8ada 0xc4441a43cf8012 0x15b442583d4918b 0x231e0b384ca9097) (w 0xcba340c7f70d01 0x149c27f432f85ee 0x2326069848e8fef 0x1b1a31ec6a90c79))))) (q (q (q (q (w 0x1aa42f946878d0e 0x19ee354867a8be7 0xf5a327c6a90c9d 0x7bc10446c78136) (w 0x179434885f09197 0x1a3a2f8c0310106 0x2004104468f8d5e 0x1a763e7869c9003)) (q (w 0x197a2efc6af0bbd 0x1e223e7c87d114e 0xd82453c49d093e 0x22da175c42505d6) (w 0x15a21b0c1491002 0x7b4386469d8d3a 0xb3c01c480183de 0x233644b8736916f))) (q (q (w 0x120624184810071 0x1a7a241c2f70e6d 0x194e32985690cea 0x441ea863b0661) (w 0x1a5c43e463b85ee 0x1a642b446978d82 0x38c03946998d6e 0xb5234fc21b042e)) (q (w 0xa4156487d8226 0x114401542ad804e 0xe942b2445388a6 0x165a1cdc3270736) (w 0x161a467c2c108e2 0x1ae433884411192 0x23460b882389193 0x13023d5c7ab0e1d)))) (q (q (q (w 0x8c2342c6a90d0a 0x3743e248d382d6 0x130246ac28b050a 0x11ec2ce48d7893a) (w 0x236e0d0828491b3 0xc245ac45b1169 0x164a28fc3b10a3e 0x15242ce48dd8a52)) (q (w 0x1adc35a858491bf 0x238642385848d6b 0x160a471c7f30cbd 0x4e414248e5885a) (w 0xeac183834491cf 0x23ae00b80a091d3 0x1a476c19f0509 0x10b43ad45b98b72))) (q (q (w 0x23c623383ea91df 0x176e01186690bb5 0x23ce02d829b0415 0xb0447ac4650b2d) (w 0xa6421f802291ef 0x23e62c285830536 0x23ee220829b0b0d 0xc247ec1bb0349)) (q (w 0x146c01545df8bbe 0x43414348ff8a32 0x1ad635a86a49203 0x23e4287850d0045) (w 0xc42f086b10baa 0x1a2a2eac8fb0a56 0x1aa430d45e18d6e 0x1a2e00b80aa8c37))))))) (q (q (q (q (q (q (w 0xea235ac6b50ae1 0x5c1a248f986b6 0x1ede0ad87b69207 0x1342482c35b09f9) (w 0xa415a4907864a 0x242e07384551213 0x8ac0ad887b099d 0x1a8c36086210cae)) (q (w 0x22a2310c07d0ae2 0x91c3104657849a 0x16f62de80068c43 0x8a003c5bf000d) (w 0x175c01145bf8bb2 0x8e2ee80228baf 0xc22ecc5e50061 0x18d417040318bce))) (q (q (w 0x15a634d856885c3 0x1982170c67505c1 0x1adc31445dd8d82 0x179e35b86628bcb) (w 0x183a2b4c6a90ad1 0x1ac4308460f8d5e 0x18a635886428c23 0x17ba2f5c6a10bd5)) (q (w 0x1a8430045ef8d42 0x16f635085bc8c03 0x17622dfc6910b7d 0x19a401845d98d22) (w 0x1e31980068063 0x1f92011c6330045 0x6ec2814633828e 0x13642be41bb89fa)))) (q (q (q (w 0x552321c4070c6b 0x198610d82190382 0x5243f5466380d2 0x19d624e86988cd3) (w 0x24a331c0090cc5 0x157427e46918222 0xae42cb469b8aae 0x1aa624f84b08d43)) (q (w 0x229c357c5070961 0x1ade35487928d63 0x1adc360c5070f25 0x1fae350870e8d6f) (w 0x1c8a43dc2b90e1d 0x129444248a98fd6 0x24361d1832a910b 0x13f2487c4d50991))) (q (q (w 0x23fc27f491191fe 0x5bc26849138342 0x245e283871a922b 0x246612382450d95) (w 0x2464372824f0d9d 0x246e03e83f09233 0xd1246ac1a111a9 0x89248ec39d0746)) (q (w 0x11643be491f83ea 0x1da23bec7870eea 0x1daa3b4c45b08be 0x1df43b4877708ce) (w 0x1b8c12086e48ed3 0x91412586f48483 0x92c37c42418482 0x10e43e046e38dd2))))) (q (q (q (q (w 0x1e9a3bec48f1052 0x17ec08e48298bee 0x1d6c22c87589243 0x19d4352475b8eba) (w 0x248e24e875e8ceb 0x10e4492c2f907a9 0xc640038638924f 0x16fc2ff4007871e)) (q (w 0x1a643614639823a 0x2ca495c6a11253 0x7bc34c48299052 0x47412488ca925b) (w 0x924032492f84d6 0xa3c10788cb007a 0x7bc217842b10e6 0x123c057892e8857))) (q (q (w 0x17b42ff842b0832 0x164c1cb85d90bbe 0x1d22215c0fb0576 0x2c43dc45ff8b2e) (w 0x24c6125856e925f 0x24ce15e82bb0f81 0x89a49ac3a5064d 0x10a41eb49378572)) (q (w 0x1904439493980be 0x24f60b088849277 0xa3e14781450411 0x165a1d7c3af0919) (w 0x1b8c2b7493f857a 0x250e22d873c9283 0x145628a80230d19 0x82a346c429112d)))) (q (q (q (w 0x17742e5841904d6 0x17c437864b0caa 0x9ae21481ef0492 0x92c147c1ef051d) (w 0x10f421c87be8cab 0x251e29b84c8928b 0x1ce240cc1cf1031 0x92c3a24949877e)) (q (w 0x253600883349297 0x253e10580cb04e9 0x7bc14880610415 0x254e03e86ca92a3) (w 0x1cea4aac19709fd 0x256622f8957878a 0x12324adc2f7096d 0x177c4a2895d8716))) (q (q (w 0xf522fdc5fb0bfa 0x16444d42f185e2 0x21cc4a282f10b7a 0x20142ef85e30f4e) (w 0x1df2178c5710d4a 0xf6208ec5fb023a 0x1ebc1f645fb85ee 0x57400a817e8bfb)) (q (w 0x5fe09c81a2802b 0xfb23bec5290f01 0x128c2dd495f88be 0x258626a87ac8b77) (w 0xbcc43980570b71 0x251444d83d505f2 0x257202bc5df0f4e 0x186c334489b88c6)))))) (q (q (q (q (q (w 0x11bc421883c92bb 0x258e1cb83ea9087 0xf5a40bc46f102d 0x1fe430b406180c2) (w 0x83a3fcc28f035a 0x7c0a280b500b2 0x9cc09984ef032a 0x186c2b4862704ea)) (q (w 0x7e0f786b90d66 0x18aa0a2c51310e5 0xa4c0e7827312ba 0x257436244ef83de) (w 0x2596078848e92bb 0x1efa3f7c7ef0ca9 0x17e405a49678a26 0xa3c10585bf007e))) (q (q (w 0x17542c9496983de 0x1e9c3098463032a 0x4fc3df85db04f2 0xa4c465828f12d2) (w 0x23ec15d82bd03de 0x1b1431588bf087e 0x1d62465c6b90bab 0x23ec4b3496b878a)) (q (w 0x22fc21f82930b0a 0x259e15d82bd0f4e 0x124a275c4eb0329 0x226c1c5843f0c72) (w 0x25b63df87a708c6 0xeba4b7c7a30b09 0x7bc3fc43af887e 0x17944b482748ff3)))) (q (q (q (w 0x165436286c30c36 0x1fe43df87a709de 0xa4c45f8585087e 0x13be231846503de) (w 0x20e647d883911e5 0x1acc30d8627129d 0xec2479c8fb0d72 0x194249809f0022)) (q (w 0x17ac01780f501da 0x175c01f89690c8e 0x19cc10582750f7e 0x1b242f9861b0bca) (w 0x13bc2cb86c50d86 0x22fc2c2843f0ff2 0x23ca017c1ef0526 0xbe01781ef0526))) (q (q (w 0x27e22385bf0ccd 0x1e9c1d6830d0665 0x22fc423859681eb 0x2482223c42d08b6) (w 0x123c068c5df01a2 0x10b439e44ef9136 0x172c35e88bf0bd7 0x10ec47745f38cd2)) (q (w 0x1e9c28887be8ccf 0x16123fcc2bd0576 0x23ce14a88ef8a26 0x226c14a836d0f81) (w 0xaf42c38583091a 0x24da490c5970576 0x144c319493783ea 0xe2c1cb8332929f))))) (q (q (q (q (w 0x1fbe12587ee92d3 0x25424b8c2e9001d 0x1f5612585710faa 0x24c435686730239) (w 0xaec15e87ef0faa 0x47639c87450b2e 0x227a3eac6e912b2 0x7bc43886a50c32)) (q (w 0x1d1402fc05f0492 0x7bc14888768fdf 0x1ba43f787388523 0x16ec34c47d58faa) (w 0x9ac02f87788fdf 0x1ba408e87390b2e 0x206202fc7d51286 0x9d4139805901f2))) (q (q (w 0x1cfa08ec1ef0416 0xef439d405f80be 0xefc1de876884d7 0x1f5622f826a8ef3) (w 0x247a40cc77900bd 0x1ed60b0856f0f6a 0x1e2a438c3bf0e79 0x524215487782c2)) (q (w 0x209c33983eb07da 0x1a8c35686190bce 0x9ac39e85710d4a 0x165c02f83d1077e) (w 0x134202fc24b1032 0xd74007442b82e6 0x227e00889689033 0xdae249836b091d)))) (q (q (q (w 0x24c6247889b1185 0x107202fc05f0dd1 0x17c3a249738bce 0x1afc3a2405f8e7e) (w 0x18202fc05f12eb 0xf0c0074061887a 0x132c0b889778782 0x16ac02f45798af2)) (q (w 0xa4414787be92f3 0x25e43a342918492 0x25ee1e6800e92f3 0x1eb231ac40f0c69) (w 0x16ac3a347ad89b2 0x2a406f812692fb 0x25a44b3497f814e 0x1ae42ea861d0c7e))) (q (q (w 0x161421f81448bab 0x51614988bf11f6 0x259c41e85790e81 0x185c2e587fd0d7a) (w 0x185c40a852710f6 0x14bc3fc45798cd2 0x134c3a083610a26 0x3d22e5c29303de)) (q (w 0x92446582910c7a 0x10fc00882bb057a 0x1ff42ea40f5917e 0x92407a86170c36) (w 0x258c49940f58022 0x196c339828f075e 0x3d435c86bb0c36 0xfe4203873b0e6e)))))))) (q (q (q (q (q (q (q (w 0x92441c85cb0afa 0x25742c940f583de 0x92420a857901ea 0xba07ac2490be6) (w 0x111c2cb86c3101e 0xbe1e8824901ea 0x14bc18786871079 0x177c42e814481eb)) (q (w 0x1d0439b849d01ea 0x96c2be84d309be 0xaec43d86d30816 0x21c20a2c1ef057a) (w 0x1f540178145088e 0x219a017c97900be 0x255c39e405f8492 0x13bc22d845f028b))) (q (q (w 0x1ff4339805f07ae 0x1acc35d864f0c36 0x1ce421d88bf0d72 0xa4c0f782bd0576) (w 0x184c2fc801e80bf 0x9cc0e780310bb2 0x3e40f786b30c4e 0x9d42cb881b0b2a)) (q (w 0x22fc35986270ffa 0x17c22387390876 0x25e414981ef005e 0x13aa00fc73f0dd2) (w 0xc241f5402f8266 0x1be400f874880bf 0xb941bb82fe803f 0x4ce0b0891e81f3)))) (q (q (q (w 0x196c32786c707d9 0x92614b8586839f 0x134c2be428f8882 0xc261e2873c8523) (w 0x1a62187c0230c91 0xe7c1934447894a 0x16ec42d44eb85d2 0x11ce2f4847289df)) (q (w 0x1cf2277c4ef0f4d 0x105a2bcc73b08ce 0x6522e5c6b30bba 0x132a2eac12d0356) (w 0x11ac41e45e98a6e 0xe5407f87a688d7 0x8c230bc7bf0be7 0x6bc30b461d84aa))) (q (q (w 0x1a62334c36f01b2 0x23ba343c4a303e2 0x7c42b446bd8532 0xb2414241f18946) (w 0x1fe62b382088d8f 0x64e0e581310325 0x72e14381b90515 0xaa40ac2e30655)) (q (w 0x1ea241cc2a90556 0x1492433c313062a 0x862465c027004a 0x257613088ef80de) (w 0x1f2632f87c910dd 0x258e17c82f30f71 0x49a4b3c4e50af9 0x25a605580a70206))))) (q (q (q (q (w 0x25e625084a30b69 0x19e24c0c7ff1151 0x19e61258149093e 0x201434c84ab07a9) (w 0x258629b89608957 0x12ae40784ab0b05 0x16124c1c19f09fd 0x3541eb498590a2)) (q (w 0xaf447a498781b2 0x262614686b491eb 0xa724c5c85b0d45 0xfb214ec5bf0c5a) (w 0x11844b2462d8102 0x263624f87a092cb 0xd3a4c7c8510b0d 0x264e1c9899185b6))) (q (q (w 0xfba4cac0ad050d 0xdbc2c14997913a 0x89c07e85969333 0x14ac2ef499b8582) (w 0x267e22c865e933b 0x15f24d0c2f30b79 0x40c04b49a389b6 0x227644e886a812f)) (q (w 0xc36237830d07d5 0x26960cf82cb0515 0x13fa4d3c1e105ad 0xe5425f49a983ae) (w 0x26b626b84ca9357 0xf5a4d7c43b117d 0x10cc2c349b18866 0x26d61c483b29367)))) (q (q (q (w 0x5da4dbc4270b05 0xb242ce49b983ba 0x26f62ab859c9377 0x3ce07880f30b2d) (w 0x26fe2a7847d0b39 0x27061ad853b09f9 0xfb24e1c43b07a9 0x119c2cb49c588b2)) (q (w 0x173e2e78012938f 0x16524e4c46707d9 0x77c4d449cb8a52 0x196c4af49a982ee) (w 0xa6c02d8210939b 0x846236859680b7 0x8e24e7c4370b0d 0x11641f549d180ee))) (q (q (w 0x20c24eac31113a7 0x26d4198483189ae 0x260a4a6c011129a 0x5043dc49838a9a) (w 0x275a4ecc14713af 0xb82319c7e50c66 0xb863fa831306a6 0x5521a9c45f0919)) (q (w 0x1fd610c821d04be 0x68a4ebc54909a1 0x37406149db836e 0x277e1bb835e93bb) (w 0x164a4c5c98b0ad9 0xe0c17f49e188ce 0x1db4099872893c7 0x58403e86da8267)))))) (q (q (q (q (q (w 0x4ce0998225044e 0x8c411a810f0125 0x1360268690844f 0x123c1d680d30f81) (w 0x12d21d6c3af091a 0x1a4633d861b0ff2 0x105c07b80cf1051 0x75428f40cf883a)) (q (w 0x165c44d848d01ee 0x19cc17c82f70832 0x22d442585e70ffa 0x15b435286a30d5a) (w 0x7ec34c47f988b6 0x17e42de85bb0166 0x7542ec85e30f4e 0xe4c07b803f0196))) (q (q (w 0x179c20b84190b2e 0xe14073802a8197 0x20a61e5800e870b 0x98400c48b5879a) (w 0x71401549e584be 0xa7c150802a93cf 0x279a4f5c21713d3 0x38e10d821701c6)) (q (w 0x8ca4f3c1a10a01 0x58a4dcc2351372 0xd1a303c0310c0e 0x271a40ac345102a) (w 0x10ec43249299252 0x27b6219858290cb 0x15b2187c30f0761 0x10d42c1489d913a)))) (q (q (q (w 0x27c6288858293df 0xa224f9c5070965 0x1f5c25a49f58182 0x61411949f78ada) (w 0x46424741858472 0x27ee298859493f3 0x205e41387fd102d 0xf524fec1390515)) (q (w 0x161a17ac44305ea 0x170c32c49ff888a 0x165c07d83ec8b87 0x280e09a81549403) (w 0x4f410b4a058462 0x21fc2598a07851a 0xfaa504c507093e 0x170e22f843b0b86))) (q (q (w 0x235a505c40b0521 0x2836298859503a2 0x8c2114c1ed0451 0x20141ea4a0f82ca) (w 0x284e037821c9423 0x13fa50ac28d1309 0xa8c2c64a178342 0x286e09b81549433)) (q (w 0x1612432c49d10c9 0x97410d4a1d8526 0x20f2510c06f143f 0x94c11a4a2388c6) (w 0x1fcc4164a25811a 0xb2411843f187e2 0x289e0fa84468fe7 0xe2514c45d07d5))))) (q (q (q (q (w 0x4dc4ed485990b2 0x5fe0eb817e93b7 0x2232017c1ad005d 0xb7400341ad894a) (w 0x1ac627486b0800f 0x62a0efc1df0071 0xb4445b488d802e 0x28ae08787e2916f)) (q (w 0x1dda516c1690461 0x199e333875d0866 0x30a3bbc49d0961 0x9422a4a2f8096) (w 0x28c608782d288ab 0x1bd2519c85d0b05 0x1aba37ac6f703ea 0xe4c34946af893e))) (q (q (w 0x165c2c9841703aa 0x21a251ac7fd0bba 0x59c0c448b99172 0x28e60da81ea946f) (w 0x8b2042c085001d 0xc3a116c2b903ea 0xbe406a83150a26 0xfac2c1858706a6)) (q (w 0x203c33983d507ae 0x1b0c364864f0cb6 0x10ec22f88a50d8a 0x19d633a856c861f) (w 0x1c12446c4e31119 0x2e41444a3b8a52 0x28fe24e886c947b 0x28ba520c55f0935)))) (q (q (q (w 0x10a43fc4a2f8212 0x290e2a9859c8ff3 0x68a522c00b0125 0x76c0d14a4783b2) (w 0x235a0d1c50109fa 0xaa2ccc599115a 0x2402227c44d089e 0x28ac26549018226)) (q (w 0x21a2515c235099a 0x39c1594a498876 0x1ffc4e34a4b8382 0x293e0e1821c949b) (w 0x23ba4f9c49f13e5 0xc742674a5181c2 0xaa529c4d50a82 0xa1414381990172))) (q (q (w 0x295e0d9829c94ab 0x14040ed853b0071 0x14f401c4a5989fa 0x86c1204a5b8a76) (w 0x206c34942418476 0x141c3444a5d8b2a 0xb5a344c49f10fe 0xa940154a5f82e2)) (q (w 0x1c410e42a5854e 0x1344294876c94c3 0x298e22b83a30b26 0x29960a882a90439) (w 0x13320cec19d0071 0x221249ac4cb126a 0x1ee22e2c5290b8a 0x7ec0fe8297052a))))))) (q (q (q (q (q (q (w 0x1c3a13bc27b04ee 0x9ee3698247848e 0x299e28181bb02fd 0x15b2534c16b0469) (w 0x14b44ce4997932e 0x29ae0f38564933b 0x29b6265817310b1 0x552537c80f11c9)) (q (w 0x29c634f8073004a 0xcd619889b50669 0x68a4dac25111a5 0x18042eb41a386ba) (w 0x15042a1803894e7 0xe9c08987dc8a87 0xc8e19184d08fbb 0x29d616282c70071))) (q (q (w 0x8da4d6c53f1359 0x5a411b4a778112 0x29e61688038846f 0x6922fac5f50165) (w 0x43414589010372 0x2be057892e94f7 0x235a497c14f146d 0x42414546818d02)) (q (w 0x27a451e4a37821e 0x13fc28c88ff147b 0xac1ac891094fb 0xdf419b83a894ff) (w 0x2a061df83030602 0x160c39c843b0e7d 0x109413f858c9507 0x2a1e24f89f6950b)))) (q (q (q (w 0x2a263b8845f0f05 0x1e643b9845f0f09 0x2a2e2c685b28ee7 0x1bcc546c14913ed) (w 0x2a343754a8f8f2e 0x2a343c746eb8f16 0x1bac2cc85290dda 0x16cc50c86f9151e)) (q (w 0x1514540459982b6 0x155c5404a8d88fa 0x1c2a540c00d0562 0x166409d4a8f951e) (w 0x115c45382b704fa 0x28642d945999516 0x11d42cc81591517 0x13542718a8d1502))) (q (q (w 0xac4180802913ce 0x166600682ed0606 0xc02540c56d0f15 0x342cc8a8d89be) (w 0x15b43eb86b68b33 0x1ac2548c7970f32 0x1e2c3ca89cb1076 0x1abc3ca483b8f1e)) (q (w 0x5243764a938f1e 0x12d43588705152b 0xefc2cc4a97914e 0x2a6623e84248b33) (w 0xac401380c305aa 0xd400680090606 0x1d7a2ccc599006e 0x1d7a54dc7610b8a))))) (q (q (q (q (w 0x210254ec761094a 0xefc2cc484183de 0x2a7e06d80c28b33 0x2a8601a803705a9) (w 0xe441581d90275 0x44c08584249547 0xc02551caa3154b 0x166c2124aa7801a)) (q (w 0x1e5a554c0090186 0x1ff435585970ade 0x17fa555c6770f9a 0x17fe25a86770ffa) (w 0x1e5a556c8a708ae 0x20ee45389f71076 0x245445382b70bfd 0x109427e84571552))) (q (q (w 0x2401c80c303c2 0x2a940138aa3027a 0x3417683030562 0x17fe2cc8aa7066e) (w 0x2a8e0f081d909fd 0x20ea552c8a713ed 0x4ec48a813d09be 0xe441581e10596)) (q (w 0x2a1421280bf0506 0x1e5a41dc9e7056e 0x1d12542c793150e 0x25d42cb4a878ada) (w 0x136409d813d150a 0x2ab24bac19b08ae 0x1f0e15b89e70f86 0x1f0a542c27b0add)))) (q (q (q (w 0xe4165819b1056 0x20ac16589750226 0xcdc41d81130072 0xbb4158830113ce) (w 0x17fc2cc800d056e 0x17fe0cd813a8b33 0xc022ccc3bf0b31 0xaca19bc33705c6)) (q (w 0xc123e1c0270052 0x1e62182c33906fa 0x12454f43398d6e 0x16662cc88b486fb) (w 0x1b14410856f1525 0x1ade55583390b2e 0x3a41dc79b0e89 0x1b0c2cb49758182))) (q (q (w 0x2a7e12e82189527 0x1b9c37b85070cf1 0x7c39787330e62 0x1b9e3558a868cf3) (w 0x3a398c5290e81 0x1a4007408f811e 0x28ee51d870280d3 0x1b42169c03705a5)) (q (w 0x1bc2543c7290cbe 0x1e4438f878d127a 0x2aa64f4821c954f 0x1a72555c3cb0701) (w 0xf543b1469d83ea 0x1f3433e86ab0ada 0x2aac2cc4aad8cfe 0x203c2c387468b33)))))) (q (q (q (q (q (w 0x1ac2557c56d0d4a 0x1662373c6e70f9a 0x13444534599877e 0x2ac614986f88f9b) (w 0x86a555c3bf1555 0x202c1ea4ab384a6 0x1ca403e86d09017 0x394073821c8da3)) (q (w 0x85c1298072956b 0x112c0154ab7843a 0x2aee08780389573 0x23e623e854f11f1) (w 0xea23f4c7e91279 0x21a43a1493d88ea 0x1b9e3738742957b 0x1d1a55fc1490e11))) (q (q (w 0xc042d084d50dce 0x1aa2373c2ed077e 0x1cba38dc71b122e 0x1e8c43446af8d5e) (w 0xce63c987990672 0x2ac3318097014d 0x1c6c15c86ae812f 0x1ccc15c871e8cc7)) (q (w 0x14a4358878c8d5f 0x208c3fe85930e86 0x1bb248bc6a50d46 0x1bb638d86b1048a) (w 0x1d1411d89170add 0x1a944118662922f 0x198e35b856f0d5e 0x1e64360869d0e41)))) (q (q (q (w 0x1bb234ec8a70e6a 0x22a43a386c50cf6 0x1ac2331c69d0cc6 0x1e5438e878b0fd2) (w 0x1a74331878f0dde 0x1a7618983ea8cc7 0x30c080849b0b65 0x141c2db46af884a)) (q (w 0x144429878f0f2a 0x8c40ad822f1536 0x3c33c89170466 0xe2117c457114e) (w 0x8c400785b782da 0x8bc23b8475122e 0x115c33184571522 0x1d02117c0270d5e))) (q (q (w 0x1aac3e98743110a 0x117c2e246638ada 0x1e3c3c1878b0ee2 0x56c3a485c58cc6) (w 0x21dc38e46638472 0x4ec09e8aa50dde 0x198c3a481790b8a 0x28bc019800f034e)) (q (w 0x94c02640c38186 0x1c720bcc2390462 0x2a042b686ef02c2 0x5e445486c51042) (w 0x115c3a485c502b6 0x16bc15680c3084a 0x1354271822f0b1a 0xac401380290676))))) (q (q (q (q (w 0xe041818301060a 0x1b9c1df83c5079a 0x1bd2061c59905da 0xdf410e41a79002) (w 0xab64aa800e845f 0xaa1bec5991379 0x2de05b80bd055a 0x3a05ec19d09fd)) (q (w 0xac434d419d808e 0x30e06182ad877e 0x4ea2e2c01f0e45 0x154401c414d829a) (w 0x19e621d877e8cc7 0x1c32357c2650cc1 0x35c42546b7950e 0x29cc0a546e790a6))) (q (q (w 0x1d64435874a8ddb 0x1f436c46f58ebe 0x1cd60b682388e1b 0x1dc6388886b0e31) (w 0x1c021bec47f06f9 0x6523f4c6fd1386 0x65613c8275039a 0x7363b6865f0db5)) (q (w 0x1ce43a389c30e7d 0x9e6128821684eb 0x1c9a36dca890f2d 0x1db6399872b0876) (w 0x1d0a025c04b001d 0x270c3b047318e62 0xe23cbc7910f02 0x2ac439148018112)))) (q (q (q (w 0x1ce248bc58710ef 0x9840394a2f9096 0x1e32539c21d042e 0x2a3406146798cf2) (w 0x2a0636288a88187 0x30a0b9c1730461 0x117c39d40c3877e 0x279c0074a878e7e)) (q (w 0x2a4629c8a7e9513 0x11f421087db0071 0xe23edc8b5137a 0x11dc21245ff8bfe) (w 0x24f42db4a9b817e 0x109414085570276 0x27f40bc42819536 0xa061e282810842))) (q (q (w 0x233c2dbca0d0f81 0x12c438d87890a26 0x1ff440b8aa70d62 0x1a8c37388230fa6) (w 0x1cec2b686a50d56 0x1c6e45387450e72 0x1c6c55b8281001d 0x16a43a483cd078a)) (q (w 0xc1452c8027066e 0xd8c54d830109c6 0x16641588a190606 0x1c6a140c2ed0186) (w 0xa1410987490462 0xa040aa8a03026e 0x2a6c27185a914b2 0x166415882ed078a))))))))) (q (q (q (q (q (q (q (q (w 0xa40618a190602 0x1e0a140c30306c6 0x2ab43b187950876 0x1f6a38dc4b513ee) (w 0xdf62cc80c306fa 0x2a2a3edc8890d61 0x1354061828106fa 0x10ec3b042818602)) (q (w 0xc0426f828086fb 0x141c3a142818702 0xa02444c6b50703 0x6841454281877e) (w 0x1dbc5318774919f 0x115c3fe882707da 0x17fc2ab893c9433 0xc0249eca9b11ce))) (q (q (w 0x24f252cc3bf09aa 0x2afc378493d856a 0x1fa410087da8de3 0x19fc42d867d0f2e) (w 0x1c6c3788a970cee 0xbb44bd893d114e 0x9c19b82b1060a 0xa0418084e302b2)) (q (w 0x29641df83030052 0x30c54485990186 0x19f61df82b1079a 0x56c4fb88851529) (w 0x1b2a33fc8a70bfe 0x1ce44fb88750292 0x4e450c80770146 0x19fc1d484210516)))) (q (q (q (w 0x201435188a70dd6 0x15b435587d30d4a 0x222a1d4c3bf078a 0xea438086ff1476) (w 0x2a3c2b686a30ffa 0x22ca1d4c8a7078a 0x5244a585290d22 0x1c1c3c5878f0db6)) (q (w 0x10864538a8f0dde 0xf3403a81270751 0x1d61df83c50842 0x6c401e83130f71) (w 0x1b9c42983eb07da 0x1d0439d89f70962 0x2fc21284570e72 0x1a8c411882700ea))) (q (q (w 0x4ac210856d0d4a 0x155c4538159001e 0x168415684e30b5e 0x296433e858d051a) (w 0xa41b1833b067a 0xc141588337004e 0x166417683030602 0xf141df80c30502)) (q (w 0x1d61df8a8d079a 0xa2a061c16f0071 0x164a0acc039017e 0x1a8c3fe82818e62) (w 0x22243a342ad8ada 0xc0612286e88563 0x16041ee43038e1e 0x78e0b481e2860b))))) (q (q (q (q (w 0x1d0a189c65f0da5 0x126a19bc3810d52 0x2774117433b8ac6 0xd8e24f8790845f) (w 0x1d21bec37d0f01 0x203c55e40758796 0x108643d87488753 0x1d0a03acaab00e9)) (q (w 0x6b43c74599893e 0xa422a467d8f16 0x177c30a81e488ab 0x185614c858683cb) (w 0x23b233fc4491571 0x21242ca46919546 0x1d2c21d874e8d97 0x13ec14446db8eaa))) (q (q (w 0xda41d944fb884a 0x9ca198c3310666 0x1fda199c29303de 0x1b141398595031e) (w 0x192419843b38c56 0x14141d943318b82 0x203c4108293143a 0x21c00743b38d4a)) (q (w 0x17063d58722810f 0x1a62315c14913e5 0x2822375c87f0402 0x272a378c823101e) (w 0x21fc0d68a0d0cd2 0x1ff44f986b110d2 0x1a8c411880f0fa6 0x2642334c6a50d56)))) (q (q (q (w 0x6bc06c838f1276 0x1ac443f84f106de 0x1b1433d88b913e6 0x164c36185e1101e) (w 0xbe428884b0871f 0x57418b84c289e3 0x261c2c3415d800a 0x119402b4317888a)) (q (w 0x1e9c18b87be80af 0x295c2c3471b88e2 0x220421d88c91242 0x18c40fd82c28e63) (w 0xfac111803110ce 0xfb43d080fb0086 0x6de0db8a1a8063 0x572318c43f13e1))) (q (q (w 0xa6c4ff415d8c6e 0x1e5e1ac83868537 0x12fc1ca871b08e5 0x203c402859101fe) (w 0x1ff435587d3141a 0x1a9441184f10d46 0x26643bb4473893a 0x164640788230a22)) (q (w 0x14641ac8449070d 0x1ef63de800e8f57 0x11cc40d871b12ad 0x203c402848b082a) (w 0x1f4c5068823129e 0x164435187fd0d56 0x12c23f4c7390d4a 0x14c446b47f786e6)))))) (q (q (q (q (q (w 0x1fa43a3415f82be 0x5742f147e98ada 0x117c231846500ae 0x57c24e86a5100a) (w 0xcb439f86ab0fa6 0x15e3528823129e 0xec42c380d30929 0x177c3df86450882)) (q (w 0x1d7423184650f4e 0x19cc407832d00ae 0x1aac3e9815f0d5a 0x1a94411894f0b22) (w 0x256439f40578e8e 0x34c1d8849482bb 0x177c4b685870c8a 0x110623184650876))) (q (q (w 0xf1440d871b0ed5 0xcb420a844108e6 0x1a8c3fe880f100a 0x1a942c886ad0ce6) (w 0x1d7422f896a8883 0x208c4a78440892b 0x1aac3e9815f0d4a 0x11041e287728883)) (q (w 0x139c02b824f092a 0x15e374856d0fd2 0x110628c80750f55 0x57202bc0570e81) (w 0x295202bc0570b5e 0xc439d415d93d2 0x1ff441e8597078a 0x57c24e86a3104e)))) (q (q (q (w 0x15c2b786ab0fa6 0x10c2f780828063 0xfb407d86990bc6 0x20f42cb83c50e76) (w 0x1f4c3fe882702be 0x15b435286ab0d46 0xc4122824f093a 0x1114124403180ae)) (q (w 0x1cac041c93300af 0x9261478932848b 0x1632018c0310dd1 0xedc1c344959072) (w 0xdb4258438786b2 0x177c32283b105f2 0xdb6247848d01e6 0xc61df80310e81))) (q (q (w 0x253c28987a31101 0xc601887448bdf 0xec63d383b11129 0x19162978315097d) (w 0x8c3df86490761 0x164c456867c8763 0x1e2c3c78529071e 0x6640a981c6871f)) (q (w 0x1eaa0e3c29f03d2 0x28f4015467d8772 0x1e8e0d0897a8ee7 0x108c2ca82b70515) (w 0x1e8c27f85010a4e 0x15b435187fd0796 0x1eae47d85b68f47 0x1d923f4c35913cd))))) (q (q (q (q (w 0x21263c68755147e 0x1614213828d09f5 0x203c42485050b06 0x2e42b686a51046) (w 0x1e8c28288ff077e 0x13ee22b803109c6 0x1e8e3aa864d0ec9 0x149c0ad88d70e81)) (q (w 0x3c0cb8955029a 0x1aac3e983cb079a 0x1cb20a6c0310ada 0x1c020cbc6f70f56) (w 0x1c0a3d5c72b117e 0x65c45f82970b6e 0x14443d5846308ca 0x2f20cbc5870b06))) (q (q (w 0x1c6a3d5c0390a7a 0x11bc4fb87770362 0xbdc24e8591141a 0x1cdc17b873888df) (w 0x1ac50f4777945e 0x2f4090833b0826 0x155c4e0814f09c6 0x19f401583c5001e)) (q (w 0x115c33f83cb00ea 0x35452b40bd879a 0x1c9c17b83dd0243 0x144435288050e4a) (w 0x68e00681a28677 0x1cb4432833b0b0d 0x1c94393872b0eda 0x176a19dc6a5101e)))) (q (q (q (w 0x144c0a586030dce 0xbdc095886d0fce 0x1d74007849d0b22 0x180e411877f0e9e) (w 0x1dda33fc9c10f55 0x10ec39c47ab89c6 0x5ec30187ab10cb 0x138c0ff86a50346)) (q (w 0x13ec01880bd079a 0x206c2ef40bd829a 0x19fc439847301d6 0x3c35e8591141a) (w 0x105439386f70e5a 0x1aac3e986a5101e 0x1bfa37bc6a30ffa 0x1c0c37d86fd08de))) (q (q (w 0x11be40788051046 0x216c37dc49d0e81 0x1bdc1e2846f03de 0x1ff435587d30d4a) (w 0xf34063848b0d46 0x68c03a867d0056 0x160c0d9819688df 0x11cc1d941978b0e)) (q (w 0x1d7430181ef0d7a 0x1a9440784150efe 0x180e35e88728767 0x1d7c37e8a0d0bbe) (w 0x118c147843b087e 0x3c33f80eb0766 0x1aac3e986a5101e 0x1db41e686a30ffa))))))) (q (q (q (q (q (q (w 0x1ff405e846f032e 0x1aac351880f0fa6 0xc4271817b0d4a 0x15b427d814d0346) (w 0xdcc0638514817b 0x13a433e87a30056 0x1e3424e88570362 0x1452075c7650eaa)) (q (w 0x3ac3c289270dce 0x6c440282f709d2 0x15b435288231092 0x1d543c6849d10ae) (w 0x7bc42d40eb8eca 0xefc05e80ea832f 0x53403a803109c6 0x81c1ee40bd8aba))) (q (q (w 0x1d8438287e705ee 0x203c43485870ea6 0xcd2075c823100a 0x1efc2e886470026) (w 0x1d8417b844510ea 0x4e28385110ea6 0x5360e886e70c2d 0x17540a581fb04e5)) (q (w 0x28343f3860f0c02 0x1cbc43985d708e6 0x141c2c087890ea6 0x1ff435587d30bca) (w 0x1a9441184f10d46 0x19a43a9414b888a 0x208c0a5886d0ea2 0x19a43b0414b8d4a)))) (q (q (q (w 0xea40a582078ebe 0x7fc453817b0d4a 0x1c6c1e2876e866b 0x21b40d884731036) (w 0x1e243a98a0d10ae 0x1f4c4078805082a 0x122c35187fd0d56 0xea6352882309e2)) (q (w 0x141c43686690ea1 0x1a9441183a90767 0x1dfc33487808753 0xbdc090830487bb) (w 0x10ec44087530b0e 0x7fc1d483dd1492 0x13c4407880504ce 0x4863528823040e))) (q (q (w 0x1c1443686bd0025 0x3ac1d9843b0ea6 0x18fc10381210027 0x1aac4118805101e) (w 0x142c0a640eb8d4a 0x6b44e582f70a12 0x1d543b28849110a 0x1f4c3fe878d0f22)) (q (w 0x1a8c07581219046 0x5ec2b686a50d56 0x2f4453803109c6 0x21b40d8833481d7) (w 0x81c453875310ae 0x53624586a51046 0x21fc43481af0295 0x5ec245814d13e6))))) (q (q (q (q (w 0x203c4118207114e 0x16da0a5c1ff0d4a 0x292444087890a26 0xf742318465051e) (w 0x203c0ff814b0676 0x1a8c3fe86ab0fa6 0x1a94411820709e2 0x203c31f8013114e)) (q (w 0x1aac1038823100a 0x484453817b0d4a 0x15b435286ab0d46 0xc4271841501d6) (w 0x12ca009c3bf017a 0xae40c9850b0356 0x181427c813102c6 0x3fc2f186110c52))) (q (q (w 0x7441ca85f30616 0x1ff444281ad1396 0x1a8c41185e10fa6 0x71a05ec6a50d56) (w 0x7442ca40eb8a36 0x4e00987448243 0xadc0ae802714fd 0x1ff42c985970a4e)) (q (w 0x3ac009856d0d46 0xee422041318062 0xc427187368297 0x203c2c88082829b) (w 0x1c8c39c856d0d4a 0x6a424e80f50b2e 0x24cc39140838d7e 0x208c2c8886d0a26)))) (q (q (q (w 0x1ce424e856d0d4a 0x1afc24e80f50b2e 0x52c041802b018e 0x20e0a681310026) (w 0x21b428987310489 0x16444078823093a 0x23cc124414b8b2e 0x165c0a5875d0e4e)) (q (w 0x203c2c887fd0ce6 0x1a9435186ad1042 0x53407a80830ada 0x4c40ff8013093a) (w 0xf62041c7470e82 0x1be442d80f5840a 0x201424e82f710ae 0x1a9435187370e72))) (q (q (w 0xcba098c4e30ada 0x1a3c2998397071a 0x165c0ea82f510e6 0x1ff435e829b0b26) (w 0x1a8c402880f0c7e 0x1c0c2b686a50d56 0x4c43a8875f0f1a 0x4c01884e30106)) (q (w 0x246a041c74509d2 0xefc04141318622 0x52e1e0800e8107 0x57600980830559) (w 0x20c0ae838f0f29 0x1a6a009c4150026 0x7bc3804083883e 0x7bc37f415d8e56)))))) (q (q (q (q (q (w 0xa9c0ae845f0e52 0xd640dc84950056 0x1a642ab869b09fe 0x1a9428b80830b1a) (w 0x1d0424e85af0ada 0x20e3a28013078a 0x3a0aec4270eed 0x814429416391aa)) (q (w 0xbdc42b86ff0327 0xd6439b883910d6 0x13f42c686f50d32 0x145c2c98527078a) (w 0x1ff4352849d02ba 0xefc2b686a3104e 0x4c018874109c6 0x1d0c009c7450106))) (q (q (w 0x1ff405e88dc8107 0x10542b685290d46 0x229c0bd814d0106 0x1d143a080130062) (w 0xc60ad86808027 0x16d2009c0130e91 0xbcc34c81fd03f6 0x2f628c87e88107)) (q (w 0x20c2da86b105c1 0x13c422288730c82 0x1a640fd81fd1046 0x38410c4083893a) (w 0x68409d40df81be 0x1ac092868a81c3 0x224a0a6c40d04ba 0x6644fa41ab893a)))) (q (q (q (w 0x6e62d480128363 0x2a42033c067001d 0x286c10e41c788aa 0x71c07280e709fe) (w 0x1ba2072c4550a72 0x1d0438787230f6a 0x39400941c7856e 0xd02072c4e30372)) (q (w 0x22dc4de41d18822 0x3940ae420584ca 0x1ef2072c0130b42 0x25540cc829f0362) (w 0xe1c01580130a72 0x396072807509ce 0x14e4015835909f9 0x57407580e482bb))) (q (q (w 0xf3440c40e58026 0x1dcc27e81a101d7 0x14e40728027004a 0x20c3b640e58026) (w 0x3ac27e40838cf2 0x2a44075c53912aa 0x158c0e841b18026 0x4c4de88d9121a)) (q (w 0x3ae075801283a3 0x2acc12081c71379 0x1ac45a867f08fe 0x14e427f8a1b01ca) (w 0x71e0d880250026 0x139c0128a4703a1 0x81434f41d18032 0x744004867f08fe))))) (q (q (q (q (w 0x1d40dc8a1b038e 0x3940d880250346 0x4c29c84ff1382 0xf6417b86da81cb) (w 0xf4c13a41b187ae 0x14410e828d155e 0x15b435288050362 0x138c45a814f0e72)) (q (w 0x6e400985a101ca 0x233a072c3bf0aba 0x2e445a867f059a 0x576075801302ba) (w 0x9ca0dcc41f09f9 0x69c48b876d1562 0x63c15b82d10e8e 0x19fc23f84ff137a))) (q (q (w 0x14e42d483cd001e 0x203c07581a30bca 0x3940ae89410d4a 0x3ae00985a10026) (w 0x82a0d1c5390371 0x1d9437e87271562 0x20ec0d380510362 0x4141688a9101d2)) (q (w 0x22d433f8955016e 0x14e40d187970796 0x1684157856300ea 0x1a9430c880502ba) (w 0x138c00985a90ada 0x1e3203ac0e501d6 0x20c39c40b790d6 0x1db455885850a26)))) (q (q (q (w 0x11ec39d80b7122e 0x1cdc03a89bd08ae 0x1ab440787d3104e 0x15b435286ab0d46) (w 0x4c20a85a10b52 0x57407584e301ca 0xb2c0b14075877e 0x1d62ae80748107)) (q (w 0xdf439c8a490e7d 0x203c3a380b7957a 0x3961df856d0d4a 0x1d400985a10b52) (w 0x1d61be87908027 0x1904279899309ed 0x6bc1428873031e 0x27cc1b7828d01b2))) (q (q (w 0x21a4358887f0a0e 0x203c2f087430e8e 0x4c3a240eb9046 0x57647f89c08027) (w 0x58e39986970e3d 0x68e082810f0151 0x24120dcc35b0375 0xdbc3fb41bb8a9e)) (q (w 0x746167859c838f 0x28ca102c03505a5 0x117c45242078876 0x82e39c873b0876) (w 0x137c1e287370e7e 0x4d400742418026 0x4c2d88240848b 0x98420580968483)))))))) (q (q (q (q (q (q (q (w 0xefc120409780de 0x4c2d287490e8e 0x2a8c16a42418e82 0x6f40df821c8493) (w 0x6760ce866084e7 0x90213ac3110e6d 0x20b2120c0130b56 0x1d2443d873b061e)) (q (w 0x1cda147c7390e8e 0xa3c3a0420b8416 0x9642e242a78e7e 0xa9c39142ad84aa) (w 0x217448b42a7855a 0x127437c81ef0e8e 0xa3e1478722855b 0x862156c2ad0e45))) (q (q (w 0x98c2be42af8fa2 0x1ca169c3ff0573 0x1d22024c04901b6 0x1a7a039c40f0416) (w 0xf341e58227048a 0x15f4039828f01b7 0x1d041e287470482 0x1ce421d82ac80e7)) (q (w 0x1cfc3a0874700e6 0x1ce2d283c5054e 0x1ca105c23f0da5 0x65c39140738b62) (w 0x16ac039423f8df2 0x1b0c2418a1080e7 0xa3e1ff857c8483 0x6520e6c1cd0e31)))) (q (q (q (w 0x117c46e403f807e 0x1ce0398744854f 0xbc42da84610d39 0x7141c242ad90e6) (w 0xb9617289de85c3 0x20ea026c3f50099 0xfa413542f183fe 0x20e2a88082860b)) (q (w 0x210a185c03314f5 0xe6408e432f862a 0xc2e089830a823b 0x240a06dc3c501b5) (w 0x8da19ac40d0776 0x2284157433b84ae 0x24aa157c805101e 0x7b4519434183ea))) (q (q (w 0x1e6439086c10876 0x15f21bec7670f0e 0xe1e207838589be 0xafc338867706d9) (w 0x12740f6856910b6 0x20b422f88a5065e 0xadc29388d486db 0x19aa1c6c5970b26)) (q (w 0x20b444581d506da 0xdb621d832f061e 0x259407d89cd0ce1 0x10ec1b6830f105a) (w 0x1cc133873f0e82 0x16943a487390ad6 0x16ac37c87470e76 0xe3e3f088b486db))))) (q (q (q (q (w 0x67c041835d0a05 0x139415c40838aa2 0x233c45a42b9881e 0x3044d24397817e) (w 0xb341cb40838106 0x46c24740c18072 0x6921cbc43d0237 0x67c53e43998396)) (q (w 0x2f44f443a98a7a 0x14ec01c80bf0512 0x22d40d083a914fa 0x2f62b5807306da) (w 0x1d1a1d4c1f90b79 0x1ec410d43b38702 0x19ec32783d700a2 0x1d1c21d85830d72))) (q (q (w 0x1cfc1dcc8a70766 0xdb42d580bd04be 0xa9c3a143dd8e72 0x1b8402e863287eb) (w 0xbcc02083f50de6 0x1ff44e1892707ae 0x1ae4359867b0c9e 0x10ec1c082070b06)) (q (w 0x229c39f83b904c2 0x16ac05e87410e8e 0x1ce42d283dd06da 0x7e40fb89a0817b) (w 0xdb6327856907aa 0x21ba05ec0bd0e75 0x23442a43b98ca6 0xfd60e282b487bb)))) (q (q (q (w 0x22a205ec3c50179 0x984147440f8ffa 0x10462ad818a851f 0x1ae221ec43b1579) (w 0x141c03a443f8d0a 0x1ce2220c5870b0a 0x13841694455887a 0x11be45788a888c7)) (q (w 0x62a239c1610dd1 0x1d22241c1e702d2 0x259a273c7fd1152 0xfd414244f987fa) (w 0x6d40df828489f7 0x23842cb41b583d6 0xb841bd8424837f 0x1c3a13fc9e904fe))) (q (q (w 0x196c189c73b0626 0x16c405e45098d8a 0x132c1d284cc8a2b 0x13340ef84c88a67) (w 0x5bc09c815883bf 0x7b438741598996 0x14ee4ad875282df 0x45229ec3870d3d)) (q (w 0x14f413080950252 0xbaa04ac2b50c3a 0xc9c04a802701ce 0xa2c09b8139099a) (w 0x14dc05f81cb050e 0x3442f81590072 0xf3428a84d3116a 0xbdc3a640958b56)))))) (q (q (q (q (q (w 0x39e21d85c307aa 0x1dac38b88790db1 0x14410d826101ce 0x193c32d87390362) (w 0x39e3a384410d72 0x1e6421d82f70671 0x39c3b387870eae 0x6d41cd850507ea)) (q (w 0x2e4146830709a6 0x5c409c88e70516 0x3c12288d502ce 0x14cc42c84c90642) (w 0x25401a80370a82 0x16ac1e6851509a6 0x1f8c2654095878a 0x2242073c1df1056))) (q (q (w 0xdf2094c3a1073e 0x6c63858793093e 0x1d243a38a87037d 0xa2414683c5036b) (w 0x244c27f80b90a0a 0x25415b85370342 0x72e45a85ab0a2a 0xbac0efc0271211)) (q (w 0x11543a342b59216 0x1cfc2ca86c3101e 0x4e426585270362 0x72c15b82b50512) (w 0x145426980e7017e 0x22d404a8a750b56 0x203c22087468363 0xc862ca82b58d86)))) (q (q (q (w 0x4e4144828d0e92 0x134c26484cd0a4e 0x97c0a7853c8673 0x2ad4175437d8012) (w 0xa2409b8a73004e 0xabc3d242eb8012 0x1e64370843b00fa 0x1d9c3ba87870e42)) (q (w 0x4ec10983210c6a 0x4ee14684cb0a4e 0x7ac09d84c70ac9 0x27a414f827f076e) (w 0xc9c1be82eb04fa 0xf140d88339060e 0xadc0738a75017e 0x217c00685ab012a))) (q (q (w 0x72c28a84d3116a 0xd452f85328277 0x25445a885f0276 0x14ea04ac51509a6) (w 0x146c27f413b93e6 0x16c404a41b18332 0x75c0ed84ca812b 0x84e1cc828a8397)) (q (w 0x9f61d183a70991 0x164a13fc43d0e7d 0x1a243cc42af856a 0x63c29382af0f26) (w 0xa2c4678159051a 0x11dc05f81131202 0x9f445a885f0072 0x115c28a84d30b56))))) (q (q (q (q (w 0x22f42c94095812a 0xabe42f803882b3 0x290a15ac0330425 0x37c09342eb8596) (w 0x3c18d84c8824f 0x98431a43218aa6 0xc9c2a989148673 0x22d41bec00d0072)) (q (w 0xe6e2d280948733 0x140a15ac2cd0569 0x29c433043a38a9a 0x96451588d2876f) (w 0x101c40e443d82d6 0x81610289be8883 0x11fc2cd8a2d0071 0x524383445588fa))) (q (q (w 0x1e3c283879488ef 0x7a40a9818c898f 0x146e1298232831b 0x1daa299c15b1065) (w 0x229c075453b918a 0x65c38440eb8d4a 0xda4246453d8e66 0xb84527436f86de)) (q (w 0x156e00b88148a9b 0x120a0f1c1e703c5 0x1cd20f3c257002e 0x13540094563859e) (w 0x15ae166859c8027 0x11f423d847f0731 0xc861e683208733 0xc8223ec3eb0e75)))) (q (q (q (w 0x4e1cc801310be 0xc86351882708f9 0x10542b682cb01d5 0x3ae3a285a10026) (w 0xe6638081970e55 0xe6423ec43b122d 0x1e421ccc4a50a7a 0x1e043978705135e)) (q (w 0x1a8c40787410732 0x11543cd43998d4a 0xe644a085710476 0x4c07580730e72) (w 0x1b7a1ccc3bf0b42 0x219c119807b04a6 0x1ccc0b181fb059e 0x58e02180770392))) (q (q (w 0x1156077809b1185 0x10ec24788c907ae 0x129434c873f02c6 0x1d0c18a88050392) (w 0x209c339874107da 0x1a8c35688210642 0xe6439c856d0d4a 0x3ac03984570b42)) (q (w 0x1cec009847b077e 0x22d2009c5a508f6 0x115c1f58307122a 0x4c35188270aa2) (w 0x1d142b6847b0e76 0x58e190856c81d7 0xf341e5816d001d 0x5b6167847b02f2))))))) (q (q (q (q (q (q (w 0x4c041816300e5 0x58e1df845708f6 0x20443384a710b5 0x1d041f681f500fe) (w 0x1c8c0b1873b0e1e 0x15b435188270392 0x4c041847b00e6 0x1c8a0b1c3bf08ae)) (q (w 0x20a2190c0130106 0x8dc371403b8076 0x4fc00a42378476 0x19543df82ad0ba2) (w 0xdac369833b0dd2 0x18640e480ef00f6 0x1ab433986ab0b8e 0x1841f5831510d6))) (q (q (w 0xfb403b86a5100a 0x562b686a3104e 0x195c45881431289 0x543d385f110ce) (w 0x1dc2b182370076 0xfac1f6831503de 0x1cfc39d87410df2 0x884167816d0642)) (q (w 0x1a8c30c882702c6 0x72422b856d0d4a 0x11ec1df80eb00e6 0x4e4a480130106) (w 0x1d1c0fa843b0955 0x1a9439f87230e1e 0x115200ac7390ada 0xfb4246848f0712)))) (q (q (q (w 0x19cc46483d707d6 0x1ab44108805104e 0xee21d86a50d46 0x4e3e585a50025) (w 0x1864eb87cd0d31 0x117403f87ef0f4d 0xc1c1f5899708c2 0x1a94351882700c2)) (q (w 0x1d1438781f50ada 0xb3c0ee873f0e46 0x4c52182eb0aa6 0x118431640618392) (w 0x4c2a3859c81d7 0x74400a413f8596 0x4fc1df85a10a8e 0x289c38740158026))) (q (q (w 0x219c514413f8e86 0x196c1b680eb0bc6 0x81c35c81f903ee 0x129421d84c71492) (w 0x74438e87950f1e 0x1cc3b180830a8e 0x18400a87830f16 0x72400983bf0b42)) (q (w 0xdf200ac3c50e76 0xdc45a84cb09b2 0xefc28a85530066 0x5428a8a4303ba) (w 0x561e28013077e 0x214a030c1ed0f41 0x22428d407385ee 0x1d142d080e48107))))) (q (q (q (q (w 0xe41ad838e81cb 0x3ae00980150ad6 0x54075854f0181 0x8bc54c40c181ca) (w 0x50e09c817481d7 0x157419384ff13ae 0x58e2a484d509ae 0x1a8c3d982250e1d)) (q (w 0x5b60d3879b0ae2 0xc040b3806711d5 0x1b4c31182250476 0x10ec0fa86210956) (w 0x1cfc3a3870f0e46 0x132c193815b02da 0x1ce439d8163128e 0xadc1e58a31020a))) (q (q (w 0x4c46f85490072 0x168406080e5002a 0x7d433a4163877e 0x1d04387816d8e46) (w 0x16720b1c0c102c6 0x3940b18a790a72 0x812009c013002a 0x58e00980e50182)) (q (w 0x6e434d817f0995 0x3aa0bac35b0fbe 0x5744ed83cd156a 0xd6c2a780350a06) (w 0x1b8c446822681d7 0x2a0c3a3415d8476 0x5742b886a5101e 0x15842af88f90652)))) (q (q (q (w 0x299c0dd80eb0a0a 0xf2c0b18175079a 0x1684009854f06b6 0x30407283bf002a) (w 0x26b2009c3c50e8a 0xba4193401582ce 0x16a42d280128183 0x3962d187468027)) (q (w 0x3ae374824f0da5 0x5764548847122d 0x27ac03881c30055 0x294405541638432) (w 0x5d603882610816 0x69e02080d50f71 0x27cc407849f0dd5 0x5940c441b99046))) (q (q (w 0x4c24341bb829e 0x74608881c9890a 0x10f2093c1a3024d 0xbf41f341f989b6) (w 0x2574037858b1072 0x8c409380aa840b 0x28842be8181030e 0x2ae12d806f0816)) (q (w 0x1dec3c284290ec9 0x10bc08d41278cce 0xd9c0668a568237 0x105c0c0c5830b0e) (w 0x1994350842d0832 0x138440141878d72 0x8962d8873e840f 0x22408f806b0141)))))) (q (q (q (q (q (w 0x89e210891e823f 0x8be3a384330e71 0x8ae48f86d10455 0xa1411bc4210e45) (w 0x42c4d342ad856e 0x1612165c289050a 0xd0439942cf8a0a 0x251c38780b706c6)) (q (w 0x196c40783eb060e 0x117c41686c50d86 0x1d2439d873f046e 0xba62d884d30b56) (w 0xbae32d86c5030d 0x1c3c3a4873d0626 0x7fc04c82250e8e 0xe6c2d585b10ed2))) (q (q (w 0x1ff40c3430185d2 0xbdc4e1864b0c9e 0x1ce439e83390e6e 0x1d1c369870f0e92) (w 0x16ac2d8876903fe 0x1cfc18082e90736 0x21943a341878b62 0xc061e2818685d3)) (q (w 0xc1c18f863b0e6d 0x1ff447b85e2862b 0x1ae4359852b06da 0x127c52488b90a5a) (w 0x116c18a89470e86 0x1c3c37487390e7a 0x49c269828f0da6 0xc043a387490b62)))) (q (q (q (w 0x16ac0c3c187044a 0x1d1a18ac5a50603 0x3449a43218bd6 0xcee21688708653) (w 0xc542d587470e7e 0x15641a243158b62 0x104426743418992 0x8b448d815b060e)) (q (w 0x213436286250cb6 0x1cec391845f00fa 0x110400d86d30e92 0xba4269825f0b4a) (w 0x16c418a85ab0e7e 0xba619d8746845b 0x8b4174839b024d 0x1c3c2d885ab0e7e))) (q (q (w 0x8b42058864845b 0x1cfc18a84d31006 0x8b62d587470b62 0x8b41fc83c5024d) (w 0x134c18a88030b56 0x11c1db422d8b62 0x36c09340478cc2 0x16c411682550b56)) (q (w 0x22d40b8893481b7 0x36c1ff83390796 0x134c41f85b1024e 0x1d1a06dc22d0b56) (w 0x1cf4093c73f085a 0x36c1df85ab0b62 0x1c3c175865e81b7 0x1da4116c7470da6))))) (q (q (q (q (w 0x1d2439f873d0e76 0x1dc4e4873c85d3 0x1ff42cb82b70c1a 0xbae338866d0cb6) (w 0x105c20c89210301 0xc5633286b90d8a 0x27411a89d90a45 0x220c4e4807700f2)) (q (w 0xc54305863d0cb6 0xbac1d7848f0236 0x1d2439b873d0022 0x1da43a386d30dd2) (w 0x190c1fc83bf05d2 0xa442d285ab1416 0x1cec0ff85b101b6 0x16c439f829107f2))) (q (q (w 0x8b4438401183f2 0xfe4008873b03fe 0x1d242d582911416 0x117c3a440118b4a) (w 0x1694008809d8e76 0x16c439f829107f2 0x196c1cd8a808023 0x1d24189822d0e7a)) (q (w 0x8841f481ff0e7e 0x183409a80468237 0xadc10b88d30c3a 0x203c2c3882d051a) (w 0x11e33687fd0cde 0x295a116ca530071 0x161c49082e98a22 0x1ae436282eb8b06)))) (q (q (w 0x11c2478397039e 0x1b4c38787490e72 0x4408d874703fe 0x16c406d85a50b56) (w 0x2442023c5b10e7e 0x251c29b891312e2 0x1cdc45187388237 0xce455e8947060e)) (w 0x134c06d8011008e 0x39f 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,3763473600595984924690),(8,1121523315103957173),(9,2089179),(10,140203236073635),(15,1144037462735388731),(17,224855228514332),(23,1342132618984276011),(24,752167665607172152),(29,113945870621598073844572206),(31,52178243255081260601996605983754985491),(35,75264155495534567378108503),(36,116558635663509),(37,106663500800151),(38,14966522007),(43,1711436583582261277),(45,93091900048575592447320089),(47,1540282755446284355),(48,544989434740138037),(51,873797844385079445),(52,959373385405841557),(57,66526158331924),(58,9298212978621948969053),(65,855784546662342809),(66,873787398823288983),(67,873798943896707223),(71,968380584794800279),(74,1144051209248342203),(75,616558824954601489610138919048),(78,139652338819167),(79,29017651170518961221894172),(85,75263897371723026096529561),(87,27505866598602031528951835),(91,1711496516295360637),(94,1121522766086627540),(96,963883583579685063),(97,1040444774828761246),(101,8458710629300250970653815149707285),(103,7017946483096804039786753329315858),(104,2877899259225504415765),(109,136904701288541),(111,101167217778845),(112,1058448727910678691),(113,1067465274222354596),(114,17114603644),(115,1044962120968954014),(117,92369178271801),(121,210015244001311),(122,12544168813477774123045),(124,13624737989),(141,8671014676763182858386),(142,3501636242490319922691048324254520553920438300),(143,55617340025842873998188680),(144,1720444884026253351),(147,138553498247259),(148,1040445327000658083),(152,103366958029716177233043481),(153,51512250320768887432064321741725777961),(157,107603031922717144818294820),(159,1878129699688603707),(161,819750801170038951),(162,737366),(165,14295515282),(166,8301940156211544694937),(172,4686036005155095937084),(174,56221766037640847205056604),(175,1612358492499599401),(177,71636714043979869497786549),(182,102262702399543),(183,12214247475),(185,1040435979876753583),(186,9187437914944326279304),(188,8228211731660604350630),(191,102266125508775),(192,114852564963780600281858075),(194,1049443179064270998),(195,628949711471127898068488724648),(198,8560118012050081652872),(201,4464494909192990515237),(202,6369414459848786694579663816376346),(203,227055728287797),(206,7158165462447820128407),(209,7969853728537095381128),(211,22972025817643301749407765),(213,66527702081572),(214,1612358492768493638),(216,130857655820461),(218,76776087713466073731285052),(219,11476992165),(220,229256563875893),(221,70124486763725866201800840),(223,4686036004055584063548),(227,195719647174733),(228,1008928926440472734),(229,127558852403371),(230,103371644043195086847918174),(231,940909694012384543488900579415),(232,1008928926440472727),(239,138552223965364),(241,8781505963632006348969),(242,351307712057147422),(243,8560194574343392796825),(248,28253265955),(252,136904701305001),(258,76473745542068633647620249),(259,136903694655657),(261,83566709366837),(264,1720444882751307807),(265,8633932013241286017178),(274,2039904),(275,93701122785810777024946214),(276,11437233557519181594646),(277,767587508751158529750236323878),(278,1040442026519478430),(279,138552692940891),(283,139650460467263),(287,227061634859106),(288,210569899245653),(290,106663836426386),(291,100063678767129),(292,9372008968161947238558),(309,1744982),(313,99517682000020),(314,109958075703367),(315,777464126407284140666438107162),(316,846777347407683748),(317,100065759666233),(318,127558852796623),(319,1711496516294647893),(320,1720503715952058462),(327,1121523864993964185),(328,136904701575352),(333,1711436583582212125),(334,2804179850670448672796),(338,139101912670395),(339,14093884488297558581335),(342,1144017671660322879),(343,1044962120968724638),(344,1135035757078478904),(346,9408893422719886155930),(348,136902687924377),(357,9372022453122037629098),(359,208923115102268),(361,1121523864993865881),(368,15906611389),(370,119860593516741),(372,4612176944325768675356),(373,63478344985927296229721284363619303452),(376,136351656124469),(378,1531292598487588937),(384,76775977064525734320971944),(385,100066833408057),(386,1761493),(388,1761370),(389,1053964920901877919),(390,1540300897388191817),(391,115759333264102050484641877),(395,1711554783766814749),(400,138553095626845),(401,1071983719337189542),(404,8560329699376321839267),(407,69825901289551),(408,812117682868901088191500763144),(409,11585118262331840045098),(410,8560302670631597842585),(411,195728774242372),(416,8560329700475900838024),(425,12987079838376689066064),(432,32644797429120939409686569),(438,15533946492997753020471),(439,1585320401457225797),(448,15704498285),(450,136903694819512),(451,136902688047257),(453,210015244394575),(454,14094370921041806483550),(461,136903896236219),(465,1058472919582498986),(468,1787965339641208866),(470,58488567355925535639224927048329166878),(472,58487999441024156863161994154395009049),(473,16913350765),(476,3615976216345591562265),(483,1761442),(484,65288746528717261354745992),(487,119861130461347),(494,7932928714643200041113),(504,38386973864500974376697878),(506,1135037410910306460),(507,8523395679932774949014),(519,1860088912900251742),(533,1071983718196240559),(543,1715931938080702502),(544,1121513418693976233),(547,229255355883570),(551,123709890928812),(553,139103053717676),(561,136903627448473),(565,1720444883556851791),(567,1400721750908461150),(569,92365889396775),(571,1116991671687782437),(574,14020363264514386042965),(576,140202699579566),(577,8560118013149727498376),(586,1139540462862434485),(597,1878069770264944690),(611,1135043461243666541),(627,1860126296564482142),(629,117661368910023),(631,15237361913145902481426),(632,1603350193397997645),(636,1121514518205628585),(637,76171071248199321952534684),(644,1724996317242130526),(650,136904634491092),(654,139104127639708),(655,2988723862498156331038),(656,16980484252),(665,196823789396038),(669,108207125960685133325140041),(673,16040911006),(678,1067474619869798548),(685,4706088545755149215797724698714265),(689,1148518522038804630),(692,28253634610),(700,119861129764959),(712,229256563843149),(716,1917027),(730,213859441066002),(731,7748766872050261587590893558546460),(732,216058464321554),(733,26374594578),(734,218257487577106),(735,220457182003228),(736,1720477324451766382),(740,544987237797265430),(741,1715923141249425482),(742,1544788004811014176),(743,213307940339721),(745,27203708975719462916685852),(747,217708402933788),(748,220457316237342),(749,222656205258780),(750,3383643),(751,213860246470686),(752,3416427),(753,217708537167902),(754,3416379),(755,3416411),(756,129208187412646),(759,4612149942521025634345),(760,23576045938027306682605586),(762,14351828114618972332050),(763,3219739),(765,186922681573396),(766,66526762426390),(767,7600900822769125843102),(769,14316384837781590286364),(771,23576045938032805247467550),(774,1121500773102297238),(778,1711436584051974189),(780,3416373),(781,3449141),(782,1121500773102297254),(783,1720444883154198590),(786,3449143),(787,3383611),(788,3219787),(789,1603350194001715241),(792,208915598680141),(795,3252551),(796,2804103275731411501080),(799,3481929),(800,3187019),(802,13208440770560141221967),(806,66526628192329),(807,3449173),(808,66527702040644),(813,3449175),(816,828761848514101396),(817,1148549312391266462),(821,2877975834164675854366),(825,3514721),(829,3449189),(835,27984830499),(836,563010433741979690),(838,1531277205727518793),(839,3187055),(840,1062978717293699247),(841,4095654622004349616158),(842,1540287703248609302),(844,27985199154),(848,1720444882952609847),(851,563016481123303480),(852,195720318378052),(855,74960116246193741512245396),(858,563016481123041336),(859,103371053621283938575827002),(862,208915598319661),(867,1148521271623344298),(869,4686036005156035461182),(881,98967321780281),(886,22971509232241996432949276),(888,1878102211830980715),(890,103371644043211582743494740),(893,1884259),(902,8264825944947636494359),(941,8265123247402617921620),(952,103371643980144688172294198),(956,139653010858079),(958,8634085102639039438944),(974,828761848581218452),(975,1044962120431902883),(976,66527030607922),(979,215509513912350),(980,2877989338365145890834),(982,1121527164602867913),(983,2809977),(985,3383607),(987,6161757490262521077810),(989,25692477869176789232009237),(992,2878034374362090684444),(993,138552223965370),(994,1071985916615409820),(995,1139541013624758459),(996,28413151353713248679927833),(999,3615985224644760625177),(1000,186926976696405),(1001,3481959),(1002,117106511978591),(1003,3088741),(1004,140201558532283),(1005,1035896640953155644),(1006,16040845503),(1007,129208120066218),(1008,1071985917487964323),(1010,195720318345252),(1013,1720475121737252923),(1014,1121496924677259414),(1016,38387453335714659312222246),(1017,1148520721666203814),(1018,9187325324954648723604),(1020,572023679639838805),(1021,1711436584387829820),(1022,3383679),(1023,25703686200),(1024,927842140230459543),(1025,1121523865061073065),(1026,3416405),(1027,1040432131384615062),(1028,27918278712),(1029,544986138151518264),(1030,229256563753020),(1031,3416445),(1032,3121529),(1033,563016480049299512),(1034,574473699433001613256558190728),(1035,227057674674255),(1039,25569468472),(1040,3449209),(1041,3416421),(1042,572023680512278584),(1043,3383639),(1046,1720444883154165822),(1047,1148521271623344282),(1048,130857387352233),(1049,196819494158374),(1050,196819964190790),(1051,3121493),(1052,139101912670389),(1053,136351657132089),(1054,1720444883556876367),(1055,1121523865061089461),(1056,11585118262331840045082),(1058,4685936918815998287934),(1061,66526628192324),(1063,69827109306430),(1064,3121273),(1065,66526158290964),(1069,27716763698),(1071,127558852403363),(1072,68727597793372),(1073,196271215050844),(1075,31133049908326391303356434),(1076,208915598762076),(1077,1540287703718486089),(1078,1603340847549161545),(1079,1531274456545533977),(1080,1744986),(1081,213310356422684),(1083,102266662002749),(1086,1144036913717919918),(1087,208915598762044),(1091,1121499673590669476),(1093,1720444884026662999),(1095,1044962120432017571),(1096,1071983718196240547),(1097,66527702040612),(1099,186923151433801),(1100,227055460081686),(1101,14094897809208430526543),(1102,544992186069606473),(1103,945885326617211867331729629209),(1107,15705358435),(1108,1720477324451766366),(1109,3449191),(1114,1794210),(1115,140201558532279),(1117,4686036005156035477596),(1120,1540314091997552710),(1123,1071984270166532259),(1124,1891580569482674205),(1125,138554371817629),(1126,186930399248469),(1127,1058450378587398298),(1128,1040435979809480854),(1129,1040435979876753577),(1130,1071985916682657955),(1133,1058450378654703779),(1135,1148547113099706558),(1137,1724930340168327193),(1138,1711436585126076507),(1139,855787295844130979),(1140,8560262138230790037575),(1143,959370087072440473),(1144,1540300897656692806),(1145,208915598368813),(1146,1720444883153936415),(1147,1720444883153903647),(1149,1711436584387518493),(1150,1067481766225600674),(1151,15906726044),(1155,1071983719337287846),(1159,130857387499718),(1160,130857655943324),(1161,1071985916481134748),(1163,1711470125062791260),(1164,819747501359702073),(1165,12617996332615760011289),(1166,8560293671679284551816),(1169,126458065084500),(1170,186923151433805),(1171,186923486978125),(1172,4685914397519326462002),(1174,229254751543349),(1175,70126220762172394527023240),(1176,63477776521376308217160503456598032408),(1177,38386272807148185243189276),(1178,8560329699376322068646),(1179,11437553315291949621270),(1180,12544222869319833788441),(1183,1720444882952609823),(1185,119855291048031),(1187,129208187412678),(1188,1794132),(1189,136343267483689),(1190,831994841859101120185189605401),(1191,1603350193733214249),(1192,11363577187812761837597),(1193,6198790603742216781847),(1197,1603340846676647972),(1199,1540300898059345942),(1200,129208120172745),(1201,3136257265096450080786),(1202,12986944727638753140767),(1204,67707815720607179921850504),(1207,196271215050812),(1209,1878052727767515162),(1210,986394983572717723),(1211,1745058),(1212,26106159122),(1214,2039932),(1215,67707815720608279433494664),(1216,6863008520379243937848),(1217,1062978720179380399),(1218,68727597793340),(1220,851249057170817080),(1221,8120975410),(1222,66527634587698),(1223,68727597662268),(1226,104466222637083),(1229,115463853326510728799469599),(1230,1751970081485447198),(1231,12618009845614806229017),(1233,1121523315305283753),(1235,1144045709810909342),(1236,8707921675158453280930),(1237,13208364209366475989071),(1240,1531292598890307604),(1241,1711436583985127484),(1242,1040435979809628329),(1243,208922041360492),(1244,8486331036854419472534),(1245,1148548761762881719),(1248,129758144454863),(1250,1540284404982276118),(1251,1720444882751512638),(1252,1540300897656692758),(1255,1711436583984922653),(1256,104465886920727),(1257,1540284404982276166),(1258,12618036870511374032969),(1264,1720444884026613847),(1265,130305551278274),(1266,136901614280841),(1267,1062978718233223331),(1268,112162871140533),(1269,918837140670292132),(1270,1711436585126027349),(1271,1711436585126027341),(1273,195721459228708),(1275,66527030706212),(1276,12986944728738600050713),(1277,1720444883556614191),(1278,855786744746107034),(1280,14094852773211955453983),(1281,94569275646117),(1282,7010591510957923827877),(1283,101167216959525),(1286,1720571878760570927),(1287,855785096552456355),(1289,959370086870974617),(1290,103912238424172),(1291,1071986469458370723),(1294,1711436585125765173),(1296,959366237774971033),(1297,1720444883556900943),(1298,968374537346662553),(1301,8560329686730864517286),(1306,1022576859755666034014611529758),(1307,102815747006615),(1308,97318457401512),(1312,8744770122915042230432),(1314,963877533245440151),(1317,1135028614817333413),(1318,4686017980310755983416),(1325,16040943774),(1326,115457101723629448165965854),(1328,959370086870974621),(1330,1139510223138218132),(1331,1071985917487956135),(1332,1040432681274646678),(1333,8781713156155114905769),(1334,8781695141206379913374),(1335,1878069771338784859),(1338,113262516986039),(1339,7010591510957521100953),(1346,206720401080441),(1353,228706942173246),(1358,1053968770869780564),(1359,846776247090618516),(1360,139651869827258),(1364,918837140468826260),(1369,824258248618221716),(1373,113262516879511),(1374,208922913775708)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2451806,get4 s2451806 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2451806 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x259424780d107ad 0x222c41681d50e72 0x193c3fe86731136 0x73c35c86b30d76) (w 0x44023873f0132 0x16943a485b101b6 0x2332023c5ab0e8e 0x1cec06d829107fa)) (q (w 0x23241754047808e 0x1ff433786b901a3 0x11c32588050c9e 0x36c2d5874703fe) (w 0x16c439f85a50e92 0x1cfa008c0110e72 0x16942d88011013a 0x250c3a44047878a))) (q (q (w 0x1694008873f008e 0x89c39140118b62 0x22a40ad86c50c4a 0x2af438785370996) (w 0x103c35940478b1e 0x16c439f8943008e 0x954269823b01b6 0x163c0c383bf0022)) (q (w 0x4412f82550afe 0x163c0a58186808f 0x4412a825f0afe 0xa2c15080c4813b) (w 0x52e09c82d711ce 0x149c165828d02b1 0x52c01a83270992 0xef43bc89350272)))) (q (q (q (w 0x27442f800d0b1e 0x11c1df85b10786 0x97c2bf858f030e 0x134c06d801104aa) (w 0x163c1de8186808f 0x4412f82550afe 0xd4c474891a813b 0x196c33986d30e76)) (q (w 0x25da0a5c6b90d76 0xadc293815991aa 0x165c2c988a90e86 0x1c408d8742839f) (w 0xd0418d8245043a 0x279426983c30996 0x8aa08dc4070022 0x132c0ad811b046e))) (q (q (w 0x1b1431287430a6e 0x161c434828d039e 0x8ec06d84d30296 0x11c20389e504c2) (w 0x89412f857f030e 0x163c0088255013a 0x1f5400882550e1e 0x9542c78187044a)) (q (w 0x11e2bf801104be 0x11e02385a50e91 0x1a62020c0410955 0x104031820312f2) (w 0xdc443985bf0bda 0x160c1ea81b301aa 0x10640788051366 0x27ca031c0130e79))))) (q (q (q (q (w 0xc0204ec5730fae 0x164a06dc01104aa 0x32e1eb82f30196 0x46e3b3843b0f31) (w 0x15f20a5c3fb07ed 0x97c008418789c2 0xeec27183448023 0x14bc1ca84c4839f)) (q (w 0xdbc1ea4203907a 0x91612a8218844f 0x2992148c03705ad 0x165a175c45307c6) (w 0xf62180c59303aa 0x1d2216cc5b905b2 0x5c0e7431380c6 0xc041d641cf881a))) (q (q (w 0x1ca40fa8714862b 0xcee18e890e8673 0xd060b584d70bd1 0x126a1a9c81f136d) (w 0xbec19f43638206 0x172c47242fb8636 0x6841444367885a 0x43c0bb861c86d7)) (q (w 0xdbe12a89b90066 0xdf64f688371361 0x1cfa1c4c45b1175 0x21bc369438f88b6) (w 0xe5e0f683b8872b 0x1be438787c90da5 0x42c16b43998e76 0xd7a144c289050a)))) (q (q (q (w 0xb5e27f850306f6 0x14021bdc54b120d 0x1c8a1d7c4ff0742 0xd414843b7858e) (w 0x41408182388523 0xee612b8a768207 0xf0e22f807707e1 0x1f3a1d3c3a70391)) (q (w 0x1c9c3ac8713153a 0xf361df85148797 0xe8a1ecc3bd0e71 0x3060ec842b0182) (w 0x1d1c39c847d0e7d 0xe8e10586f883b3 0x1ce21f1c54f0cc5 0x97c3ce4395872a))) (q (q (w 0xfde008851487e3 0x1acc3a1849f047d 0x2542d88747016e 0x2562d583f70026) (w 0x2de20582631345 0x1c3a04ac3bf0129 0x25bc25b423f8746 0x81e1fc820684c7)) (q (w 0xe8e3bf877d0f0d 0x25a21c2c4070709 0x223c1e343f780de 0x39e08980e687f7) (w 0x792155c2ab0431 0x5f44cd815f0406 0x182431186830d86 0x10b41c4416182c2)))))) (q (q (q (q (q (w 0x796205857c82fb 0x25a101c06f1565 0x123a04bc01d077a 0xc02069c0d301b2) (w 0xee351803b0ffa 0x1c3a08dc11b0f0d 0x90e36986e90486 0xfb4435807d0da9)) (q (w 0xf220e6c1cd0ee2 0x240494389802e 0x2600480c48127 0x3a005c00b0189) (w 0x2ec007404f809e 0x2ee2a484fc801f 0x732062c01101b5 0x254408e40db87d2))) (q (q (w 0x201402089b0823b 0x73623289f88083 0xf2623280f3091d 0x160a207c5910b6d) (w 0x203c221880b06e2 0x52a208c5710d4a 0x61a045c4790116 0x17344ea414b84b2)) (q (w 0x24a210c42d08b2 0x43c522442b821e 0x43e12a82310fda 0x1612217c3010cd5) (w 0x3544d8443d8402 0x204414d4453853a 0x28ac11844558ada 0x20f429789aa88bb)))) (q (q (q (w 0x12c084800a88c3 0x12c08480088097 0x11962388a008097 0xf1a046c08d14d1) (w 0x95c04644798f3e 0x11ee2198040811b 0x2af223ec4330c99 0xa344ca447f885a)) (q (w 0x21cc13785f4890b 0x1a6420c80ef0086 0x179c1f680d3091e 0x209c33985870366) (w 0x1a9435186ad101e 0x582069c459085a 0x7b4077c1490d32 0x129612988ee890f))) (q (q (w 0x12fe26181d3097d 0xb8c0338087014d 0xeec2068335068e 0xfb2043c0170376) (w 0x2342053c46900f6 0x4a453a8039146e 0x260c4bb89e70342 0x6ee0f08aba8253)) (q (w 0x1592171c42d0c29 0xfa0e5c1cb1472 0xc4a000c0650002 0x1aa201fc45908be) (w 0x5d41fb406585ee 0x27220bac2610816 0xc94061431380fa 0x30e1e384c90996))))) (q (q (q (q (w 0x1ea2192c25b03c9 0xa1203dc07b00f2 0x774265433594ea 0x77614282cb0512) (w 0xcd2165c5790b25 0xe841af43f783be 0xdaa22cc4ff0a02 0x11a64bb81a10f8a)) (q (w 0x68422c83af07ed 0x13fa1fbc3c112ee 0x218c27841cb8396 0x3422c44c38a22) (w 0x5cc400823288b3 0x128c0fd885a82e7 0x133e1e080688997 0x762278c4371025))) (q (q (w 0x15fc0ff82670b62 0xb405a41d9901e 0x1cf41df81d8805b 0x1cfc40782930ff6) (w 0x9f407341d98b62 0x2104016802e81cf 0x1a6405a80f70666 0x28742f281ef00b2)) (q (w 0x654219880f0536 0x17e42f686130002 0x1af434385bf0bb6 0x28741b985e503de) (w 0x203c149858701ae 0x13a430c8293041e 0x7bc4078a1d0702 0x14c4bc86028003)))) (q (q (q (w 0x28741b986990002 0x83c407858701ae 0x630c81ef0526 0x284052840d0039) (w 0x7bc2568698805b 0x64078a1d0002 0x5d2017c15b0bd1 0x53c4bb4053803a)) (q (w 0x110c49240a19442 0x239428280ba816b 0x203c2f384170692 0x26d41288a2a81af) (w 0x784060419582d6 0x13ba060caa105aa 0x205c2cb83010446 0x209c1f6807f0ffa))) (q (q (w 0x18a4283835080ff 0x7dc1d441e185b6 0x7de12b83dc83df 0x83e26e831f08f1) (w 0x266a111c54314d9 0x2324498427d8672 0xb4404942938602 0x8c2049c7ed0c3a)) (q (w 0x1162168c2350856 0x1e3a16ac9e706f2 0xfc39d433393e6 0x70c07143398e7e) (w 0x105c350818081c7 0x199435c86c50832 0x1b0c4cf82928303 0x15a416086590cde))))))) (q (q (q (q (q (q (w 0x7b424e89290d32 0x271432d81808527 0xa4c37c42c180fa 0x21ca149c42d0e82) (w 0x1e521b9c50f0a1a 0x10241f3437990fe 0x1b603680e88753 0x1e9a0b3c1670651)) (q (w 0xbac4bb43298c52 0x816203820485d7 0x25da194c32906a1 0xdbc52243518342) (w 0x21405143dd80d2 0xcc0e440a38246 0x144c0b0442b806e 0x8f410483610c32))) (q (q (w 0x21a0b0c14903da 0x41c054408789c6 0x41e48e81d10392 0x62e0c481bd0315) (w 0x6f608081090151 0x82618e83b50689 0xc763a7853b0efd 0xf9a1b0c0dd0095)) (q (w 0x75c0a14479867a 0xe2e1c5851e8287 0x1fb430e82b70785 0xb440c5818902ae) (w 0x6720abc25907d2 0x7e428a410f821e 0x3860b280e08313 0x201436280cb07a9)))) (q (q (q (w 0xe62065c6590cb6 0x7fc39f843b0672 0x1c3c160873a8317 0x10ec40183fd0da6) (w 0x1cf422d82b909ca 0x67637c873f0e92 0x67428a80c50df1 0xe5c387419d87a2)) (q (w 0x118c12cc43b0da6 0x1cfc0ce8741093a 0xae40c5420f841e 0x1a0cec20f033a) (w 0xdf435c805903e2 0xe0455e83670df2 0x32c4788307128e 0x1cec0ae839b0e7a))) (q (q (w 0x1d241e8843b018a 0xcb439f83390972 0xe040be400789b2 0x251c39e852700b3) (w 0x1c18f83c50f5a 0x1e26c873f0e92 0x1ba40f6823d01dd 0x32e24e82990e1e)) (q (w 0x26cc35c816f0ad1 0x1d0424e86f90196 0xf4428a873d051e 0x1be2077c4df0e92) (w 0x57624e873f04b2 0xf5c1b6805d0bad 0x6042f7864f016a 0x7fc38786d30dd2))))) (q (q (q (q (w 0x116c21d849d02ba 0x1d241e885150e7a 0x1cfc0ce800701de 0x1fd2077c0070e82) (w 0xab414381990092 0x1be42cb838d056e 0x3bc22d818b0a12 0x26cc146843b157a)) (q (w 0x145439e873f0e92 0xe1a024c3d1000e 0x1d0406586f904c2 0x1cf44d980490e92) (w 0x67400383d10a2a 0x3241c584908093 0x17dc02280b30042 0x3dc24e87a70ad2))) (q (q (w 0x105c20c87410726 0x19cc2c985970602 0x1acc35d87fd0bba 0x10ec39180490d72) (w 0x145439e845b065a 0x1cfc003874907a2 0x1cec18787408043 0x116c07780210fd6)) (q (w 0xf4400385150e7a 0x902003c73f0e92 0x31443b40218876 0xf442c385150736) (w 0x3b40d98314808b 0x106424785830b0e 0x193c2ee866f0d72 0x1cdc44b864b100a)))) (q (q (q (w 0x843a4843b08b6 0x474169820a8093 0x31443b801f0df2 0x1c8c28a870f09a6) (w 0x1acc31386b90c36 0xce42e0843b008a 0xe6c11b80210b2e 0xf4400380490e7a)) (q (w 0x912003c73f0e92 0x11614680218fa2 0x106407b83930cd5 0x19aa024c301082e) (w 0xc04511841901ee 0x116c3fe85dd0b2e 0x165c02485928167 0x18e2024c7fd0bba))) (q (q (w 0x10424786c301e6 0x96c1c3873705ea 0x1c49c839511f6 0x6cc336864b08b6) (w 0x1acc2c183d10b0e 0x10639f843b0e92 0xa3402080210df1 0x12432586b30b0e)) (q (w 0x116c00382210876 0x245a010c73f0e92 0x192c3598587008a 0x106003873f0876) (w 0xb7c51a84a70b71 0x9c43d3885b09da 0x105c20c83930162 0x165c2c9830111ea)))))) (q (q (q (q (q (w 0x99c02087fd0bba 0x1d2421d845b0042 0x62400f40218e7e 0x14541cd80c50e46) (w 0x1c1e880210e7a 0x860fb83c6800f 0x1e2d885a5000d 0x10609180890151)) (q (w 0x11636186f10e85 0x1162054c0070e71 0x2c60d088db03be 0x7fc22d829304d5) (w 0x52c38787490e7e 0x1c39c85b10b4a 0x316003873910e2 0xa6411e849d090d))) (q (q (w 0x1d043a486e902c2 0x32e00389488193 0xeb2076c00707b1 0x19c4171858702be) (w 0x196c078880f0fa6 0x108442286590cba 0x116c076873b13aa 0x1d24065873d0642)) (q (w 0x1d042d8873f0afe 0x169406286e90e6e 0x764362842e818b 0xcbc32c865b0232) (w 0x27542108293108a 0x1cdc3a0873f03fe 0x1cec19c840b0da6 0x1c39c80c507f2)))) (q (q (q (w 0x3162d287490b62 0x31606280cb0e79 0x7640a586c31151 0x1d240ff8267003e) (w 0x8a425e891a8197 0x1f603e86230cb2 0x203c47d86310c05 0x164c47b85df00fa)) (q (w 0x1c3c01f883d0602 0x1b4c47182b90da6 0x324387803f0572 0x1cfc1c2823b0e1e) (w 0x3142d287410e92 0x1f62d880070e72 0xc840e680b30cd9 0x165c33583bf0e7a))) (q (q (w 0xfc3a0883d0602 0x18c41d840b38442 0x253c02d815f0c8a 0x186c455880f0ce6) (w 0x1b1436186c90cf6 0x1b4c24e81490166 0x1f40a5825b0dd2 0xcb439f803f0196)) (q (w 0x8ec3a08749080e 0x16c406285a5070a 0x9ac00387390afe 0xa0201fc0070e72) (w 0x1ff41e4407d871a 0x2ce35686730d46 0x3161a58431082d 0x32618f84d507f5))))) (q (q (q (q (w 0x32e18589fd0471 0x19c435c86c501a1 0x20cc25f860681a3 0x4441b140ed893a) (w 0x3c629b856481df 0x1a8c40b84110f81 0x43406540f38ae2 0xb242a283a703a2)) (q (w 0x3de1b082848197 0x44624e8461081d 0x2a4a08cc43b131d 0xe442e9411d8002) (w 0x13cc27a84a906ca 0x5761b0828a8297 0x173c198415f866a 0x3fc1f641618bbe))) (q (q (w 0x43415a40fb81f6 0x1de403b85fc81ff 0x220b7c23504d6 0x233c086817d81ba) (w 0x6440a5418991b6 0x26ec0cf84808297 0xf42dc418b8d8e 0x64615f89fa807b)) (q (w 0x2a7a0cec7b706f5 0x14d441a41cd80de 0x12bc42941d1897e 0x7c60b883c683b3) (w 0x13fc14483a10669 0x1d1a0fbc6910a02 0x10a439f420b8152 0x8f62d5820a841f)))) (q (q (q (w 0x8f428281290701 0x9061de823c8253 0x12212cc8e50e7d 0xce439f8049885a) (w 0x1acc11082670482 0x1d242d8812904b2 0x57c30641298e7a 0x8f41a883af14ea)) (q (w 0x58e4f4816284b7 0x8f412a825b0a32 0xce41c6897684b7 0x1ff41de823d0e92) (w 0x1cf428282590d66 0x96c1fb823d0b62 0xe8a12dc57f047a 0x1acc3fe85930092))) (q (q (w 0xe043a4822104b2 0x96c1de873d0672 0x16c4094823d04ce 0x574473404992fa) (w 0x169402441298272 0x2c61fa80b08093 0x12611e83bf0091 0x1d1a0aec3e3134d)) (q (w 0x100c24d425b859e 0x101c26f833e8513 0x10b4023832b063a 0xdd41448339082e) (w 0xb544f3834906ee 0x22ac40785e704b6 0x1d242ca86c50d86 0x57401a8105059a)))))))) (q (q (q (q (q (q (q (w 0xa8423485270fba 0xd441b5828d13d2 0xadc0248977077a 0x1cf42d587470782) (w 0xfc37c4105877e 0x68417082d4807f 0xa442aa82d684b7 0x68400680490b4e)) (q (w 0x1d22144c977077e 0x16940da41bf837e 0xa341de82b70512 0x25dc1b587c70a0a) (w 0x11642d581de836b 0x25dc0d0836b036a 0xa42082c3bf020a 0x1240ae82d70b4a))) (q (q (w 0xa0c1df83c10216 0x42e0ac8105820a 0x233c46d80dd0161 0xdfc1ba89e68163) (w 0x16b424d80b113d2 0x40412d81890806 0xefc46d80dd0012 0x4060828977119e)) (q (w 0xf9c10a85570af9 0xd4172825b0216 0x279c46d80dd0012 0x4144bb88cf077e) (w 0x133406d873a82b3 0xc9c1f8821b1406 0x102c1ef857b0aee 0x199432d8159080e)))) (q (q (q (w 0x1244f38349083a 0x2401a80ad0782 0xefc39e88cf01ba 0xa7c08083bd0672) (w 0x23fc082897711b6 0x25dc46d88cf01ba 0x25dc1df80b1020a 0x25cc3614009820a)) (q (w 0x1de44f382cb0692 0x242cf851d0e92 0x233c06e80ad0202 0xefc39e897711b6) (w 0x4140858527077a 0x2b610787388013 0x1d1c00380090e71 0x1c4be40098b56))) (q (q (w 0x15a424f86dc8163 0x196c39e873b133e 0x1c343b5410183da 0x189411481018202) (w 0x96435c823f0df2 0x1c3c3a3873d0702 0xfca082c0090092 0x1cec26683070202)) (q (w 0x1ae432d833909b6 0xe0412c810502b6 0x16ac3a380090e7a 0x124387823d016e) (w 0x1bfc4cf86cc8203 0x1ae432d81010e02 0x2439e838104b2 0x12438785ab0e8e))))) (q (q (q (q (w 0x2404a823d016e 0x4411e83bd0b62 0x16ac02387468023 0x126216873e808f) (w 0x2562d885ab024d 0x1d0c374862b0df1 0x160c35c867b0022 0x11c2d58747012a)) (q (w 0x4611e88710012 0x24008838112f9 0x2560f785d68023 0x16943a4852900b1) (w 0x443a080090e86 0x1cf42d587470e7e 0x1d1c0038739077e 0x1cea004c5b10b56))) (q (q (w 0x7d4099893712a6 0x4600487230e1e 0x741228a4b08f1 0x240ba806f0406) (w 0x166192840b0b62 0x1b0a029c20500a5 0x24c08740b78002 0xf744dc40938fda)) (q (w 0x1ac15541018cc2 0xe1c04b8738820b 0x9842d58747000e 0x1d1c02c80a8812f) (w 0xdbc124861c80b3 0x4141e7851d1352 0x25c1e6805900a6 0x11c2d880090482)))) (q (q (q (w 0x2ac11e405384c2 0x102c37a40598b62 0x1d1c0c3800707fe 0x1cf422d82b904c2) (w 0x8943a48047079a 0x2ae1f88976812f 0x1b1432d85ab012d 0x1cf422d80591152)) (q (w 0x11c1128053079a 0x82a029c0090e92 0xf9a02cc0530b3e 0xcf4477821b1496) (w 0x7942d881750012 0x25e037840b04c2 0x167c04b80ab0039 0x14c02c817500de))) (q (q (w 0x11bc00840538b62 0x90411b83390023 0x16c411d825f04aa 0x1663a48009008e) (w 0x2411b82430021 0x196c06840118e92 0x10b439d873713aa 0x8943a083cd0e7a)) (q (w 0xce4023874903fe 0x55a04bc7470b62 0x4c4188870f0a66 0x8943a086d30e6e) (w 0x169404b401b8036 0x16c419c40978482 0x25e2d580968157 0x16942d883390021)))))) (q (q (q (q (q (w 0x14c22083bd0023 0x20fa029c047012e 0x101c02980d189be 0x42029c23d012e) (w 0xf2a008c0470482 0x110427c86d70eb6 0x16c4004801104be 0x4620a8053008e)) (q (w 0x4439c840701a1 0x14a423987f08023 0x1c3c11b81f50e86 0x11041c2823b04aa) (w 0x1c8c00980bd0e92 0x14c02385b10012 0x1cf40588010817b 0x460238741017a))) (q (q (w 0x16419c80450501 0x1d1c12087490b62 0x11602380530b56 0x105c20c82db015d) (w 0x12343a187db06d2 0x6a409583390e46 0x2410d80710566 0x1acc2ee880d0cde)) (q (w 0x4d4443828d0b12 0x2a412a81010126 0x1cf421685b10482 0xe0402382250026) (w 0x14c2d58747008a 0x36c09f8658808b 0x1c8c054833904d6 0x1d1c12080450012)))) (q (q (q (w 0x11c02980110b56 0x11602387410b62 0x22ac270801b0e75 0x2ac14086c50cb6) (w 0x14c02385a50e92 0x82a008c0450022 0x4402285ab040e 0x9841c380968023)) (q (w 0x1d1c01f80118022 0x2dc3f5401b8b56 0x2439183390df2 0x1d1c1de80110b62) (w 0x6c0fc87490b56 0x16ac3a380070e72 0x1c8c00885b1003e 0x258a003c5a50012))) (q (q (w 0x261ea83d700ba 0x460cf82c503c5 0x8cc11c823b0061 0x6e00385270f2a) (w 0xc6142817d0515 0x94025403f946e 0x1d12022c213034a 0xe742b24047800e)) (q (w 0x3fc29f89ba8097 0x4c01280538016 0x14a012c2c911a2 0x940d2828501ba) (w 0x4c4688213009e 0x11fc3bf40258592 0x203c3e984c10f1a 0x229c2b786a50d56))))) (q (q (q (q (w 0x1e2c21f837880a7 0x26ec29380530f1e 0xa2c146810d0b52 0x229c09c88e70062) (w 0x4c39e802502ee 0x8cc11d823902b6 0x1e32012c0070592 0x15bc023401b8036)) (q (w 0xe0412c86b91042 0x4c39e89bb0036 0x8cc11c816b0476 0x13ea00dc5a90592) (w 0x722018c8cb11fa 0xc2c24080cb0096 0x60c0c285a90036 0x94411c81650062))) (q (q (w 0x6e01282c90466 0x96109804501ed 0x4dc08485450bfd 0x26ec0098129007e) (w 0xb245078257009a 0x1e54344878e8063 0xa341588045800e 0x8ec009803f031e)) (q (w 0x95c02689bb0a4e 0x20ba025c2c9141e 0x1a8a018c04b0062 0x11c2b7826b1132) (w 0x26ec22b8481079e 0x1dc08485ff0a8a 0x1fcc11d803f026e 0xb2400d80250252)))) (q (q (q (w 0x8ec158404b8026 0x1fcc0258287051a 0xb2400d80250252 0x5e423b404d8026) (w 0x26ec33d84810666 0x1142c285270d72 0x1343ca84c70dde 0xfc018818f0252)) (q (w 0xa3400d8013004a 0x1c164804b050e 0x26ec2d4842a8037 0xdc164815f03b6) (w 0x66c1e3801b0026 0xdc164801302be 0x37400540258036 0x75c142828b009e))) (q (q (w 0xcc01282390ac6 0x2e16480130036 0x1d1200dc38104b1 0x2052012c00704f6) (w 0xc62718017081a 0x21da01fc4e30ab5 0x1164c7828d11de 0x9e410c814f099d)) (q (w 0x263c37c86e9051a 0x114369824d049e 0x9da022c23b0e1e 0x9b413782690bca) (w 0x262c35282f905e6 0x12742b6884b0232 0xb741a681d08097 0x9bc34785b50836))))))) (q (q (q (q (q (q (w 0x1f4c265887303fa 0xa5428885e70d32 0x1a9435586a3052e 0x1142b788130d4e) (w 0x163c274804b0e72 0x1c8c39f80130e7a 0xc843a3816d093a 0x105a022c0130e7e)) (q (w 0x4c39e83bd0672 0x239428280bb0692 0x1cf4352880f0bce 0x4c2d4873f0642) (w 0x1143a0856d0e8e 0xa540d340458b52 0xf5c05a84ab05e6 0x2014265884b0232))) (q (q (w 0x11435286a30e72 0x1d1c39183210ada 0x1162d480130e7e 0x34a025c5a90e7d) (w 0xba42c3404d8a22 0x20844078a6f1192 0x13e19c856d0d4a 0x13c2828a17078d)) (q (w 0x1cf413387470642 0x1d1c19088610026 0x16a402285390026 0x35c352404f8096) (w 0xc843a3873d0ada 0x672029c0130096 0xbc415b87d903da 0xce44dd88df0e1e)))) (q (q (q (w 0x11429c805308ae 0x14e003804f0b52 0x127438782f100c1 0x1b8c4094059800e) (w 0x62c240828d0022 0x6aa008c5391376 0x15b44c78201009a 0x164008873b1316)) (q (w 0x7fc0298741093a 0x12c3a38321009e 0x1d14009873d008a 0x104a008c0070b42) (w 0x1c2d94013800e 0x12e0038264808b 0x1aba026c0071295 0x1c41d404f800e))) (q (q (w 0xe41638232800f 0x25fa029c5171382 0xd1401a83071182 0xfe00b84e3007e) (w 0x2240d181bd0229 0xed42498039022e 0x209c339803f0756 0xce42b686a30d5a)) (q (w 0x1cfc010873b020e 0x138c0f380170b5e 0xa9c0298742807f 0x1cf449687fd0e46) (w 0x15b43fc86a50d46 0xfc2048739093a 0x8ec3a4889d0e6e 0xce439f80330dc6))))) (q (q (q (q (w 0x934369808907d2 0x8ca01fc4b9000e 0xd411d803f116e 0x1c12686d30112) (w 0xfc5348740807f 0x8ec12686d30112 0x8b201fc6e3000e 0x1cea029c4dd0906)) (q (w 0x1dc3d7833907da 0x1b8c11a802100b3 0x934369823b000e 0x474391405d8df2) (w 0x1062030c2b7058e 0x1cf41908587090a 0x179c0008723116a 0x41db8747101e))) (q (q (w 0xfc3a3856d0d4a 0x8419c873b0e7e 0x59437c824d0da6 0xe4371800700ba) (w 0x174371800702d2 0x25e45a873c8127 0xd0c17683d5015a 0x201441383eb060e)) (q (w 0x102439c86a50d46 0x15b411d803512fe 0x8439d80170672 0x5941da824d0da6) (w 0x1be4371800700ba 0x1b4c01080590126 0x1b8c00386f9049a 0x21aa01ac6e309c6)))) (q (q (q (w 0x1a8c413873b0672 0x109439e40598ada 0x1c010805880bb 0x1cdc12686d30dc6) (w 0x1cea01ac6f9006a 0x1843a340598042 0xce43a483b9007e 0x23429f85430e76)) (q (w 0x5ac12686d31062 0x1b8c37c80350e82 0x5c0294035800e 0x4072403f82d6) (w 0x1fcc391856d0d4a 0x149c418400182d6 0xadc4694053800e 0x15b435187fd0b2a))) (q (q (w 0x1be4000874900a6 0x8ec00386e3006a 0x1034020803e8003 0x443a4403f802e) (w 0x14e2a0833a8083 0x21a030c4d50411 0xdc40f0408784a6 0x24e1ac873c811b)) (q (w 0x1cf2054c35d0e79 0xd6c39e40ab86aa 0x2c6224873c815f 0x1cf205bc44b0e79) (w 0x107c39e40bb88ea 0x32e211873c817b 0x1cf205fc0bf0e79 0x25d439e40b98172)))))) (q (q (q (q (q (w 0x34e20a835e81a3 0x47a06bc4150911 0x117c01d40db84a6 0x73c13a873a8077) (w 0x1312010c3070042 0x3f40b085310242 0x1d244358695061a 0x1f4c3fe88270b52)) (q (w 0x15b435586a30c7e 0x1b4c010804d0916 0x43a086f9049a 0x13601a80070dc6) (w 0x1dc1c481251221 0x209c0d683ef0e86 0x15b435586a30fa6 0x86369840d0042))) (q (q (w 0x1de09280b70935 0x73c1cf83a50041 0x20542d487490da6 0x138c00b840d0776) (w 0x1b4c1f4804d0e6e 0x43a086f9049a 0x16401a80070dc6 0x1c371824d0da6)) (q (w 0x5c422e40018df2 0x8626a845c800f 0x23a026c1f11449 0x2440dd82af0646) (w 0x201c26b816b1542 0x2c3994059936a 0x59c04b408f8e3e 0x37605784fc8123)))) (q (q (q (w 0x12dc25181af0dd9 0x152c06e40e58962 0x3de4f3809681bb 0x342054c0a909f9) (w 0x34605c80a91226 0xd3a07ec0930a01 0x3fe27b84f30a56 0x244c3f0802701a5)) (q (w 0xc0c023400d801a 0xb42013c0250142 0xef44bb80a102ca 0xac0a980ea8203) (w 0x129410c821700e2 0x11c013823b1072 0x41608080ea80e3 0x5ba083c2fd0751))) (q (q (w 0xa411d8a030b42 0x11c2d780270406 0x9c11d810100e2 0x8ec0138047020a) (w 0x8640a7804a804f 0x1bc0834029843a 0x4f4530852080e3 0x15bc35288230966)) (q (w 0x1d0c2c6849f0a0a 0x1daa082c047004e 0x1632083c61f138e 0x41617581050a2e) (w 0x27842c9845b0ed5 0x40612881008213 0x1072014c02912ed 0x16ec16e885b04e2))))) (q (q (q (q (w 0x274c4e2807900f6 0x205c2f388270f4e 0xaec35286a30996 0xce42b88a4d057a) (w 0x1b4c39f87230e76 0x16bc1de88710e92 0x4141518047004e 0x26d450240798b42)) (q (w 0xadc10182530e82 0xce441688a9113a 0x1a8c3fe85af0e7e 0x1d2439d87370aea) (w 0x1c415482a3004e 0x11440238079060a 0x9e2d081051072 0x1e606880bf14b5))) (q (q (w 0x1ee01a838f1301 0xb0c0f685990f41 0x11942ec862f0df2 0x205c083838d0602) (w 0x15c435187fd104e 0x25dc013803504d6 0x99c2d783bd0ef2 0x2fe3a4804710e2)) (q (w 0xc1c18888910e81 0x42447885270e6e 0x1ec35187fd104e 0x25dc01a826b0ae2) (w 0x1d240238871077a 0x1ee01385af017e 0xe00182dd019d 0x10c18c84bb0d31)))) (q (q (q (w 0x178c00185b90c6e 0x119447883ed0f4e 0x205c18085970b26 0x1a8c2f387fd104e) (w 0xd413585710d4a 0xe43889770256 0xfb415b816513a1 0x1ff441385971152)) (q (w 0xc2b8801f0d46 0x1de44bb803504d6 0xcb401385af008e 0x16843a480bf00f6) (w 0x9e27587e08007 0x9f423880810b91 0x1cc265803c806b 0xf6413805f07da))) (q (q (w 0x12d2021c49f0ec1 0x17e0f9896301ea 0xe3c18485af0671 0x51c25940738b5e) (w 0x23dc03f814480f7 0x16bc39f86a30ffa 0x1fe039856d0e1e 0xb641c5809b0925)) (q (w 0x7f40fd803d0be2 0x1a6449387a70cd6 0x2014232895f07d6 0x5143fe8301104e) (w 0x165c2c9852b007b 0x1a8c35687fd0ce6 0xc39c80730d4a 0x1d0c24f85af0e7e))))))))) (q (q (q (q (q (q (q (q (w 0x2062b6807f0442 0x1a3424680b30715 0x1cfc3a180ad018a 0x1ff433983010e72) (w 0x1a8c35688050bce 0x1cc2d780030d4a 0x1ea039c56d0102 0x1d2203dc49f0a16)) (q (w 0x89a039c04700e6 0x1fc3a440818872 0xa941b5809680ff 0x26c04980f68137) (w 0x125204dc51700f2 0x13f400f8093017a 0x7e28b85370682 0x213c049c3090671))) (q (q (w 0xf205ec5af0e92 0x1ce411080bd0126 0x118435686730d4a 0x1ff424e86ab0fa6) (w 0x7c3a0856d0d46 0x1d242d7873f0006 0x1fc039809b0e46 0xb6c194401f808e)) (q (w 0xf5420b830108d6 0x1ff451a86730102 0x1ab405988050bce 0x15b422d86a50d46) (w 0xc39c873f015a 0x7c03984e90b5e 0xe2d080470e92 0x7e3dd81d90419)))) (q (q (q (w 0x209c3fe86a10d6d 0x1ce053866a807b 0x1d1a03fc401068d 0x150c06140818006) (w 0xfa045c08b09aa 0x11ec352403f84ae 0x17a40b880968127 0x224404b409b89aa)) (q (w 0x29e06e80a9064e 0x135c056c8c7078d 0x24c2b640b38a6e 0x258c0c989f68127) (w 0x1af422a898b03e6 0x1a1c2b686a5101e 0x1e205ec5750d4a 0x16a03cc0b911fe))) (q (q (w 0x3b42f881490496 0x7cc433840f07de 0x262c343846503da 0x203c35e88270c32) (w 0x1ff450684610d4a 0x15b435587d30d46 0x1af414d805e80b7 0x201440786870d32)) (q (w 0x110c261405f9046 0x128405a801e8173 0x159c02f401f8946 0x2f202fc5710d4a) (w 0x203c35e805f003e 0x15c435288050c32 0x1ce437c80810002 0x754349401f808e))))) (q (q (q (q (w 0x271c4f08465061a 0x27a02fc8270ffa 0x36425981c7035e 0xeec26a81ca813f) (w 0x278205ec537016b 0x2fe3fe805f133a 0x1fe26a83bb00fd 0x1ff405f80fb138d)) (q (w 0xc0434940bf904e 0x119c4f0881708ca 0x30e39d88270ffa 0xef40dc80c58972) (w 0x1be435286a3003e 0x1a92067c56f0102 0x1e4c3cc856f0372 0x33c00186f90082))) (q (q (w 0x33c438801e819f 0x65c0f6808e819f 0x23e35286a30d32 0x6a068c5a9019d) (w 0x1a9440780630022 0x204067801b8ade 0xc04740cf81a2 0x5600a8976811f)) (q (w 0x16a039c073138d 0x1d041de873b093a 0x20437c80cf003e 0x24cc108401f8e92) (w 0x12742308591081e 0x13c202dc80f11e6 0x1f4c352805b052e 0x15bc35187fd0d56)))) (q (q (q (w 0x16140d784b281a3 0x23c2ba40dd8a26 0x1be43a08011093a 0x1a62047c01f019e) (w 0x208c40787e5087a 0xe0437c8809093a 0x7c3a08011011e 0xc292401f819e)) (q (w 0x1160018044811f 0x1f0a067c0031195 0xc03a40ed8006 0x3d6001822e80eb) (w 0x292a07bc0030235 0xc1d940fb8006 0xe001800a820b 0x2e1b989ef10e5))) (q (q (w 0x2a018c3bb0061 0xa5c4e74107817e 0x24fa02dc05b0213 0x10cc3ae410b88e2) (w 0x7a087c8e50b06 0x7fc000c0470002 0x132c02a8008803f 0xc22004c4331362)) (q (w 0x1d243a0872301a2 0x114c4d940558102 0x2423d4117803e 0x1c8c06888708013) (w 0x44402b873881a3 0x344391873b0216 0x203c3e987fd01ba 0x1a9435586a31046)))))) (q (q (q (q (q (w 0x1d0402a849d0ade 0xa7202ac0810e92 0x34600f805781ba 0x18c1c080490d4d) (w 0x284000404980aa 0x442d480488233 0x3d4353404980aa 0x126024808080ab)) (q (w 0xf9c07682e705fd 0x4202806f094a 0x94c00386608237 0x6c022411d80de) (w 0x135401f811c8037 0x944010403f8002 0x2342010c00102d6 0x40c077849b01ce))) (q (q (w 0x13544bb8171055e 0x1841f084010776 0x100401f801900fe 0x141405a403f8042) (w 0x14dc04d80f50b06 0x52a04dc03f0042 0x42c07983010a5a 0x1c8c14a873b0e72)) (q (w 0x1a9435187fd0bc2 0x1d2435a80d90ae2 0x2af407a8743016b 0x203c064809b0702) (w 0x6c01f85710d4a 0x29ac01c403f8092 0x17043a440398a86 0x135446389768137)))) (q (q (q (w 0xfc3ff809b0a4e 0x34c533409b8092 0xbec28c85e900a6 0x14dc1dd84d50802) (w 0x25da064c871017a 0x135413981eb10be 0x6fa069c00100de 0x43403680e7851a)) (q (w 0x1c424d802b08ae 0x40918401089e 0x115c0738a1280db 0x10044bb849b02a2) (w 0x48c03683530002 0x135406985650a86 0x2624014406d8776 0x1b400c807f07ca))) (q (q (w 0x26c0648381046e 0x4024801b007e 0x113c038802a8053 0x71450940e78002) (w 0x3be00080e70386 0x1fc17e80e3011d 0x33c07780190096 0x12404d80c90052)) (q (w 0xa6000803f0036 0x14dc27f817f0bd1 0x12426a80f103d2 0x28a03fc01b0776) (w 0x18418d803900ce 0x97400b81cf125e 0x41dd84d5081a 0xa418480b48073))))) (q (q (q (q (w 0x203c55e80f50137 0x28e2b886a50e86 0x1fe014807f0702 0x8ac0e9803514b9) (w 0x1704351870f0f66 0x23fc0a687ff0ae2 0x12e427489610082 0xfc11b801b0092)) (q (w 0x23a01ac00100fe 0x5c0c683470706 0x41dd840d04ba 0x141401a80a2811f) (w 0x160a01ac02900fe 0x1a943a1880f016a 0xcc06b407f8ae2 0xe0403f4033806e))) (q (q (w 0x6c05e8309006f 0x1fe0248029006a 0x28e40780f51579 0x2f42b886a500fe) (w 0x12401a80290036 0x15c427386a2806b 0x15447f807708ae 0x22c20680370a0a)) (q (w 0xfc0148049006a 0xa402a801b0776 0x8aa01bc0350a0a 0x8dc26a8961005e) (w 0x1a8c3d9803f0e1e 0xbe02480370ae2 0xbc3a180a30135 0x15c4352880f0b06)))) (q (q (q (w 0x16a401480350a0a 0x7f44c6401b8036 0xaf444f86928053 0xc0438886e50d9e) (w 0x12e401e8597104a 0x1ff4355863f0092 0x15cc35188270d6e 0x50c268402f8036)) (q (w 0xde26b8090806b 0x6c26b83090121 0x18c022403d8092 0xc2400d80a6807f) (w 0x13ac01a80490a6e 0x6c29b84fd09fe 0xd61848049007a 0x87c4a682530da5))) (q (q (w 0x8c028813d0c92 0xbdc17a85fb12b6 0xa5439b87390dd2 0x31c3918001051a) (w 0x32c0db87de8047 0x49403580e9043a 0x2902028c001016e 0x4c01780df08ae)) (q (w 0x8c02887490096 0x23fc2c280b7051a 0x122c18480350a0a 0x203c31f8871007e) (w 0x1a943558823100a 0x6c024803d0ade 0x4e000806309d2 0x1d2c3b3805f0eb1))))))) (q (q (q (q (q (q (w 0x1c9423e87268047 0x23cc0048738805f 0xef401786a3100a 0x6c2b786a5101e) (w 0x31402440098026 0x242b786a309d2 0x2600887490026 0x1cea009c1010001)) (q (w 0xa5439b8749020e 0x203c2c287430e46 0x1a9c35286a3086e 0x6c02484b90ade) (w 0xef443880090702 0x1cdc0328738806b 0xf61c088230e86 0x6c01a803f9012))) (q (q (w 0x12400a80358012 0x2400d803e802b 0xa42de4015802a 0x27cc354814105de) (w 0xa5439b86e90bae 0x203c2c287430e46 0x1a9421b84351046 0x241c0856f0d4e)) (q (w 0x5400d803500c6 0x248c04f40098102 0x1cfc01d8738802b 0x16c391401b8ada) (w 0x1a8c40787d30ffa 0xa62b686a50d56 0xd63a4874110e2 0x1d243a080290611)))) (q (q (q (w 0x42c18b81108053 0x1c8c39d873911e6 0x1f4c3fe8805101e 0x15b435286ab0d46) (w 0xd401487410e92 0xcc43e40298102 0x4941dd82310936 0x4d4015811b10e2)) (q (w 0x198407681c101f6 0x1bc2528203080a 0x23cc00540338002 0x1d643a58023017e) (w 0x1a8c407810908f6 0x12e4017856d0d4a 0x164000400b8052 0x8c02680ea8047))) (q (q (w 0x8e00080290012 0x135c0b58a2b1369 0x5ba01ac001005f 0x6c037866102e2) (w 0x20439d874901d6 0x2411d8029006a 0x1b2a00dc0010046 0x13244a38527020a)) (q (w 0x126c03384270636 0x22408982b7014a 0x88c00381730246 0x13541dd840d00a6) (w 0x8c2003c0010476 0xee55080af14ce 0x23fc0b880a900cd 0x22406d8235005a))))) (q (q (q (q (w 0xec0b980c10246 0x15b4352803d0a6e 0x1d24003801d0016 0x3ac01980810132) (w 0xa401180350036 0x1e00080090476 0x23a00dc851021d 0x135c0a6803911fe)) (q (w 0x149c056401d8002 0x46401e86c30b82 0x7426b80810166 0x8e0048303004a) (w 0x74123800b006d 0xc0c01280810232 0xa43a480450046 0x172003c009000e))) (q (q (w 0x2e05880bb0156 0x44c28a071125 0x243a1849f0476 0x20400380110702) (w 0x71c06c8056800f 0xe0455e88a70d6a 0x208c407800704ce 0x2600f856f0d4a)) (q (w 0x8e14e81af0275 0xa6402880f022d 0xb600080a10e71 0xdac4f4851901f9) (w 0x1e404b80338342 0x9fc01ac001000e 0xb42b686a5101e 0x40a780e0806f)))) (q (q (q (w 0xe044c24039812e 0x403c80328077 0x111a01ec0970067 0x1bb43a98751025e) (w 0x2e444980dd10da 0x36441188a7002a 0x15b4352880f157a 0x5600f8381130a)) (q (w 0x54000825d005d 0x122c0bd80870072 0x400380370142 0x1e40058030802b) (w 0x534015801d0612 0x138c12e8017031a 0xbb4328400b8002 0x5c20683bb068e))) (q (q (w 0xe0400e88a709c6 0x2e00380370016 0x262a00bc043013d 0x7640d78711012a) (w 0x4ec17b82f307a6 0x110c4c280d901ca 0x203c55e8017003e 0x26142b686a51046)) (q (w 0xe04050848b02f6 0x2c0008007007a 0x2e0408037002a 0x5604c80930e71) (w 0xb200ec0930ecd 0x20400580990126 0x88c16380828017 0x99c0e380568057)))))) (q (q (q (q (q (w 0x127c2c180d9000e 0x1354015402d803e 0xa34019803a8057 0x1c12984a50cc2) (w 0x2017c00100de 0x2f41c0402b8056 0x15a018c6a70a0a 0x208c407800704ce)) (q (w 0x2614453856d0d4a 0x5c221801f0702 0xf41c0898501b2 0x1a94411848b000e) (w 0xf455e40338ada 0x203c0038033006f 0x114015856d0d4a 0x1d0a015c00710e2))) (q (q (w 0x1ad4016c381005a 0x208c003803d0702 0xc0c2b886a5101e 0xae005802b0067) (w 0x12940e082a101cd 0x1c00a80010406 0x1f201cc02b008a 0x1c4bb826b08ce)) (q (w 0xc0c2b786a30ffa 0x2aa40db81dc8077 0x4037807113d2 0x21415b8114807f) (w 0x126424b806d001e 0x15940a883810a86 0x11342a68aa9017a 0x34c17d803f089e)))) (q (q (q (w 0xeec206800709aa 0x2c01c8303008a 0x1d22007c00100de 0xe4015800f0076) (w 0x2343d3400f8016 0x33423683db0836 0x644235818101aa 0x1ce43a0870f053a)) (q (w 0x7c0d9800704ce 0x204c2f388050a22 0x208435387fd0606 0x15bc07a86a50d46) (w 0x3d4018403b8606 0x3c00e83030076 0x2c04c802b0072 0xdc003400f808a))) (q (q (w 0x762b686a5101e 0x7c00382670045 0x161406c80170886 0x1c00e803d0702) (w 0x1a9440788230916 0x114017801d8ada 0x98a011c00b001e 0x3e41c185010702)) (q (w 0x27a422783e705da 0x4f40db81c1051a 0x1bc2028203094a 0x8c00a8001000e) (w 0x8e00780450016 0xb9c4f189e7066d 0xf9c4bb82ed01f2 0x4202806f000e))))) (q (q (q (q (w 0x15340cc81f68057 0x109c2278abd053e 0x1c037802b0002 0x1a944078823008a) (w 0x3c01183030ade 0xca007c0010016 0x3c0058023002a 0x28540e6400b8102)) (q (w 0x2743c0400f8002 0x284c407813d11ca 0x1ad42b8828d0d4a 0xc031800f0606) (w 0x2c0088381000e 0x18c1c0801b0002 0x16a4040800b0022 0x27ac000400b8016))) (q (q (w 0x563788000801f 0x1bb200dc01f0539 0x58c000401f803e 0xae03480008047) (w 0x2017c1950001 0x28340394001809e 0x1b4c39d874108d6 0x2c00382670e92)) (q (w 0x1d24369873b0626 0x1f4c3fe88270016 0xef42b686ab0d46 0xe04008803190e2) (w 0x7c097885a8067 0x10dc21a84b301ba 0x1bec03186a7006f 0x208c01286a3101e)))) (q (q (q (w 0x4c0058a850d4a 0x4e018803302f6 0x1a940d983710051 0x99c2b6898f1096) (w 0x10cc2c18433000e 0xa62b686a5101e 0x2af4222844301a1 0x26143528823101e)) (q (w 0xe0400382670ada 0xa439c4033914e 0xee01a80130073 0xec00980330e71) (w 0x8e28c80228027 0xce01880390611 0x1914506831300e5 0x1d643e987fd104e))) (q (q (w 0x1b5c3b389230ebe 0x15b401486ab0d46 0xd4005800704ce 0x22014c0310066) (w 0xa4009800b01d6 0xa60e3801a8013 0x1614003826701a1 0x10d445380110702)) (q (w 0x208c03186a7086e 0x24642b786a5101e 0x4c00580070006 0x2600480110702) (w 0x1a8a009c07b0035 0xd040208a850186 0xef427484b90016 0x3200dc8710012)))))))) (q (q (q (q (w 0x14dc200897700c2 0x25dc0138890801b 0xd5c0074027877a 0x285c00081550056) (w 0x2c025800709fa 0x34013804b0046 0x21c400d8019008a 0x2429b81b10016)) (q (w 0xe401a4001800e 0x208c01680018002 0x2c54286a5101e 0x240108985001b) (w 0x32007c0010702 0x41c08985005e 0x1d0a004c00909ae 0x10d4006c6e90026))) (q (q (w 0x203c2c280d910e2 0x15bc35386a51046 0x1c133800901d6 0x2600083810016) (w 0x1904002812d01fd 0x6bc0e38873003e 0x1d407b89f3093e 0x72002c0d90702)) (q (w 0x17840bd8005001e 0x1a944078abd1046 0xe0400489850ada 0x1ec014400f8002) (w 0x99c03a8005093e 0x36441185e1000e 0x15b4352880f157a 0x41c08009130a)))) (q (q (w 0x5c221800c800b 0x99c00780050916 0x2af406c8823000e 0x26142b686a5101e) (w 0x3d400083810012 0x15b4352880f157a 0xda000c0010012 0x5424f804b02f6)) (q (w 0x208c407842d0f02 0x9435286a30d4e 0x16a41c08003150a 0x18c00580070022) (w 0x2380810002 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u56 := (R u120 Z2859 120)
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
  have good : Claims4 f s2451806 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1274,Z2260,Z3491⟩,⟨Z493,Z1462,Z2425,Z3784⟩,⟨(R u71 Z714 71),(R (R Z1743 u66 66) u114 114),(R (R Z2751 u113 113) u125 125),Z4055⟩,⟨Z981,(R u70 Z1949 70),Z3178,Z4142⟩⟩,⟨⟨(R u6 Z262 6),Z1322,(R u105 Z2315 105),Z3572⟩,⟨Z574,Z1513,(R u57 (R u50 Z2496 50) 57),Z3854⟩,⟨Z769,Z1784,(R u120 Z2793 120),Z4076⟩,⟨Z1048,(R u71 Z2000 71),(R u128 (R u120 Z3292 120) 128),Z1048⟩⟩,⟨⟨(R u1 Z376 1),Z1379,Z2345,Z3661⟩,⟨Z625,Z1553,(R (R Z2616 u52 52) u59 59),Z3881⟩,⟨(R u50 Z849 50),Z1847,(R u120 Z2838 120),(R (R Z4096 u32 32) u96 96)⟩,⟨(R u70 Z1100 70),(R u121 (R u105 Z2098 105) 121),Z3328,(R u70 Z1100 70)⟩⟩,⟨⟨Z440,Z1417,Z2389,Z3733⟩,⟨(R u70 Z673 70),(R Z1661 u41 41),(R u120 Z2691 120),Z4031⟩,⟨Z907,(R Z1901 u69 69),(R u128 (R u120 Z2900 120) 128),Z4118⟩,⟨(R u71 Z1156 71),(R u105 Z2148 105),Z3384,(R u71 Z1156 71)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1291 u58 58),Z2264,Z3509⟩,⟨Z506,(R (R Z1479 u89 89) u125 125),Z2434,Z3801⟩,⟨(R u71 Z723 71),Z1748,(R u50 Z2759 50),Z4061⟩,⟨Z1001,(R u7 Z1965 7),(R (R Z3183 u58 58) u61 61),Z4153⟩⟩,⟨⟨(R u70 Z279 70),(R Z1346 u59 59),Z2330,Z3591⟩,⟨Z578,Z1525,(R u57 Z2505 57),Z3861⟩,⟨(R (R Z791 u72 72) u96 96),(R Z1796 u67 67),Z2817,Z4080⟩,⟨Z1057,Z2005,(R u128 (R u120 Z3298 120) 128),Z1057⟩⟩,⟨⟨(R u65 Z399 65),Z1389,Z2357,Z3696⟩,⟨(R u6 Z635 6),Z1573,(R (R Z2641 u113 113) u123 123),Z3885⟩,⟨(R u50 Z860 50),Z1852,Z2843,(R (R Z4101 u32 32) u96 96)⟩,⟨Z1110,(R u121 (R u105 Z2106 105) 121),Z3337,Z1110⟩⟩,⟨⟨Z457,Z1429,Z2395,Z3756⟩,⟨Z682,(R u65 Z1679 65),Z2700,(R (R Z4035 u32 32) u96 96)⟩,⟨Z929,(R u6 Z1918 6),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),Z4123⟩,⟨(R u120 Z1202 120),Z2170,Z3390,(R u120 Z1202 120)⟩⟩⟩,⟨⟨⟨Z161,(R Z1295 u58 58),Z2272,Z3519⟩,⟨Z519,Z1487,(R Z2459 u64 64),Z3823⟩,⟨(R u71 Z730 71),Z1754,(R u50 Z2770 50),Z4065⟩,⟨Z1019,(R u7 Z1973 7),Z3231,Z4160⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z1370 u89 89) u123 123),Z2334,Z3611⟩,⟨Z599,(R Z1530 u96 96),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3868⟩,⟨(R u1 Z804 1),(R (R Z1823 u44 44) u52 52),Z2824,Z4087⟩,⟨(R u6 Z1076 6),(R (R Z2034 u8 8) u56 56),(R u128 (R u120 Z3307 120) 128),(R u6 Z1076 6)⟩⟩,⟨⟨Z421,Z1403,Z2372,Z3712⟩,⟨(R u6 Z644 6),Z1579,(R (R Z2646 u113 113) u123 123),Z4018⟩,⟨Z876,(R Z1875 u5 5),Z2847,Z4107⟩,⟨(R u7 Z1127 7),Z2117,Z3352,(R u7 Z1127 7)⟩⟩,⟨⟨Z466,Z1440,Z2401,Z3760⟩,⟨(R u7 Z694 7),Z1698,(R Z2721 u61 61),Z4046⟩,⟨Z939,(R u6 Z1924 6),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4129⟩,⟨(R u57 Z1225 57),(R (R Z2195 u44 44) u59 59),Z3427,(R u57 Z1225 57)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R Z1318 u89 89) u122 122),(R (R Z2299 u41 41) u61 61),Z3564⟩,⟨Z527,Z1499,(R u128 Z2477 128),Z3835⟩,⟨Z746,(R Z1769 u3 3),(R u120 Z2782 120),Z4071⟩,⟨Z1039,(R u7 Z1978 7),(R (R Z3236 u59 59) u64 64),Z4167⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z1374 u89 89) u123 123),Z2340,Z3651⟩,⟨Z616,Z1547,Z2594,Z3876⟩,⟨(R u65 Z830 65),Z1837,(R u120 Z2834 120),(R (R Z4091 u32 32) u96 96)⟩,⟨(R u70 Z1091 70),(R u120 Z2051 120),Z3319,(R u70 Z1091 70)⟩⟩,⟨⟨Z431,Z1410,Z2383,Z3718⟩,⟨(R u6 Z653 6),(R u1 Z1644 1),Z2681,Z4024⟩,⟨(R (R Z897 u66 66) u114 114),Z1886,(R u128 (R u120 Z2893 120) 128),Z4113⟩,⟨(R u71 Z1150 71),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3376,(R u71 Z1150 71)⟩⟩,⟨⟨Z478,(R Z1453 u61 61),Z2415,Z3776⟩,⟨(R u7 Z701 7),(R u50 Z1710 50),(R Z2726 u61 61),(R (R Z4050 u32 32) u96 96)⟩,⟨(R Z949 u67 67),(R u70 Z1940 70),(R u128 Z3096 128),Z4137⟩,⟨(R u57 Z1232 57),Z2252,Z3446,(R u57 Z1232 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1275,Z2261,Z3495⟩,⟨(R Z495 u3 3),Z1468,Z2427,Z3786⟩,⟨(R u71 Z717 71),(R (R Z1744 u66 66) u114 114),(R (R Z2752 u113 113) u125 125),Z4057⟩,⟨Z982,(R u70 Z1950 70),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4144⟩⟩,⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1334,(R u105 Z2320 105),Z3574⟩,⟨Z575,Z1514,(R u57 (R u50 Z2497 50) 57),Z3858⟩,⟨Z772,Z1786,(R u120 Z2794 120),(R (R Z4077 u32 32) u96 96)⟩,⟨(R Z1051 u69 69),(R u71 Z2002 71),(R u128 Z3293 128),(R Z1051 u69 69)⟩⟩,⟨⟨(R u1 Z382 1),Z1383,Z2346,Z3663⟩,⟨(R Z627 u69 69),(R Z1555 u32 32),(R (R Z2618 u52 52) u59 59),Z3882⟩,⟨Z850,Z1848,(R u120 Z2839 120),(R (R Z4097 u32 32) u96 96)⟩,⟨(R u70 Z1102 70),(R u121 (R u105 Z2100 105) 121),Z3331,(R u70 Z1102 70)⟩⟩,⟨⟨(R Z442 u2 2),Z1421,Z2390,Z3735⟩,⟨(R u70 Z676 70),(R u65 Z1670 65),(R u120 Z2692 120),Z4032⟩,⟨(R Z919 u3 3),Z1905,(R u128 (R u120 Z2902 120) 128),Z4120⟩,⟨Z1158,(R u105 Z2150 105),Z3385,Z1158⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1292 u58 58),Z2265,Z3510⟩,⟨Z507,(R (R Z1480 u89 89) u125 125),Z2435,Z3803⟩,⟨(R u71 Z726 71),Z1749,(R u50 Z2760 50),Z4062⟩,⟨Z1002,(R u7 Z1967 7),(R u128 Z3200 128),Z4155⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z1347 u59 59),Z2331,Z3593⟩,⟨Z579,Z1526,(R u50 Z2547 50),Z3862⟩,⟨Z792,(R Z1798 u67 67),Z2820,Z4082⟩,⟨(R u6 Z1063 6),Z2011,(R u128 (R u120 Z3301 120) 128),(R u6 Z1063 6)⟩⟩,⟨⟨(R u65 Z405 65),Z1390,Z2359,Z3707⟩,⟨(R u6 Z638 6),Z1575,(R (R Z2642 u113 113) u123 123),Z4015⟩,⟨(R Z866 u2 2),Z1860,Z2844,Z4102⟩,⟨(R u7 Z1122 7),(R u121 (R u105 Z2107 105) 121),Z3339,(R u7 Z1122 7)⟩⟩,⟨⟨Z459,Z1431,Z2396,Z3757⟩,⟨Z686,(R u105 (R u65 Z1684 65) 105),Z2707,Z4042⟩,⟨Z933,(R u6 Z1920 6),Z3052,Z4124⟩,⟨(R (R Z1210 u72 72) u96 96),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3415,(R (R Z1210 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z1306,Z2273,Z3524⟩,⟨(R Z522 u67 67),Z1488,(R (R Z2460 u44 44) u64 64),Z3824⟩,⟨(R u71 Z732 71),Z1760,(R u50 Z2771 50),Z4066⟩,⟨(R Z1025 u5 5),(R u7 Z1974 7),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4161⟩⟩,⟨⟨(R u71 Z311 71),(R (R Z1371 u89 89) u123 123),Z2335,Z3613⟩,⟨(R Z601 u5 5),(R Z1531 u96 96),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3873⟩,⟨(R u1 Z811 1),(R (R Z1824 u44 44) u52 52),(R Z2829 u56 56),Z4088⟩,⟨(R u6 Z1077 6),(R (R Z2035 u8 8) u56 56),(R u128 (R Z3313 u96 96) 128),(R u6 Z1077 6)⟩⟩,⟨⟨Z424,Z1404,Z2374,Z3713⟩,⟨(R u6 Z647 6),(R Z1581 u96 96),(R u120 Z2678 120),(R (R Z4019 u32 32) u96 96)⟩,⟨Z882,(R Z1876 u5 5),Z2850,Z4108⟩,⟨(R u7 Z1129 7),Z2135,Z3372,(R u7 Z1129 7)⟩⟩,⟨⟨(R Z469 u66 66),(R Z1450 u61 61),Z2404,Z3762⟩,⟨(R u7 Z695 7),(R u50 Z1701 50),(R Z2722 u61 61),Z4047⟩,⟨Z942,(R u6 Z1925 6),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z4130⟩,⟨(R u57 Z1226 57),(R (R Z2196 u41 41) u59 59),Z3434,(R u57 Z1226 57)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R Z1319 u89 89) u122 122),(R (R Z2301 u41 41) u61 61),Z3566⟩,⟨Z528,Z1500,Z2483,Z3837⟩,⟨Z752,Z1775,(R u120 Z2783 120),Z4072⟩,⟨Z1041,(R u71 Z1991 71),(R u128 Z3247 128),Z1041⟩⟩,⟨⟨Z368,Z1375,Z2341,Z3653⟩,⟨Z618,Z1549,Z2606,Z3878⟩,⟨(R (R Z840 u89 89) u113 113),Z1839,(R u120 Z2835 120),(R (R Z4092 u32 32) u96 96)⟩,⟨(R u70 Z1093 70),(R u120 Z2054 120),Z3320,(R u70 Z1093 70)⟩⟩,⟨⟨Z433,Z1411,Z2385,Z3719⟩,⟨(R u70 Z664 70),(R u1 Z1647 1),Z2682,Z4026⟩,⟨Z898,Z1892,(R u128 (R u120 Z2894 120) 128),Z4114⟩,⟨(R u71 Z1152 71),(R (R Z2142 u41 41) u58 58),Z3378,(R u71 Z1152 71)⟩⟩,⟨⟨Z481,(R Z1454 u61 61),Z2420,Z3778⟩,⟨(R u7 Z703 7),Z1721,Z2736,Z4051⟩,⟨Z951,(R u70 Z1941 70),(R u128 Z3097 128),Z4138⟩,⟨(R u57 Z1234 57),Z2254,Z3469,(R u57 Z1234 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1277,Z2262,Z3501⟩,⟨Z501,(R (R Z1476 u89 89) u125 125),Z2430,Z3787⟩,⟨(R u71 Z720 71),(R (R Z1745 u66 66) u114 114),Z2753,Z4058⟩,⟨Z986,(R u70 Z1951 70),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4145⟩⟩,⟨⟨(R u70 Z277 70),(R Z1344 u59 59),(R Z2326 u125 125),Z3575⟩,⟨Z576,Z1516,(R u57 Z2499 57),Z3859⟩,⟨Z778,Z1789,(R Z2804 u114 114),Z4078⟩,⟨(R Z1053 u69 69),(R u71 Z2003 71),(R u128 (R u120 Z3295 120) 128),(R Z1053 u69 69)⟩⟩,⟨⟨(R u1 Z385 1),Z1384,Z2348,Z3689⟩,⟨(R Z628 u69 69),Z1571,(R (R Z2619 u52 52) u59 59),Z3883⟩,⟨Z856,Z1850,(R u120 Z2840 120),(R (R Z4099 u32 32) u96 96)⟩,⟨(R u70 Z1103 70),(R u121 (R u105 Z2102 105) 121),Z3333,(R u70 Z1103 70)⟩⟩,⟨⟨(R Z443 u2 2),(R Z1426 u96 96),Z2392,Z3737⟩,⟨(R u70 Z677 70),(R u65 Z1673 65),Z2693,Z4033⟩,⟨Z926,(R u6 Z1914 6),(R u120 Z2908 120),Z4121⟩,⟨(R (R (R Z1187 u8 8) u32 32) u56 56),(R u105 Z2152 105),Z3386,(R (R (R Z1187 u8 8) u32 32) u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1293 u58 58),Z2267,Z3512⟩,⟨Z510,Z1481,(R (R Z2456 u44 44) u64 64),Z3817⟩,⟨(R u71 Z727 71),Z1751,Z2761,Z4063⟩,⟨Z1003,(R u7 Z1968 7),(R (R Z3209 u122 122) u125 125),Z4156⟩⟩,⟨⟨(R u7 Z295 7),(R Z1348 u59 59),Z2332,Z3602⟩,⟨Z580,(R Z1528 u96 96),(R u50 Z2548 50),Z3863⟩,⟨(R u1 Z798 1),Z1799,Z2821,Z4084⟩,⟨(R u6 Z1067 6),Z2016,(R u128 Z3302 128),(R u6 Z1067 6)⟩⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z1391,Z2366,Z3708⟩,⟨(R u6 Z641 6),Z1576,(R (R Z2644 u113 113) u123 123),Z4016⟩,⟨Z872,Z1863,Z2845,Z4103⟩,⟨(R u7 Z1124 7),(R u121 (R u105 Z2109 105) 121),Z3341,(R u7 Z1124 7)⟩⟩,⟨⟨Z460,Z1433,Z2398,Z3758⟩,⟨(R u7 Z688 7),Z1693,Z2712,Z4043⟩,⟨Z935,(R u6 Z1921 6),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4126⟩,⟨(R u57 Z1220 57),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3417,(R u57 Z1220 57)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z1307,Z2276,Z3545⟩,⟨(R Z524 u67 67),Z1490,(R (R Z2461 u44 44) u64 64),Z3830⟩,⟨Z735,Z1763,(R Z2777 u56 56),Z4067⟩,⟨(R Z1027 u5 5),(R u7 Z1976 7),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4165⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1372 u89 89) u123 123),Z2337,Z3629⟩,⟨(R Z602 u5 5),(R Z1533 u96 96),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3874⟩,⟨(R u65 Z821 65),(R (R Z1825 u44 44) u52 52),(R Z2830 u56 56),Z4089⟩,⟨(R u70 Z1086 70),(R u120 Z2043 120),Z3317,(R u70 Z1086 70)⟩⟩,⟨⟨Z425,Z1405,Z2381,Z3715⟩,⟨(R u6 Z650 6),(R Z1584 u96 96),(R u120 Z2679 120),Z4020⟩,⟨(R (R Z894 u66 66) u114 114),Z1880,(R u128 (R u120 Z2887 120) 128),Z4111⟩,⟨(R u7 Z1130 7),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3373,(R u7 Z1130 7)⟩⟩,⟨⟨(R Z472 u66 66),(R Z1451 u61 61),Z2410,Z3763⟩,⟨(R u7 Z697 7),Z1704,(R Z2724 u61 61),Z4048⟩,⟨(R Z945 u67 67),(R u70 Z1935 70),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z4131⟩,⟨(R u57 Z1229 57),(R u105 Z2209 105),Z3441,(R u57 Z1229 57)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R Z1320 u89 89) u122 122),(R (R Z2302 u41 41) u61 61),Z3568⟩,⟨Z533,(R Z1502 u32 32),(R u57 (R u50 Z2490 50) 57),Z3839⟩,⟨(R (R Z760 u8 8) u32 32),Z1778,Z2787,Z4074⟩,⟨Z1043,(R u71 Z1993 71),(R (R Z3263 u123 123) u125 125),Z1043⟩⟩,⟨⟨(R u1 Z370 1),Z1377,Z2342,Z3654⟩,⟨Z619,Z1550,Z2613,Z3879⟩,⟨Z845,Z1841,(R u120 Z2836 120),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u70 Z1095 70),(R u121 (R u105 Z2093 105) 121),Z3321,(R u70 Z1095 70)⟩⟩,⟨⟨Z434,Z1415,Z2387,Z3721⟩,⟨(R u70 Z667 70),(R u1 Z1653 1),Z2683,Z4027⟩,⟨Z902,Z1895,(R u128 (R u120 Z2896 120) 128),Z4115⟩,⟨(R u71 Z1153 71),(R (R Z2143 u44 44) u58 58),Z3380,(R u71 Z1153 71)⟩⟩,⟨⟨Z484,Z1456,Z2422,Z3780⟩,⟨(R u7 Z704 7),Z1730,(R (R Z2747 u113 113) u125 125),Z4052⟩,⟨(R Z973 u52 52),(R u70 Z1944 70),(R (R Z3102 u122 122) u123 123),Z4139⟩,⟨(R u57 Z1235 57),Z2257,Z3470,(R u57 Z1235 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1286,Z2263,Z3505⟩,⟨Z503,(R (R Z1477 u89 89) u125 125),Z2433,Z3789⟩,⟨(R u71 Z721 71),Z1746,(R u50 Z2758 50),Z4060⟩,⟨Z993,Z1952,(R (R (R Z3181 u58 58) u61 61) u64 64),Z4146⟩⟩,⟨⟨(R u70 Z278 70),(R Z1345 u59 59),Z2329,Z3589⟩,⟨Z577,Z1517,(R u57 Z2503 57),Z3860⟩,⟨(R (R Z789 u72 72) u96 96),(R Z1794 u67 67),Z2806,Z4079⟩,⟨(R Z1054 u69 69),(R u71 Z2004 71),(R u128 Z3296 128),(R Z1054 u69 69)⟩⟩,⟨⟨(R u65 Z396 65),Z1385,Z2351,Z3690⟩,⟨Z633,Z1572,Z2639,Z3884⟩,⟨(R u50 Z858 50),Z1851,(R u120 Z2841 120),(R (R Z4100 u32 32) u96 96)⟩,⟨Z1105,(R u121 (R u105 Z2104 105) 121),Z3335,Z1105⟩⟩,⟨⟨Z450,Z1428,Z2394,Z3746⟩,⟨(R u70 Z679 70),(R u105 (R u65 Z1675 65) 105),(R Z2697 u114 114),Z4034⟩,⟨Z928,(R u6 Z1915 6),(R u57 Z2927 57),Z4122⟩,⟨(R u120 Z1196 120),(R Z2169 u122 122),Z3388,(R u120 Z1196 120)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z1294 u58 58),Z2269,Z3517⟩,⟨Z516,Z1486,(R (R Z2458 u44 44) u64 64),Z3818⟩,⟨(R u71 Z729 71),Z1752,Z2762,(R (R Z4064 u32 32) u96 96)⟩,⟨Z1004,(R u7 Z1971 7),Z3211,Z4159⟩⟩,⟨⟨(R u7 Z296 7),Z1356,Z2333,Z3610⟩,⟨Z590,(R Z1529 u96 96),(R u50 Z2551 50),Z3866⟩,⟨(R u1 Z800 1),(R (R Z1820 u44 44) u52 52),Z2823,Z4085⟩,⟨(R u6 Z1074 6),Z2022,(R u128 (R u120 Z3304 120) 128),(R u6 Z1074 6)⟩⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z1395,Z2368,Z3710⟩,⟨(R u6 Z642 6),Z1578,(R Z2645 u123 123),Z4017⟩,⟨Z873,(R Z1874 u5 5),Z2846,Z4105⟩,⟨(R u7 Z1126 7),(R u105 Z2112 105),Z3351,(R u7 Z1126 7)⟩⟩,⟨⟨Z463,Z1434,Z2399,Z3759⟩,⟨(R u7 Z691 7),(R u50 Z1696 50),Z2713,Z4045⟩,⟨Z937,(R u6 Z1923 6),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4127⟩,⟨(R u57 Z1223 57),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3425,(R u57 Z1223 57)⟩⟩⟩,⟨⟨⟨Z187,(R (R Z1317 u89 89) u122 122),(R (R Z2297 u41 41) u61 61),Z3563⟩,⟨(R Z526 u67 67),Z1491,(R u128 Z2464 128),Z3833⟩,⟨Z739,(R Z1768 u3 3),(R u120 Z2781 120),Z4069⟩,⟨Z1037,(R u7 Z1977 7),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4166⟩⟩,⟨⟨(R u71 Z313 71),(R Z1373 u123 123),Z2339,Z3645⟩,⟨Z610,Z1534,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3875⟩,⟨(R u65 Z824 65),Z1828,(R u120 Z2833 120),(R (R Z4090 u32 32) u96 96)⟩,⟨(R u70 Z1089 70),(R u120 Z2049 120),Z3318,(R u70 Z1089 70)⟩⟩,⟨⟨Z428,Z1409,Z2382,Z3716⟩,⟨(R u6 Z651 6),(R Z1585 u96 96),(R u120 Z2680 120),Z4021⟩,⟨(R (R Z896 u66 66) u114 114),Z1884,(R u128 (R u120 Z2890 120) 128),Z4112⟩,⟨(R u71 Z1148 71),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3375,(R u71 Z1148 71)⟩⟩,⟨⟨Z474,(R Z1452 u61 61),Z2412,Z3775⟩,⟨(R u7 Z700 7),(R u50 Z1707 50),(R Z2725 u61 61),Z4049⟩,⟨(R Z947 u67 67),(R u70 Z1938 70),(R u128 Z3095 128),Z4132⟩,⟨(R u57 Z1231 57),(R Z2221 u123 123),Z3443,(R u57 Z1231 57)⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z1321 u122 122),(R u105 Z2307 105),Z3570⟩,⟨(R Z552 u44 44),Z1512,(R u57 (R u50 Z2493 50) 57),Z3840⟩,⟨Z766,Z1780,Z2788,Z4075⟩,⟨Z1045,(R u71 Z1997 71),(R u128 Z3291 128),Z1045⟩⟩,⟨⟨(R u1 Z373 1),Z1378,Z2343,Z3656⟩,⟨Z622,Z1552,(R (R Z2615 u52 52) u59 59),Z3880⟩,⟨Z847,Z1846,(R u120 Z2837 120),(R (R Z4094 u32 32) u96 96)⟩,⟨(R u70 Z1097 70),(R u121 (R u105 Z2096 105) 121),Z3327,(R u70 Z1097 70)⟩⟩,⟨⟨Z437,Z1416,Z2388,Z3722⟩,⟨(R u70 Z670 70),(R u1 Z1659 1),(R u120 Z2690 120),Z4030⟩,⟨Z905,(R Z1900 u69 69),(R u128 (R u120 Z2899 120) 128),Z4117⟩,⟨(R u71 Z1155 71),(R u105 Z2147 105),Z3382,(R u71 Z1155 71)⟩⟩,⟨⟨Z490,Z1457,Z2424,Z3782⟩,⟨(R u7 Z706 7),(R (R Z1742 u66 66) u114 114),(R (R Z2748 u113 113) u125 125),Z4053⟩,⟨(R Z975 u52 52),(R u70 Z1947 70),Z3158,Z4141⟩,⟨Z1269,Z2259,Z3472,Z1269⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
