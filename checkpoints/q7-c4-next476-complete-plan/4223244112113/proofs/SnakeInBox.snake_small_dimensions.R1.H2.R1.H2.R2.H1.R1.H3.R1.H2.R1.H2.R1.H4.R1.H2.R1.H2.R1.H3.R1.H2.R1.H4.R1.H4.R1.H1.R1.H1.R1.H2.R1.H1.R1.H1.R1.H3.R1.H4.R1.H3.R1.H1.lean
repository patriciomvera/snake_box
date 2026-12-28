import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s2473765 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3359031) (lf 286725) (lf 286725)) (node (lf 127005338427555) (lf 16108011632) (lf 127005338427555) (lf 127005338427555)) (lf 106115691421881) (lf 141302345490593)) (node (node (lf 1695903) (lf 3473761) (lf 1695903) (lf 1695903)) (lf 15906349229) (lf 1646665) (lf 1941613)) (node (node (lf 119307817394327) (lf 1884165) (lf 119307817394327) (lf 119307817394327)) (lf 11363464596172608782356) (lf 14027448523) (lf 141303419314353)) (node (node (lf 12819095703) (lf 131951596797976) (lf 12819095703) (lf 12819095703)) (lf 35738222026797) (lf 22951804950) (lf 3326211))) (node (node (node (lf 303109) (lf 3473729) (lf 303109) (lf 303109)) (lf 128104984289445) (lf 9445602264933595545760) (lf 6644342821)) (node (node (lf 1812127763) (lf 3375473) (lf 1812127763) (lf 1812127763)) (lf 11745452199) (lf 8560262138234951729288) (lf 8389500973)) (node (node (lf 32437673615379) (lf 12482723847) (lf 32437673615379) (lf 32437673615379)) (lf 1396146674166186006) (lf 62127843418185) (lf 17249018073)) (node (node (lf 106113677893785) (lf 116560312827956) (lf 106113677893785) (lf 106113677893785)) (lf 95509714830349899919622172) (lf 1794139) (lf 3162383))) (node (node (node (lf 79790579942186610048679940) (lf 3195211) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 58827831861283) (lf 13624729795) (lf 132506789404841)) (node (node (lf 83418980732527781374738436) (lf 3391869) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 91882494649641645491191824) (lf 129206509461699) (lf 7584211023)) (node (node (lf 1286173) (lf 16912539772) (lf 1286173) (lf 1286173)) (lf 136902151184565) (lf 8855446076609906966672) (lf 140754468831420)) (node (node (lf 87650737709102135901454371) (lf 16644522042) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100905971869) (lf 53332555817037) (lf 3277083))) (node (node (node (lf 1679517) (lf 3408215) (lf 1679517) (lf 1679517)) (lf 3020251173) (lf 918844288368394372) (lf 59930565173291)) (node (node (lf 1677910035) (lf 1187973) (lf 1677910035) (lf 1677910035)) (lf 434227) (lf 7315628109) (lf 1974385)) (node (node (lf 12684861589) (lf 1884305) (lf 12684861589) (lf 12684861589)) (lf 32439015923739) (lf 1531274456545771588) (lf 141303956250849)) (node (node (lf 99517413499043) (lf 128657088397396) (lf 99517413499043) (lf 99517413499043)) (lf 516143) (lf 105181121531399715726917660) (lf 3522857)))) (node (node (node (node (lf 1335429) (lf 3506487) (lf 1335429) (lf 1335429)) (node (lf 1035923583015338118) (lf 16644915306) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 106115691389089) (lf 1013431976446263456)) (node (node (lf 270353) (lf 3391845) (lf 270353) (lf 270353)) (lf 3288719399) (lf 1477224663142137864) (lf 62129722712109)) (node (node (lf 119307280490633) (lf 16107217008) (lf 119307280490633) (lf 119307280490633)) (lf 103916265447573) (lf 13893198023) (lf 9445818464107210014896)) (node (node (lf 1318945) (lf 102265856147496) (lf 1318945) (lf 1318945)) (lf 33539064504349) (lf 123709622493337) (lf 3482023))) (node (node (node (lf 1351813) (lf 3178821) (lf 1351813) (lf 1351813)) (lf 6789194545579406164104) (lf 1597507) (lf 1603340847549022244)) (node (node (lf 10403094675) (lf 3482023) (lf 10403094675) (lf 10403094675)) (lf 16040452263) (lf 43435877294147) (lf 139104127639757)) (node (node (lf 10404368998033204142098) (lf 14228185172) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4362543157) (lf 101553901283135817486237712) (lf 16711884985)) (node (node (lf 7084274890716363292816) (lf 128654940913716) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139101174472891) (lf 50033349713947) (lf 3293455))) (node (node (node (lf 7379382255801213173892) (lf 3391821) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 129204361732267) (lf 46734412128323) (lf 136905372803273)) (node (node (lf 99516339626131) (lf 3506557) (lf 99516339626131) (lf 99516339626131)) (lf 106114751783081) (lf 1053955576194228418) (lf 13503521126143666798638)) (node (node (lf 6241361947) (lf 12080021521) (lf 6241361947) (lf 6241361947)) (lf 106115288604825) (lf 5704933443) (lf 3129454)) (node (node (lf 93469629776035) (lf 123158187999296) (lf 93469629776035) (lf 93469629776035)) (lf 9298023808193998979228) (lf 68725718605909) (lf 3424547))) (node (node (node (lf 385041) (lf 3539287) (lf 385041) (lf 385041)) (lf 4094009381) (lf 1630279) (lf 13355938164705535475754)) (node (node (lf 188435) (lf 12080021509) (lf 188435) (lf 188435)) (lf 483379) (lf 15906480331) (lf 1657386792661942320)) (node (node (lf 2214846487) (lf 16912449553) (lf 2214846487) (lf 2214846487)) (lf 11584825526706189451290) (lf 12544200348022960848916) (lf 1157563659344281824)) (node (node (lf 810740302977712260) (lf 123159932829786) (lf 810740302977712260) (lf 810740302977712260)) (lf 105565935583406) (lf 123160269275294) (lf 3309867)))) (node (node (node (node (lf 1597575) (lf 3440955) (lf 1597575) (lf 1597575)) (node (lf 31339370061863) (lf 16913465468) (lf 31339370061863) (lf 31339370061863)) (lf 106115557171361) (lf 1153045214162190496)) (node (node (lf 1319057) (lf 3539301) (lf 1319057) (lf 1319057)) (lf 7449468971) (lf 119311039013061) (lf 68726792478797)) (node (node (lf 7969714099905612644488) (lf 16912523388) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103366442524820) (lf 16040714439) (lf 9445818463007429755056)) (node (node (lf 53330676293661) (lf 123156577386536) (lf 53330676293661) (lf 53330676293661)) (lf 35738221977645) (lf 136904298930377) (lf 3178761))) (node (node (node (lf 319495) (lf 3227975) (lf 319495) (lf 319495)) (lf 8560118009301034123400) (lf 6644342851) (lf 15638257831)) (node (node (lf 29138736029715) (lf 3473779) (lf 29138736029715) (lf 29138736029715)) (lf 35737416622121) (lf 12175256455500821782594) (lf 1135039063399416012)) (node (node (lf 102814874558611) (lf 1884295) (lf 102814874558611) (lf 102814874558611)) (lf 4362543129) (lf 132505178595529) (lf 2072701)) (node (node (lf 2617548835) (lf 105565599039546) (lf 2617548835) (lf 2617548835)) (lf 139100906021037) (lf 1558295504352788506) (lf 3277077))) (node (node (node (lf 630801) (lf 3342673) (lf 630801) (lf 630801)) (lf 102816082649251) (lf 5167980613) (lf 1117024664621465800)) (node (node (lf 117108525703317) (lf 3408255) (lf 117108525703317) (lf 117108525703317)) (lf 132503030833321) (lf 5167996997) (lf 132507192058063)) (node (node (lf 4093878293) (lf 12885426193) (lf 4093878293) (lf 4093878293)) (lf 864792845361676440) (lf 679955) (lf 25636487230)) (node (node (lf 3557072931) (lf 16644571200) (lf 3557072931) (lf 3557072931)) (lf 4362592303) (lf 53332555767885) (lf 3309861))) (node (node (node (lf 647215) (lf 3490139) (lf 647215) (lf 647215)) (lf 11611234469) (lf 12027628456416746422278) (lf 131407546245291)) (node (node (lf 86871620378758) (lf 12885991488) (lf 86871620378758) (lf 86871620378758)) (lf 1482805) (lf 1062963875027697860) (lf 132507192107217)) (node (node (lf 4228112407) (lf 102264782405656) (lf 4228112407) (lf 4228112407)) (lf 103916399583387) (lf 118761551593620) (lf 1157561459784024256)) (node (node (lf 25841275035683) (lf 16644784218) (lf 25841275035683) (lf 25841275035683)) (lf 105015844126878) (lf 193520556802080) (lf 3260721)))) (node (node (node (node (lf 873787397950718084) (lf 3350935) (lf 873787397950718084) (lf 873787397950718084)) (lf 10920724719606218129416) (lf 141300197728417) (lf 7181459523)) (node (node (lf 1543675923) (lf 3211631) (lf 1543675923) (lf 1543675923)) (lf 11879702699) (lf 128107668971721) (lf 7584194605)) (node (node (lf 7969822190145161560200) (lf 11274616839) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4228325399) (lf 53331750412361) (lf 203416228479026)) (node (node (lf 123705863954589) (lf 16644374568) (lf 123705863954589) (lf 123705863954589)) (lf 68723839311901) (lf 1117015867454554312) (lf 3244301))) (node (node (node (lf 1368199) (lf 3424585) (lf 1368199) (lf 1368199)) (lf 32438613270563) (lf 6644392003) (lf 15503777959)) (node (node (lf 29139004497941) (lf 3449251) (lf 29139004497941) (lf 29139004497941)) (lf 62126769446957) (lf 120410282221763) (lf 1135039063399170220)) (node (node (lf 120409073901723) (lf 16107233392) (lf 120409073901723) (lf 120409073901723)) (lf 31339638497305) (lf 132506252353741) (lf 208915598639164)) (node (node (lf 3422871587) (lf 123157785346106) (lf 3422871587) (lf 3422871587)) (lf 139101174472885) (lf 122060489179290) (lf 3522841))) (node (node (node (lf 630829) (lf 3473749) (lf 630829) (lf 630829)) (lf 837765199746654370) (lf 112713432342723) (lf 1117024664621220008)) (node (node (lf 7822122132367603810436) (lf 3539327) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 8855234388183685070992) (lf 6241787981) (lf 1080995317913796814)) (node (node (lf 10537361557) (lf 14630920282) (lf 10537361557) (lf 10537361557)) (lf 34638710399003) (lf 51132995625029) (lf 141304224751809)) (node (node (lf 3557138469) (lf 16644636744) (lf 3557138469) (lf 3557138469)) (lf 4362592287) (lf 68725987057693) (lf 3309863))) (node (node (node (lf 1302663) (lf 3318163) (lf 1302663) (lf 1302663)) (lf 12685025453) (lf 127007486173379) (lf 130857723322538)) (node (node (lf 10330428900450345598996) (lf 14630469637) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 29140480991253) (lf 7449747535) (lf 132507057856721)) (node (node (lf 14966595743) (lf 119856968712216) (lf 14966595743) (lf 14966595743)) (lf 103366643761306) (lf 5570617367) (lf 3219847)) (node (node (lf 10846892702916925472774) (lf 131956428636256) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 11806208975238779568176) (lf 141302345490649) (lf 3424565))))) (node (node (node (node (node (lf 286739) (lf 3408183) (lf 286739) (lf 286739)) (node (lf 783718705347707014) (lf 2031846) (lf 783718705347707014) (lf 783718705347707014)) (lf 106115691421857) (lf 123709622460577)) (node (node (lf 1695919) (lf 3490145) (lf 1695919) (lf 1695919)) (lf 8707709976289488486564) (lf 44535120453701) (lf 7584194667)) (node (node (lf 101715631349909) (lf 1884293) (lf 101715631349909) (lf 101715631349909)) (lf 11363446580124630417428) (lf 14027448519) (lf 132506789224625)) (node (node (lf 14966579351) (lf 16644243480) (lf 14966579351) (lf 14966579351)) (lf 35738222026781) (lf 188021991850006) (lf 3350935))) (node (node (node (lf 565253) (lf 3522881) (lf 565253) (lf 565253)) (lf 101716705222793) (lf 9445602264933595480224) (lf 195720318304324)) (node (node (lf 3422740499) (lf 3408241) (lf 3422740499) (lf 3422740499)) (lf 12819226795) (lf 8560262142083443769480) (lf 139104396091627)) (node (node (lf 50031738740763) (lf 12885426183) (lf 50031738740763) (lf 50031738740763)) (lf 1396149973103722518) (lf 62128917192781) (lf 17249018041)) (node (node (lf 123705863938201) (lf 119858847760436) (lf 123705863938201) (lf 123705863938201)) (lf 106115557187765) (lf 51133398278219) (lf 3211535))) (node (node (node (lf 79791760533807327459983364) (lf 3244363) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 10994520702001000833058) (lf 111063963566275) (lf 136904835915977)) (node (node (lf 86321931657363) (lf 3416479) (lf 86321931657363) (lf 86321931657363)) (lf 91882494649641645356941328) (lf 129207314800843) (lf 7584210991)) (node (node (lf 2214830107) (lf 10200743953) (lf 2214830107) (lf 2214830107)) (lf 101716973658265) (lf 8855446076609906933904) (lf 17181941948)) (node (node (lf 11208532131) (lf 138550948364346) (lf 11208532131) (lf 11208532131)) (lf 7084401006900703232156) (lf 68725987057755) (lf 3178785))) (node (node (node (lf 1679533) (lf 3424599) (lf 1679533) (lf 1679533)) (lf 7315234859) (lf 954873085387358340) (lf 59930564976683)) (node (node (lf 2080579607) (lf 10201636888) (lf 2080579607) (lf 2080579607)) (lf 3959857203) (lf 100344827939109294114947140) (lf 62129856946257)) (node (node (lf 846764701413228692) (lf 16107044881) (lf 846764701413228692) (lf 846764701413228692)) (lf 11584834534455804051498) (lf 12544200348022960848916) (lf 141303956250817)) (node (node (lf 99517413531813) (lf 131955623329876) (lf 99517413531813) (lf 99517413531813)) (lf 516127) (lf 105181121517887267174711324) (lf 3162411)))) (node (node (node (node (lf 1597573) (lf 3522871) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 138554169589866) (lf 1384489) (lf 1384489)) (lf 141300197744825) (lf 1153045214564909216)) (node (node (lf 401425) (lf 3424613) (lf 401425) (lf 401425)) (lf 4228259887) (lf 114912455614661) (lf 8389501035)) (node (node (lf 119309428007061) (lf 2031621) (lf 119309428007061) (lf 119309428007061)) (lf 101716973625493) (lf 14966972619) (lf 8892402629997261095088)) (node (node (lf 53328528793625) (lf 105564391079976) (lf 53328528793625) (lf 53328528793625)) (lf 68723570860085) (lf 136903762026697) (lf 3514795))) (node (node (node (lf 1613957) (lf 3195205) (lf 1613957) (lf 1613957)) (lf 8560118009301034123428) (lf 4765294659) (lf 195720318058532)) (node (node (lf 10403111059) (lf 3359091) (lf 10403111059) (lf 10403111059)) (lf 16040583343) (lf 58829979623499) (lf 139104127639725)) (node (node (lf 87421711769747) (lf 14630469639) (lf 87421711769747) (lf 87421711769747)) (lf 3825639465) (lf 101553901350691461298487312) (lf 141303956185305)) (node (node (lf 8264866511433774596240) (lf 131953475846196) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 103916399665325) (lf 1558296054712647754) (lf 3326223))) (node (node (node (lf 7379454313395251101828) (lf 3178833) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 102815948431523) (lf 5167947843) (lf 136905372803241)) (node (node (lf 117108525670547) (lf 3539325) (lf 117108525670547) (lf 117108525670547)) (lf 132503030849705) (lf 1053962173398212802) (lf 132507192090855)) (node (node (lf 2214830101) (lf 12080783412) (lf 2214830101) (lf 2214830101)) (lf 136902151184553) (lf 5704933395) (lf 25636487230)) (node (node (lf 1351717) (lf 15436611648) (lf 1351717) (lf 1351717)) (lf 1564735) (lf 51133398294557) (lf 3457315))) (node (node (node (lf 647185) (lf 3359067) (lf 647185) (lf 647185)) (lf 7315234853) (lf 43435608825923) (lf 13355929156955920744490)) (node (node (lf 253975) (lf 12080685108) (lf 253975) (lf 253975)) (lf 417827) (lf 14027432133) (lf 1657386792527724592)) (node (node (lf 4228128799) (lf 16912621692) (lf 4228128799) (lf 4228128799)) (lf 11584834533905444192282) (lf 1531274456545656852) (lf 1157563659344281792)) (node (node (lf 810742502000967812) (lf 15436824666) (lf 810742502000967812) (lf 810742502000967812)) (lf 105565935583390) (lf 122610177917086) (lf 3178801)))) (node (node (node (node (lf 1335443) (lf 3522875) (lf 1335443) (lf 1335443)) (lf 26940786647049) (lf 141300197728441) (lf 876643)) (node (node (lf 1450129) (lf 3359083) (lf 1450129) (lf 1450129)) (lf 4228243495) (lf 128107132035269) (lf 68726792478765)) (node (node (lf 7969822190145161576596) (lf 1105937) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101167217803412) (lf 16040845519) (lf 811091)) (node (node (lf 53330676293657) (lf 15436415016) (lf 53330676293657) (lf 53330676293657)) (lf 35738221977629) (lf 123709622395033) (lf 3211529))) (node (node (node (lf 581639) (lf 3342663) (lf 581639) (lf 581639)) (lf 8560118009301034107016) (lf 5033746499) (lf 16040911047)) (node (node (lf 46730922074131) (lf 3506547) (lf 46730922074131) (lf 46730922074131)) (lf 62125695688745) (lf 12175328513094859710530) (lf 1135039063399415980)) (node (node (lf 120409073885339) (lf 15704342535) (lf 120409073885339) (lf 120409073885339)) (lf 3825541145) (lf 132506252353743) (lf 68726792364093)) (node (node (lf 2885984291) (lf 109963645616186) (lf 2885984291) (lf 2885984291)) (lf 139100906021021) (lf 122610245001371) (lf 3375385))) (node (node (node (lf 630789) (lf 3375445) (lf 630789) (lf 630789)) (lf 129204361715875) (lf 5704851525) (lf 1117024664621465768)) (node (node (lf 117110136316053) (lf 3441023) (lf 117110136316053) (lf 117110136316053)) (lf 132504104607917) (lf 6241755211) (lf 132507192058031)) (node (node (lf 6241361941) (lf 14227767313) (lf 6241361941) (lf 6241361941)) (lf 1116998273120764072) (lf 6107586627) (lf 25636487230)) (node (node (lf 29140078370853) (lf 138551351017536) (lf 29140078370853) (lf 29140078370853)) (lf 4362592287) (lf 68725987057749) (lf 3162407))) (node (node (node (lf 9961593105864873607174) (lf 3178845) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12684992683) (lf 113812943986883) (lf 130307900137643)) (node (node (lf 86871553228934) (lf 13422862408) (lf 86871553228934) (lf 86871553228934)) (lf 31339638579221) (lf 1695823) (lf 132507192107185)) (node (node (lf 10805829787) (lf 105563317338136) (lf 10805829787) (lf 10805829787)) (lf 105015911211163) (lf 14497259668) (lf 3162371)) (node (node (lf 2751782947) (lf 138553095848026) (lf 2751782947) (lf 2751782947)) (lf 1581121) (lf 1585320401323032608) (lf 3309873)))) (node (node (node (node (lf 1089541) (lf 3375425) (lf 1089541) (lf 1089541)) (lf 97318121824421) (lf 141300197630113) (lf 7181459491)) (node (node (lf 1812111379) (lf 3285391) (lf 1812111379) (lf 1812111379)) (lf 11879702695) (lf 8560262142083443769540) (lf 68727060930637)) (node (node (lf 1269787) (lf 11275395112) (lf 1269787) (lf 1269787)) (lf 4228276247) (lf 62127843434569) (lf 2040039)) (node (node (lf 106113677910169) (lf 138549740404776) (lf 106113677910169) (lf 106113677910169)) (lf 68723570810925) (lf 1008925627771322520) (lf 3260685))) (node (node (node (lf 1630343) (lf 3457353) (lf 1630343) (lf 1630343)) (lf 58827831877675) (lf 97322144410151951708749891) (lf 1071984270166769830)) (node (node (lf 46732801155093) (lf 3187075) (lf 46732801155093) (lf 46732801155093)) (lf 62126769446953) (lf 129206375243971) (lf 1957999)) (node (node (lf 120409073868947) (lf 2031623) (lf 120409073868947) (lf 120409073868947)) (lf 35737953443865) (lf 132506252353737) (lf 1711436585126035516)) (node (node (lf 6644097059) (lf 15436562490) (lf 6644097059) (lf 6644097059)) (lf 139101174472877) (lf 14698496154) (lf 3162395))) (node (node (node (lf 9887797121271134814212) (lf 3490133) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1053937981860438178) (lf 117111478853827) (lf 1925227)) (node (node (lf 7822230220957683957892) (lf 1105925) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 8855301943827497320592) (lf 7315529805) (lf 1080995317913796782)) (node (node (lf 12684861595) (lf 15033171985) (lf 12684861595) (lf 12684861595)) (lf 33539064487979) (lf 51132995624981) (lf 141304224686305)) (node (node (lf 88253503491431971867082756) (lf 119860995244116) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 516155) (lf 68725718556749) (lf 3375401))) (node (node (node (lf 1433735) (lf 3375457) (lf 1433735) (lf 1433735)) (lf 15906250925) (lf 927851487757353094) (lf 1071986469458493610)) (node (node (lf 10330428896601853558792) (lf 14630821978) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 33538930286629) (lf 5302214727) (lf 141303419347153)) (node (node (lf 10671579287) (lf 123155503644696) (lf 10671579287) (lf 10671579287)) (lf 104466155389082) (lf 22951903302) (lf 3227907)) (node (node (lf 96218610196643) (lf 16644833376) (lf 96218610196643) (lf 96218610196643)) (lf 11806208975238779568160) (lf 123710025179297) (lf 3473717))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3424567) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1035920284480454790) (lf 16913318012) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 141300197744829) (lf 141302345375905)) (node (node (lf 927837191354318982) (lf 3514795) (lf 927837191354318982) (lf 927837191354318982)) (lf 1433647) (lf 12101424440460528091144) (lf 68727060930667)) (node (node (lf 119307817394325) (lf 15704563818) (lf 119307817394325) (lf 119307817394325)) (lf 11363464594523139899412) (lf 14966989007) (lf 141303419117745)) (node (node (lf 14966841503) (lf 138548666662936) (lf 14966841503) (lf 14966841503)) (lf 68723839311931) (lf 123709622493385) (lf 3416479))) (node (node (node (lf 1122437) (lf 3547567) (lf 1122437) (lf 1122437)) (lf 128105521225897) (lf 9445602264933327044768) (lf 195720318304292)) (node (node (lf 5570256915) (lf 3441009) (lf 5570256915) (lf 5570256915)) (lf 16040452267) (lf 8560262142083443753096) (lf 132507057873101)) (node (node (lf 50031738707987) (lf 12886007872) (lf 50031738707987) (lf 50031738707987)) (lf 1396149972701069334) (lf 62128917192777) (lf 16712016089)) (node (node (lf 123708011454621) (lf 123157382692916) (lf 123708011454621) (lf 123708011454621)) (lf 106115557187757) (lf 51133398278171) (lf 3244303))) (node (node (node (lf 110512261243017) (lf 3260747) (lf 110512261243017) (lf 110512261243017)) (lf 10994736874783114616866) (lf 1613893) (lf 136904835915945)) (node (node (lf 99516071190675) (lf 3441021) (lf 99516071190675) (lf 99516071190675)) (lf 106114751783085) (lf 129207314768067) (lf 7449960527)) (node (node (lf 1946378261) (lf 10201735192) (lf 1946378261) (lf 1946378261)) (lf 136901614280873) (lf 696403) (lf 140754468831420)) (node (node (lf 11476967587) (lf 116561118134336) (lf 11476967587) (lf 11476967587)) (lf 9298023808194401632412) (lf 53332555816989) (lf 3211553))) (node (node (node (lf 918828892453732484) (lf 3473751) (lf 918828892453732484) (lf 918828892453732484)) (lf 3288703013) (lf 954875284410613892) (lf 61030076604459)) (node (node (lf 2080579607) (lf 11274616837) (lf 2080579607) (lf 2080579607)) (lf 3557187619) (lf 14027432139) (lf 1657386792662171728)) (node (node (lf 1302559) (lf 2031633) (lf 1302559) (lf 1302559)) (lf 11584834534455804051482) (lf 1531274456545771540) (lf 141303956119745)) (node (node (lf 6641602578041397330052) (lf 16644735060) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691405487) (lf 123710025195727) (lf 3195179)))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 1204359) (lf 1204359)) (node (lf 26940786663461) (lf 16644964464) (lf 26940786663461) (lf 26940786663461)) (lf 106115691323553) (lf 1153045214564843680)) (node (node (lf 663569) (lf 3457381) (lf 663569) (lf 663569)) (lf 3154468903) (lf 119311039013063) (lf 7315742797)) (node (node (lf 101715631349897) (lf 2031749) (lf 101715631349897) (lf 101715631349897)) (lf 103915996881045) (lf 16040714443) (lf 9445818464107209818288)) (node (node (lf 53330676293663) (lf 116559507521576) (lf 53330676293663) (lf 53330676293663)) (lf 68723570860077) (lf 119311307448473) (lf 3547567))) (node (node (node (lf 73735) (lf 3342661) (lf 73735) (lf 73735)) (lf 8560081976655523119240) (lf 5033730115) (lf 16040927463)) (node (node (lf 84672462880915) (lf 3391859) (lf 84672462880915) (lf 84672462880915)) (lf 8781505959783715651750) (lf 58829979639883) (lf 139104396091597)) (node (node (lf 102815008792731) (lf 15033491552) (lf 102815008792731) (lf 102815008792731)) (lf 3825639449) (lf 114912858317001) (lf 141303956054201)) (node (node (lf 8265006124671624773776) (lf 16644472884) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 103916399665309) (lf 1558296054712647706) (lf 3178773))) (node (node (node (lf 237585) (lf 3211601) (lf 237585) (lf 237585)) (lf 129204227498147) (lf 5704818755) (lf 132506789159081)) (node (node (lf 117110136283283) (lf 3359103) (lf 117110136283283) (lf 117110136283283)) (lf 132504104607919) (lf 1679437) (lf 132507192090831)) (node (node (lf 4093911069) (lf 12482723857) (lf 4093911069) (lf 4093911069)) (lf 136902151184537) (lf 745555) (lf 3129406)) (node (node (lf 29139809902627) (lf 128655746220096) (lf 29139809902627) (lf 29139809902627)) (lf 4362592315) (lf 68725718605901) (lf 3195173))) (node (node (node (lf 385055) (lf 3391835) (lf 385055) (lf 385055)) (lf 7315365933) (lf 4899528771) (lf 13355938164155175485482)) (node (node (lf 87421443301523) (lf 12482723845) (lf 87421443301523) (lf 87421443301523)) (lf 417811) (lf 15906513101) (lf 132507192107241)) (node (node (lf 2080595991) (lf 92369177608216) (lf 2080595991) (lf 2080595991)) (lf 105016045559979) (lf 119311307415701) (lf 1157563659344150720)) (node (node (lf 810742502202318980) (lf 128657491050586) (lf 810742502202318980) (lf 810742502202318980)) (lf 864796144299262110) (lf 1843297) (lf 3211569)))) (node (node (node (node (lf 1597587) (lf 3195197) (lf 1597587) (lf 1597587)) (lf 10920724719606218145828) (lf 106115557105825) (lf 811075)) (node (node (lf 1712273) (lf 3391851) (lf 1712273) (lf 1712273)) (lf 7449468967) (lf 128107668906181) (lf 8389533805)) (node (node (lf 7969822186296669536392) (lf 1187975) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103366241058964) (lf 8781650092566125297862) (lf 811059)) (node (node (lf 87045020344130017658339344) (lf 128654135607336) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723839311925) (lf 136904298930329) (lf 3178765))) (node (node (node (lf 1122439) (lf 3375433) (lf 1122439) (lf 1122439)) (lf 1400875) (lf 6644359235) (lf 16040911015)) (node (node (lf 29139004465171) (lf 3539315) (lf 29139004465171) (lf 29139004465171)) (lf 62126769446959) (lf 120410416455883) (lf 1080994218401956012)) (node (node (lf 102815008776339) (lf 15704580202) (lf 102815008776339) (lf 102815008776339)) (lf 35737953542185) (lf 123709085556937) (lf 208915598770268)) (node (node (lf 6644080675) (lf 116560715481146) (lf 6644080675) (lf 6644080675)) (lf 106115557138605) (lf 14899962058) (lf 3408153))) (node (node (node (lf 368669) (lf 3391829) (lf 368669) (lf 368669)) (lf 129205167055019) (lf 5704884293) (lf 1080992019110232232)) (node (node (lf 117110136348821) (lf 3473791) (lf 117110136348821) (lf 117110136348821)) (lf 132504104607913) (lf 7315497035) (lf 131407411994831)) (node (node (lf 6241624093) (lf 14228267092) (lf 6241624093) (lf 6241624093)) (lf 1116998273120665752) (lf 6107586579) (lf 141304224751857)) (node (node (lf 3020234789) (lf 119860189937736) (lf 3020234789) (lf 3020234789)) (lf 532543) (lf 53332555767837) (lf 3211559))) (node (node (node (lf 1302673) (lf 3277149) (lf 1302673) (lf 1302673)) (lf 15906218155) (lf 127007083520195) (lf 131407411765419)) (node (node (lf 1253401) (lf 14227767301) (lf 1253401) (lf 1253401)) (lf 33538661834789) (lf 5436465227) (lf 141303419363561)) (node (node (lf 10805829783) (lf 109961363914776) (lf 10805829783) (lf 10805829783)) (lf 104466222637226) (lf 118761551593620) (lf 3187075)) (node (node (lf 3154452519) (lf 15436873824) (lf 3154452519) (lf 3154452519)) (lf 35738356260897) (lf 193520556703776) (lf 3375413)))) (node (node (node (node (lf 73733) (lf 3408193) (lf 73733) (lf 73733)) (lf 101716168335525) (lf 7121298999747529801888) (lf 7315677253)) (node (node (lf 3422724115) (lf 3309935) (lf 3422724115) (lf 3422724115)) (lf 12819243183) (lf 7969930299079227113608) (lf 68727060930605)) (node (node (lf 32437673631771) (lf 12080021511) (lf 32437673631771) (lf 32437673631771)) (lf 1396149973103820838) (lf 62128917192783) (lf 2031846)) (node (node (lf 123705863954585) (lf 102266661453876) (lf 123705863954585) (lf 123705863954585)) (lf 68723570810909) (lf 1117012018828214424) (lf 3293453))) (node (node (node (lf 1122313) (lf 3490121) (lf 1122313) (lf 1122313)) (lf 58827026554915) (lf 13356277955) (lf 136905372803303)) (node (node (lf 46732801187861) (lf 3219847) (lf 46732801187861) (lf 46732801187861)) (lf 91880723694654925561987088) (lf 129207314784459) (lf 7584211051)) (node (node (lf 837756402579759250) (lf 2031751) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288703145) (lf 8265082710607389065360) (lf 141304224653501)) (node (node (lf 3422904355) (lf 128655343566906) (lf 3422904355) (lf 3422904355)) (lf 139101174472861) (lf 122060489179290) (lf 3195163))) (node (node (node (lf 1286289) (lf 3539285) (lf 1286289) (lf 1286289)) (lf 1417261) (lf 117111747289283) (lf 61030211084363)) (node (node (lf 1237015) (lf 1089543) (lf 1237015) (lf 1237015)) (lf 8855301943827497287824) (lf 6241755205) (lf 1080995317645164718)) (node (node (lf 10805813397) (lf 15033573472) (lf 10805813397) (lf 10805813397)) (lf 33539064422427) (lf 46734814781461) (lf 141304224686273)) (node (node (lf 95119098552483) (lf 123159530176596) (lf 95119098552483) (lf 95119098552483)) (lf 4228341807) (lf 68725718556701) (lf 3408169))) (node (node (node (lf 1695879) (lf 3408225) (lf 1695879) (lf 1695879)) (lf 12684992677) (lf 1035941177416278150) (lf 129758144315562)) (node (node (lf 10330428900450345598984) (lf 15033171973) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 33538930286613) (lf 7449731147) (lf 141303419347121)) (node (node (lf 12819095707) (lf 15436283928) (lf 12819095707) (lf 12819095707)) (lf 1548349) (lf 22951903254) (lf 3260675)) (node (node (lf 127004935774371) (lf 138553498501216) (lf 127004935774371) (lf 127004935774371)) (lf 11806208975238779502624) (lf 141302345490641) (lf 3506485))))) (node (node (node (node (node (lf 1204357) (lf 3473719) (lf 1204357) (lf 1204357)) (node (lf 1035923583082487942) (lf 131957099724906) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 106115691389105) (lf 1153045214564909264)) (node (node (lf 139273) (lf 3375461) (lf 139273) (lf 139273)) (lf 3288719403) (lf 1477220814650114056) (lf 62129722712141)) (node (node (lf 101715094446217) (lf 16107044869) (lf 101715094446217) (lf 101715094446217)) (lf 11363464596172608667668) (lf 16040730831) (lf 9445818464107210014928)) (node (node (lf 8191210140627843104918) (lf 98967321215016) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504365) (lf 136904298930389) (lf 3449251))) (node (node (node (lf 1220741) (lf 3424579) (lf 1220741) (lf 1220741)) (lf 128104984289417) (lf 9445602263833815416992) (lf 195719646969892)) (node (node (lf 10134659219) (lf 3457393) (lf 10134659219) (lf 10134659219)) (lf 12819226791) (lf 1663051) (lf 132507057873069)) (node (node (lf 10404224882845128286226) (lf 13422878792) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1515577) (lf 101553310987325458780586000) (lf 16712016057)) (node (node (lf 123708011454617) (lf 15436513332) (lf 123708011454617) (lf 123708011454617)) (lf 106115557187741) (lf 51133398212635) (lf 3260687))) (node (node (node (lf 6198790635083801870468) (lf 3342667) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 102816082665643) (lf 4899512387) (lf 128108608430249)) (node (node (lf 117108257235091) (lf 3473789) (lf 117108257235091) (lf 117108257235091)) (lf 132503030849709) (lf 981897982156300482) (lf 7449960495)) (node (node (lf 4093878299) (lf 11274616849) (lf 4093878299) (lf 4093878299)) (lf 136901614280857) (lf 6107603027) (lf 16980476092)) (node (node (lf 11476983971) (lf 119859653066816) (lf 11476983971) (lf 11476983971)) (lf 9298010295745849426076) (lf 51133398294605) (lf 3277089))) (node (node (node (lf 253969) (lf 3490135) (lf 253969) (lf 253969)) (lf 4094042157) (lf 954875284611965060) (lf 13355938164705535475786)) (node (node (lf 204823) (lf 11275378728) (lf 204823) (lf 204823)) (lf 3557187603) (lf 13758980293) (lf 1657386792662171696)) (node (node (lf 2214846491) (lf 2031761) (lf 2214846491) (lf 2214846491)) (lf 11584834534455803985946) (lf 1531270608053633044) (lf 141303419248833)) (node (node (lf 774711505958748292) (lf 138552693194836) (lf 774711505958748292) (lf 774711505958748292)) (lf 106115691405471) (lf 123710025195679) (lf 3260715)))) (node (node (node (node (lf 1335431) (lf 3391803) (lf 1335431) (lf 1335431)) (node (lf 31338833174565) (lf 138554572243056) (lf 31338833174565) (lf 31338833174565)) (lf 141300197744817) (lf 9445746397715736690848)) (node (node (lf 1187977) (lf 3506533) (lf 1187977) (lf 1187977)) (lf 4228243499) (lf 128106595147913) (lf 7315742765)) (node (node (lf 6789122479188201341064) (lf 16912449541) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103366442524836) (lf 14966972615) (lf 9445818464106941382832)) (node (node (lf 53328528777241) (lf 119858042454056) (lf 53328528777241) (lf 53328528777241)) (lf 68723570860061) (lf 136903762026649) (lf 3383707))) (node (node (node (lf 188423) (lf 3211591) (lf 188423) (lf 188423)) (lf 8560118005452542083208) (lf 5570601027) (lf 15638257863)) (node (node (lf 1220629) (lf 3424627) (lf 1220629) (lf 1220629)) (lf 1450033) (lf 58829979607107) (lf 139104396091565)) (node (node (lf 120407194837147) (lf 1884167) (lf 120407194837147) (lf 120407194837147)) (lf 4362543145) (lf 123709085573321) (lf 1153058409375531192)) (node (node (lf 1335331) (lf 138550545711156) (lf 1335331) (lf 1335331)) (lf 139100906021045) (lf 1558296054712582170) (lf 3227925))) (node (node (node (lf 368657) (lf 3244369) (lf 368657) (lf 368657)) (lf 129205167038635) (lf 46734412161093) (lf 136904835670185)) (node (node (lf 99516339658901) (lf 3383707) (lf 99516339658901) (lf 99516339658901)) (lf 106114751766697) (lf 5436448843) (lf 132507192090799)) (node (node (lf 6241394717) (lf 12483436602) (lf 6241394717) (lf 6241394717)) (lf 136901614182553) (lf 680003) (lf 25636487230)) (node (node (lf 2751766563) (lf 131954281152576) (lf 2751766563) (lf 2751766563)) (lf 4362592315) (lf 68725718605853) (lf 3227941))) (node (node (node (lf 647199) (lf 3440987) (lf 647199) (lf 647199)) (lf 11879686315) (lf 5302198343) (lf 131407546245323)) (node (node (lf 83573018345606) (lf 12885426181) (lf 83573018345606) (lf 83573018345606)) (lf 3959840803) (lf 15906480325) (lf 141303419363565)) (node (node (lf 4228112411) (lf 98966247473176) (lf 4228112411) (lf 4228112411)) (lf 105016045559963) (lf 14497259716) (lf 1157563658807279808)) (node (node (lf 1368103) (lf 131956025983066) (lf 1368103) (lf 1368103)) (lf 105565935485086) (lf 193520556802128) (lf 3244337)))) (node (node (node (node (lf 1597603) (lf 3277117) (lf 1597603) (lf 1597603)) (lf 10920724715757726105608) (lf 141300197728433) (lf 811043)) (node (node (lf 1204243) (lf 3457387) (lf 1204243) (lf 1204243)) (lf 7449600047) (lf 128106595131529) (lf 7584194637)) (node (node (lf 7969822190145161576584) (lf 10201653272) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 846777897163456660) (lf 1712209) (lf 679987)) (node (node (lf 87046200935750735069642768) (lf 131952670539816) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723839311917) (lf 136903761928345) (lf 3195149))) (node (node (node (lf 1237127) (lf 3408201) (lf 1237127) (lf 1237127)) (lf 32438747504683) (lf 5570650179) (lf 131407143297191)) (node (node (lf 46732801122323) (lf 3252619) (lf 46732801122323) (lf 46732801122323)) (lf 62125695672361) (lf 129206509478091) (lf 1135037413930401964)) (node (node (lf 120407194820755) (lf 16107044871) (lf 120407194820755) (lf 120407194820755)) (lf 35737953542169) (lf 132505178579145) (lf 208915598770236)) (node (node (lf 2886000675) (lf 119859250413626) (lf 2886000675) (lf 2886000675)) (lf 106115557138589) (lf 14899962010) (lf 3424537))) (node (node (node (lf 630813) (lf 3424597) (lf 630813) (lf 630813)) (lf 129205167022243) (lf 97926090784102505085681668) (lf 1117020816129196200)) (node (node (lf 6641530511650192507012) (lf 3506559) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 7084346957107568115856) (lf 5436448837) (lf 131407411994799)) (node (node (lf 10805813403) (lf 14630469649) (lf 10805813403) (lf 10805813403)) (lf 1531963) (lf 1744981) (lf 141304224751841)) (node (node (lf 3557105701) (lf 15436677192) (lf 3557105701) (lf 3557105701)) (lf 4362592303) (lf 68725987057741) (lf 3227943))) (node (node (node (lf 1695889) (lf 3342685) (lf 1695889) (lf 1695889)) (lf 11879686309) (lf 127007486189767) (lf 130857723322570)) (node (node (lf 18143619768341) (lf 14228168788) (lf 18143619768341) (lf 18143619768341)) (lf 33538661834773) (lf 5436465223) (lf 132507192074449)) (node (node (lf 12819112095) (lf 116558433779736) (lf 12819112095) (lf 12819112095)) (lf 104466222637210) (lf 14295793812) (lf 3195139)) (node (node (lf 3154436131) (lf 128657893703776) (lf 3154436131) (lf 3154436131)) (lf 35738356162593) (lf 123710025179345) (lf 3391797)))) (node (node (node (node (lf 172037) (lf 3440961) (lf 172037) (lf 172037)) (lf 128104984289447) (lf 9445602264933595545776) (lf 7315677221)) (node (node (lf 5570207763) (lf 3342703) (lf 5570207763) (lf 5570207763)) (lf 16040468655) (lf 8560226109437932765320) (lf 8389501005)) (node (node (lf 50031738724379) (lf 12080701492) (lf 50031738724379) (lf 50031738724379)) (lf 1396149973103820822) (lf 53331750395977) (lf 17249018089)) (node (node (lf 123708011454623) (lf 105565196386356) (lf 123708011454623) (lf 123708011454623)) (lf 95507501207548606221221916) (lf 1117015867454455960) (lf 3326221))) (node (node (node (lf 40134926082057) (lf 3162443) (lf 40134926082057) (lf 40134926082057)) (lf 58827831894059) (lf 13624713411) (lf 132506789404873)) (node (node (lf 83417800140907063963435012) (lf 3375485) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 91882494582086001678942224) (lf 120410416439491) (lf 62129856929839)) (node (node (lf 981871590655615122) (lf 16912449543) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288703129) (lf 8855378520966094717072) (lf 17181941996)) (node (node (lf 6644129827) (lf 131953878499386) (lf 6644129827) (lf 6644129827)) (lf 139100905971885) (lf 53332555817045) (lf 3244315))) (node (node (node (lf 1417373) (lf 3359063) (lf 1417373) (lf 1417373)) (lf 3288703019) (lf 117111747322053) (lf 61030211084331)) (node (node (lf 1677910035) (lf 1089553) (lf 1677910035) (lf 1677910035)) (lf 8855301943827363070096) (lf 7315497029) (lf 1076488969238724782)) (node (node (lf 12684894365) (lf 1884177) (lf 12684894365) (lf 12684894365)) (lf 34638576115739) (lf 51132995510293) (lf 141304224555201)) (node (node (lf 99517145063587) (lf 15436775508) (lf 99517145063587) (lf 99517145063587)) (lf 4228341791) (lf 105180088500219139439820828) (lf 3424553))) (node (node (node (lf 1433759) (lf 3440993) (lf 1433759) (lf 1433759)) (lf 15906218149) (lf 1035941177349128326) (lf 130857655943338)) (node (node (lf 119307280507029) (lf 15033475168) (lf 119307280507029) (lf 119307280507029)) (lf 11363464596172608782372) (lf 7449731143) (lf 141303419314385)) (node (node (lf 14966579355) (lf 128653061865496) (lf 14966579355) (lf 14966579355)) (lf 35738222026805) (lf 188021991850006) (lf 3293443)) (node (node (lf 127005338443943) (lf 15705358442) (lf 127005338443943) (lf 127005338443943)) (lf 11806208975238511067168) (lf 123710025113761) (lf 3522869))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2312509c43f0ced 0x285639a87878f0e 0x1e8a50bc7a300e5 0x140398777117a) (w 0x286e25f84429433 0x1a5450ec3950e6d 0x28861ed874a943f 0x192511c3a306ed)) (q (w 0x2002512c6ab0d52 0x22ec3ca4a27919e 0x14514c05b0ee6 0x28b6262867c9457) (w 0x2dc3b9c7730009 0x1de43cb4a2f8eea 0x28ce3d18a3180b6 0x72251ac1cb0391))) (q (q (w 0x13a40324a37854e 0x28e633c867f0502 0x28a251dc3b31449 0x214a514c00503b2) (w 0x1ddc0024a3d8f1e 0x29063bc80b7147f 0x290e3c287f70601 0xc7a522ca3d10bd)) (q (w 0x1e244464a4781ce 0x292e09d85b69493 0xddc526c1850b6d 0x29460578564949f) (w 0x16ea529c4e90e7d 0x233c4494a5589d2 0x184c34186689127 0x296612b867e94af)))) (q (q (q (w 0x20a641f88bb1051 0x1252dc0f7063d 0x29763bc87770c2a 0xbfa52fc4530c4d) (w 0x1f9a530c2e30716 0x298e3e087e79136 0x23d2532c3b90e81 0x151c2b345638ac6)) (q (w 0x20c645b883094cf 0x218c534c8b911a5 0x20f63c5883c94d7 0x29b6010801f0605) (w 0xd8c406c78f1019 0x1f5e45b87d694df 0x2332538c5c30e71 0x29243fd4a73919e))) (q (q (w 0x29d646188548ff7 0x216c53bc8850ff9 0x2234454885894f3 0x216a53ec56714f7) (w 0xeec0324a7f8f16 0x1ffe3c687fe8777 0x23343a54a818606 0xb542134a838f1e)) (q (w 0x8c00f8a66950b 0x2a1e46188c094cf 0x15ba2b5c5d30ad5 0xe1439c4a8988ba) (w 0x2a362a285669517 0x1b9a547c023003e 0x2a46466878f1142 0x1092549c3af06ed))))) (q (q (q (q (w 0x23343a64a9585aa 0x1b043a44a978f1e 0x15ec27f87489533 0x2a7654b87f49537) (w 0xfba3dec8bd0f79 0x22ec3dd4a9f830a 0x2004467881a8f77 0x2a8e22f856e9543)) (q (w 0x192534ca690e95 0x230c4444aa58d5e 0x1fde46187f69113 0x2072553c4f90e91) (w 0x28f44664aa98fee 0x2aae1538084947b 0x2ab63a48a7310f5 0x215a557ca8f11e9))) (q (q (w 0x1e1c3fc4ab18f0e 0x2a963568aa49567 0x221a55acab30e71 0x22e43ef4ab794e6) (w 0x1f863c687e08fbf 0xdea55cc3b90e85 0x1a5439a4abb8276 0x2154461887c957b)) (q (w 0x2afe1c5836490ab 0x1e0e03987830f55 0x15aa3d5c3a3061d 0x2a122b5c023003e) (w 0x1a5439b4a85867a 0x205645e88149583 0x1d32561c189022d 0x1c6c4804ac5947a)))) (q (q (q (w 0x2b26467885e958f 0x218a565ca450af5 0x29ac2bd4acd9172 0x1d32568c74d159f) (w 0x2b1c4854ad387aa 0x2b5653988be958f 0x22343134ad78e6a 0x1d2a3c4c8590f12)) (q (w 0xf6c3a6485987aa 0x20ee454883a911b 0x1d2256cc2a90461 0xee41884adb8d76) (w 0xd240d3811695bb 0x2b861de874295bf 0x1cfc35786ad00ca 0xeee1de83ba95c7))) (q (q (w 0x184c50186cb1411 0x2b8e3ae8ae295cb 0x2b9e21f84e708c9 0x1d3a41fc8bb107d) (w 0x12ac515474f879e 0x16ac08f8125095e 0x2ba611d82410b5a 0x1b243d488791139)) (q (w 0x2854445489d80e6 0xc02576c62315d7 0xe5439c4aef8176 0x2bce345873495e3) (w 0x15923b9c7750ee5 0x2bd62a287758176 0x2a323cac79500b5 0x2e41804a8d8176)))))) (q (q (q (q (q (w 0x2be6170831e95ef 0x644519ca3300e5 0x1de42268a3e95f7 0x1dde45e87768ef3) (w 0x184c51fc6830c45 0xc74534880495fb 0x2bfe174871894d3 0x1cda580c7550e7d)) (q (w 0x233c3d94b038d16 0x1a043a348019002 0x2c1e2e98734960b 0xc7a584c75b0e7d) (w 0x1dca585c0e7079a 0x11b42434b0d8a9e 0x11443114b0f888e 0x2c4e06983149623))) (q (q (w 0xf6c21183a9129d 0x1494375494f8796 0x2c5e29286e4962b 0x1d223c3c7871115) (w 0x1e1c5814b198d7a 0x2c7644386249637 0x208a58fc8cd0f1e 0x23641fd878d8f1a)) (q (w 0x2c861e7874c9047 0x1892591c4c90b79 0x2c7c3a44b258c26 0x2582594c6bd164f) (w 0x1af437249618e36 0x15142b24b2b8a4a 0x2cbe1be8746965b 0x2cc630986831651)))) (q (q (q (w 0x17ba599cac90fe9 0x15142b04b358a4a 0x2ce6073857c966f 0x158242fc78f10be) (w 0xaec3734b3b88a6 0x2cce5998300967b 0x259a42fc85f10a5 0x64c2f84b3f92c2)) (q (w 0x2ec42f8b2c9683 0x2cb25a1c54510bf 0x216c5964acb9596 0x1e2e18187fd0f16) (w 0x1ff643088c31159 0x1e3e3c788ab0e31 0x22ae43388851011 0x17c25a2c37f06c9))) (q (q (w 0x1fec52f4b478296 0x20125a4c1d705fe 0x2d2e46988059172 0x2d361ea8ad3063a) (w 0x19da5a7c0bb0605 0x234c3a44b518d02 0xd4c069835496a7 0xfd61fa85f096ab)) (q (w 0xbfa5abc2e105fd 0x2a1c43e4b5983ae 0x2d762f8873916b7 0x1d223f0c7e10431) (w 0x2d8639a8b5f95aa 0x19da5b1cad50e71 0x233c4504b658dba 0x2da63728b67919a))))) (q (q (q (q (w 0x1e163c288c10e69 0x1ce25b5cac910f5 0x2ad417f4b6d8716 0x2dbe3428734956b) (w 0xc7a441c8851105 0xf6c174874d1696 0x1e963d2807296e3 0xf54455c8ab063d)) (q (w 0x2dce07383311672 0xd8a567cacf0e91 0x2dd64618235101e 0xc025bbc6831649) (w 0x229a42dc85b14ee 0x2da458c4a779152 0x2444a74b798d7a 0xd2420e494f8126))) (q (q (w 0x2df635d867896f7 0x202a5bfc6950dc9 0x201418f480b904a 0x5342f84b81918a) (w 0x20e645c88389707 0x1d223dbc8b90f6d 0x2e16433888511ae 0x228a445c8b91115)) (q (w 0x215a5c3c6e50f0a 0x114c50ac561142a 0x215e45c88569713 0x2b4a5c4c6951711) (w 0x22fc466c8cf119a 0x2cb25c6c7351717 0x1e242b04b8f81ee 0x2e4617182fe8f13)))) (q (q (q (w 0x2e4e013802b0aed 0x2e5638c87fd0af5 0x2e5e01381611549 0xbfa5ccc43f0991) (w 0x22ec3d047fb8ff6 0x2bfc3fe8b388f43 0x2bfe0ad85ba8ffb 0xf0a5cdc61313fd)) (q (w 0x114c3c44b9d84f2 0x151c59d478983ae 0x26d44d989b71677 0x2aae01c8aaa9367) (w 0x1c625cfc4830bdd 0x13b429e48ad915a 0xc3c0b080d89743 0x18c1e14ba38626))) (q (q (w 0x13dc2bd4ba580c2 0xf3c1fc4ba78bea 0x26444fc89b90576 0x2eae5b48a209753) (w 0x1ce25d6c3e30e99 0x231443f85d91706 0xfac03f83e89707 0x56c529806487d3)) (q (w 0xfae2db85b50502 0x17c35a4baf8e86 0xf6c1b24bb180c2 0x185422b4bb385d2) (w 0x1aca5dac6250c56 0x28e2358c6b100c6 0x1ace1bd837502b6 0x1b9c39b8a871145))))))) (q (q (q (q (q (q (w 0x2ee63528676976f 0x2eee3b3853b0e1d 0x278a5dec54d13b5 0x1a545db4bbf8d2a) (w 0x5cc0ab81aa9783 0x2f161d184209787 0x8ca5e3c25706e9 0x14d43044bc98396)) (q (w 0x230c46087369797 0x2f3e56a8736979b 0x25da5e8ca6b1671 0x170c39a4bd381ce) (w 0x1142cb811697ab 0x2f66548874897af 0xdd25edc25b06e9 0x1c6c4ef4bdd838e))) (q (q (w 0x43a5f0c9e517bf 0x7140f54be3808a 0x2a40ac80da97cb 0x22e4431857c97cf) (w 0x193c2cb872e90c7 0x2fae1d4874097d3 0x2ce2415c8bd1055 0xdf41ba4bed8e2e)) (q (w 0x2fc612a837497df 0x2fce14582890639 0x1e4c3bbc7770009 0x2fde543886097eb) (w 0x220645388a91101 0x1494453cb690e91 0x1c24276870e97f3 0x2ff6301871097f7)))) (q (q (q (w 0x1cda5ffc5c313b5 0x23045604c018d0a 0x15342bd48c19186 0x16c43c879c9807) (w 0x301634a8b148f3b 0xc02603c1530601 0xc7205cc0b9073a 0x16a604c297052a)) (q (w 0x1cd41ce839b0bae 0xe7439c4c0b8e6e 0x145c2fa4c0d8bb2 0x304613a825a981f) (w 0x1ca609c4b70ced 0x93c1ba47a18f42 0x1a943538064982b 0x306629c860c982f))) (q (q (w 0xab260dc17f06ed 0x1a4402d4c1d848e 0x22f43cb8c0b0d26 0x303436280730f46) (w 0x1e5e0ab84208d27 0x1fe23d1c8c31129 0x225617f87f99172 0x12c2605c6730b75)) (q (w 0x11408c483f907e 0x225e4548896983f 0x19da610c32d148d 0x1c42611c4c30daa) (w 0x1c3a612c7090a0e 0x109a613c5130a0a 0x2d9c3a54c298342 0x181c0d3859c9857))))) (q (q (q (q (w 0xea43a14c2d8c1a 0x30c60228116985f 0x30ce0c9833707f5 0x189261ac26f05b5) (w 0x30de38a82eb03b6 0x30e60ef81e304b5 0x2e62573c02b15cd 0x9c5f34b9989ce)) (q (w 0x2f0e0488bc297cf 0x7a20f2c02903c9 0xa40f341e98052 0x7ae01481ea83cf) (w 0x1182233c02b08cd 0xac23244618056 0x82601c820888cb 0x6b2102c0390409))) (q (q (w 0xa40f641ad8122 0xb6e04982da83db 0x80a079c03701e5 0xe410342038072) (w 0x3be01b80ee840f 0x6aa078c03701e1 0xd402441ab8122 0x11e01a80468093)) (q (w 0xb7a048c0910351 0x24c16e41a98126 0xb5e04982d685bb 0x36a16cc09305b1) (w 0x9c06c40db804e 0x9e01380d681b3 0x150206bc0950a7d 0x25429e42df812a)))) (q (q (q (w 0x12e01a804a8a7b 0x11f2015c02b08c5 0xec23d44638076 0x11f601d847e88f7) (w 0x2e8223fc0950a85 0x24c61a4095812a 0x14fe1a087aa8127 0x2fa2a0c27117c9)) (q (w 0x23429440bf803e 0x14ae046852a8a53 0x10a020c01d0081 0x234293401d803a) (w 0x115e01184568087 0x7e2238c03308e1 0x840ed41f98062 0xaf604582bc83b7))) (q (q (w 0x65a060c01f0181 0x2240ca41978112 0xb0e04582c2832b 0xb0215fc08b057d) (w 0xd3c5eb42c18116 0x150e1a78be88a4f 0x123bdc77b0009 0x1dfc002477d8efa)) (q (w 0x163c080048eff 0x16a3c0c79b00b5 0x1e7c02d47998f32 0x1e6e3d3807280b7) (w 0x702039c7a900e5 0x1f2c0e0479f8f92 0x10ee413843a8383 0x1c62271c84909c5)))))) (q (q (q (q (q (w 0x22bc38c47a79162 0x1f2645987188f53 0x70238cc8b50e31 0x221443341c19152) (w 0x209e44288708f97 0x204a3dcc8250f71 0x233c4354813904a 0x203e461880e904b)) (q (w 0x138a424c8c310d9 0x230c45644e39186 0x1e7e45c879e90cf 0x1ea221dc8b90875) (w 0x22ec3e947a99172 0x1f8e45d87e28fa7 0x1f923e6c8bd0f99 0x22f442047e5917a))) (q (q (w 0x1ebe45b87ae9083 0x1dea3e7c8b70f9d 0x226c3f8477b916e 0x211644d88448fe3) (w 0x1e023bec89b0ef9 0x226c3cd47819136 0x1dfe43c877e8f37 0x12039c87900e5)) (q (w 0x206402d40059032 0xde01b801880b7 0x6203ec07d0031 0xd400c481991b6) (w 0xe601c8018806b 0x6201dc03b0031 0x1ec00c407980f2 0x21ae489801880f7)))) (q (q (q (w 0x62436c9150031 0x24c400c48719236 0x221648b801890f3 0x6244dc91f0031) (w 0x24d400c48a9924e 0x22be49e8018915b 0x62458c92d0031 0x249400c48b39282)) (q (w 0x22de4948018916b 0x21200cc9390031 0x3c042400d801a 0x460088084801f) (w 0x72020c02d0081 0x21c020401d805a 0x76043801c805b 0x11a020c0250091))) (q (q (w 0x940254047804a 0x12e14c80928093 0x2062014c0290a81 0x9401a401b8036) (w 0xd646f886a804b 0x21c2042c8e110d9 0x240c43c408791ce 0x150647188848127)) (q (w 0x22a240cc8eb1135 0x2414456486b91e6 0x21c648688ae90db 0x22ca43cc8ff1161) (w 0x23c445a48859222 0x22a647b88b69137 0x30da00cc9090031 0x220437548ad85c2))))) (q (q (q (q (w 0x170c4db48818be6 0x9c40f248af9372 0x19dc13a867e83cb 0x22ce26284429163) (w 0x22d61e6832f07f1 0x22de171833516b1 0x15ba457c8af0e69 0x22e626284bd08c2)) (q (w 0xc4c188827d03cd 0x298245ec0cd1177 0x7140f248c383ae 0x19dc45886b883cb) (w 0x15e62bc8320919f 0x1cda46dc0610279 0x1a5446188df9566 0x4c45e48e18716))) (q (q (w 0x10fc22e88ce917b 0x239e137867891c7 0x268a478c2d904f6 0x1cdc1c589a50b86) (w 0x1cd2482cabd11e7 0x2412457c8af11e6 0xcc44b648f38d2a 0x7044034905865e)) (q (w 0x46424b80488383 0x12604780489213 0x17a2047c18301e5 0x17a2488c07d00f2) (w 0x144c36e891380fe 0x1a543458a06922b 0x246e3098622922f 0x2b4c4d8491f90da)))) (q (q (q (w 0x249e3458622924b 0x1d42f449299736 0x5fc09e407580ee 0x2496446892480ef) (w 0x3c2496c50508fd 0x142c22140f18306 0x22c412c49318a1e 0x24d6041850b0cfe)) (q (w 0x19e249ccc170ced 0x270249ec257182e 0xaa40e44941911a 0x5e40d54b59854a) (w 0x2f5e21f85ba9743 0xc425f2c0e70b01 0x1c2a5f4c0d5076e 0x28ca248c491092a))) (q (q (w 0x62c61ac5230a3a 0x260c2f885ef031e 0x27ec49d8965141a 0x95c359418f9216) (w 0x141428784a2986f 0x27ec2e189f09877 0x30fe174831c987b 0x15f245bc37f116d)) (q (w 0x185c50c4c418a9a 0x31163de8a169887 0x311e1e78a9d116d 0x16b42b2885710dd) (w 0x1f1c0ca81430296 0x17bc2f88aa70f36 0x652624c5470b7e 0x2ec3b981230f86)))))))) (q (q (q (q (q (q (q (w 0x16b42f8809b028a 0x28aa625c6150c2e 0x18546214c4d870e 0x1e2e05d878a9887) (w 0x21244418c4b1659 0x234446b88570f52 0xb8c623894111a6 0x27044d685bf0a8e)) (q (w 0x27ec4cc893b13e2 0x210a625c9e51216 0x31462598c4f8ef6 0x1744629c4550ac1) (w 0xe1c3b9879518ab 0x185430b80bd016e 0x1fdc43383031722 0x223262bc2e314ea))) (q (q (w 0x23e462b8c5991a2 0x15140eb89571256 0x316e4f4898f0656 0x317623880051065) (w 0x1f1a62fc03309f6 0x13d40ca84b3108a 0x2b2443d85ef0be2 0x2dc0918c5f0af6)) (q (w 0x114c22a80bd0176 0x16ac30a86170c26 0x158459688b70b5a 0x1fdc424886714ce) (w 0x16fc2a382e314ea 0x299e3c087c6908b 0x2ec1c38c61832a 0x22dc5c8811f099e)))) (q (q (q (w 0x1ffc2d685ab165a 0x1f2438c886f14fe 0x75c2a382e30f52 0x2dc62e4c63811a) (w 0xcc2b08b2d08a6 0x313262ec6170c2a 0x2e4408f8125099e 0x20943ff85ad0b56)) (q (w 0x185c62e885310ba 0x75c2a38c630c2a 0xcac04684f70066 0x17bc2f88ac702d2) (w 0x218443e857b0afa 0x21162a385bf108a 0x1cfa626c71b13e9 0x318e529844309de))) (q (q (w 0x2342422c8451899 0x1c6c4c94c4d90ce 0x211662d884518cb 0x1cfc3a183bd1449) (w 0x184c633c9e118b7 0x23dc4aa8c5910ce 0x311c4e289db0a9a 0xb8c422898d13ce)) (q (w 0x31a630b8c5e908b 0x31a443382ef18bd 0x219c30b877698d7 0xf741af84fd142e) (w 0x1f2c46b874d0e92 0x48c0928c6b0af6 0x16b42d58453089a 0x316453a88490ac2))))) (q (q (q (q (w 0x25244d185bf0a8e 0x26844d288e9123a 0x11342384845908a 0x16fc4d985610902) (w 0x26d44db85471372 0x2840a1812698b3 0x215c62c4c6b82d2 0x1f0463585ad10de)) (q (w 0xa5c3c1879b1066 0x1d343a484f702d2 0x15ec2be85ef0be2 0x2484430887d11a2) (w 0x26dc2a385bf129a 0x1efa62cc9b51372 0x49c1728c6b8ef6 0x15f4634816d10ce))) (q (q (w 0x31140934c6d8af6 0x5ac27e829718df 0x21ec3a687490be2 0x31b43e58ac911ae) (w 0x120422680bd016e 0x158459685ad0b56 0x316453a88491366 0x26744db85bf0a8e)) (q (w 0x26d44768921129a 0x211662588451372 0x17d2476c2e310cd 0x2e42490c08d0112) (w 0x25361ac81950672 0x3024d9c71b1409 0xc145c880990672 0x17142e08795070e)))) (q (q (q (w 0x47c4a649b785c6 0x1f1c4db85ad0be2 0x13fc3cd87a10f62 0x248401983dd0e92) (w 0x1ebc3cc494d82e2 0xdf41958b909897 0x316646987f90e86 0x31b64d981d70e9a)) (q (w 0x219c638c8d10e99 0x31941ed8c6c98e7 0x13fc14887a498db 0x48c0928b3d0ef6) (w 0x1a8c1b283631356 0x1d0c39f837d0d02 0x23a64a4891d11d2 0x15ea48ec1251455))) (q (q (w 0x2b344078a7711d2 0x1d3446988d111aa 0x26a462d899f079e 0x1c5430a86170c26) (w 0x23a64a588eb0a9a 0x23ae46982e90f51 0x23a44a4c3db0e9a 0x15346368987135e)) (q (w 0x3043be87b091d3 0x7cc073838918db 0xc7418f8b910606 0x153c2a883db0656) (w 0x234c3fc88050f52 0x316c4f68613111a 0x311c0eb82e3138e 0x263c4ac89a313e6)))))) (q (q (q (q (q (w 0x23a447c892b11f6 0x184c43348e98aae 0x25364a6857c91f7 0x24344b38c5b1411) (w 0x311c4e8861312b3 0x25345ca49ed9332 0x1f2c3c787f510f6 0x1d341e787c9104e)) (q (w 0xb8c2a6886711a2 0x26642ab81d71216 0xf7c1ee8a32929b 0x27b44a689f098eb) (w 0x23a450889ad13f6 0x1e52422c357108a 0x17142e089b703a6 0x20cc3d68471166a))) (q (q (w 0x1d22419c0050ee6 0xf6c18f48e991a2 0x26de3d787be929b 0x26c0b381290182) (w 0xd9461983fb0286 0xd3439749ed8602 0xaec19a83f898ef 0x30cc3c688d898f3)) (q (w 0x220c2f74c7b8e9a 0x31fe0e982fe98fb 0x31e45064c81870e 0x147c2f74c839332) (w 0x219a642c5c10a3f 0x28ca643c6190aa6 0x2de2644c95f125e 0x1dea5bcc6830a4a)))) (q (q (q (w 0x152c3b94c8b8aaa 0x13d42594c8d8a92 0x211c0ca85f3099e 0x185c3bb80050f8a) (w 0x48c21c8c470c26 0x16b42d5811f024a 0xc02648c775191f 0x20943ff85ad06b2)) (q (w 0x2ec3ba885310ba 0x16fc2a382e30672 0x21244418c9086b3 0x234446b88570f52) (w 0x1574313477591a6 0x32022aec3030e26 0x17445184c8185c6 0x75c62b4c918baa))) (q (q (w 0x325640988d89927 0x314264bc6bd1441 0x17bc22a812509ea 0x185c30985ad0b56) (w 0x212444185610c2a 0x234446b88570f52 0x31462df854711a6 0x1184032843f15fd)) (q (w 0x15cc2bb858b09de 0x1da57fc2811726 0x294c2dd8c998152 0x2ebc57f816100ca) (w 0x1d0c39f82811726 0x1d3464a836495ff 0xf0c2db894f0236 0xdf41ab805d00ea))))) (q (q (q (q (w 0x1763a1873f0502 0x2bfa03ac50b1731 0x176171835700ba 0x2b8c4f18b3118cd) (w 0x25540eb8c47138a 0xfac39f48f791ee 0x23dc4c643eb8e86 0xb8c52d405d80ba)) (q (w 0x16c43b85e291ef 0x17c42fa84d9129f 0x1cba4aac90f12d2 0x163c1a685751212) (w 0x25ac0c488f7130a 0xe1c4aa83db015e 0x220c5c883030712 0x234c46b87f9100a))) (q (q (w 0x311c4e981d705c6 0xcac446899b13ce 0xdfc4f648f79336 0x234c3fc82e3079e) (w 0x23643c688d1101e 0x168402e88f69213 0x32642bb405d908a 0xeec52984ef0b76)) (q (w 0x75c5c848f7877a 0x1d0c1be88d30ff2 0x25ae0eb862a92ab 0x28324f6c4450c55) (w 0x259c4ac8ae31632 0x1d341e789d11726 0x2cc24aac99912aa 0x25645718a0d03ae)))) (q (q (q (w 0x255419a896713a2 0x25564f28b931332 0x4a252dc03f0911 0x1f9412283690136) (w 0x5141b24b318f7a 0x3401c4b938602 0x25545084baf8022 0xa1c622405d80ba)) (q (w 0xc041fc809b0252 0xf3c1bf836506c6 0x203c46987f905c6 0x255646c878d11a2) (w 0xe24622c0bd0601 0x15143d44c6785c6 0x1a5c29184e29933 0x113415f85d10952))) (q (q (w 0x1f043bd87f10f02 0x26c0d981290f7e 0xd8c5c8830100e2 0xdfc4aa83f906ca) (w 0x234440782e3079e 0x1fe463388d90f1a 0x6341fd42bf91a6 0x15142be44a986fe)) (q (w 0x12a40ec82be89c7 0x23944a385a11722 0x1fe41bf83cf1232 0xca446c878d11a6) (w 0xafe4c583cf0e9a 0x1ea23f8c24d0cf1 0x30d24aac5490c32 0x326e37386e50566))))))) (q (q (q (q (q (q (w 0x32764908c610be1 0x91264fc16d063d 0x1d0a531c12914c6 0x32863fc8b9106fa) (w 0x272a651c4530c55 0x1d341e78ca58e36 0x31940eb8ca111a6 0x329e38d89029943)) (q (w 0x2232654c11b0b6d 0x2e443fa8cab94e6 0x24ca656c74106fa 0x248462b88dd144a) (w 0x29b431287130c26 0x235c44587f91106 0x2b8417188d311a2 0x2584656888d0d02))) (q (q (w 0x237663281d71942 0x2372499c4830be9 0x91246ecc650656 0x1f043bd87e712aa) (w 0x2a9c2f747e78f7e 0x2b861e789d092c3 0x11262a484490ac1 0x324a62bc43110cd)) (q (w 0x234444587f90aba 0x24ec48582e311a6 0x32860eb874d12ca 0x3282656c6131411) (w 0x328646e899907b6 0x2822657c4530acd 0xcac6504cb18d7a 0x2c7246ec8dd1332)))) (q (q (q (w 0x237402e4b1d8f1e 0x1d3464988d091bb 0x24fc2a283db1943 0xcac4cd890f12d2) (w 0x71c12c493f9336 0x17446e893e838f 0x221c2a2878e80bb 0x1a044fb86130c4a)) (q (w 0xb8c0eb873f18b6 0x272246ec95d11fe 0x264446e88ff988e 0x277457f89fa91bb) (w 0x1744fe895d11ba 0x297202ec84506ae 0x11243bb48458c2e 0x1c6c4d344498f2a))) (q (q (w 0xfaa49fc9ad11bb 0x23de39f874311ee 0x285a02ec05d127d 0x25944b087a10892) (w 0xc040e680b71276 0x2e446338c8114da 0xf741ef82e30716 0x29cc46287f910ae)) (q (w 0x2db44648883117e 0x1fe446144498ba6 0x2db452ec8c512bb 0x32d627f857a9967) (w 0x32de2a580b70ac9 0x319c18080b70251 0x2f41824cb985c6 0x32f654b88be9977))))) (q (q (q (q (w 0x33062e98cbf96da 0x98c537ca6f0fe9 0x1eec3ca4cc39902 0x2db41b285db1972) (w 0x2a1c4078c671902 0x331646988d10ff2 0x912663c6a10f29 0x6fc131879d0fd2)) (q (w 0xd8c2ed85dd0cc2 0x2a1c4078b6d0e6e 0x1d3446988d10f52 0xb8c1c58cc98a8a) (w 0x2042665c95b11fa 0xe2c148836312ba 0x33143a5429185c6 0x23f4171838b0522))) (q (q (w 0x1684665832b12b6 0x1b466442919322 0x330447e895b0522 0xb8c02e838b07b6) (w 0x2e9e0ca8ba68523 0x1e0404d87c10251 0x33161718c810602 0x33262a880a10af9)) (q (w 0x2e4464081cd1455 0x198633082449997 0x2a9c2eb8c610be9 0x14642fa4ccd92c2) (w 0x33460eb8304999f 0x33365188ccd142d 0x334e04c85510af9 0x147a66ac7870e6d)))) (q (q (q (w 0x312c060451f8bae 0x330e1718cc29897 0x335e6068ab30171 0xd940b685d71989) (w 0x2a1c407831f16da 0x234c46887f9100a 0x1684171838b0e9a 0x2e4a66cc95311ea)) (q (w 0x231445f87f9101a 0xe2c66c8b93981a 0xfc2944cd985c6 0x91434285f501fa) (w 0x1bc0b681670182 0x21343d787e900da 0x73404d80fd998a 0xd8c51887990f3a))) (q (q (w 0x29b45c8830106ca 0x1edc3fc880f1106 0x1d3446988d111ae 0x1cdc2eb8cc312ca) (w 0x1684171838b16da 0xe2c5c94cdb997a 0x1e7407e4b9385c6 0x26c4908a310f32)) (q (w 0xc041b28363039a 0x203c4418a6d1722 0x234446b87b70ff2 0x175c661874d11a6) (w 0xb8c1c58b6d0e6e 0x297652e80fd9726 0x3c4384cdd8b42 0x72403f820699bf)))))) (q (q (q (q (q (w 0x338628581cb0bd2 0x91266ec32b19b9 0x1f040948b0300da 0x175c3ce87810fd2) (w 0xd8c13081b30136 0x2e441808b6d06ca 0x23443fc8a87101e 0xe2c5c9874d11a6)) (q (w 0x338e472894705c6 0x16ec0438ce10609 0x2f5c05780c70b6e 0x163c2b9856f0e36) (w 0x3386196896c97af 0x46c11a899917ae 0x1fe4407836506c6 0x338c3a688d311a2))) (q (q (w 0xe2c1ed8cdd131a 0xa442d082e300ba 0x177c3c0887497af 0xc043fc881099bb) (w 0x33740a4815306ca 0x2db439b84e11986 0x23f465e82e30716 0x26441ed832b12b6)) (q (w 0xa442d0805d17ae 0x146423784848523 0x5b4050812891fb 0x112622489e482db) (w 0x16aa4adc5c3197d 0x28c43bb84cf0aa6 0x133e4b085ef142e 0x1741ed8a9d1185)))) (q (q (q (w 0x32fe1ed895a97af 0x2f5c661c991131e 0x2ffa5ebc29100ba 0xcac5eb4bff8ba6) (w 0x176148805d1986 0x2062148c1690329 0x252c0068011001e 0x252e0c983fa9033)) (q (w 0x139429e4bd7870a 0x13f462187a89987 0x16b42d5812506be 0xd7e46288bf104a) (w 0xe34621c6a10e6d 0xe3426d8a3299c7 0x1ce439a85ef12c2 0x33963a683dd07be))) (q (q (w 0x2f5a673c05d1359 0xba44a64bd7879e 0x65426d8a66929b 0x291a674c5f10bde) (w 0xf7450b4ceb8666 0x5b45d94ced87be 0x1cdc131836299df 0x23746734cf1871a)) (q (w 0xe2457b405d80ba 0x7341814af785c6 0x33ce1ab894099cf 0x33d60ca8c350be9) (w 0x12ca603c389180d 0x15842d5843109a2 0x21f442b87a91092 0x21042a38c4910fe))))) (q (q (q (q (w 0x31262df89f08863 0x9a603c2e3180d 0x19da67bc1590152 0x13642f84cf9894e) (w 0x1e6c3e34cfb8bea 0x16ea67fc19519fb 0x33dc2dd4d0182fe 0x341625985b09a07)) (q (w 0x341e2d684d30b61 0x1b92684c11f0b59 0x291a343c5210d0e 0x20141718d0b87b6) (w 0x33cc4cc833911a6 0x301c5a383009a1b 0x234c3fc82e30712 0x253a5a3c8d71106))) (q (q (w 0x253e64d8ce909c2 0x149459a814f0be9 0x33a619a89089937 0x253c67a86c119f9) (w 0x235453b80eb168e 0x320467488d71106 0x7d446987f90656 0xf6c195831f063a)) (q (w 0x33a44e8875d141a 0x242c49d89651a1a 0x2014171805d1332 0x16842ab8cf311a6) (w 0xdfc619494f9422 0x1dca67ec3cf19eb 0x17d43ca80f719ce 0x1fe40c78c350b82)))) (q (q (q (w 0x242c46b888311a6 0xce407a89651276 0x7c410a418f941a 0x1c41598833039a) (w 0x3840728435031e 0x15342be88670af6 0x2b343ef88d105c6 0x24ec48588d71106)) (q (w 0xce46408af712ca 0x155c50688d30ff2 0x27443ae899913e2 0x23643c6805d19fa) (w 0x6542918a66831f 0x7c62f885ef02d2 0x234c566806f174d 0x17d2419c8d71106))) (q (q (w 0x20cc23885250522 0x170451887c5105e 0x1fe46408b4703e2 0x15ec2be88d71106) (w 0xcac4698acd0a9a 0x234c566857b086a 0x153443389651216 0x3422148c8d105c6)) (q (w 0xa444f84a678b8a 0x1743b88a0d07e6 0x27420c7c18f1332 0x1740c7875d188e) (w 0x33cc4a78a111332 0x20bc4198470831f 0x151464942918f8a 0x259449d890b11a2))))))))) (q (q (q (q (q (q (q (q (w 0x33cc0c789e51332 0x166456185f4905f 0x20ce24085250092 0x29020f8cc9103e1) (w 0x74c1b483050472 0x1ef40b681f1070e 0x10d406e88330522 0x15142bd84e310ce)) (q (w 0x234c56687f905c6 0x235c44188d1101e 0x259449d890b1332 0x2cb20e9c98313ca) (w 0x215c0e985d5017a 0x74e2d089e511a6 0x151c2df8c8f10cd 0x212417181d313e2))) (q (q (w 0x266446b888311a2 0x28344f2893b1216 0xcd419c89d10eba 0x2664508882f064e) (w 0x27ec679805d031e 0x155c1ed8cda831f 0x32ca0e9c3db1726 0x27ec4cc81d3187a)) (q (w 0x112466089e483a7 0xcac4fd899903a6 0xd7a0c7c18f1332 0x34042da41d38a9a) (w 0x155c674874c83e3 0x63c3ac8ca50b42 0x1dc2dd423980ba 0x26cc1ed82388523)))) (q (q (q (w 0x140c16f4239831e 0x62e0c58a3286bf 0x32921c3c5f5190a 0x223446c878d19fa) (w 0x112602e818f0eb2 0x1f8c3b98c870489 0x734281c0c10f5a 0x32040c882b10136)) (q (w 0xc045c8836506c6 0xdfc19a83fb07f2 0x24dc48389cf079e 0x20be40782e313de) (w 0x31e2419c7591949 0x20cc4a7c3cf06fe 0x23643fc878d105e 0x112444688d311a2))) (q (q (w 0x63c02e87590eaa 0x63c11c89b30aae 0x17d464d81948473 0xd5c49244498a4a) (w 0x7343f38cb8905f 0xd8c64082b10136 0xfe41808b9106ca 0xf3c1bf83350952)) (q (w 0x278c49b8907139e 0x11c2158c7f905c6 0x15146504471886a 0xcac491895111de) (w 0xac44a789c507b6 0x234446c880f0f1a 0xac62d0882f11a6 0x285a254cc47139d))))) (q (q (q (q (w 0xf741ac86c10862 0x1d343a48b1907be 0x16fc491895105c6 0x248c2a385bf0eea) (w 0xb8c4e289c711de 0x10c654b881a86b3 0xdfc19a82bb07f2 0x12a41ac8775879e)) (q (w 0xac63ac87550562 0x26ca1acc5450af5 0x63c02e82390562 0xac619489088473) (w 0x140a254c5570b42 0xc0414681b704c2 0xd8c1948b4d1722 0x203c1b28125023e))) (q (q (w 0x263c171837f079e 0x1fe43c68cfd0952 0x1d3446988d111b2 0x262c1e7891911ca) (w 0x1740c7899b0eb2 0x263a254c5570472 0xb8c3a682bf18a2 0x262c1e7891911ca)) (q (w 0x266c254898d0eb2 0x8e60c7805d0472 0x1a1449b854f1995 0x1f8c330824510ce) (w 0x2484662879506d2 0x2c42eb83df07ba 0x2db407e8737039a 0x298453683011902)))) (q (q (q (w 0x1fe4543880f1106 0x223446988d111ae 0xe2c171833919ae 0x1743b185570472) (w 0x331a07ec5a1031e 0x2db460687370bae 0x185c59842bf8716 0x1894182805900ae)) (q (w 0x222c3fc880d176a 0x1a5415f88c5117e 0x33b43d0882b03ae 0x120438d890112be) (w 0xf7c2ab838b05c6 0xe2c560405787ba 0xda40e68244857f 0xb8c0a58143060a))) (q (q (w 0x2bc668414380aa 0x2604254c58f0ae6 0x23461a450385c6 0x1cdc34a85028fcf) (w 0x234c46887f9150e 0x8e41c580fd111a 0x3f60c7805d0ec6 0x320405881cd099d)) (q (w 0x29cc441830114c2 0x22fc46487f9104a 0x2db41ef83dd118a 0x258c4f785c312b6) (w 0x335c1c58937120e 0x23ca267c2e30672 0x17ba281c8d1150e 0x133a417cb6d16b6)))))) (q (q (q (q (q (w 0x133e3b1833911c2 0x22fc53981d30e91 0x256c5b683df07ba 0x241c4b189ef0b86) (w 0x8e407e8763126e 0x31d20e9c05d031e 0x170c34e88f912ae 0x2db460688af0bae)) (q (w 0x1f1c22448af86ae 0x255c02b879b13aa 0x220c1ee83df0b86 0x17ca02bc8af1192) (w 0x33fa224c08d0112 0x33b43f285f10286 0x203444180570892 0x231445f88c90ff2))) (q (q (w 0x133c1f9838b115e 0x63c11c80fd00ba 0x1d341ee83df1632 0x15e0e987490d82) (w 0x23140a1cacd0b05 0x24ac2e18b6d0a9a 0x3f402b8033005e 0x3f40e985030472)) (q (w 0x153c2bd40578472 0xf6c4ad8a5c81fb 0x25ca0e9c5570672 0x234c67487f90952) (w 0x74c1ed895b0e9a 0x15c2ab838b05c6 0x2efa02bc239031e 0x74e5b687370ba6)))) (q (q (q (w 0x74a1efcab30601 0xe2c3a688d1150e 0x276c19a8cd883a7 0x1d8c660895b138a) (w 0x17402b83db03a6 0x234202bc239031e 0x74e3a6838b1182 0x1d8c4c585570561)) (q (w 0x256c0e989970e9a 0x8e40c7805d07b6 0x32ac45f42b180ae 0x26342e98b6d0893) (w 0x15e11c80570562 0xdfc19a84311751 0x1d643aa89c9079e 0xc0211cc99106ae))) (q (q (w 0xcac47042b18ff2 0x133e0df86608953 0x27f44c884a913f1 0x15c02e818f0472) (w 0x8e43b188fe8473 0x1740c780571322 0x17623680fc80af 0x252a07ec5470ac1)) (q (w 0x139c230418f879e 0x26b2254c43f0473 0x64c1ff450380ae 0x2d6c39a433b8676) (w 0x2e3c27146618bde 0x1cda3e3cacd10ae 0x22be1c687e58d3a 0x21fc5c1851f0f29))))) (q (q (q (q (w 0x238615b86ea9183 0x140e02b88dd0a05 0x147c2fa85d90315 0x1ce20c5c525166a) (w 0x1d7c50848e5871e 0x27441bf8c8291df 0x23fe45b89d091e7 0x23fc3fb881d11e5)) (q (w 0x140c47788f395c2 0x27c42a688fa91df 0x259c486895911ee 0x23fe4688b1891f7) (w 0x25aa47dc95911f6 0x1e52483c4550d2e 0x319c1818909945e 0x32ea486c2e31902))) (q (q (w 0x2432491c2e30712 0x185430b89070656 0x259449d890b03ae 0x10c02d8850921b) (w 0x1fdc48688669257 0x23ec4f285451112 0x2504468835705c6 0x23bc5068a1106ae)) (q (w 0x85c14482c091df 0x1af43a542178432 0xcc017857e91f7 0x23be47788f28067) (w 0x1d2a479c45315f9 0xf761ee890d8d86 0x236046808b0dd1 0x2c6249bca490f4d)))) (q (q (q (w 0x252e57e8941956e 0x2802477c8ef1331 0x2c644ff494f8e36 0x189434189fe92b7) (w 0x256c5cd88d31116 0x2cfc0eb890318b6 0x159a481c7650e36 0x1c6c4ff496794f2)) (q (w 0x26360eb8b769317 0x140c4a789031365 0x141406b490391de 0x24924cdc60b0c22) (w 0x1d5c1ab81d718b2 0x1104284847a93ab 0x283c3ba89d293df 0x23bc281890313aa))) (q (q (w 0x151405d8cae8eeb 0x275614083c29207 0x182a4fcc33715dd 0x29fc3e44a2f834e) (w 0x23bc3ba8c649483 0x23be40988ca8eeb 0x297645f88250b55 0x2572536c51716fd)) (q (w 0xf6c3a688d30656 0x8560db821492bb 0x337253cc7b910d1 0x2a0c45f4ab38292) (w 0x25764ae87749507 0x2b0e360846f159d 0x2b3e0d982610489 0x25744cb83db03a5))))))) (q (q (q (q (q (q (w 0xb4c38641d38eea 0x2b862a385ac8eeb 0xc0a577c5390c21 0x153c3bb4af78fea) (w 0x2d1e0d381189663 0x2dde0078011006d 0x2e3e05882e70601 0x2e4e2a7846d0afd)) (q (w 0xa4e18f82930641 0x219a5d3c33f0f55 0x310a5d4c61705ca 0x7445144bbf8736) (w 0x185c17287a89453 0x310e49b8622986b 0x242623c4d108ad 0x22e42dd4c5182f2))) (q (q (w 0xbfa45cc57319ee 0x1fe43128c598e2a 0x13644954c659116 0x1cdc39a8399072e) (w 0x49c05085829257 0x228c56688490b62 0x2cf42a687bb114a 0x13dc27c8cdd0f2a)) (q (w 0x24ac26c806f09ea 0xe5c1cc83850e6a 0x2632037c6950e6e 0x228a050c613126e) (w 0x24ae59e84f99112 0x24de30986bd0c46 0x2a1c53b806f0dd5 0x1a5415d88d111aa)))) (q (q (q (w 0xb845c08a1c80df 0x75c6324b8187aa 0x304263cc395066a 0x30461bb83790546) (w 0xdea640c1730c11 0xf22641c37704e6 0x321e1bb837b04e6 0xc7c521ca431005)) (q (w 0x32464338802991f 0x1842649c88b0c45 0x10f423e4ca18a76 0x32ae29d84a2994b) (w 0x2ec42dc85b0acd 0x13bc0324caf8a8a 0x32ce39f83b10766 0x19265ccaff0e86))) (q (q (w 0x129265dc3bf0782 0x17c35b4cc18c92 0x34c1884cc580c2 0x2c960ec8b24998f) (w 0x16ea665c1790359 0x6242f84cd18a16 0x33663c788be99af 0x336e22a844d1455)) (q (w 0x17c2673c63d0125 0x64c57a8ce990aa 0x12841af84a499db 0x33ce351867686bf) (w 0x151405d8b331671 0x340632280929667 0x1cda45ac2bb1169 0x237c1804d09918a))))) (q (q (q (q (w 0x29e653c80fa91bf 0x28aa686ca771629 0x25aa687c6150c2e 0x1c4c4b347fb8ff6) (w 0x75c2298a5f0606 0x185430b877292cf 0x3740c4810e9a23 0x219c30e85609a27)) (q (w 0x157c181461d94ea 0x2a1c30e87349a2b 0x345e1ea831c8c3b 0x1d0a68cc2550cf1) (w 0xb241564d1b8ebe 0x30243734d1d83fe 0x1aec3a84d1f856a 0x5540a88b2c9a43))) (q (q (w 0x53c0a58b2c9a47 0x2cda0a7cd2307f6 0xfe2692c4d709b2 0xdd2693c3ff029a) (w 0xea41ba4d298746 0x34b609c85b69a57 0xe7e3c08817073d 0x12c2697c0eb0af9)) (q (w 0x16545a34d31885a 0x34ce2ed8734968f 0x21c269ac71b0125 0x2c0048007194e) (w 0x263108866800f 0x2e1d08781102d 0x16b41e5811b06ed 0x38c18f48178e9a)))) (q (q (q (w 0xe6c3f240e387c6 0x25ac26e87348fcb 0x1b143d04ca78d3e 0x1d8c324872e9a6f) (w 0x34ee2e98b369a73 0x234c39c837d102d 0x21845668a871092 0x34fe2a3885e9a7b)) (q (w 0x3e43d98ac909c5 0x1ece0c983290176 0x15ea0bac17501e5 0xe4c6224d4188de) (w 0xf4c075831e988b 0xfe21e9c2e10652 0xbfc18e820d072a 0x23643fc88050f1a))) (q (q (w 0xf54170832911a6 0xaac1f74d43872a 0x351e3eb81f89a8b 0x28aa6a4c5d316d9) (w 0x9941fc4d4b84c2 0x353e1c882ff1a9b 0x2b4a63fc39118fd 0x17242b24d5191a6)) (q (w 0x172439c4d538a8e 0x355e22685609aab 0x138a6acc3af0629 0x138a3e5c8090f96) (w 0x13dc295480981ce 0x1fbe3eb87ee8a57 0x356e176854b10cd 0x6e60dc81b105fd)))))) (q (q (q (q (q (w 0x1cdc40eca871039 0x5ac3a64d5d87f2 0x358628986769abf 0x1b3433b4d638b6a) (w 0x64c07c4d658986 0x359e299870681f3 0x75c4b3871514bd 0x1074380876892cf)) (q (w 0x241814d698842 0x35ae56684e28013 0x3942714d6d918a 0x114c53e89669adf) (w 0x35c6378860c92cf 0x35ce35083970e6d 0xfc52d852b090d 0x14ae36b8d18890f))) (q (q (w 0x34e252dc64b0e5d 0x2ec4b34d198b22 0xc0a6bbc5451aeb 0x1e626bcc1d105ca) (w 0x348c312877b04da 0xc0c183871505ce 0x159c0eb8d79089a 0x73c51543078a8a)) (q (w 0x1d7c62d4a2b83aa 0x35ee365863a9a47 0x28a622a844d1451 0x348a6bec3d90ea1) (w 0x1d643a14d23800e 0x2dca6bfc3c110e2 0x34344104d818a8a 0xb7c24e833b10d6)))) (q (q (q (w 0x1d0c3ab872d10f2 0xaec18a80d508ca 0xd142a0808703ce 0xec012807d068e) (w 0xcee00383c10032 0xc3c0f38d010461 0x226c16d83d50676 0x1a0403d80251afe)) (q (w 0xf0435186a90d56 0x1c01c8085144a 0x9c412c402590e2 0x2ae43ac8870810b) (w 0x1cb60ad813c8677 0x442410c4e7098d 0x13bc23048798b1a 0x28ee0038a3a9a03))) (q (q (w 0x28e2512c0071449 0x1c0324a39800e 0x2b8e0038ae280cb 0x2a921ddc0070775) (w 0x1c5d14aa5800e 0x305e0038c169747 0xea359c0070d65 0x1c01c403b800e)) (q (w 0x1f6003807c8073 0x1e201bc007006d 0x1c49c4079800e 0x244600389109273) (w 0x30da03dc00700f5 0x1c49e4c37800e 0x316e0038c5a927b 0x2eba47bc00711ed))))) (q (q (q (q (w 0x1c1f54baf800e 0x2dde0038b7687d7 0x32ca65dc0071975 0x1c65c4cb3800e) (w 0x32e615c8a32800f 0x343618f80e712f9 0x17c26bfc161004d 0x17ba6c1c1910baa)) (q (w 0xc726c2c5230ba2 0x15026c3c2e10652 0x25140078011001a 0x360c42a8b2c8a83) (w 0x33442db4945817a 0x362630f8c5899a3 0x362e01180210c55 0x363629d87670c21))) (q (q (w 0x17c428c814d1465 0x2c420a6c51f0bde 0x316431345198d3e 0x1d0a6c7c88b0ff2) (w 0x2a926c8ca250782 0x364e3a1873f0766 0x16ac0b7814918dd 0xbbc4334c6f8b62)) (q (w 0x1f043bd8845024e 0xa5c3cd87a5142e 0x13f40b7809b028a 0x21242d58ae10e9a) (w 0x322e2a98c8a8f37 0x219a6cac82711ad 0xd1c0234d978c3e 0xe3c3ca4d99868a)))) (q (q (q (w 0x366e39a87390d36 0x19f2145c28b1219 0x1aca6cec3790b66 0x28de337827f146e) (w 0x1926cfc28100c9 0xc3c6d0c3ab075a 0xc3c0b08d9e9b47 0x95c33e4d9f8626)) (q (w 0x8e650982389b4b 0x199a2bcc7170af1 0xebc1ba4da78d06 0x36ae1de8a249b53) (w 0x12926d6c2d50e11 0x15ca6d7c4a3194a 0x29c0794db181a6 0x2a626d9c119022e))) (q (q (w 0xf844864db594e6 0x36de2a68c72921b 0x36e64338803148d 0x114c37284f90c45) (w 0x4ec2dd44f98a4a 0x36f62e487349b77 0x2bb250ac6851429 0x21342944aed8d2a)) (q (w 0x370634f87349b7f 0xde26e1c68b0c49 0xce46574dc58276 0x372626285b49b8f) (w 0xc526e5c3d5148d 0xe1439b4dcd81b2 0x2b245398a9a9b9f 0x396072857c9537)))))))) (q (q (q (q (q (q (q (w 0xe541708a431b95 0x2d426e8c3310176 0xad465c4b51894e 0x176c22785609973) (w 0x374e2ee8738889f 0x1e144304dd58732 0x1d340b8857c8f0b 0x375e009813c82e3)) (q (w 0x35426ecc2e10601 0x1a8c39f4d51959a 0x8c40e181ea9bb7 0x2e2c39b4ddd8466) (w 0x1af46158b3c9bbf 0x35ae6b588d29857 0xc3a6f0c6990f29 0x2c0c312837d0396))) (q (q (w 0x7226f1c68b0c26 0xf643a64de583da 0x174c3c2857a9bcf 0x10f423247858a8a) (w 0x37ae5b1874a9bd3 0x331a610c2e11841 0x219c4304ded867e 0x185c0d886249bdf)) (q (w 0x114c2e98aec9be3 0x37d617083209be7 0x2fd601680b717e9 0xd0c2c680d3183d) (w 0x37e612b86789bef 0x79a6fdc3af0e8d 0x207445a4dfd838a 0x2e2240ec3851b9e)))) (q (q (q (w 0x1d8c63b4dff8a8a 0x15e62bc8b389c03 0x1cda701c3d51b0d 0xd0c1894e058716) (w 0x22d61c288b49c0f 0x9a704c38b11bd 0x29ac3a64e0b8026 0x29d459b4e0d8b02)) (q (w 0x38462e185ee9c1f 0x2d5a57dc18d15f5 0xf6c61f4b578652 0x38563dc885c9c27) (w 0x2aaa5d7c00f175d 0x4444d4aab967e 0x385e59f800f001a 0x3c00680110125))) (q (q (w 0x7140424e19967e 0x71e15081c6810b 0x311a150c263099d 0x144c49a442d885a) (w 0x24d621c8c68899f 0x31fa623c43318bd 0x184c6d34c5f866a 0x31fe4808c8898d3)) (q (w 0x2cca644c08919fd 0xca45c04b33865a 0x74e17881d29703 0x28aa514c0211451) (w 0x20c36d4a2b8042 0x56403246d98db2 0x1a3c59246db967e 0x24a632d8928964b))))) (q (q (q (q (w 0x372a599c2e11665 0xbc402b4cff8662 0x24de341893680af 0x31724aec20b12b9) (w 0x31e44c94c5d8a8a 0x2ebe59f8bae98f3 0x1141184da78552 0x386e02282329b97)) (q (w 0x119270ec29d0461 0x387e25084a309d6 0x344424e2188fa 0x388e59f800f0022) (w 0xf22521ca43148d 0xcdc07c4e2582c2 0x139416f40f98176 0x17244f44e278a02))) (q (q (w 0x2dda5ffcbff13ba 0x2f5a5bbcb3f001a 0x336439a4bd78662 0x2672715c5451c53) (w 0x164424d4e2d85d2 0x16443034e2f8c92 0x184c4934e318a76 0xa5c27e889c924f)) (q (w 0x20943a687490b56 0x2b5459044fd94e6 0x1ea71acdcf1c67 0x4cc09d8065146e) (w 0x38de59f84c5097a 0x1d4a71cc27d06e9 0xf6c71dc86711a2 0x38fe0fe822e9c7b)))) (q (q (q (w 0x1c32720c2350cd1 0x2cfc2ff81a5182e 0x391613782d69c87 0x1e2723c0d70c0d) (w 0x1c4c5c44e4981da 0xf6c17483249c97 0xf6c17488aa9c9b 0x393e4688a209157)) (q (w 0x307a280c5011985 0x1a043304cc3869e 0x198638787090a2e 0x1c42728c1850c19) (w 0x1dfc3e84e538c9a 0x1f3c4568d1e8fa3 0x347e3ca87990f42 0x16da72ac7671b59))) (q (q (w 0x19346e54e5782fa 0x396e09983789cb3 0x182272bc1851cad 0x96a37dc60b0df6) (w 0x296a260c0170982 0x316a52dc34b0ec6 0x1cfa72ecb3f0eb2 0x9626c8cb3f1b22)) (q (w 0xa9412c4e5f8546 0x1182730c67d0cee 0x398e2b985770b0a 0x4c232806303d5) (w 0x61460d4e65802a 0x35c63778d709837 0x399e59f8a250cf1 0xc42734c5d315e5)))))) (q (q (q (q (q (w 0x3682735c0cf067e 0xb9462f4da1967e 0x337a62fc7771462 0x7aa66fcb3f0022) (w 0x184c6e14e6d84fa 0x1e6408e87a49b87 0x1b4423b863a823b 0x9b41cf4e6f8c7e)) (q (w 0x28ee59f8a3a9ce3 0x28e2512cb3f1449 0x2cfc0324a39967e 0x10659f804080cb) (w 0x2b8a023cb3f008d 0x2cfc1dd4ae3967e 0x2a9659f8aa48777 0x305a5cbcb3f172d))) (q (q (w 0x2cfc3594c17967e 0x4659f80108d67 0x3a006cb3f0019 0x2cfc49c400f967e) (w 0x30de59f8c369273 0x316a49ecb3f1279 0x2cfc47b4c5b967e 0x2bfe59f8afe91ef)) (q (w 0x32ea1f5cb3f07d5 0x2cfc6594cbb967e 0x1e59f80069967 0x364a691cb3f1a45) (w 0x2cfc6d14d93967e 0x367e59f8d9e9b47 0x28da6cccb3f1b31 0x2cfc6d54a37967e)))) (q (q (q (w 0x312662489fa967f 0x36ae468880f1765 0xcbc17581f31a2d 0x35361348d4c9ce7) (w 0xc5273ac75b1b25 0x28ca5aac30f16aa 0xec40324e778956 0x19273dc3b31cf3)) (q (w 0x205a73ec3a7074a 0x5f409f4e7f8b86 0x1bfc3054e8186f2 0x94e129800e9d07) (w 0x19a2742c0470939 0x23443d187a906b6 0x1ab465d435b91a6 0xc3a743c7430e7e))) (q (q (w 0x31443034e8983be 0xec460a4c518c22 0xfe455482fe9d17 0x3a36469874c9553) (w 0x16d409984bd00c9 0xed40324e8f8b6e 0xfd43a64e91876e 0x3a5606783109d27)) (q (w 0x2a69bc6c71a6d 0x17542e880f903b2 0x39c5a78b330ba6 0xb2c385400b9686) (w 0x17462c4857281f3 0x2f5216cc27705b1 0x9dc16d4b4f950e 0xd9216dc231045e))))) (q (q (q (q (w 0x57c0484ca99952 0x3a6615d8bb69d2f 0xb5a3e7c7cf0f31 0x3a6e387870704f6) (w 0x184274ec29d0e19 0x220c2fa4e9f81ae 0x3a8e16482289d43 0xd92752c5f90add)) (q (w 0x1a0c4954ea791de 0x2b9c24f492b931a 0x247608f891c931b 0x38fa754c1e3062d) (w 0x3a4474a4e3f83be 0x13942214e9580ca 0x8e2755c459093e 0x16ea11cc939182e))) (q (q (w 0x15e2756ccd11732 0x8c22bcc8611006 0x2bba757c2d50c82 0x18c1e34aef8ece) (w 0x17244f54eb180c2 0x2ac0794eb3940a 0xa9c1f740ab82f6 0x396e6d08e5a9d6b)) (q (w 0x3ade33c86a5182e 0x3ae603284bd1271 0x3aee099816106f1 0x337275ec4d919b9) (w 0x1cd4290815504ce 0x3afe37386e50e6e 0x722760c07d19bd 0x87e0ee8283043e)))) (q (q (q (w 0x2852761ce7b0e8d 0x252c4f14a158ba6 0x252c5054ec593c2 0x722764ca0f1d8f) (w 0x174c4fd4ecb8c62 0x2b142a285611d9b 0x37ec5068ec71d8a 0xf2c3238ecb03da)) (q (w 0xc541a180d8958b 0x2b1438e4ec5861e 0x16d42dd85e506e6 0x245c3154ac59b4a) (w 0x1cfc1d487709d8f 0x18c5624ecf8e8e 0x11142328ae70056 0x23ec5044ac5802e))) (q (q (w 0x3b1c768c88714e6 0x7240e58a11141a 0x3b1e328865903fa 0x1d34769cab70c45) (w 0x1b9a503ca070c26 0x1d3446a8a771962 0x18aa76ac283055e 0x3b54768c1cb1da2)) (q (w 0x3b5e445862a9dab 0x3b6e3a68ed991a6 0x281c48b83cb1da9 0x19476483cb122e) (w 0x11146d28ec708be 0x1d1c09983730796 0x281e5628cd106de 0xf2c3188ed10391))))))) (q (q (q (q (q (q (w 0x2b165088917141a 0x1114562821f0ca5 0x4cc03284c30e8e 0xdcc1b78a07096a) (w 0x28544fd421f99a2 0x281e5068a0913ca 0x20c50ac2070391 0x281448b8eda958b)) (q (w 0x2b140e581ed1bf6 0x36941e585bb06e6 0xac03186430c9e 0x5c222846515ce) (w 0xdcc50a4ec7843e 0x36cc0134ed18b76 0xb74203840d0a7e 0xb7604180810506))) (q (q (w 0x280448b8ed912b5 0x15cc16e81cb140a 0x19424a84970c9e 0x16d425a84c308c2) (w 0xdcc00b8013088a 0x33441b787470266 0xb7610f8ec70e36 0x256a203c345061d)) (q (w 0x2e6c48b8a011da6 0x256e1a28e88881b 0x3694206c40d1409 0x1d1c22282dd0a16) (w 0x87c38d8cd106de 0xb5c3b6870c843f 0x3b1e445862685bb 0x1184769c63f0e39)))) (q (q (q (w 0x87c00b85b5096a 0x2ade55b874c9dab 0x28245088ed99b86 0x28244938a109db7) (w 0x1d1c2228da5124f 0xf2c3a688d31116 0x33441b78ed50a16 0x26a40eb89949dab)) (q (w 0x2e6c4cac6271252 0x3a3476ec88b1353 0x192c0418ed09dbf 0x2e6c7634ed18c7a) (w 0x72c770ce8d1d8f 0x139c6d28ed11dc7 0x3b54324863d08c2 0x87c00b83cb088a))) (q (q (w 0x3b4609e85ba843f 0x4c00b846500c2 0x3b5610f808115ce 0x1d1a772c5451369) (w 0x33d44be4ee78776 0x27d44dd89cb134e 0x38144b5898899eb 0x2bf45054989922e)) (q (w 0x2afe1718abe95fb 0x283a774c9170c45 0x15ca57ecee915fa 0x4f46684ee9892a) (w 0x5c009846100c2 0x4f2775c081043e 0x140c4dd4eed82b2 0x334477685729ddf))))) (q (q (q (q (w 0x3bac24a80810026 0x3b4210fc21f1daa 0x5f42dc4ed18026 0x3b467688ed5830a) (w 0x3b42775c7670e19 0x5c2328ae700c2 0x3bc64ae89ac9da3 0x3bce15582a30cf1)) (q (w 0x28044ff89371395 0x24dc4e84ef59326 0x3bde50689991412 0x3be631f86430c8e) (w 0x245c5058683141d 0x234c4458afc941f 0x3bee5cd8afd8e9a 0x192477d8dfb1bc9))) (q (q (w 0xf9477c8a030c9e 0x6140078aab04a2 0xac0318da50b6a 0xf2c222846515ce) (w 0x3796768821f002e 0xa9c768c2510391 0x3b6e1e58eda9df3 0x1184030813d1d59)) (q (w 0x3bf603f80170026 0x12542b98eed1d59 0x1fc6f280131dfa 0x87c72b800f1de6) (w 0x3b6676c8a089dfb 0xdbc3a381cb1db5 0x395c0078ef91d5a 0x118276dcefd043e)))) (q (q (q (w 0x3bfe324870d09d6 0x117c03281e10505 0x1c7c77f895b0caa 0x2812780c71b002e) (w 0x192c57e4edf9dbe 0x3c0457ecb9b1dbe 0xf2c2228edb0e36 0x4cc14e82a30556)) (q (w 0x3c756836f0e8e 0x3bf410f8de51cae 0x87c72b800f1de6 0x18403183c4843f) (w 0x3b6e275870c9bcb 0x3bf624984eb08cd 0xac233801511b5 0x3c0648b873691b7))) (q (q (w 0x280a781c4090c21 0x1fc46d863f0c92 0x28442a28a069e0b 0x2a47764a0793ca) (w 0x3c0e2058f029ddb 0x222c54389891359 0x22ec3a688d311a2 0x11147648eed0796)) (q (w 0x280c03f88db0c8e 0x20c77e85e91e06 0x262603f88db092a 0x2624781c6431df5) (w 0xf2c2228f0507d2 0x87c2dd88db0b6a 0x28324c4c07f15ce 0x234c4458a09147e)))))) (q (q (q (q (q (w 0x10143a34a3f8e9a 0x100e20186109e0b 0x26241f48f050e7d 0x284473489fa9313) (w 0x234454389e51412 0xfc2782c5e50e9a 0x26264c48ae71daa 0x2742493cab7124d)) (q (w 0x1c7c4934905920a 0x32b451f4f078e1a 0x234c0e58ec6947f 0x195457e874d080e) (w 0x2bf67838a3f0e36 0x28fa763c63f1dc1 0xa0c0e58ec71e06 0x111457e845900ca))) (q (q (w 0xca44e84a3f9dfa 0x1ec3a38a3e95fb 0x16ec09d836f0266 0xf2c15582a3053a) (w 0x28fe4c48ae7043e 0x337a763cae70b69 0x3b1c7828ee1801a 0x3b1e5738ed50796)) (q (w 0x1c3416b853f1dbd 0x16d428981e70e3e 0xac233801100c6 0x1114324864b0c7a) (w 0x2b9c76a8efd0796 0x87c4c48a3f1d8e 0x3b7c38d8efa9dbf 0x28fc1e584451d8e)))) (q (q (q (w 0x16ec1b78746947f 0x26264c48ae7147e 0x11ea51fc3430621 0x3b5c4624ec7887a) (w 0x16d248bc9171e02 0x3ab276bc0831732 0x17a276fc5731dda 0x161c76f4efb8106)) (q (w 0x3c0e25485b49dbf 0x26f64de894b137d 0x26fe72b8efb07e1 0x3b7c784c445124d) (w 0xf2c1f88ed7137e 0xfb24dfc9891cae 0x12a42da85f91df6 0x3bb42028573092a))) (q (q (w 0x26fc3a38ead0e7e 0x1f21f6c9891cae 0x3b8a202cb99087e 0x19414189270e36) (w 0xfbc14e807b08ba 0xdcc72b83cb088a 0x4ec1b787470266 0x26241f6821f1d5a)) (q (w 0x1c7c3ba840c937f 0x141422e80650e36 0x11142f489110a26 0x3b5e38d8e188eeb) (w 0xf9478487750bca 0x1d1c20285b5137e 0x3ab409d836f0266 0xf2c4c48e5707da))))) (q (q (q (q (w 0xb8c5a243ed843e 0x32606480ac8eeb 0x27044d682e306c9 0x26fe5208b369313) (w 0x2662520ce910629 0x36ea5a2c9c11de2 0x16d276fc00d0a16 0x234a202ca4b080a)) (q (w 0x26b459082e30562 0x100a771c9c113a2 0x3bcc1f644038eca 0x12a47768ee89de3) (w 0xfc2774c5b50b6e 0x21c277dcef11cae 0x284c03d4f09801a 0x190c36e4a138556))) (q (q (w 0x1f44388f0b8c92 0x19dc28980110056 0x3b546dd85b51426 0x3bec1f6821f15ce) (w 0x1f47858cde9427 0x93c254867900f6 0x37245258e8f0b6a 0x395c77d83ed043e)) (q (w 0x273c6a189aa99bf 0xdcc33e4997932e 0x38626a1c4a90b76 0x116c03e8ec10c86) (w 0x3b7c1f6821f1a86 0x395c77d8cdf1de2 0x368418a421f9426 0x29fc59b89e487db)))) (q (q (q (w 0x20c1f84a13911e 0x350e748831099bf 0x267a74ec2ab1d39 0x3c22760c38b070a) (w 0x72403d4ef1801e 0x337e0408cde9df7 0x19e433e84c30db9 0x2612784cef3049e)) (q (w 0x1182786c9af1842 0xa741414f0f8c9a 0x19242304f118546 0x3c562f285149e27) (w 0x27fa78bc3410621 0x2e6278cca010d7a 0x3c6e2da8ee90102 0x1c3278ec00d0279))) (q (q (w 0x124c3034f1f859a 0x5d408a4f21892a 0x270a08cc119117a 0xf6c493417587b6) (w 0x3c8e22288bd9382 0x3bae36982cd1dd5 0x23444078bb31381 0x2b8c08d837d124a)) (q (w 0x3c8c25485bb0e8e 0x3c9e0bf8eec9e4b 0x3c92794cead0ae6 0xb847164f259da6) (w 0x2a43f880789c5b 0x3cae2db8ee90db6 0x1dc796c0131cc1 0x18c2da8f2f8b76)))))))))) (q (q (q (q (q (w 0x3cc62328ae700c2 0x12a432b86cb0ced 0x16d479385ba9e67 0x964065807a9e6b) (w 0x3b4c7994f3780ca 0x3cbc7814ed39e4a 0x1934030806309ce 0x3b4e7928ed31e1e)) (q (w 0xda2787c2530cf1 0x32541b14f258716 0x3ce60cf8d8c9e5f 0xd9a79dc3d51361) (w 0x32561ed888d192a 0x3cf62f385e5001d 0x2e6279fc2730629 0x3ca478d4f418a1a))) (q (q (w 0x3d0e2a28c429e37 0xc3a7a2cafd1359 0x94c7304f4783c6 0x2b9c031867d03e2) (w 0x3caa7a4cc2308ca 0x3d2422f85730c5a 0x3b4c32c8653092a 0x1fc40324f4b9e46)) (q (w 0x33406a862d1222 0x117c7a58b450ae6 0x196432984951e92 0x3c727a5cf231da6) (w 0x16ec03086d702fe 0x12a42308f030cee 0x1e278ec6471846 0x1fc36e4137826e)))) (q (q (q (w 0x15cc7748f2b1e9b 0x6b2795c5b50986 0x21e643c81150692 0x279c4d78a8d1309) (w 0x3d4644689ba9e9f 0x3c8c7a58f1d1405 0x16d47748ae69e97 0x92479b85729ea7)) (q (w 0x3bc436b8f0f0cf2 0x196424a845f0493 0x17947698f491e3a 0x3bc67918f4b1ea6) (w 0x3c7633b82a50cf9 0x3202778cef11405 0x3c0c2db84950926 0x3bc67a58ef10bce))) (q (q (w 0x2232791c5d313e9 0xdf408d89bd1b56 0x3b4c22287471d5a 0x2ccc4c149bd9de2) (w 0x3d242f48ee89e6f 0xda7a4c9bd1846 0x3b9c3b840a7814e 0x1944798845f0e7e)) (q (w 0x26f47788ed31e92 0x16ec796813c9e63 0x1194573806100c6 0x1794124413d937a) (w 0x17e42b98f35097a 0x26f47988ee90e7e 0x3b8a124cef1027a 0x399c6d38229064e))))) (q (q (q (q (w 0x9f413982490ca6 0x19465d849704f2 0x3cd40b084bd0952 0x17e42f28573015e) (w 0x1cfc7748d2306fa 0x26f4798813d0e8e 0x16da09ecef11da6 0x1cfc3b885e71902)) (q (w 0x1d1c1dd84950926 0x7c45cc84bd0952 0x3bc4769813d0102 0x9263e781da827b) (w 0x125e21183491785 0x43a329c2e91729 0x56c3cb435386a6 0x1f3e1ca89b08f2f))) (q (q (w 0xda41b2828f0489 0xda659c897c851f 0x19e46d38efb0db9 0x130c2f285b4937b) (w 0x320648a85b49787 0x3582769c279078d 0x94c4de4d618986 0x3b8e1628282937b)) (q (w 0x15ca6b1c4c31ac5 0x8942114ee981a2 0xf3c4e54ef19ad2 0x174c4da4efb9376) (w 0x269a4dac9c31372 0x34ec4f04f2d9c0a 0x36c24f0ca0b13ee 0x1c0c21249f78b12)))) (q (q (q (w 0x3cc659089ca9417 0x267676087cf1339 0x362719ce331515 0x3d2618a830f068e) (w 0x277c791cf231409 0x272c45b89a69e97 0x3cd418a4f539326 0x3c746b18b649eab)) (q (w 0x3d5e0e989a696cb 0x2e647acc0811dd9 0x26ea7adcf351d5a 0x1c9c1894f579eae) (w 0x71433e8ef49ebb 0x18c6f28f5503ce 0x29cc51089ba9bcb 0x281478c8737117e))) (q (q (w 0x3bd61be8b65141e 0xd0477a8f350621 0x11942228ae71bca 0xac321864f0c92) (w 0x19247ab4de5827a 0x4f401586430c9e 0x1c7c6284de59bca 0x3546d884931deb)) (w 0x4f46f285870ae6 0x927 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089733908562725355524),(3,9445872513348911407301),(4,1032535083077694282964859764756),(5,419274400994052857934810353839312696639492),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,1080970574069645424),(13,106663500726277),(14,145140366901257),(18,76473302905768810835624082),(19,810733705035423890),(20,12080996517),(21,116561655931074),(22,145138219417609),(25,22951903239),(26,106663500726289),(27,106663500767378),(28,106663836401810),(29,109414427410578),(32,13423018121),(33,12396644407632502292552),(35,11275534473),(36,13423149193),(37,131954281685163),(43,123156577083445),(45,15089778950057228369924),(46,22951829571),(50,13691617436),(55,63639325879206770071616748937982115844),(57,14942214005766452543494),(58,128657827389637),(59,1004404981955256466),(60,106663500832914),(61,106664373272722),(62,113812473921682),(66,102266259726501),(67,873790697559441448),(70,202317723713553),(71,14966513810),(72,864779649745649816),(73,126456857641106),(74,1067476271016558792),(80,4169446090902021226537),(83,106663500767381),(85,1269911),(92,93091900048575593386844185),(95,10182836931263069331474),(96,10182981046451145187346),(100,815237854552834195),(107,1080978823360118984),(108,954848893111279762),(109,954862087519248530),(113,1396146674166128665),(114,188021991530521),(119,10201784466),(120,14966522007),(121,10604437650),(124,72846562344937562890952873),(126,1531274456948449348),(140,534854479060395820786889425032),(142,65798368007487139863547262943834980356),(155,986394981894971547),(158,74962108728768922662748346),(161,231452701147158),(166,3925101312243605753475342567640764150993436676),(167,102770500966292360578662429),(182,1270064574820999191),(184,210029672808479),(186,138550948364351),(197,3925101314902163169476219742113141895546847236),(199,96717644530287598717304857),(202,10625612834976808796184),(203,10625756950164884652056),(212,1080969475564863656),(213,1008894837821505688),(214,1008911880453079196),(220,11363464596172608692259),(224,93997598262078939068661795),(227,102266125508775),(233,131952670105653),(237,10773132750418941878306),(242,98967523492005),(243,94569275629730),(244,98967322140834),(245,98967590576290),(246,98967590600869),(248,14698496159),(252,1324083581899038754),(257,95668787273890),(258,126455112851618),(259,126455515512999),(260,126455515504802),(266,89462576903015238763577379),(267,6166585413865649138679527527186440),(271,1062977619862528191),(284,8892402629445357707420),(292,1541591888941272553707278082113540),(297,1058459173606678686),(325,210014304608303),(327,6369414459848786694579663816376346),(328,8228234256256012091538),(329,1396146674166259734),(336,1342132618984276011),(344,15532428756830967447572),(350,11215908654132681343016),(351,1711436585461309493),(352,11216124835161333678124),(353,11216124835161333661736),(363,864788446912544936),(364,1080961229026295973),(365,594281343638898662748470952072),(366,343045836812825348836782470954661065359528),(367,1080987069898670284),(387,3969995480534465426223052429172059877222170628),(413,9334926305739763105938),(425,5030513005088560560491621940101256),(428,22951927878),(429,948295319537619351837998555195),(431,594281344819634415148780257416),(436,188031924633682),(451,32154117731298068357091582896328168803007346032644),(463,1541621604640814286542195166150660),(477,139101912703165),(489,170428664815647),(494,210014304690223),(495,14056689230934203318292),(500,12886466746),(501,140754468716763),(502,918837140468826260),(506,12986944727637276745789),(513,75263934278735717098578109),(514,8634076146023091626146),(515,1121499673456353444),(518,1135039063198056516),(534,1459212463790161989),(536,2629694),(541,127243058445614023782727747),(548,3121211),(551,12544348966810664149065),(555,11953868503918762827842),(560,112163609419970),(561,126457663258823),(562,116561924366530),(563,116561924391109),(568,1468227909583437895),(573,113263121064130),(574,126457663250626),(575,1080987069898670280),(579,6815701749346197538292087801585689),(584,72846562344929316084162736),(585,343043842808540203053954998837285444075701),(587,5192851514010108884825965029826715),(596,13624737989),(608,7637866384454172639403),(615,1058468521871622306),(625,22951927830),(636,34156213174252132622835785),(638,8376912496916868640841675953012742),(640,123159329726664),(641,123157383282747),(652,1603350193397932105),(655,1585335794821341257),(659,9187383865151929393302),(660,12396716465226540220488),(661,1062978720179380399),(670,1008921229322191048),(671,1121502422638174372),(672,927837191354384408),(673,1153058407294771353),(686,881506398395621404264207106084),(689,102766516501106982958301189),(693,1531292599292960773),(700,1873536481407320089),(744,123709353566356),(782,15385147558010427162674),(809,53881573261371),(816,633898146676441593120836821084),(835,13577312605488443662409),(841,517249969158873018266992701427225173475332),(856,138554573168874),(857,1071985916682657962),(876,131957436268774),(877,112161730027669),(893,8892398120349648748704),(908,237501088940082),(918,851282594758877330),(935,210014103412795),(953,14351864145614343290884),(954,11584848046354197815322),(955,14499438098204019703812),(956,118780098034396914232901636),(957,14647012050793696116740),(958,14794586003383372529668),(959,14942159955973048942596),(960,14794631044877875544068),(961,15089787958356128956422),(962,563009333559468102),(963,3121509),(964,29622077164319030540410921),(965,27808430049859721188638745),(966,3547457),(967,227055728476210),(970,14315015698961427202052),(971,9445602264933326889115),(972,14610163604140780027908),(973,4650225343795194767512392835635963335654031364),(974,14942204997467551956996),(975,127243058301481241373081635),(976,14351918195407746891782),(977,3416427),(978,14610172612439680614406),(979,233103042428978),(980,231453774987314),(981,869297544769216676),(983,3252501),(985,3579051192005664382998),(987,3449113),(988,3547417),(989,3186971),(990,3219739),(995,1896066026362380313),(996,235302065684530),(997,20871553046),(998,3219749),(999,7084387462558729584693),(1000,10810089283462109380612),(1001,3186983),(1003,3252519),(1007,3449129),(1008,15975132595802635272200),(1009,3186987),(1010,1711436585461260333),(1011,2292152470062705267505270049783812),(1015,2498855),(1016,1071986469458256035),(1019,3416373),(1020,3449141),(1021,267415602438437107638873694244),(1022,53881573171225),(1023,3547445),(1024,2547993),(1026,3449143),(1028,22951927833),(1029,3547447),(1030,3383611),(1031,3416379),(1033,3547451),(1034,3219773),(1035,115465181766875633651769426),(1036,927840490963058740),(1038,4612194984563271229481),(1040,981897982089142466),(1041,14130498728526183071776),(1042,3383643),(1043,3514715),(1044,2711877),(1045,3219781),(1047,4612122918174146912309),(1048,3252551),(1049,141304224751680),(1052,3449161),(1053,3481929),(1054,3514697),(1055,14351972256198548873282),(1056,3219787),(1058,1769969080590188548),(1060,3416411),(1066,2892117),(1067,3449173),(1068,25636487233),(1069,210474592166844187422956601364),(1071,414377900465627161),(1073,28253503510),(1075,229254751731762),(1077,900826588974825544),(1078,1053948976305422442),(1080,136352462291090),(1084,304928894237698004548296326711805285138568),(1088,34156139337732942207516704),(1089,3514721),(1090,1135013769598091388),(1092,3416421),(1093,3449189),(1094,3129403),(1097,3383659),(1098,15532428756830967447588),(1099,3481963),(1101,873803891698974784),(1102,277332120402480537225142599686),(1107,62129789829200),(1108,954869784503271508),(1109,188570204045334),(1110,107605171330657843182632964),(1111,1711436585461309485),(1112,130857655943341),(1113,1058466322244468931),(1114,11806479219254303875113),(1115,1387144423317872681),(1116,71032472549158379721228440),(1117,828761848514101396),(1118,1135043461244207172),(1120,1039986903416344957671581024260),(1121,11363757331797856657449),(1126,3383361),(1127,9298240007917838893258),(1133,7822320315492702863515),(1134,16711581748),(1135,37782916629923850497703956),(1136,13577312604387119833129),(1137,76171182144862936817508547),(1138,1711436584052023325),(1139,1071986469458288813),(1140,3407982),(1141,210563054059579),(1142,1878054926186668085),(1143,3121467),(1144,8855509141296394911912),(1145,1603343596932210761),(1147,9445872496855834173626),(1149,210014305083454),(1150,12101501004952929599496),(1151,27918213227),(1153,1531270607449530393),(1154,1116998271979683897),(1155,13134590733973505613865),(1156,115708633757849303062952971453800430747652),(1158,25636511791),(1160,1008928925097934994),(1161,123160269275311),(1162,1080995317645312223),(1163,8855491066417430102052),(1165,195720318378052),(1166,15121510078609214046209153087049875460),(1167,107603031895715890569510980),(1168,23623114769),(1169,11363577187812560371741),(1170,25637159098),(1171,1135043461243240510),(1172,1603407919570575428),(1173,4169459615445604016169),(1174,1080987070838218952),(1176,122609439637699),(1177,12986944717192318984224),(1178,3652793136153727483908),(1179,508965586328887337),(1180,1085498367852232860),(1182,8892402629444485013660),(1183,1474612),(1184,23958790251),(1186,3579082728198977789981),(1188,6577340475),(1189,7584178244),(1190,170428262187030),(1191,16712073328),(1194,1896074272699867186),(1196,1153060609472340074),(1197,1121499673456353443),(1198,1080962870575276073),(1200,1720568578212331599),(1203,25692699261632521009700884),(1205,1603340845535633449),(1220,94909827262577441050689562),(1221,16712024170),(1222,70125519893996081396629640),(1226,881484038617951225741583335492),(1227,115763502530046219839840368),(1229,77380107905920324871979168),(1230,864793395117137981),(1236,107603032057855374236033092),(1241,16913473660),(1242,9298167936026860560442),(1243,2318613),(1246,39881627104115277281023180606786486418),(1247,3615976216347537866802),(1258,8744621485983115149468),(1264,102767992880222101798993988),(1270,195726291075108),(1271,13624737991),(1275,123709353795737),(1276,93090424349585941761245209),(1283,76171477301774766407581764),(1285,633898146491870578942523408544),(1287,138554573144173),(1289,1607921420640944196),(1290,8486285993711320203427),(1291,14462598659850004201478),(1292,1582191371073917402547305542893572),(1293,986402131136774339),(1294,1711436585125814325),(1295,1711436585461358645),(1296,25636487227),(1297,869299194237984922),(1298,139104127639708),(1299,3383607),(1300,210470662604424519479910858758),(1301,188186834760201105790816354310),(1302,1062978719374139562),(1303,9445746397715736567961),(1304,14499483139698522718212),(1305,1582216129875072045039775274549252),(1306,93469629767717),(1307,586854610503392973041473765539),(1308,1071985916615409820),(1309,1139541013624758459),(1310,3137877),(1311,846776247090618516),(1312,918840439003709588),(1313,18740564065546316900671508),(1314,2810197),(1315,1396149973103820825),(1316,3481957),(1317,122060489056403),(1318,120409342337178),(1319,986391685037809818),(1320,1531305793096949842),(1321,140754468577483),(1322,130306826412186),(1323,1630365194897940522),(1324,1071985917487964323),(1325,1121528812863496361),(1326,1715922041670615114),(1327,1603335349118509092),(1328,11363757331797856657444),(1329,17614096474918247351157474233877225490),(1330,1153060608667033781),(1331,12765583798204147130397),(1332,495430047629721638),(1333,3137879),(1334,1657439570226978926),(1335,11400367093718708535338),(1336,1711436584387829820),(1337,3383679),(1338,3416405),(1339,3481969),(1340,12654718649889257062408),(1341,2924885),(1342,1607831801718931476),(1343,3514709),(1344,15975132598552018321428),(1345,25569378366),(1346,77380144655277889508679840),(1347,3416445),(1348,118761551667395),(1349,1711436584052072507),(1350,1531270607113986073),(1351,22817710085),(1352,1724940787072729136),(1353,1139515171880214682),(1354,77380144655278989221634208),(1355,3383358),(1356,25636511823),(1357,27716632655),(1358,2531390),(1359,122608432963758),(1360,2629943),(1361,118761551667401),(1362,139104396091548),(1363,25636249679),(1364,160950945671164982053787009060),(1365,113262516822174),(1366,2891886),(1367,22818750469),(1368,3121493),(1369,1947341606001797778061369744162820),(1370,37782326334113491792052260),(1371,2924606),(1372,140754468479157),(1373,986392784549527699),(1374,208915598811228),(1375,11585118262331840045082),(1376,208915598811196),(1377,62127910543433),(1378,8486434612499023429795),(1379,5),(1380,3383639),(1381,414377900465766420),(1382,3449175),(1383,1342130966160039973),(1384,5503500350),(1385,3129409),(1386,3137917),(1387,210564866211932),(1388,72241877839983394625495176),(1389,3129583),(1390,1139516820946329748),(1391,68010047216050380687458440),(1392,1558296054712672282),(1393,16980517057),(1394,136355617038435),(1395,14228742341),(1396,57491281263333675548262985215131041796),(1397,196271215050844),(1398,563012082405703748),(1399,8892344072205176938656),(1400,1711436584052072501),(1401,208915598762076),(1402,1531274456545533977),(1403,15200369347456217153556),(1404,1396149973103845398),(1405,16118471665027722502496899308154044420),(1406,136352327213109),(1407,9445872513348911407290),(1408,139104932995308),(1409,208915598762044),(1410,16980082797),(1411,1711436585126076501),(1412,139104396083425),(1413,11437274092115052609561),(1414,14351940706808008589316),(1415,180324806451208),(1416,1603340847549096009),(1417,959370086870974617),(1418,13577312604388260913200),(1419,13577312605488510935113),(1420,25636511851),(1421,196271215042620),(1422,486442641329111076),(1423,210563725279268),(1424,25636118587),(1425,70730351788226115544826010),(1426,195720250826797),(1427,60480388087844),(1428,508966138702217252),(1429,13577312604388932198473),(1430,186923151433748),(1431,16980475965),(1432,14499514659397685002244),(1433,46733271146521),(1434,1585329197751697481),(1435,186923151433796),(1436,22951903257),(1437,1531274456948449353),(1438,13577312605488510672937),(1439,1139541013624791229),(1440,1585320401322909721),(1441,50583239565337),(1442,1117024661466939560),(1443,75263934175139728844816520),(1444,242661940067096226279310377001),(1445,3137847),(1446,35737886408742),(1447,1878069771338784859),(1448,130857655181387),(1449,3440750),(1450,74961259993876903796998308),(1451,1387144423384981540),(1452,131403384914083),(1453,3121505),(1454,563003285909766176),(1455,3121262),(1456,68726859595868),(1457,210564866080828),(1458,8855500134100697309386),(1459,3137905),(1460,1724940787072729168),(1461,2892119),(1462,1711436584052023349),(1463,1711436585461702748),(1464,3959881750),(1465,45084339224601),(1466,15385354707098933878834),(1467,113261375897751),(1468,62129588412489),(1469,58337681405927365620793497),(1470,129758144053359),(1471,1657393389933281360),(1472,563009331411722262),(1473,230905831235613),(1474,2809966),(1475,4612194985665668808784),(1476,4612194975768520573001),(1477,3121217),(1478,68726725247041),(1479,11363464596172608577555),(1480,11363464597822077575204),(1481,188021387845654),(1482,53881573261362),(1483,1139543212782231701),(1484,128656686538949),(1485,15705358435),(1486,7084401006900703273116),(1487,12986944727637813682245),(1488,1008928922883293336),(1489,7822248249101095469202),(1490,923343489412317364),(1491,869297544567750809),(1492,229253677752355),(1493,508967238280806459),(1494,3129375),(1495,113261375971486),(1496,131957302050973),(1497,172627352576026),(1498,881511234947454604767563907076),(1499,4612194985665668546608),(1500,1085498367852257482),(1501,72846562326919315621159088),(1502,119860995194963),(1503,208915598319661),(1504,563012083210747952),(1505,129207717552335),(1506,77378373754335464955224224),(1507,1058450378654703779),(1508,8560118009301033877541),(1509,8302034751047589240992),(1510,229256563884092),(1511,210564866211900),(1512,25703366681),(1513,116558433779735),(1514,1711436585126076507),(1515,11806479210458210852889),(1516,62129789829168),(1517,70729171056983362311127202),(1518,855787295844130979),(1519,16711843924),(1520,1736788),(1521,60755311598650549368701076),(1522,22951804953),(1523,116560313409685),(1524,959372835851509917),(1525,1153060608667033787),(1526,22951649305),(1527,104466155388989),(1528,1058450378654703791),(1529,1396146674166276143),(1530,14124386225482306836784080913900290052),(1531,3121495),(1532,508967238280945737),(1533,9445818464106941358256),(1534,633898146602654643770208157857),(1535,1008926177526521949),(1536,1711436585461702716),(1537,22951977030),(1538,13577366650332568428592),(1539,11363613216609780801565),(1540,1396176911138701359),(1541,1067482319001313434),(1542,1711436584387518493),(1543,193528073035808),(1544,8744810636617775857818),(1545,1071986469458534605),(1546,1058450378654703789),(1547,132507057873052),(1548,9445818456959444689056),(1549,122608164495519),(1550,71938096872088344611627174),(1551,65289410679062857581273236),(1552,170428463489049),(1553,1062978720179642575),(1554,9445818463007429746864),(1555,9445818460807802511536),(1556,77378373745326615895974041),(1557,4169450608246349348905),(1558,633900261816965556605950689473),(1559,140754468479163),(1560,65289410679062857581273238),(1561,96717644530288698296016921),(1562,231452701007907),(1563,1071985916682657955),(1564,8633891473697612832933),(1565,8560293671679284551816),(1566,1117015867520950365),(1567,1396149973305196582),(1568,22951976982),(1569,486442641329258546),(1570,93090424349583742737989661),(1571,2767335909264548052996),(1572,1117015867520688213),(1573,1703910586891928834940339568640004),(1574,210563054059570),(1575,12212041833064035303428),(1576,77379554463061318086918296),(1577,1531274456545771597),(1578,1531277205324841037),(1579,1878046129221296178),(1580,11363640238757300838436),(1581,140754468823233),(1582,841829151022677807420081086468),(1583,4382515672016318803437522207894360869488869380),(1584,1541621599501957116888347532460036),(1585,1153060606586699971),(1586,15532644931812305838116),(1587,11363577187812761837597),(1588,1630365194897940554),(1589,10441154401987918348292),(1590,1703885825068828578298268649308164),(1591,470965917450381615364382445435432260993030),(1592,3407934),(1593,53881573195826),(1594,1582216135013560243774555336785924),(1595,9445854489604351598745),(1596,127247928773387091154837557),(1597,3578961118364319522841),(1598,235851754471504),(1599,69516112662215539636289564),(1600,8855513642150397698250),(1601,104466155413658),(1602,1585320401255899209),(1603,76169411041232688092774554),(1604,193137990638882247014594314246),(1605,14647124667723489001476),(1606,14351949740946371952644),(1607,18740564065546316900646932),(1608,170980635459634),(1609,231454446207044),(1610,32989308600346),(1611,210014305083451),(1612,231453775011890),(1613,1585329197751541789),(1614,58487999436071791800262698384448749572),(1615,11437260579666500247579),(1616,9445818456959042003104),(1617,1603340846676647972),(1618,126457663250629),(1619,14021128846211247677481),(1620,94908868180439524536967218),(1621,72846340934460285912662152),(1622,16644915299),(1623,25692182694251661986512921),(1624,136355146244207),(1625,1153060606049755323),(1626,188023938105423),(1627,1531274456545533971),(1628,18776927656597554358921924727409786884),(1629,139101912670389),(1630,3121214),(1631,563003285842649141),(1632,75264524574546076341141640),(1633,75263602169766953224446100),(1634,138554371817629),(1635,959370087072440473),(1636,22951452691),(1637,1008928924963709084),(1638,285878490665677213313643393933224842425828776930754564),(1639,1585320400450560032),(1640,14698537114),(1641,22951403539),(1642,196271215050812),(1643,193524851810396),(1644,209463542431794),(1645,1724175665335251888982071854546948),(1646,1947341606001797778061369811271684),(1647,13893099706),(1648,756688304107593768),(1649,208915598368813),(1650,520014602124711450491054257581354672766980),(1651,9187564044323678077074),(1652,187473242849312),(1653,1396149972701093913),(1654,3579082728198977789977),(1655,94911081208762918173376535),(1656,114859537981652103437107245),(1657,1139543212849717450),(1658,792351146642277355529981591614),(1659,98966449619093),(1660,130857723322443),(1661,193520556679200),(1662,11806353092076055732249),(1663,170428664791065),(1664,130305551278274),(1665,986399381149384853),(1666,7018530795329298214214326133735450),(1667,1558295504352813082),(1668,230905831325756),(1669,1396148323836379161),(1670,11438017237181262135346),(1671,245135098992517561557031370756),(1672,1751954682080706564),(1673,6789090951241090211863),(1674,762599174861357561160967536676),(1675,1396151622371262502),(1676,9187564039926101582008),(1677,139103321989308),(1678,71939609532131683140452521),(1679,18481970014608444131287848475356139829193877758882906747486212),(1680,25637543998),(1681,139103993340097),(1682,186922681638989),(1683,11806208975238511067165),(1684,869299194237984938),(1685,1139516821349032106),(1686,122060489056415),(1687,22951903263),(1688,12175256455500821782597),(1689,1711436585125978189),(1690,136902218104978),(1691,14352066847730554765318),(1692,9187564034978299257016),(1693,1531292599292960836),(1694,12655308676420722188370),(1695,414381199201837081),(1696,188021991923785),(1697,918840439205175444),(1698,131404525985950),(1699,1787954343518199842),(1700,14020088499304699224117),(1701,12629004705464568999712994250933190660),(1702,11806208975238511042597),(1703,792374714829109685930913316909),(1704,2809921),(1705,1531292598890307604),(1706,1711436583985127484),(1707,1531274456545771587),(1708,1139513522209980564),(1709,229254751756307),(1710,37782916652445147639250992),(1711,25635856415),(1712,1062978719642771663),(1713,129758144454863),(1714,1085497268340744399),(1715,77380144857966264442429647),(1716,5111781308807900498647422900568224),(1717,25703391254),(1718,25569173526),(1719,188022192857113),(1720,8892407134146174632096),(1721,208915598417965),(1722,25692699261632521009700889),(1723,3136275286093304504345),(1724,1387139475112747028),(1725,8892389116999288537254),(1726,210014103412767),(1727,851279295821291666),(1728,46733606666265),(1729,1585320400853147677),(1730,1585329197751640141),(1731,1396151622773940262),(1732,11363685296194319745077),(1733,23891640325),(1734,8892344072204908503200),(1735,15532464787827211018276),(1736,140754468823221),(1737,140754468872379),(1738,3137883),(1739,1878060973500547109),(1740,136901614280841),(1741,7870515798429806254981881165643780),(1742,71335294331400890841784490),(1743,1067465274222354596),(1744,112162871140533),(1745,918837140670292132),(1746,1062978718233223331),(1747,131405465313438),(1748,1139515171880214698),(1749,210560503734298),(1750,77380144857966264442167465),(1751,70126184012814281074090120),(1752,118761551470745),(1753,7969822190145497145480),(1754,27716886607),(1755,53882177175602),(1756,3615931167705135464473),(1757,120410080764051),(1758,1711436585126027349),(1759,14462751801482010001480),(1760,208915598639181),(1761,195721459228708),(1762,986391685037899923),(1763,25692182694250012517670937),(1764,129207516225731),(1765,70125113957525223174881433),(1766,64080005230588764028600466),(1767,1711436585125814331),(1768,562996687028002841),(1769,1711436583582269469),(1770,1711436583582310429),(1771,837759151493054619),(1772,1387141674337476628),(1773,140754468872427),(1774,70124486750212318741995656),(1775,68726725025852),(1776,117269973957713831009583108),(1777,14021128878653820608619),(1778,623993115020358064898966044858),(1779,25636118559),(1780,116561924382917),(1781,563010432735363132),(1782,959372836119945369),(1783,188572821504050),(1784,195720317820963),(1785,4612194979067860787273),(1786,1396146674367512598),(1787,7859218298442515480729),(1788,1071986469458370723),(1789,139104060137653),(1790,94569476980901),(1791,563012082002993225),(1792,9187564043775398912153),(1793,170428664815654),(1794,1711436585125765173),(1795,815244452293714068),(1796,37782916625420250870333460),(1797,810737553594581141),(1798,4698128406),(1799,229254349103172),(1800,1585335794821455952),(1801,170428262187046),(1802,2793753),(1803,927847088032825408),(1804,126457663045790),(1805,70125113957525223174865049),(1806,70124745022643199228035208),(1807,70125667485961969869537416),(1808,574473699432992604957456220296),(1809,1135020367473262716),(1810,9298023808193998979221),(1811,131956429430987),(1812,4612172461069388365874),(1813,4612172461069388390450),(1814,12483723315),(1815,75264524615078472987492548),(1816,9445854494552758141129),(1817,68725651284027),(1818,68726725025851),(1819,586854611093760847591421329563),(1820,855786745148817573),(1821,495449840583950386),(1822,495449840583925810),(1823,70126220762172394527023240),(1824,13356212885382383886434),(1825,5192893617573520432040601749684385),(1826,864788446912536744),(1827,633897843965326329546490347720),(1828,873787398823288983),(1829,4612194979617281056841),(1830,170428262039574),(1831,27918188603),(1832,9445746390017477181599),(1833,77380144848943669944123561),(1834,72846562344937564031951017),(1835,14698406047),(1836,72845197051658138817970329),(1837,8080592741425252483229),(1838,139104932946113),(1839,860289794953273506),(1840,8707921659766498492578),(1841,1013427027838517396),(1842,954871434978828435),(1843,1139541563380416668),(1844,1711436585058967637),(1845,869298094323507353),(1846,103915929772194),(1847,1085494517682479270),(1848,2210970833029067331860461986643972),(1849,170428664717347),(1850,139104395993275),(1851,145655974592827369775372087065332959723524),(1852,1139522868595875996),(1853,139101912670395),(1854,112163139592379),(1855,945890769034245209017639723090),(1856,65893504672012992762839186),(1857,72846377827951732873371808),(1858,65289669010057028514939032),(1859,140754468872373),(1860,846777897163497635),(1861,1139539911093215405),(1862,3440702),(1863,1058467972921122988),(1864,112163139592373),(1865,14094897792715420344381),(1866,7527140877968797434009),(1867,864795043109781656),(1868,37783101322573157069455401),(1869,633898146676441610717519790248),(1870,9445818463005819003055),(1871,633897843965299302451033735328),(1872,235851754373152),(1873,58337459986447837458366600),(1874,1157548814259364036),(1875,14056698240332883968026),(1876,6936804533563641110676),(1877,8560212598639050645640),(1878,128657558904986),(1879,72846303896839356083912840),(1880,1135019818724311220),(1881,1135033564565053525),(1882,105565935427742),(1883,72846562340426815028764842),(1884,8892402629446632571036),(1885,986391134141128853),(1886,1947341606001797800579367948124164),(1887,4237642504136405637113980894198707373828341764),(1888,864790092890742843),(1889,139104060276923),(1890,64080005230591513344573586),(1891,113263121064133),(1892,1135039063197188164),(1893,1049465718180184227),(1894,1117015861279563861),(1895,9335169525961855860923),(1896,842269348727128227),(1897,9298010295745849467036),(1898,120410080796831),(1899,136903023509662),(1900,1117021358837448740),(1901,77380144857966262630260912),(1902,127248076626593098325008452),(1903,8228234248008869593235),(1904,136353267695774),(1905,71333744647248522018898084),(1906,116560715472954),(1907,139104060276929),(1908,118761551274137),(1909,72846488535439421625344175),(1910,102265185853589),(1911,1035951072081248424),(1912,42540407646426115833420473351871471776),(1913,129758144225455),(1914,616564567795119654100096221336),(1915,9150666053126253248580),(1916,860290344910356643),(1917,126456723619903),(1918,128107333427397),(1919,5192913425520954092845508001808560),(1920,1711499815500619836),(1921,122060489162949),(1922,623996741834728415181716185150),(1923,41875570517270124006366047229950066750),(1924,594282554151345458040014332077),(1925,9187555037125228961966),(1926,11438116331772267429950),(1927,8781713157804248031390),(1928,8707723493685574607012),(1929,9187564044324349452482),(1930,71939388288306286689861830),(1931,1121502422705283220),(1932,131957100691567),(1933,70730757616601235317104826),(1934,129758144315567),(1935,77380144857966262831554735),(1936,9445782428162425692357),(1937,1135033564967706709),(1938,94905288791508336031121434),(1939,122608030015637),(1940,70730388681719761126072506),(1941,21925156367801113723149285449856355237586364022970),(1942,14020561422897990434875),(1943,14130485216627722174506),(1944,210022157516859),(1945,614091105974102074567610114216),(1946,120410080755861),(1947,1116976276176338997),(1948,8892344072204908503199),(1949,105565599031354),(1950,1013432526403125411),(1951,815246651786821780),(1952,131407344656581),(1953,486442641530585138),(1954,136352328220729),(1955,846777897163530409),(1956,75263454537274165730443410),(1957,1135033564968681565),(1958,1080995317645164703),(1959,102767992781118716714647620),(1960,25637470394),(1961,11364230282884576247867),(1963,1080990366889836712),(1964,113811936993429),(1965,1053962722549907605),(1966,1121524412467937428)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2473765,get4 s2473765 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2473765 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d9420f8277061d 0x19424983411d22 0x161c2b9821f01aa 0x3d5c6f2845f027a) (w 0x3cd2249c13d0c9e 0x15cc2498f558952 0x124e09e8de50b0e 0x15cc24986491ea9)) (q (w 0x124e09e8de50b0e 0x15cc24986431ea9 0x124e09e8de50b0e 0x3cac48889150fe1) (w 0x35403280cd0926 0x379422f84950ae6 0x12546f285731eb6 0x3d7413e83109e57))) (q (q (w 0x3cac7774f558e4e 0x124e09e864f0926 0x1c94795cf350ae5 0x37942498f5d8952) (w 0x20c4894493827a 0x124c3248f5c9227 0x4f438d813d1bca 0x379638f873e8927)) (q (w 0x1b7209ec13d0926 0x3732249c6771e3a 0x3a6e6c3a3174e 0x179c2dc4ed19da2) (w 0x36945034f5d8272 0x3b345084f5f90e2 0x284e3138a1313ca 0x3b445ac829b0e19)))) (q (q (q (w 0x2c6c4944ecd801e 0x2c6e31686769253 0x18b41564f6195ce 0x3c10082511ec7) (w 0x6449b889a9ecb 0x17947b2808710da 0x11140d4876b1e42 0x3732043c6470c7e)) (q (w 0xe8c1ba8dbb038a 0x6a403d825a8353 0x3d8404383a306ea 0x87c5738dbb1eba) (w 0x18c030813d1bf6 0x3d7c0158a0308ca 0x37ec2228a030c7e 0xac09e8ae71b76))) (q (q (w 0xdd40e28f48810f 0x231c7808a048353 0x2e6c50786231492 0x36940d4837d0ed7) (w 0x21c32486430126 0x1114232802b00c2 0x87c5738dbb1bf6 0x17e47664087827a)) (q (w 0x42c18741a98bca 0x92c049489b862a 0x117c6d0806506ea 0x33406a8651126f) (w 0xdd412588709ebf 0x3d8622f8da100ca 0x3d9e2b980cd01aa 0xb2c1ba83090451))))) (q (q (q (q (w 0x77c007825103f6 0x3c0c0f885e510e2 0x3d9c25486570082 0x15cc0668db11ebe) (w 0x21b44a580189ebf 0xdd4127824b1ecf 0x111422f8da100ca 0x3da62b980cd01aa)) (q (w 0x21c40ef81fd1da1 0x3c0c0f885e51ed7 0x3347b484a90cb2 0x4f40438f5f0ae6) (w 0xb346284f69843e 0x17947b2800f0e02 0x3c0c0f884eb10e2 0x3da431f84a908c2))) (q (q (w 0x36c409e821f1ebe 0x21c2b980cd01aa 0x3d961ea89d09ebf 0xdc47788f69924e) (w 0x7f46d281c90ed2 0x17a2778c65903be 0x16ec2228ef100fa 0x3c0c5d084a903e2)) (q (w 0x37ec50180cd1ec2 0x3d7c6d8821f027a 0x3bc6043857301aa 0x188c07d87b91121) (w 0xfc309868b01ce 0x28444ec8a091306 0x35a41938f6d9332 0x17a404182dd0746)))) (q (q (q (w 0x190479986410c5a 0x18c2758ba11de2 0x12a42308f0303e2 0x3347af8a031ec2) (w 0x15cc6d880af01aa 0x37ec043821f088a 0x3dac32c4d69827a 0x27441ea8ed89de3)) (q (w 0x6a477581cb1422 0xd520d4c5e5001e 0x79c45d83150746 0x3bc43208f330352) (w 0x37ec4fb85e50e3a 0x18c25481f11b76 0x15b4781846109d6 0x21c6b48495027a))) (q (q (w 0x195c703859e8353 0x3bac0ef88709dd7 0xe8c6f646578cae 0xb7616e86589dd7) (w 0x3bac16e81df1c0d 0x167c31685e90106 0x195c43881f11bf6 0x36ec03184eb0352)) (q (w 0x15b425484611e06 0x4f40438d69092a 0xdd41d18ef48353 0x1794049800f04a2) (w 0x118478181f109d6 0x27dc09e89370952 0x15cc06680d5043e 0x1c6c04381a90b0e)))))) (q (q (q (q (q (w 0x35449b42dd8352 0x2f1416b4657819a 0x192c38f87271dfe 0x7c42f480830a26) (w 0x3545d0846100c6 0x3c0c2548da5081a 0x36c410f85730cae 0x4f40438dfb05ba)) (q (w 0x3c0c48881a9088a 0xb7409e821f0cae 0x1c6c0438573019a 0x21e0d487250352) (w 0x272a0d4c25706f5 0x1d9c61642dd87aa 0x24de321802a8caf 0x7225d0cf1916bd))) (q (q (w 0x8040074c2d8496 0x3b3c50342019da2 0x7b47b382010bca 0x191c6dd81f10b6a) (w 0x11940158ae700c6 0x35a609e8087088a 0x3bda703c4451ecd 0x1941258375074a)) (q (w 0x4cc222865908be 0x8847b14ef19d5a 0x1794007820104a2 0x125c4e8422183fa) (w 0x1af45484225844a 0x282450684979632 0x896112841e9deb 0xdf41b88a35122d)))) (q (q (q (w 0x3bd415789d1044a 0x3b243b4892707aa 0x3c0c1108ecf141e 0x381c778864703fa) (w 0x35a475681390276 0x88609e821f088a 0x310c50b85511661 0xf8c1f0868b0c26)) (q (w 0x25944d68a1105c2 0x2824112c90b1276 0x13cc0d78445124e 0x118403181ed0402) (w 0x21c3208dbb10e2 0x88431f84a903e2 0xdc476541af827a 0x7b443881af0e8e))) (q (q (w 0x11847568dbb00c6 0x88431f86410952 0x21c20d7c13d010e 0x292c43842219b76) (w 0x15cc0b08376922f 0x2b9c2d9824f00ca 0x18b4110867909ce 0x87c32c8495122e)) (q (w 0x2c6a110c1af027a 0x6bc11086470952 0xec61d887468443 0x245e31f86411e65) (w 0x95c007813906f5 0x308c29589170442 0x6be09e821f035e 0x16dc273813300c9))))) (q (q (q (q (w 0x3cdc4f242218b6a 0x245e05589ad0222 0x1c7251acf190e91 0x26a450241af835e) (w 0x2cc60fd82ac9637 0x35a62dd83710cf9 0x339a703c5b306ed 0x36ec69a4ce79b76)) (q (w 0x4f45e381af1c0e 0x3c2c2544d35843e 0x34d460a8e8e9c0f 0x321a60ac13d043e) (w 0x39f424a857302c2 0x139c2d98ae70952 0x35a410f813d010e 0x6bc6f28c15027a))) (q (q (w 0x1ec7038678892b 0x8044de45b38986 0x3c4c261813d0b66 0x4e41b8827d09ce) (w 0x292c2da85b71d1e 0x6bc09e8c15092a 0xb841958a80892b 0x269c58d81d71122)) (q (w 0x1c942b980af1326 0x1924325863d0056 0x2cac75f402b888a 0x21ac2ab88c71146) (w 0x190c49b8a491112 0x1af43428093123e 0x6c01a88850032 0x36ec22285a110da)))) (q (q (q (w 0x1c6c206401980ea 0x21c3a384450056 0x6200dc495035e 0x3b3200cc07519ce) (w 0xf240f68ac50ec6 0x18f4789806309d6 0xdc409981f10c96 0x6c00c80750b76)) (q (w 0x125409e8087035e 0xae599897e8033 0x1c6c22280190ed5 0x6bc00d849506fa) (w 0x285200cc1af1bca 0x9f40418f030c9e 0x8845cc83710e36 0x642da85b7080a))) (q (q (w 0x6bc09e84950036 0x358c78e80108033 0x3b6c032401b83e2 0x273201ac247054a) (w 0x144c386408795a6 0x91c1ba413d8a0a 0x4f41378374835f 0xa0a24ac0110443)) (q (w 0x16ce24a82c7006a 0xdd2321c01717b5 0x190c369870d0532 0x7a42d9806509d6) (w 0x74450945b3802e 0x8961128613135a 0x249c032845d1412 0x13cc2f2813d04f2))))))) (q (q (q (q (q (q (w 0x18c41564643888a 0xdc403282790c63 0x16cc32180110da6 0x4cc00d8641043e) (w 0x6421f81f10b76 0x3c7c1e4476b9406 0x1b4c3b5806309d6 0x87c2d986430022)) (q (w 0x16ec0f8801b0266 0x280c3208019087e 0x5c24a825a8b67 0xd614c8034892b) (w 0x4f224ac375092a 0x3da2321c01105ae 0x11142d984950746 0x16ec09981f1043e))) (q (q (w 0x125600c843f0036 0x272a2d9c9291409 0x269c502876b872a 0x19ac28f883e90d7) (w 0x222c44988831182 0x184c4b58887111e 0x27644cc89fb0d16 0x25944d68a111412)) (q (w 0x4427985e51216 0x9741418235048e 0x10a422285a100ca 0x1d220f4c01703d2) (w 0xe7453987951a6e 0x2d2444383e30736 0x184c1958dc31db2 0x27944cc81d705c2)))) (q (q (q (w 0x26b45088a0913b2 0x1174485893b12ca 0x3db20f4c1e9099a 0xfb419380af01a6) (w 0x1942338271061e 0x3d9478343ed888a 0x11740f38dcd107f 0x7a41ba83ed00c6)) (q (w 0x5c00a821f088a 0x1c0437a86ff0266 0x7a650186410c7e 0x1db42f286310021) (w 0x16ec1b881f11cfa 0x89478243ed887e 0x1d9c50485e909e6 0xfb4031845d0792))) (q (q (w 0x1bd409981f1088a 0x89621f85bb0e02 0x7a411283a3107d 0x1bfc37a87011406) (w 0x16ec10f8445092a 0x6421f801b03e2 0xe941238ee283d3 0x28344a0891a844b)) (q (w 0x11140f48a0f1412 0x7a600c843f0036 0x4cc0f483b100c9 0xfb600c843f0b76) (w 0x12563a3845d1cf1 0x26644d68d771305 0x44448289d913ca 0x5406d85990156))))) (q (q (q (q (w 0x4cc1d48ccb0092 0x280c32087471cea 0x4cc0f484951bf6 0xfb422c843f0b76) (w 0x89c48b45998032 0x17e4300862d055a 0x19640ff8dfb0e7e 0x7c42f280110ca2)) (q (w 0x12546fd801501b6 0x16643a3837106fa 0xfb42dd813308b2 0x7a410f8019087e) (w 0x7a60f485991d9e 0x7a421f801b1179 0x27921f6c4450032 0x1cb43a345998a8a))) (q (q (w 0x7a41f685bb03e2 0x7a600c843f002a 0x16d21f6ce830c11 0x7a600c843f03d2) (w 0x81438186f71839 0x161c22e861100ca 0x1d8431e864b002e 0x3bf439286108c5b)) (q (w 0x179400887610c5a 0x10fc2dd81330bce 0x18c673e83748c5b 0x27dc5028edd16a5) (w 0x1c3435d86310122 0x117403282c7048e 0x3d3a318c761088a 0x1d2446988571dba)))) (q (q (q (w 0x69c29f870d0d76 0xdd2328c761059a 0xc6c27146598792 0x29cc564878f0e9a) (w 0x277c2a2856710a6 0x19641a388bb015e 0x18c0f386510122 0x18b42ff863108ce)) (q (w 0x192c3248017088a 0x87c78e863d1736 0x10fc2dd8133006a 0x179400881e90ec2) (w 0x3caa01ac0190bce 0x236c2dd431b8b0e 0x10fc2f386490636 0x1cfc00c81e9006a))) (q (q (w 0x107a01ac1e90ec2 0x1d8c73e82d30e4e 0x21ac2d9431b80ca 0x281476e88d3010e) (w 0x368438f8220810f 0x18f432585e9010e 0xd410f84450636 0x1940f481f10036)) (q (w 0x10fc2dd813308ba 0x39a44fa40878032 0x26544478a7f13c2 0x2e6c76e88c513be) (w 0x79c222853f140a 0x192c00b846700c6 0x6421f801b010e 0xd40f4863d0c92)))))) (q (q (q (q (q (w 0x20c38f8642843f 0xd410f864b0bd2 0x18c00c843f03e2 0x7a4324808708ce) (w 0x1da01ac1e91602 0x18414840778f2e 0xd478d408788ce 0x1c9400c843f0036)) (q (w 0x192400a808703d2 0x6421f803503d2 0x21e1668422806b 0x87e1ba8299083d) (w 0x2602110c3a30682 0x1032148c9e31666 0x6c0f4871b088a 0xd600c843f006a))) (q (q (w 0xc6e2f285e70021 0xfb2206cb9b1925 0x163c6d843ed8b0e 0x379401a85b48b67) (w 0x6600c843f03d2 0x3d2201ac7590e7d 0x1241a941e99b42 0x27441ca89ac86a7)) (q (w 0x18c657989fe8c5b 0x18f600881390b79 0x96a321c27d0791 0x19461bb83790546) (w 0xb0232cc4bf0021 0x167a160c7a10fd6 0x1bfe2b7857701a6 0x21a380c39b0e71)))) (q (q (q (w 0x3bcc5f8472d87ca 0x20fe19f8e948f2f 0x126630684990c15 0xe961d28bdd1859) (w 0x192435ca871801 0x16dc2da81330972 0x221656b874a90db 0x130c33c82a90db9)) (q (w 0x22ee6d282570392 0x292a45ecda106ed 0x3c643a548c19dbe 0x241616e874c91b7) (w 0x245e1c582e306c5 0xd8c3a5823516f9 0x15da48fc81111a6 0x1a0448f492781aa))) (q (q (w 0x25060678316926f 0x1e524bfc3851d31 0x23524c0c5dd0bb6 0x179c2db4995912e) (w 0x27360668576937b 0x21aa4f0c53900c9 0x370a1adc8d106b6 0x55c048486b83ae)) (q (w 0x2a1c6f149e382e6 0x1a7c3114a139112 0x9c46fe4a1588aa 0x2b162eb8dc09503) (w 0x13c256bc39d1ba5 0x19258dc6a5097a 0x69424c4b2b849e 0x13843114b5380ca))))) (q (q (q (q (w 0x1a9400c8b1a96fb 0xdd40998b2a9637 0x2f6e6d08b2b86ee 0x1d1a472c5dd11c9) (w 0x14dc2784bf19976 0x22404583fe9803 0x307673e8b2a982b 0x285c294818d0be5)) (q (w 0x17ce17087a88a53 0xa0a294c84d0a51 0xeac168824f03c6 0x324e72d8064909b) (w 0x339e64984bd0cf9 0x183269ac4bd1b49 0x67c5424d6382be 0x2a2c4e54d778ece))) (q (q (w 0x69c2134a8b9376 0xb42444dc18692 0x26e45b689a49b9b 0x374e3b38a849373) (w 0x359400786cf1e1d 0x37f65df87949bcb 0x3d1a703c1e31d89 0x1a9c4264e5b8756)) (q (w 0x2c943c38bbe909b 0x2c6e29c8b1a9cd3 0xcf43b38e91083d 0xbe42b34e7985aa) (w 0x1464389844e9d07 0x3a663c98dcc9d2b 0x8a619e81e30451 0x219a75fc01301b1)))) (q (q (q (w 0x157644487f70aba 0x3b2e73e83e50845 0x3a12766c893110d 0x2cb2742c5fb034e) (w 0x1b3c7214ed9815e 0xa8c1bb4e43859a 0x1be46b18aa49db7 0x3b7e14c870c9ac7)) (q (w 0x339a771c24f06f1 0x34d2778c1e7038a 0x16346d84ef58d4a 0x109c0d08aa49def) (w 0x30277fc75d0e8a 0x2e5c39f4f05813e 0x3c2e29a86069e0f 0x1782787c2570391))) (q (q (w 0x3a8a2f0c05b10ee 0x3d1c032487783f6 0x3c4e0f180649d47 0x1d1c51f80cf1449) (w 0x33c0d18c1e9e37 0x11f278fc5930686 0x324a799c4b50972 0x247a605c1331816)) (q (w 0x247e1e7837f05c6 0x26c279bca250e8d 0x234a7afca2110b2 0x23b44744c999932) (w 0x3d861278dc491d3 0x389c16f85070ced 0x3d8e67b8eac8a0f 0x15da51dca3b0e85)))))))) (q (q (q (q (q (q (q (w 0x13bc2748f679e6a 0x1d0c39f83af1976 0x23de61788f69ed3 0x28fa0b4c169032d) (w 0x17bc4dc4197819e 0x6e262801a9373 0xd927b5c1a50c19 0x75c4a34f6d85d2)) (q (w 0x359660b8d64928f 0x272c4dd83851ed9 0x3dbe0b98eec9edb 0x3dc64f38af5135d) (w 0x2af27b9c2cf0839 0x350a55eca011e96 0x60408b4d43867a 0x9cc1e24f7582ee))) (q (q (w 0x130c46743c59472 0x2df626e8b7c9eef 0xfec143816714c5 0x2ec43a3416787f2) (w 0x373c1e68ea694c7 0x38aa753c2e9070a 0x2dc6474e2b8ba6 0xcac4d64c8f81d2)) (q (w 0x3dee29c8e909ef3 0x1a2c22982e91e85 0x27fc50289df13ae 0x15ca7becb9b1376) (w 0x16dc2c383ed1ede 0x26a622989a887db 0x10827b7c1c30071 0x165408b8db30302)))) (q (q (q (w 0x6045054f7f834e 0x165408b860f1b66 0x192c024834d034e 0x462505c7610c92) (w 0x46606983470b1e 0x214c7c0ca731ea1 0x275c4fa84531a76 0x28144ef8a030c92)) (q (w 0x39c3e58d0c9f07 0x26ec174897d0666 0x2cdc5588a8a8f97 0x67477681149f0b) (w 0x16542db860b0156 0x1d841ed87cb068e 0x264c4dd80491f06 0x280c32489df0c96))) (q (q (w 0x3bec54e8f529f07 0x25f45058f879376 0x192c4c985031b8e 0x19244eb89df08a6) (w 0x269c1c582e31406 0x371e5028f831376 0x234c19988051a19 0x3d441ed82e912fa)) (q (w 0x371c1f685030232 0x192c02489bb1326 0x321f6ca030c92 0x24c15584c3033e) (w 0x19e433e841f084e 0x9c413f8277145a 0x2d4c748830f03c2 0x16443b283411e16))))) (q (q (q (q (w 0x2e1e34a8b86945b 0x2c8a686c4bd0b69 0x67c06c8eed002a 0x107c2138cdf034e) (w 0x17c7aa830f04ee 0xd047858b531d22 0x15ba591c5910eca 0x162c2b74b538b0e)) (q (w 0x371e1f68a030caa 0x1ae413f87271b3d 0x280c6e3801908be 0x15ba6e3c3ed0caa) (w 0x193c7818a030e4a 0x3dc44c24f559406 0x3d360408f4c9ee3 0x1d4a7c1c4531885))) (q (q (w 0x7440b34f8998ea 0x281465e8abc9f17 0x3e364dd83db07da 0x264c516881d1395) (w 0x281450086950caa 0x34345e18e46903b 0x193c1f687650e4a 0x38d44e54a2d9406)) (q (w 0x20745008695145a 0xfb44dd8a051f1a 0x29cc58c481d9406 0x27d45838a2d917e) (w 0x391e502868513be 0x264c4bf8b231395 0x3c6472386850caa 0x2804502881d13fe)))) (q (q (q (w 0x25fe50189bb07da 0x5541c6851b1f11 0x24a457686870dca 0x284c22988a311a2) (w 0x25fc327834513ae 0x257c49789011736 0x27fc78c868513be 0xfb45008a05103a)) (q (w 0x343a343ca031376 0x113c2b385dd016e 0x188c0ec85451bfe 0x193c4eb84531946) (w 0x2314445885703a6 0x240450186951c0a 0xfb4500895f125e 0x1a1c4d38a051376))) (q (q (w 0x3d2c6ff444f93be 0x113a343c9df140a 0x113e2278f551b8e 0x381440ecf81117d) (w 0x26ec34a844f134e 0xfb61f68a051402 0x30aa227c7551d0d 0x1a0c59e497f8d06)) (q (w 0x30ae3ac8ab89647 0x16d2687c75707d5 0x1d0c39f8cbb09d2 0x113c5004dc78eae) (w 0x862723ca0307da 0xcbc6c1801d1456 0x1ddc4e587930576 0x185430b80e91cba)))))) (q (q (q (q (q (w 0x31542718b391736 0x1f7c56687a91106 0x151446988d710ae 0x257c49789010e9a) (w 0x264c17483db13ea 0x195424089bb13be 0x280c1f68dc7089e 0xf46894f559c8e)) (q (w 0x344e27185f5015e 0x220c2b3848906d2 0x235c42b8839159a 0x14942a2874d11a6) (w 0x27d44eb83db08a6 0x193c1a289bb13be 0x280c6e38e471eaa 0x3c6427c4dc787da))) (q (q (w 0x1d6462d86811736 0x122227cc6e1006a 0x2b3444185671a26 0x3bba689c8571072) (w 0x362468f4e479b8e 0x31540a78d4f07a6 0x29dc3c6837f0652 0x215c3fc88050f52)) (q (w 0x235446c89cb1116 0x223427c8ac311a6 0x27d44eb83db0a8a 0x24bc4af89df134e) (w 0x192c50089bb1202 0x280c723820b0c9e 0x53e6e38e2d07da 0x1d0c1dd8a530b69)))) (q (q (q (w 0x130c24c80d689f3 0x56c0af85b90c1a 0x13e45d283c30d6a 0x1d0c39f8d630502) (w 0xfb46e3814f0eae 0x2cf44cf40d79406 0x28947ad414f930e 0x16dc2b781590032)) (q (w 0x35c57f872b0ae6 0x1d2206bca0307da 0x5f421043ed94e6 0x41618881051dda) (w 0x366054815901b1 0x1c1c388829f0dbd 0x13a429b8159896a 0x3641888e91097a))) (q (q (w 0x13940ac44998b36 0x41474884bd09d2 0x1cbc2db85b50932 0x4163b180d70682) (w 0x187433088d115b5 0x3bbc171854505aa 0x28144ef8f4b134e 0x35c3b181051376)) (q (w 0x23ac590410593ea 0x32f454541598a8a 0x12665028f4b1df6 0x23b44684105820a) (w 0xac474644f99642 0x19867258df28b37 0x38ac2bd896118b9 0x2af236fc9010a8a))))) (q (q (q (q (w 0x4160828a05103a 0x1cae6788ab306c9 0x25ce194832d12e5 0xd8c30b80b302cd) (w 0x159c5818f6d19e2 0x203c433881f0bba 0x20147c28a75150e 0x151452384531006)) (q (w 0xe141e6833105d2 0x277c4e5897d13ae 0x1d8439785910b2a 0x207e2d0810501ae) (w 0xa9c38786030849 0x8cc0e182090552 0x1f2a301c2d50462 0x180c4c989df07b6))) (q (q (w 0x1cbc2ca85910082 0x2a2e08280d70ec2 0x7ac213827f17f9 0x8c411981c31cda) (w 0x2a2c40f4ab385aa 0x151419c8d74903f 0x207e40f89ba8673 0x2a2e3b0853b0c0d)) (q (w 0x219c5cd89370e6d 0xe144018805150e 0xd1c1a78f86926f 0x151449b8a4712fa) (w 0xc9c4e583cd05d2 0x24de4dd881f13be 0x264c4be833913ad 0xd2c1a68abd934e)))) (q (q (q (w 0x277c49b8e310682 0x207e0828761103e 0x126c220850908f9 0xcc4585450995ce) (w 0x2314402893785d2 0x25f434a83850e6e 0x2b6e40f8a011396 0x11429386050949)) (q (w 0x16dc57380ab0b22 0xd3c3978b0b8b6a 0x1e342c888b51326 0x272c34a8dcf1196) (w 0x41406b8adb1402 0x26c6a548b5903e 0xe141e68ea706c6 0x185c6e788bf101a))) (q (q (w 0x188c2b387150c2a 0x231444588571946 0x37fc6e785dd0bb6 0x275c34a854508a6) (w 0x24bc4af8a011396 0x277c40f88b51202 0xd2c7ab48b59376 0x35c2c8872f0682)) (q (w 0xcb46574adb8eca 0x350a5fec2e90716 0x269c68685b701b2 0x25f43e5899317fa) (w 0x31da3e5c3db13be 0x3df262ec7650b2a 0x114c06b8c5d0f96 0x207c45a8adb13ae))))))) (q (q (q (q (q (q (w 0x4164dd89df020a 0x28123e5c5911515 0x2a8449b4105820a 0x22d62188cfc903f) (w 0x2a8678e80850cf9 0x2b6e4b9833112dd 0x1cba63bc34f0e5d 0x31da657c595068e)) (q (w 0x165c6614c778b2a 0x2ec1968a42997b 0x330e26e85e09487 0x25f45b68ab115e9) (w 0x15445864af59e96 0x1eee3dd8128961b 0x3b944d88b7312e1 0x26c664c874a92e3))) (q (q (w 0xfae082875507d5 0x1ad25b9ced90621 0x389c2844c9989d2 0x219a284c5970b6a) (w 0x151417488d11736 0x3c644dd89df1442 0x1e3467a4cfd87d6 0xf6c686c74d11b2)) (q (w 0xda24b8ce2d12e2 0x277c4698545159a 0x26ec68fc3db0e9a 0x35e1f580d70a12) (w 0x159c244805d17e9 0x215c41c8acd186a 0x1d34292845311a6 0x3bec4eb854512ba)))) (q (q (q (w 0x24bc4ef89f5134e 0x3d450089bb1202 0x344c46b497192e2 0x1d34229834711a6) (w 0x275c68f85250a8a 0x26ec4ef89f51df6 0xfac06b89711402 0x343c0828cfd1cba)) (q (w 0x26c14740d7820a 0xfae1a48e1a820b 0x34c221fc43f1041 0x20c260482189a2) (w 0x11ee287847a8983 0x38ba4b8c3f315b5 0xb8c7924adb8a76 0x8a6167822897eb))) (q (q (w 0x88267ec2e31c11 0x1804721422187ca 0x2576178895c8c03 0x28da4a2c5d51289) (w 0x1d8c7184a3784ae 0x344e3398e369a1f 0x87a68fcf290add 0x22c160421f87ca)) (q (w 0x282e5058c5c8583 0x22b2698c5ff1d09 0x17c74748ad9b16 0x2ed66c58bb49a97) (w 0x19243cc58d10f1 0x1d9c5594c0b9816 0x536490814c9567 0xc1a005c32d0015))))) (q (q (q (q (w 0x7c3cd4307951e 0x33964908ce48f37 0x39aa6b1c75b1d0d 0xb845214d75876e) (w 0x21e602288789487 0xd6a6c4c8af1b35 0x1b1c349435b8d0a 0x1a4e2a3879a8d0b)) (q (w 0x1e6e05e85d50ac9 0x366e2c9819d0c15 0x1c226e3c0d71405 0x13b416f4df38c96) (w 0xc040e88c6c9c13 0x22a2636c32916ae 0x5e429348a9801e 0x193c61d85e90306))) (q (q (w 0x22a2293c597008a 0x34e2006c00d0022 0x272a454c34d0b2e 0x277c2a289bb09f2) (w 0x39745718a3489f3 0x3c8c6728a049c37 0x231453f879b1c36 0x1ea43e4887d11a2)) (q (w 0x151417184f911da 0x27d44ef89011376 0x25438444f9925e 0x39745cd40958e1e) (w 0x34ec241857a9c37 0x23144eb8857159a 0x2bd44178b6d0a4e 0xbc47918a051dde)))) (q (q (q (w 0x277c4fa89bb0e26 0x5b40df8c6a905f 0xd941b184351992 0x2b3440784e30af6) (w 0x2c844a288d311a2 0x386c4e5837f1df6 0x277c48089bb105e 0x1c4c38a892f13ea)) (q (w 0x13e66e385a109f2 0x2344543880f0e55 0xf3c71a8b2109c2 0x23d44f3837f1c66) (w 0x1cae17189c512a6 0x296a417c2cb1be5 0x36ca47ac34b1566 0x1654454864b0092))) (q (q (w 0x2ace62e81a7069a 0x296c57ac0471b5d 0x1924635c5910a76 0x16446504cc99566) (w 0x37ce20688d29943 0x1da1a8c3510e5d 0x34c42dd847d002a 0x100c208872f0c9e)) (q (w 0x1de2f285910c22 0x1d3427086c118e9 0x23a439c8ad70fca 0x24044978a011c0a) (w 0x22fc47688d112be 0x26ec1c582e30f1e 0x25f448189d68807 0x29fc2018ab31992)))))) (q (q (q (q (q (w 0x15144dd82e30f92 0x1dc4eb440393be 0x23cc64c84ef09da 0x27fc50082810776) (w 0x397401a8ae31a36 0x3cc43b28403140a 0x23b43c788d1110e 0x277c4dd854505c6)) (q (w 0x371c27c85e50bce 0x1e743f482a0806b 0x2a1c4078cf1122e 0x1d342ed85dd11a2) (w 0xa1477d8e331c6a 0x257c70c89cb140a 0x17b42d0872b1202 0x1de38a85e50bce))) (q (q (w 0x3a7a201cddb1735 0x27e44be85950a86 0x3cc40e988d30ff2 0x57c20189df1396) (w 0xdf41408ba50786 0x1dc3ab87430e7e 0x1de38a85e505e2 0x100e1a5864f0e5d)) (q (w 0x2acc208cb3312f9 0x2074560472b93be 0x28141c5872b1402 0x26ec2f380771c36) (w 0xd66e384f9006a 0x2d6c59a40779406 0x26ec0ac89ca89f3 0x113c24c415993be)))) (q (q (q (w 0x1efc1c08cee8933 0x185c688877b0f2a 0x36146c1843501d2 0x203c44184e30af6) (w 0x234c46888d7159a 0x269c24c8a011642 0x24044af89bb1396 0x1c4c49789f513be)) (q (w 0x1de03b85a102b2 0x5664dd88eb1ea1 0x3d4221ac9df0a8a 0x281430e849991a2) (w 0x1c5470d89df1e46 0x1de03b84350e26 0x8cc117829b0411 0x1de03b8a028537))) (q (q (w 0x1ec04b8d1102b1 0x28044ff8de50036 0x1a5434586a10f2a 0x38d42ed85dd0d02) (w 0x257c480892f1c66 0x15142f385e51c32 0x252221ac9df01ae 0x28143ab8d911736)) (q (w 0x277c4e58545086a 0x36646d74435934e 0x1d842c8853b0e5e 0x10d621a89ba8e57) (w 0x2fea40ec5951b65 0x18042138e911636 0x562300c2cd0d9e 0x38642a286011736))))) (q (q (q (q (w 0x17941a0876513be 0x10820acc0d70bce 0xdf40d38427053a 0x2a1c59c873712fa) (w 0x3d4446988d1159a 0x281450085450d2a 0x1d940ac8e1913be 0x179c2f28c2b0682)) (q (w 0x1de429440d781ae 0x34ec54780331242 0x215c566888318aa 0x151457888c51192) (w 0xf5463940338ba6 0xf5c019415985c2 0x34ec65b874d08a6 0x215c61a8a731536))) (q (q (w 0x3d2c57888c5117e 0x277c2a289f51396 0xce4d38a050dc2 0x1dc01987551b25) (w 0x275c2a18c788067 0x1a54343897d118a 0x272c5008ced15e2 0x27d43b789df0ba6)) (q (w 0x1806262863c8a53 0x269c01985291409 0x18f615a86e68a53 0x142632785270a11) (w 0x1eca293c0331401 0x275c284897d01ce 0x74452f450993ea 0xb43c88d110ee6)))) (q (q (q (w 0x159c244805d016e 0x215c41c8acd151a 0xb622985451116 0xfde3a883f70dd1) (w 0x31fc15c86991629 0x6341fb86c30d82 0x22944698d850bea 0x1424292802d10fe)) (q (w 0x251449789010416 0x10ac313402d93ea 0x1e443c98d1118be 0x15ec05b80bb003a) (w 0x2b3448383070432 0x222c42b87df0ff2 0xaec0eb83350a8a 0xf5c34c87e6860f))) (q (q (w 0x35f43a886e9167a 0xfde46988a50576 0x1b8c63f818d0be9 0x234c482442b8d32) (w 0x24bc48083070913 0xc1e4c9894512be 0x363c651837d1609 0x142622981d71116)) (q (w 0x2c5436186c10855 0x21fc45283f71b0a 0xcd415d83070a12 0x27d44a2802d1326) (w 0x14a42938901125e 0x269c4e589df0066 0xce099837a805b 0xc1e1e882b507fd))))))))) (q (q (q (q (q (q (q (q (w 0x19421e8cc8304b5 0xfde6d080650266 0x78c6fd86a91815 0x9fc7848e8a8857) (w 0xc3a215c42b03ce 0x364421585098e46 0x13145b2442b875e 0x14a649885e88a4f)) (q (w 0x1ae42778dc903e2 0x1ae2293c4c50a4e 0x12f46d0468794aa 0x35842f484931836) (w 0x24c09d86871d1e 0x1de603b81e30a4e 0x9fc13e8f0906e9 0x1dc3bc81e71502))) (q (q (w 0x16f46b084928ef3 0x149c049813b0d0e 0x149e6d083ab097a 0xddc12a8e5707dd) (w 0xc541a380d906f2 0x10ac3bc8527061e 0x3bc2215c077005a 0x4cc5128f491e12)) (q (w 0xebc6d4895b06f2 0x1cda293c2570026 0x2f1c1be8a0516be 0x24542dc81391a8a) (w 0x1a042748a590d76 0x77c0f08ef11926 0xb4215852704ae 0x2454747452780ee)))) (q (q (q (w 0x101c1d583ad1472 0xaa435943ab80ee 0x7241d58207054e 0xb421582570a4e) (w 0x9f46e243ab80ee 0x16f2215ca8103ce 0xc2425e80ad01e2 0x2f6a184c13b1b42)) (q (w 0x441f78d6500c2 0xb41d5807703e2 0x95475b4527898a 0x149c04945bd8d9e) (w 0x1dc01683ab0b7a 0x31407680ac8a4f 0x2b40788a4a8ef3 0x306c74747b38276))) (q (q (w 0x4ec3bc87b3061a 0x22965b18ad28f67 0x368c35284bd1ad1 0x149c46087b3080e) (w 0xeac2de8345109a 0x2b2a3d9c077005a 0x12f46dd484d8a8a 0xc2452748e99b46)) (q (w 0x2304215877911d2 0x16f43d985270276 0xc2601683ab00ee 0x4e41bc8ef51b41) (w 0x16f475b86cd001e 0xb41d5830904ae 0x14a4488430980ee 0x13bc27481390b6a))))) (q (q (q (q (w 0x78c1fb86511bf6 0xeae03b83af080e 0x18c02f8a8103d1 0x37ea215c65106f2) (w 0x4cc7a481e704fe 0xebc18483ab0856 0x1d021d5c077005a 0x194460882710a12)) (q (w 0xc241d5813b1b8a 0xeae03b802d075e 0x10ae45f8a731209 0x277c50285d30e6a) (w 0xeac284ca0f13ea 0x2c7c46d43ab8612 0x72c0e28da90796 0x37ec3408bb11e92))) (q (q (w 0xebc18480131736 0x14241d5802d00ee 0xbb43bd43ab8612 0x3d2c3458b8c8a13) (w 0xc244e589ff140a 0xb601683ab089e 0x2cb2184c1cb0c51 0xeae2e9874d147a)) (q (w 0x21a43fb87b90015 0xb842a28b3910c2 0x231442b86de8017 0x2c1c430887d11a2) (w 0x280417086950c3a 0x28142e98545134e 0xb472e89f513be 0x149e3ac8c2e889f)))) (q (q (q (w 0x1cd2294c02d00ee 0x28142e986519742 0x14a450789f513be 0x2ac4583444f889e) (w 0x28147a58695165a 0x14a64ef89f51402 0xe8c18880af1856 0x113c016834100ee)) (q (w 0xc64604889c889f 0x25843a48bad0e9a 0x218443e88d109c6 0x1514170861d1006) (w 0x27d44d38a051e96 0x196c497895f13be 0xb42278ae30dc2 0x1a2c1708e2a8dbf))) (q (q (w 0x27d44d389ff140a 0x2b8c36f8b9b13be 0x2a0236fc02d089e 0x335c21047799872) (w 0xeac53a83cb10fa 0x27d45028f4b165a 0x113c571876313be 0x1dc1d18311015e)) (q (w 0xb636f802d0682 0x1cfa03bc3df0e71 0x13bc23343df9476 0xf2614083c8889f) (w 0x236a36fc29f0461 0xca457c47b385ba 0xca41978986913b 0x311448c8a289183)))))) (q (q (q (q (q (w 0x2cf4312891b05c2 0x222c5008683029e 0x235453b88d30ff2 0x23643c683d5182a) (w 0x1ecc46889ff1ab6 0x264a474cf191736 0x23a2475ca011646 0xb6a460c9cb1182)) (q (w 0x253479d48e9975e 0x13ac16f48ed863e 0x8c216fc4a30942 0xa7c16b49038596) (w 0xde248cc7110e0e 0x251609989319db6 0x1ae24c3c2090461 0x242514c06100be))) (q (q (w 0x18343038f5d0b2a 0xecc73d84ed14a6 0x1d5c3a1873f185e 0x1fc04086008123) (w 0x292c0d480788c03 0x26f20d4c6010272 0x29cc3d946018272 0x28744d349bd917e)) (q (w 0x28f66e480929477 0x22ea559ca3b1395 0x3c51b879704fa 0x16d45e18e8f147a) (w 0x199c4ff48bb9496 0x23443d185b5094e 0x2e6c78c82dd11b6 0x24469688bb141e)))) (q (q (q (w 0x4e445d4ac1805a 0x44a45dc02d0b6e 0x2b2e1a681a70b2a 0x3e0a57cc0410465) (w 0x283c4d389d705c2 0x182a591c5451736 0x2d8e3b281a70b2a 0x2c8c5d2c3a31e2d)) (q (w 0x2b042db8b6301b2 0xb404889df1176 0x23445438ab29177 0x1cdc5024ab3946a) (w 0x2b0648288d1150e 0x2802591c75707bd 0x2a1c4d389cb143e 0x2b02604c90511a2))) (q (q (w 0x19fc3408d4517de 0x2b0603184bd19ce 0x324c6d1827f1b39 0x25f41a38ac11b42) (w 0x234c2a28acd1672 0x95450289051812 0x17945918e1913be 0x2b0601688bb0bce)) (q (w 0xa444798b3312e9 0x277c44589a70056 0xac46987b28057 0x1cbc11381148057) (w 0x3c460834f1662 0xdc44ef86d90126 0x165463185bb06de 0x36ec04780db0056))))) (q (q (q (q (w 0xecc1d78e7b09d2 0x1d5c3a1873f06fa 0xb42f284630bce 0x284a015c8bb1582) (w 0x2ce44ff897d068e 0x151446988d1159a 0x283c50287b31566 0xae560802b13be)) (q (w 0xa463b2834d1efd 0x1ece1a681a71039 0x36cc32a82270849 0x31741a681a70b2a) (w 0xcb400442278eca 0x269c54682e10176 0x2ce44308a750fee 0x8842a2822712fa))) (q (q (w 0x1d9470c89df07ca 0x22ec2f285e70056 0xb147654009805a 0x10d406b89a68057) (w 0xb40048035806a 0x15046e888188013 0x3670b8e23001a 0x91c06bc86d00f5)) (q (w 0x16da113ca4b04a2 0x1c3a128c60d13c6 0x66464342c5853a 0x3be52580ef030e) (w 0x279c4d78a431309 0x66617089a6830f 0xdd221ac6010059 0x14cc12845418792)))) (q (q (q (w 0x31dc73a8435001a 0xb400487610c96 0x77c4368092886b 0xd145258ba303c6) (w 0x1d843258c77086a 0x190a21ac02d0012 0xdec1ba822d0266 0x1fc04182a51b4e)) (q (w 0x1941e481ae9033 0x2fec2db81af8266 0xb2c3258819105e 0x192c63b80411cea) (w 0x2421a802d0ec2 0x9fc74786b6903b 0x3ad44178bfb045a 0x10473a881d1a8a))) (q (q (w 0xb43b0864b18ee 0x2421a82cb00fe 0x78c52580d6903b 0xd14118823303f6) (w 0x10421a82cb103a 0x243b0864b18ee 0x95466240d7805a 0x2fec0d78c8706f6)) (q (w 0xb2c3258819105e 0x7ee13f81ea835f 0x6be73a8761035d 0x6644e58d8112f9) (w 0x26845e98b80886b 0x1a0421a89c513ce 0x1040d78d45105e 0x35c2f285e71c32))))))) (q (q (q (q (q (q (w 0x39d43b0864b18ee 0x1c3a0d7c009005a 0x1cbc11885f70552 0x386416581af068a) (w 0x10406b85e50bce 0xb43b0864b18ee 0x9e41ba40d78012 0x38620d7c2d704de)) (q (w 0x305a21ac5e50bce 0x165430348199a96 0x29fc59b425184a2 0x2af44ef481d911e) (w 0x22ee30083ee905f 0x9420f4c27f03d1 0x180470c42518ec2 0x2421a82510a66))) (q (q (w 0x22cc03d4975805a 0x2f7410249a1986e 0xb1c38482ad0792 0x89c2db813300ca) (w 0x94429c8e750ec2 0x7b476842c7805a 0x20c45986a700f6 0x231451d41ed80fe)) (q (w 0x277c2298edd1396 0xf26340881913ae 0x2814163829d0e12 0x240168e750ec2) (w 0x26a2163c97501ae 0x13242da48199116 0x89c1568205002e 0x14e477e89a10106)))) (q (q (q (w 0xb452582510e06 0x20c23180d70012 0x3a72102c2c712ea 0x206474642278792) (w 0x1be433c89d713be 0xf2c1518a05044e 0x39d43b082c7040a 0x25d406b8009005a)) (q (w 0x89e0198c16840b 0x19e2128ccc50a81 0x234a113c255044e 0x275c4ef89051032) (w 0xb473a8227140a 0xab64ba80d70012 0x24c2163c2550d65 0x4445f380db02c2))) (q (q (w 0x2f3c3a6408f811e 0x3714264c37d0793 0x17dc3408351011e 0x1d8438787090bfe) (w 0xb473a8a050092 0x2c6c23381ec811f 0x275c4d489de83db 0x1cdc1be8dc503da)) (q (w 0x7b604184630d02 0x277c33c881913ad 0x23444458a8703da 0x2814047874d11a6) (w 0xf2c14e82a70546 0xb473a8205055a 0x23e4ba80d70012 0x206446982dd0e95))))) (q (q (q (q (w 0x1b3c50289d713be 0xb473a808f0d76 0x23e4ba80d70012 0x4cc09d8a811e91) (w 0x27fa0f6c37706ea 0x275c4ef84531252 0xdf41138205940a 0x17c0f4422783da)) (q (w 0x1c246d08c931b8a 0x103424442ad97f6 0x275c4ef845308c7 0x89c2de8e9d0d02) (w 0x25d404780d70ec2 0x119e004802d1cea 0x275c4ef8ab714bd 0x324c78881cb1736))) (q (q (w 0x119c29c86f91b42 0xa7415182ad0b7a 0x25d473a82270796 0x243b080d7011e) (w 0xdf4102408f805a 0x1b3c15282ab06ea 0xb473a8975011e 0x180c52d408f8012)) (q (w 0x10206bc7610696 0x1d8432588f518ee 0x282c2f387b2840b 0xb41028049105e) (w 0x122102c08f0012 0x89e62e82910c96 0xde4540864b01ad 0xc44113804101b2)))) (q (q (q (w 0x81429f83a30682 0xd40168009011e 0xcc3214009805a 0x179c0d4403383ca) (w 0x39ec29a8c50811f 0x16443ab87430766 0x24621a809081af 0xb6c5858f3d0411)) (q (w 0x193c0228c77069e 0x179451e41a9805a 0x95c01981c883cb 0x179452581e5178e) (w 0x53a019c08f1c32 0x265c3d48a7705c2 0x3c6446d88d311aa 0x15140198b9b141e))) (q (q (w 0x6a41038a0505ba 0x24016809113be 0x179c09c80ee8067 0x196478a409181ae) (w 0x61a077c52f08e6 0x18220c3c9d307aa 0x278c30441a99d2e 0x179429781a906ee)) (q (w 0xcc2c880911c32 0x277a019c02d0012 0x1d5c1ef85431182 0x36ca048c02d0012) (w 0x31dc1a78daf0c0a 0x6a62c8864f008a 0x7964e58395134d 0x24144cb86950792)))))) (q (q (q (q (q (w 0x6a4102ca0505ba 0x20c004802d0122 0x269a048c03300fe 0x277c4be82dd1486) (w 0xcc12a8bef044f 0x218c46940338122 0xb7407388db0523 0x277c2a2803312fa)) (q (w 0x53c4d540338122 0x29dc39b89cb072a 0x1d2c46888d5150e 0x2465078f19140a) (w 0x3dd41f780830351 0x53e2c88045069e 0x29d47b88cc31e9d 0x30841c983911006))) (q (q (w 0x274c4d78985030e 0x89a0c3c90f12d2 0x168406b818703ca 0xf2c004802d0bda) (w 0x2c8c10240d78066 0x2401980d7029e 0xdbc52a4187805a 0x1d5c3a1873f1cf6)) (q (w 0x35c0a781870122 0x2401680330796 0x1cbc3ab8a048067 0x2462c8864f068a) (w 0xdf406bc2dd0791 0x6a434080d90622 0x12f45e184930b76 0xd140488bdb011e)))) (q (q (q (w 0x12e42784187805a 0xfdc22c85350353 0x256c0f1813b0126 0x3c041be840706ee) (w 0xb7446d88d1150e 0xd1439787570d62 0x2440c3864f0b22 0x246019802d0012)) (q (w 0x3c241f785e71d1d 0x12f435c41879de6 0xa8c115867f03c6 0x22ec155829d054e) (w 0x15145e841e5830e 0x53c0f2897d11b6 0x1d5c4ef80910796 0x164432783450e5e))) (q (q (w 0x246019802d0012 0x36ec69a801b0125 0x1a0406b414f897a 0x3c0206bca05029e) (w 0x368450280d7137a 0xcc0f6837d075e 0xa8c33f40d78122 0x12f47ae8d4507de)) (q (w 0x17c7b081e8829f 0x61c0a78da10d72 0x23aa0a7c02d1646 0x272c46a89ff14ee) (w 0xf2c0a78f1911b6 0xce019809101ae 0x88c00686cf0e1d 0x3282048c6490a86))))) (q (q (q (q (w 0x24406bc351021a 0x23c3e585e51b5e 0x1d843978e750a76 0x242c880330c92) (w 0xb141f74091805a 0x1f2c2f3814f9a8a 0x19243b0853b0122 0x24601680090066)) (q (w 0x1c3c38882a504a1 0x19242a18223001a 0x17942f38daf01ae 0x1cbc73a853b0f96) (w 0x164401986490ec2 0x36048802d0012 0x53c2f381770c1d 0x1cac2f28a8a8123))) (q (q (w 0x192429d8091001a 0x242c880330ec2 0x3c2c60e400d805a 0x2400685910eca) (w 0x2b2c2084033805a 0xdd41bd837d17ce 0x386412a8abb01e6 0x277c04780330bca)) (q (w 0xce006802d134e 0x89404980ef1c31 0x4cc0148065074a 0x39f42db83750272) (w 0x1ac436c8a4b1e16 0x242c885270066 0x23e006802d0eca 0x39f4015894500c9)))) (q (q (q (w 0x2bd2048c5350bfe 0x1d942c8840318ba 0x18447998d308127 0x1c9c10f8e7d09e2) (w 0x386404880930032 0x1ac404785e50bce 0x164420185270066 0xb400687650012)) (q (w 0x179429786068067 0xf9c1f28e19011f 0x1d9400485910066 0xde2019c02d001a) (w 0xc4454081a701b2 0xd0411082d9084e 0x100c019853f0746 0x343b280090b22))) (q (q (w 0x17946874033805a 0xcc454864918d6 0xd40168009001a 0x192c63b4009805a) (w 0xd3c6e5400d8ec2 0x11e450d40338c9e 0x199c4ca874a806b 0x1af434186130123)) (q (w 0x93c353867881af 0x53e38d800881df 0xde20c3c3d106f5 0x294c6dd41e59502) (w 0x7b6402889c83d3 0x15da102c6d70cfd 0x3da43a180071afe 0x1e003856e843f)))))))) (q (q (q (q (q (q (w 0x19fa110cf531375 0x22d44d742238952 0x270c4e989fd130a 0x89e40f8bd6844b) (w 0x9461c28bcd1005 0x2a1c566857917c9 0x369c36f429d918a 0x5742b942a591d2)) (q (w 0x2bc2b941ad835a 0xb1665282de855b 0xfea0d6c1ad1b65 0x1a2c50842d98322) (w 0x66c5bd43519412 0xd601a801086df 0x26644e8892b1359 0xa0a1e8ca0d1412))) (q (q (w 0x876167841d043a 0x2752208ccb30e85 0x1d0c7b484359762 0x3b4c21244678e7e) (w 0x9fc38544898842 0xc5a249c2d10466 0x63465c454181a6 0x16f6020822c8af3)) (q (w 0x17fe16881e30465 0x1c2a301c589145d 0x118433d84eb0532 0x1aac1d846058952) (w 0x190e0428f3e8763 0x196620984191b65 0x127a36cc58d0ae1 0x11d422146df808e)))) (q (q (q (w 0x137426b85ee8e07 0x10b4414882089af 0x1c9e1a48c30885b 0x40e2118103083d) (w 0x1cae37e82990cf1 0x10d63a184350e7d 0x11bc58a85790be9 0x1ff44c145798a4a)) (q (w 0xe061c08a308f97 0x32a240cce271319 0x114c4ec481f870a 0x20be074857c9053) (w 0x349465c48638ee6 0x23454786e70dca 0xae434486e6811b 0x22ce138825a8d13))) (q (q (w 0x822431c8630f29 0x22d61f581c38386 0x22be45789811b11 0x2d5a45dc9b7017d) (w 0xbac3e848c18ff2 0x1a6c69947d1915a 0x1a9c4738708915b 0xcc6198898291b7)) (q (w 0x239e50486131651 0x7240fe8cb107a1 0xd448888e70396 0x16ec6dd83711226) (w 0x1a0473d8a5303e2 0x3da42088ecf0e86 0xd65068a110ee2 0x3a94222894b1411))))) (q (q (q (q (w 0x16245298d0287a3 0x1d0c2b785771cf6 0x28441e88f690822 0x1dc201aca0d006a) (w 0x284468f84670bf2 0x20a44f24035806a 0xae444587d087a3 0x23446ad8867089a)) (q (w 0x25fc2a2849711a6 0x184c3418b191296 0x27945048f6513a2 0x283401a890b1276) (w 0x1d7c47b40359406 0x1494216894a8573 0x29dc34186e50a3a 0x23443d18c6911aa))) (q (q (w 0x155c4fd86bd1632 0x10b65048a0d0b42 0x113441081b3189d 0x1b944a586250a3a) (w 0x234c44586830c26 0x295c63488d514ee 0x1af458c88d10f46 0x27ec21689e51ab6)) (q (w 0x184c49d890b0b42 0x28245068b1911a2 0x15142f989ac885b 0x1d7c15c8ab913ca) (w 0x2c6430988d3085a 0xd45048a11141a 0xae60f7863a806b 0x2ce2216c6bd18d1)))) (q (q (q (w 0x201474644678a9a 0x1b961ea8cff0be7 0x9940fc87ef0579 0x1920d8c1b10512) (w 0xc446d180d504fe 0x1fbe3ab873e8fa3 0x3372410cb6b0af9 0xe7443387991916)) (q (w 0x2bcc5818b7d05ea 0x7445928a870c26 0x3aaa473c8891b86 0x66c5f148e988ea) (w 0x111450348eb81da 0x2f8c20a823091eb 0xd2402280371ede 0x243e65e8a0291ef))) (q (q (w 0xb7c23e801501e5 0x82404182a917f6 0x2ebc29684a28413 0x40410481ff0c72) (w 0x23d424f4101808a 0x2ebc51c8bfb0a5a 0x71c0ff86350c72 0x2b742a183b50746)) (q (w 0x106408083b710f2 0x86c0d3819b0622 0xd246a1831303be 0x10642a1871d008a) (w 0x1242080c3490622 0x14b43b4849f09de 0x23ac1f88baf084a 0x18d431c8eab11ee)))))) (q (q (q (q (q (w 0x307c2c9890f03fe 0x11410d8101197a 0xc441d18d4315ba 0x4061a4831303be) (w 0x18ec24f86d511e9 0xda104c4770a5a 0x8245bb80ed11d2 0xc4c0ef8d4315ba)) (q (w 0x105c2a182c905aa 0x307c2c9810f1bee 0x1140808231082a 0x150c38e83490622) (w 0xc440808231082e 0x19201bc349008a 0x6842758e911d52 0x11460f84a30942))) (q (q (w 0x2aac20e41018692 0x20c03f82c90462 0x16fc4f94209930e 0x3fc01b421b97fe) (w 0xaa62cb8a0281ff 0x3fe154864701fd 0x109623b852d093d 0x11f60ff82c90461)) (q (w 0x13ac7488f7300c9 0x11d406784a30942 0x6040cd8079183e 0x11471f80ff01da) (w 0x3ca076c6470692 0x11dc0808635818a 0x191c23e80ed16ee 0x3b607f8349008a)))) (q (q (q (w 0x3a4403282cf0411 0xda080c0a708b2 0x194c4da42098c6a 0x2e6c4ef8545109a) (w 0x13b41bb8aa10e8e 0x11a422080650a6a 0xa6c25081e3061a 0x5ec0c080a70202)) (q (w 0x3b402280811b5e 0x307c06780af1bee 0x3fc1a482090336 0x29c00b8e20814f) (w 0x824040819b1bee 0x29e07680ff008a 0x3fe0ef83b91d89 0x4062a2821b0ac9))) (q (q (w 0x29c32780ed1405 0x3b61148064814f 0x33c104c1a1183d 0x38243a3421b8692) (w 0x128424e864d0a5a 0x381c032422988b2 0xcec1dc8adf0452 0x314069821b01fe)) (q (w 0x1141a480a7022a 0x40c3ac871c8453 0x4416484750772 0x3fc19d819b08e6) (w 0x45406280d30436 0x29c39380450692 0x2aac0198a028207 0x4416484750206))))) (w 0xcec393819b08e6 0x314069821b01fe 0x29c0228349022a 0x338452)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,15089733908562725355524),(3,9445872513348911431893),(4,136904634491092),(5,29319587333385205233876996),(6,1121528813467279513),(7,113261375938718),(8,113262785314974),(12,129758010237125),(13,129758144454851),(14,145140366901257),(18,76473302905768810835624082),(19,810733705035423890),(20,12080996517),(21,77378779596215884843425952),(22,1121522766086627540),(25,76472527989394777948102809),(26,9150666053128334041212),(27,70125113998060368600178836),(28,106663836401810),(29,109414427410578),(32,13423018121),(33,12396644407632502292552),(35,11275534473),(36,13423149193),(37,131954281685163),(43,123156577083445),(45,15089778950057228369924),(46,22951829571),(50,13691617436),(55,63639325879206770071616748937982115844),(57,14942214005766452543494),(58,128657827389637),(59,37782326334113491792052244),(60,106663500832914),(61,106664373272722),(62,113812473921682),(66,102266259726501),(67,77380144655278989490118816),(70,500952138589626941808100802910167341694982),(71,9445746396066469241033),(72,4058770143806306730046),(73,616564265748172723577484288193),(74,633898146676441619514552549552),(80,4169446090902021226537),(83,7416460411876467220631),(85,1269911),(92,93091900048575593386844185),(95,10182836931263069331474),(96,10182981046451145187346),(100,815237854552834195),(107,62129588224062),(108,116558635663509),(109,954862087519248530),(113,1396146674166128665),(114,188021991530521),(118,61662338058802992224895112),(119,1085498367852109997),(120,14966522007),(121,10604437650),(124,72846562344937562890952873),(126,1531274456948449348),(127,626461740068100451349329838226),(128,841875397305817554864799653908),(130,52178243255081260601996605983754985491),(140,9187437914945064476808),(142,65798368007487139863547262943834980356),(155,986394981894971547),(158,9445818463006825767088),(161,231452701147158),(166,479138343779737030453533028276460467568644),(167,16711901396),(172,53881573220405),(179,29231214808626033813761762493379106538569716686866),(180,10625756950164750401559),(182,1270064574820999191),(184,210029672808479),(186,138550948364351),(195,8633932013241286017178),(197,3925101314902163169476219742113141895546847236),(199,96717644530287598717304857),(202,10625612834976808796184),(203,846776247090651289),(204,15436513331),(212,8707849605472270713027),(213,1008894837821505688),(214,554662427453287320824640118920),(215,7084405511049885106344),(216,288257316871266341),(220,11363464596172608692259),(224,93997598262078939068661795),(225,126455515504805),(227,102266125508775),(233,131952670105653),(237,10773132750418941878306),(242,846779545558491290),(243,94569275629730),(244,9445872496855297253523),(245,98967590576290),(246,1896051181412065302),(248,14698496159),(252,1324083581899038754),(253,130304208838818),(256,8523323606392395554974),(257,95668787273890),(258,1058472919582498986),(259,126455515512999),(260,534850852614991881575043637396),(266,89462576903015238763577379),(267,6166585413865649138679527527186440),(269,65289410719601851901386905),(270,4787126568747871563520468321624224),(271,77380587629354282248241298),(272,11364230282884978999464),(273,1071985917353828522),(274,623989486730117570584348950590),(275,563003284097818649),(284,8892402629445357707420),(292,1541591888941272553707278082113540),(296,1400688210837250107),(297,1058459173606678686),(325,210014304608303),(327,6369414459848786694579663816376346),(328,25703366678),(329,1396146674166259734),(333,70126183868677649702600840),(334,209460723499033),(336,1342132618984276011),(338,4868370110340477774517897425830024),(340,126458401464473),(342,14497259541),(344,15532428756830967447572),(348,1071984270166769703),(350,11215908654132681343016),(351,1711436585461309493),(352,277322145214811609954594832390),(353,11216124835161333661736),(354,4868352778576129060271875627196552),(355,1071985916682657967),(363,864788446912544936),(364,96717644530288698296041501),(365,594281343638898662748470952072),(366,15436611647),(367,594281344819634416248291901576),(387,11806425149669892284448),(388,1603372184301748292),(397,1013432526403297454),(408,136349642924089),(412,382846104058011673),(424,138555110015085),(425,5030532815756409343310322390450324),(428,22951927878),(429,948299853193923863182257569851),(431,594281344819634415148780257416),(436,188031924633682),(439,58337681405927365620785305),(448,973043842867233055622014566404),(451,32154117731298068357091582896328168803007346032644),(463,1541621604640814286542195166150660),(466,7121298999197035692195),(469,563003285440020500),(472,139103993028781),(477,139101912703165),(482,76171108344352201986490524),(484,68726725001276),(488,136353670561861),(489,170428664815647),(494,210014304690223),(495,140754468823227),(500,12886466746),(501,70125113998057619821199513),(502,3383406),(506,12986944727637276745789),(507,70730241040197231972810914),(513,9445854480807251943593),(514,8634076146023091626146),(515,1121499673456353444),(518,1896144101419352132),(520,140754468511931),(530,70126220865768382243831944),(533,25570361536),(534,199019188805706),(536,2629694),(538,77380587588830130530107572),(541,127243058445614023782727747),(543,119860593516741),(548,3121211),(551,130306356609221),(555,11953868503918762827842),(560,112163609419970),(561,1053968769527676996),(562,116561924366530),(563,22951976985),(568,1468227909583437895),(573,122608969900226),(574,70126220802706440843501704),(575,1080987069898670280),(579,6815701749346197538292087801585689),(580,5192920838652308857113610638590108),(584,72846562344929316084162736),(585,596759038582046463027678879880),(586,76473265913203121821540508),(587,62129655603248),(588,27919171770),(596,13624737989),(608,932356736383549611),(612,103912238317630),(615,1058468521871622306),(619,193520556679237),(625,22951927830),(636,1715933586945441865),(638,8376912496916868640841675953012742),(640,123159329726664),(641,123157383282747),(643,8855500134100294574284),(644,14647012060140618694660),(652,1603350193397932105),(655,1585335794821341257),(659,139104932602043),(660,9298240003519054250004),(661,1062978720179380399),(670,1008921229322191048),(671,1121502422638174372),(672,7859159753297432445081),(673,1153058407294771353),(686,126034132639500296744484900),(689,102766516501106982958301189),(693,1531292599292960773),(700,33618462743591284902146863794319366817671769276420),(716,16644735059),(717,2287666511907509387284),(729,136903493329049),(734,70125077028004430244774040),(744,123709353566356),(752,2515256503451195987853398637674500),(761,2547774),(767,72846340749793457857699976),(768,123709756498079),(769,9445746397715535241369),(770,4888650045274046785104982274752687),(782,15385147558010427162674),(790,1116998272784769085),(792,1711496516697301084),(798,13577312605488510672943),(801,6863004042621630111892),(808,8855491124145616158812),(811,614091105568215146606508966081),(812,77681453772978409536954504),(816,4612194978517769429065),(834,63140865375838991487669998701407944708),(835,9298240007367009075354),(836,13577312605488443564077),(841,69293757435607832186108712034486059014),(856,138554573168874),(857,1071985916682657962),(876,959377234703098004),(877,112161730027669),(879,70125372288515545213763736),(882,4362485785),(893,8892398120349648748704),(895,9150593983987880329397),(896,1711436584051974189),(897,1040442578087477443),(908,237501088940082),(915,65289410719595254227607702),(917,9482711952254561558703),(918,77380144655277889911382176),(935,210014103412795),(949,1035933475800588341),(953,14351864145614343290884),(954,11584848046354197815322),(955,14499438098204019703812),(956,1053941830285353125),(957,14647012050793696116740),(958,14794586003383372529668),(959,14942159955973048942596),(960,14794631044877875544068),(961,15089787958356128956422),(962,563009333559468102),(963,3121509),(964,29622077164319030540410921),(965,27808430049859721188638745),(966,3547457),(967,227055728476210),(970,14315015698961427202052),(971,1062978717293699247),(972,14610163604140780027908),(973,12544222866021097578525),(974,14942204997467551956996),(975,127243058301481241373081635),(976,14351918195407746891782),(977,3416427),(978,14610172612439680614406),(979,233103042428978),(980,231453774987314),(981,869297544769216676),(983,3252501),(985,9187491964736991600776),(987,3449113),(988,3547417),(989,14351972229807048187922),(990,3219739),(995,1896066026362380313),(996,235302065684530),(997,1116976277048934459),(998,3219749),(999,7084387462558729584693),(1000,71636714043979869497786549),(1001,3186983),(1003,3252519),(1007,3449129),(1008,15975132595802635272200),(1009,3186987),(1010,1711436585461260333),(1011,2292152470062705267505270049783812),(1015,139104932954337),(1016,1071986469458256035),(1019,3416373),(1020,3449141),(1021,267415602438437107638873694244),(1022,53881573171225),(1023,3547445),(1024,2547993),(1026,3449143),(1028,22951927833),(1029,3547447),(1030,3383611),(1031,3416379),(1033,3547451),(1034,3219773),(1035,115465181766875633651769426),(1036,594281344819616400200514977928),(1038,196269000269892),(1039,777493448134444314532340260914),(1040,23690100758),(1041,14130498728526183071776),(1042,3383643),(1043,3514715),(1044,136352864313413),(1045,3219781),(1047,22951903251),(1048,3252551),(1049,141304224751680),(1052,3449161),(1053,3481929),(1054,3514697),(1055,918840439003775129),(1056,3219787),(1058,1769969080590188548),(1060,3416411),(1062,50583239704596),(1066,2892117),(1067,3449173),(1068,25636487233),(1069,210474592166844187422956601364),(1071,414377900465627161),(1073,56826160165579487874480574935647436804),(1075,229254751731762),(1077,1603350194001715241),(1078,999919526887252140),(1080,136352462291090),(1083,58337459986447837324140680),(1088,34156139337732942207516704),(1089,3514721),(1090,563010433809350718),(1092,3416421),(1093,3449189),(1094,3129403),(1097,3383659),(1098,15532428756830967447588),(1099,3481963),(1101,977384485380456601),(1102,1396151622773940246),(1106,68725651284028),(1107,62129789829200),(1108,1121528811856863385),(1109,188570204045334),(1110,1711436585461522509),(1111,960756323050513455011801989124),(1112,130857655943341),(1113,1053937981793280162),(1114,4706088541220902484858987082997913),(1115,1387144423317872681),(1116,71032472549158379721228440),(1117,10441091348295003054098),(1118,918838790139060378),(1120,1896051181277847588),(1121,11363757331797856657449),(1126,3383361),(1127,9298240007917838893258),(1133,9445818464107142906029),(1134,16711581748),(1135,37782916629923850497703956),(1136,13577312604387119833129),(1137,76171182144862936817508547),(1138,1711436583582261277),(1139,8458074322074875739739718055673860),(1142,11437846119086717026326),(1143,3121467),(1144,8855509141296394911912),(1145,1603343596932210761),(1149,210014305083454),(1150,12101501004952929599496),(1151,27918213227),(1153,72846340749790159054356616),(1154,25637470400),(1155,13134590733973505613865),(1156,115708633757849303062952971453800430747652),(1158,25636511791),(1161,15034212527),(1162,1080995317645312223),(1163,11585118262331840045098),(1164,633898146602654634422681567400),(1165,195720318378052),(1166,15121510078609214046209153087049875460),(1167,15496328000625061617717),(1168,23623114769),(1169,11363577187812560371741),(1170,25637159098),(1171,117111143178397),(1174,1080987070838218952),(1176,103366643802266),(1177,12986944717192318984224),(1178,3652793136153727483908),(1179,170428664864793),(1180,1085498367852232860),(1182,8892402629444485013660),(1183,1474612),(1184,6936804533563037032601),(1187,92362533806097),(1188,6577340475),(1189,7584178244),(1190,170428262187030),(1191,16712073328),(1194,1896074272699867186),(1196,1153060609472340074),(1197,1121499673456353443),(1198,131945355190313),(1200,1720568578212331599),(1203,25692699261632521009700884),(1205,1603340845535633449),(1208,98966247579705),(1209,105563317280821),(1215,508965586127536169),(1219,574473698252238837059125788808),(1220,94909827262577441050689562),(1221,16712024170),(1229,77380107905920324871979168),(1230,864793395117137981),(1240,495449840785276978),(1241,16913473660),(1244,940940823593994209807714451536),(1247,3615976216347537866802),(1254,117111143178387),(1264,1085491219281576092),(1265,105563922063512),(1270,195726291075108),(1271,13624737991),(1275,123709353795737),(1276,93090424349585941761245209),(1287,138554573144173),(1289,1878102211830980715),(1290,1603350193397997645),(1291,14462598659850004201478),(1292,1582191371073917402547305542893572),(1293,986402131136774339),(1294,1711436585125814325),(1295,1711436585461358645),(1296,25636487227),(1297,869299194237984922),(1298,139104127639708),(1299,3383607),(1300,138554573168797),(1301,188186834760201105790816354310),(1302,25569402987),(1304,14499483139698522718212),(1305,1582216129875072045039775274549252),(1306,210022828949734),(1307,71637525696214962529476771),(1308,1071985916615409820),(1311,846776247090618516),(1312,918840439003709588),(1313,382840057213919257),(1314,2810197),(1315,1396149973103820825),(1316,3481957),(1317,122060489056403),(1318,120409342337178),(1319,986391685037809818),(1320,1531305793096949842),(1321,140754468577483),(1323,1630365194897940522),(1324,1071985917487964323),(1325,1121528812863496361),(1326,1715922041670615114),(1328,11363757331797856657444),(1329,1139542662825083037),(1330,1153060608667033781),(1331,12765583798204147130397),(1332,495430047629721638),(1333,3137879),(1334,1657439570226978926),(1335,11400367093718708535338),(1336,1711436584387829820),(1337,3383679),(1338,3416405),(1339,3481969),(1340,12654718649889257062408),(1341,2924885),(1342,1607831801718931476),(1344,11476992165),(1345,25569378366),(1346,77380144655277889508679840),(1347,3416445),(1348,118761551667395),(1352,1724940787072729136),(1353,1139515171880214682),(1354,77380144655278989221634208),(1355,3383358),(1356,25636511823),(1357,27716632655),(1358,2531390),(1359,122608432963758),(1361,118761551667401),(1362,139104396091548),(1363,25636249679),(1364,160950945671164982053787009060),(1365,113262516822174),(1366,2891886),(1367,22818750469),(1368,3121493),(1370,37782326334113491792052260),(1371,2924606),(1372,140754468479157),(1375,11585118262331840045082),(1377,62127910543433),(1378,208915598680141),(1379,5),(1380,3383639),(1381,9187491964736656031892),(1382,3449175),(1383,1342130966160039973),(1384,5503500350),(1385,3129409),(1386,3137917),(1387,1711436583582212125),(1388,72241877839983394625495176),(1389,9187564039926101622980),(1390,1139516820946329748),(1391,68010047216050380687458440),(1392,1558296054712672282),(1393,16980517057),(1394,136355617038435),(1395,14228742341),(1396,57491281263333675548262985215131041796),(1397,196271215050844),(1398,563012082405703748),(1399,8892344072205176938656),(1400,1711436584052072501),(1401,208915598762076),(1403,15200369347456217153556),(1404,70125077064037075755761816),(1405,16118471665027722502496899308154044420),(1406,136352327213109),(1407,9445872513348911407290),(1408,139104932995308),(1409,208915598762044),(1410,16980082797),(1411,1711436585126076501),(1412,139104396083425),(1414,1751945887061426180),(1415,180324806451208),(1416,1603340847549096009),(1417,959370086870974617),(1418,13577312604388260913200),(1419,13577312605488510935113),(1420,25636511851),(1422,486442641329111076),(1423,210563725279268),(1424,25636118587),(1426,195720250826797),(1427,60480388087844),(1428,508966138702217252),(1429,8670956115124821655739),(1430,186923151433748),(1431,16980475965),(1434,1585329197751697481),(1435,186923151433796),(1436,22951903257),(1437,1531274456948449353),(1438,13577312605488510672937),(1439,1139541013624791229),(1440,1585320401322909721),(1441,50583239565337),(1442,1117024661466939560),(1443,75263934175139728844816520),(1444,242661940067096226279310377001),(1445,3137847),(1446,35737886408742),(1447,1878069771338784859),(1448,130857655181387),(1449,136904298897604),(1450,74961259993876903796998308),(1451,1387144423384981540),(1452,131403384914083),(1453,3121505),(1454,563003285909766176),(1455,3121262),(1456,68726859595868),(1457,1121520017173127321),(1458,8855500134100697309386),(1459,3137905),(1460,1724940787072729168),(1462,1711436584052023349),(1463,1711436585461702748),(1464,3959881750),(1465,12544632748019657965653),(1466,15385354707098933878834),(1468,62129588412489),(1470,195719647174733),(1471,1657393389933281360),(1472,563009331411722262),(1473,230905831235613),(1474,2809966),(1475,563012083211010128),(1476,4612194975768520573001),(1477,3121217),(1478,68726725247041),(1479,11363464596172608577555),(1480,11363464597822077575204),(1481,188021387845654),(1482,53881573261362),(1483,1139543212782231701),(1484,128656686538949),(1485,15705358435),(1486,7084401006900703273116),(1487,12986944727637813682245),(1488,209473073135846),(1490,1121502422638174356),(1491,869297544567750809),(1492,229253677752355),(1493,508967238280806459),(1494,3129375),(1495,113261375971486),(1496,131957302050973),(1497,172627352576026),(1498,107606351922296704683540516),(1499,4612194985665668546608),(1500,1085498367852257482),(1501,72846562326919315621159088),(1502,119860995194963),(1503,208915598319661),(1504,563012083210747952),(1505,129207717552335),(1506,77378373754335464955224224),(1507,1058450378654703779),(1508,8560118009301033877541),(1509,8302034751047589240992),(1512,25703366681),(1513,116558433779735),(1514,1711436585126076507),(1516,62129789829168),(1517,8670956115124821647541),(1519,16711843924),(1520,1736788),(1521,60755311598650549368701076),(1522,22951804953),(1524,959372835851509917),(1525,1153060608667033787),(1526,22951649305),(1528,139104060276917),(1529,1396146674166276143),(1530,11585118260682169860122),(1531,3121495),(1532,508967238280945737),(1533,9445818464106941358256),(1534,4612068861783069597721),(1535,1008926177526521949),(1536,8892393605753562800324),(1537,22951977030),(1538,13577366650332568428592),(1539,11363613216609780801565),(1542,1711436584387518493),(1543,193528073035808),(1544,8744810636617775857818),(1545,1071986469458534605),(1547,132507057873052),(1548,9445818456959444689056),(1550,8670956115125022998715),(1552,170428463489049),(1553,1062978720179642575),(1554,9445818463007429746864),(1555,9445818460807802511536),(1556,77378373745326615895974041),(1558,842268249215500451),(1559,140754468479163),(1561,96717644530288698296016921),(1562,231452701007907),(1563,1071985916682657955),(1565,8560293671679284551816),(1566,1117015867520950365),(1567,1396149973305196582),(1568,22951976982),(1569,486442641329258546),(1570,93090424349583742737989661),(1571,2767335909264548052996),(1572,1117015867520688213),(1573,1703910586891928834940339568640004),(1574,210563054059570),(1576,77379554463061318086918296),(1577,1531274456545771597),(1578,1531277205324841037),(1579,1878046129221296178),(1580,11363640238757300838436),(1581,140754468823233),(1582,1121523865665151129),(1584,1541621599501957116888347532460036),(1586,15532644931812305838116),(1587,11363577187812761837597),(1590,3434429106416450869538842444045957745015308292),(1591,470965917450381615364382445435432260993030),(1592,3407934),(1594,1582216135013560243774555336785924),(1597,3578961118364319522841),(1598,235851754471504),(1599,69516112662215539636289564),(1600,8855513642150397698250),(1601,104466155413658),(1602,1585320401255899209),(1604,193137990638882247014594314246),(1605,14647124667723489001476),(1606,14351949740946371952644),(1607,25691961333322777471893523),(1608,170980635459634),(1610,32989308600346),(1611,210014305083451),(1612,1080994218401947820),(1613,1585329197751541789),(1614,58487999436071791800262698384448749572),(1615,11437260579666500247579),(1616,9445854494552757969056),(1617,1603340846676647972),(1618,126457663250629),(1619,14021128846211247677481),(1621,72846340934460285912662152),(1622,16644915299),(1623,9445854489604955480217),(1626,188023938105423),(1627,1531274456545533971),(1628,18776927656597554358921924727409786884),(1629,139101912670389),(1631,563003285842649141),(1632,75264524574546076341141640),(1634,138554371817629),(1635,959370087072440473),(1637,1008928924963709084),(1638,285878490665677213313643393933224842425828776930754564),(1639,1585320400450560032),(1640,14698537114),(1641,22951403539),(1642,196271215050812),(1644,209463542431794),(1645,1724175665335251888982071854546948),(1646,1947341606001797778061369811271684),(1647,13893099706),(1648,756688304107593768),(1649,208915598368813),(1650,63478344985926690733771271677411377156),(1652,187473242849312),(1653,1396149972701093913),(1657,1139543212849717450),(1658,792351146642277355529981591614),(1659,98966449619093),(1660,130857723322443),(1661,193520556679200),(1662,4612172439626495467540),(1663,170428664791065),(1664,130305551278274),(1666,7018530795329298214214326133735450),(1667,1558295504352813082),(1668,230905831325756),(1669,1396148323836379161),(1670,69521499633979594542088254),(1672,1751954682080706564),(1673,71637525768281353465749659),(1674,762599174861357561160967536676),(1675,1396151622371262502),(1676,9187564039926101582008),(1677,139103321989308),(1678,71939609532131683140452521),(1680,25637543998),(1681,139103993340097),(1683,11806208975238511067165),(1684,869299194237984938),(1685,1139516821349032106),(1687,22951903263),(1691,14352066847730554765318),(1692,9187564034978299257016),(1693,1531292599292960836),(1694,12655308676420722188370),(1695,414381199201837081),(1696,188021991923785),(1697,918840439003750548),(1698,131404525985950),(1699,1787954343518199842),(1700,14020088499304699224117),(1702,11806208975238511042597),(1703,792374714829109685930913316909),(1704,2809921),(1705,1531292598890307604),(1706,1711436583985127484),(1707,1531274456545771587),(1708,1139513522209980564),(1709,229254751756307),(1710,37782916652445147639250992),(1711,25635856415),(1713,139104395993269),(1715,77380144857966264442429647),(1717,25703391254),(1718,25569173526),(1719,188022192857113),(1720,8892407134146174632096),(1721,208915598417965),(1722,106115020071065),(1723,72846082535912671397879967),(1724,1387139475112747028),(1725,8892389116999288537254),(1727,851279295821291666),(1729,1585320400853147677),(1730,1585329197751640141),(1731,1396151622773940262),(1733,23891640325),(1734,8892344072204908503200),(1735,15532464787827211018276),(1736,140754468823221),(1737,140754468872379),(1738,3137883),(1739,1878060973500547109),(1741,9445746397714729656473),(1743,1067465274222354596),(1744,112162871140533),(1745,918837140670292132),(1746,1062978718233223331),(1747,131405465313438),(1748,1139515171880214698),(1749,210560503734298),(1750,77380144857966264442167465),(1751,70126184012814281074090120),(1752,118761551470745),(1753,7969822190145497145480),(1754,27716886607),(1755,53882177175602),(1756,3615931167705135464473),(1758,1711436585126027349),(1759,14462751801482010001480),(1760,77379554359467530467483801),(1761,195721459228708),(1766,99141657449598617896943640),(1767,1711436585125814331),(1768,562996687028002841),(1769,72846082535912671397879968),(1770,1711436583582310429),(1771,837759151493054619),(1772,1387141674337476628),(1773,140754468872427),(1774,70124486750212318741995656),(1775,68726725025852),(1776,117269973957713831009583108),(1777,14021128878653820608619),(1779,25636118559),(1780,116561924382917),(1781,563010432735363132),(1782,959372836119945369),(1783,188572821504050),(1784,195720317820963),(1785,1725007315579273284),(1786,1396146674367512598),(1788,1071986469458370723),(1789,139104060137653),(1790,960756323050346804231322861572),(1791,563012082002993225),(1792,9187564043775398912153),(1793,170428664815654),(1794,1711436585125765173),(1797,810737553594581141),(1798,4698128406),(1799,229254349103172),(1800,1585335794821455952),(1801,170428262187046),(1802,2793753),(1806,70124745022643199228035208),(1807,70125667485961969869537416),(1810,9298023808193998979221),(1812,4612172461069388365874),(1813,4612172461069723934770),(1814,12483723315),(1817,68725651284027),(1818,68726725025851),(1820,855786745148817573),(1821,495449840583950386),(1822,495449840583925810),(1823,70126220762172394527023240),(1824,13356212885382383886434),(1826,864788446912536744),(1828,873787398823288983),(1830,170428262039574),(1831,27918188603),(1832,9445746390017477181599),(1833,77380144848943669944123561),(1834,72846562344937564031951017),(1835,14698406047),(1836,72845197051658138817970329),(1837,842274297536159913),(1838,139104932946113),(1839,860289794953273506),(1840,8707921659766498492578),(1841,1013427027838517396),(1842,954871434978828435),(1843,1139541563380416668),(1844,68726657818669),(1846,103915929772194),(1847,1085494517682479270),(1848,2210970833029067331860461986643972),(1849,170428664717347),(1850,139104395993275),(1851,145655974592827369775372087065332959723524),(1852,72846082585455016682102953),(1853,139101912670395),(1854,112163139592379),(1855,945890769034245209017639723090),(1856,65893504672012992762839186),(1857,102761830983068566870712357),(1859,140754468872373),(1860,846777897163497635),(1861,1139539911093215405),(1862,3440702),(1863,1058467972921122988),(1864,112163139592373),(1865,14094897792715420344381),(1866,13135613073079688339529),(1868,118486831746674119514849304),(1869,633898146676441610717519790248),(1870,9445818463005819003055),(1872,235851754373152),(1873,7527118359970660556956),(1878,128657558904986),(1879,72846303896839356083912840),(1880,1135019818724311220),(1881,1135033564565053525),(1882,105565935427742),(1884,8892402629446632571036),(1885,986391134141128853),(1886,1947341606001797800579367948124164),(1887,954852741670437013),(1888,864790092890742843),(1889,139104060276923),(1891,113263121064133),(1892,1135039063197188164),(1894,2974053),(1895,9335169525961855860923),(1898,120410080796831),(1899,136903023509662),(1903,77380144857966262831407275),(1904,136353267695774),(1905,1058449279075852442),(1907,139104060276929),(1908,118761551274137),(1909,959372836052836505),(1911,1035951072081248424),(1913,129758144225455),(1915,117111478722713),(1916,860290344910356643),(1919,76473450290566917829034137),(1920,1711499815500619836),(1921,122060489162949),(1922,10182981076687983411221),(1923,1153060609002545301),(1926,11438116331772267429950),(1927,1058448727910678691),(1929,918833841128644764),(1931,1121502422705283220),(1932,131957100691567),(1933,9335110950575706284185),(1934,129758144315567),(1935,8301940156211544694937),(1936,9445782428162425692357),(1939,122608030015637),(1941,986407079945781434),(1942,14020561422897990434875),(1943,14130485216627722174506),(1946,120410080755861),(1947,139103993036956),(1948,8892344072204908503199),(1949,105565599031354),(1952,131407344656581),(1953,486442641530585138),(1954,136352328220729),(1955,846777897163530409),(1958,131957436235935),(1960,25637470394),(1964,113811936993429),(1965,1053962722549907605),(1967,210019607330926),(1969,8634062623128440471701),(1970,16644571199),(1971,986405429940093114),(1973,9445746397715199697053),(1975,106663836426386),(1977,58337681405931763935813792),(1978,7969853728537095381128),(1979,76171182144862937220243660),(1980,136351521906729),(1981,8892344068356080902325),(1989,239462111712264469002336358348481760792121526676840466)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2473765 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3e0ef8877001d 0x40e323864f1405 0x27946248ce90201 0x2bc56f822993f6) (w 0x1141a4811501a6 0xcc05387270312 0x106c4ad89868593 0xb2432785430cb2)) (q (w 0x1c9c0cd8349008a 0xfaa164c083014e 0x19419dc1e3059e 0x191c23b84a30a5a) (w 0x280a20dc21b008a 0x454069802d805a 0x29c0228adf0692 0xb2620d82c90836))) (q (q (w 0x78c03285370a51 0x11d40578daf0536 0xb240cd800f0076 0x2b7c10d80d30066) (w 0x1141a48115018a 0x8a220dc0a70e4e 0xb420d82298c9e 0x2bc56f803b08ea)) (q (w 0x3c019818901a6 0x314393819b0592 0x29c0228349022a 0x13ac2ff8064801f) (w 0x8a46d784a105be 0x11f40088e1e8077 0xd2408a80d30c8e 0x29c393819b008a)))) (q (q (q (w 0xea008c00f0592 0xb240078011005a 0x2bc06981890066 0x45456f821b0e4e) (w 0x3e0538349008a 0x396424f84590071 0xd2402282d50a6e 0xd2402285ff00ca)) (q (w 0x11445a82308023 0x6845f1402d8692 0xce0538349019e 0x19da01cc2a9001d) (w 0x191c19d403b8976 0x206438141158072 0xe4323858d0b26 0x165c438800f008a))) (q (q (w 0x1143238e3f001e 0x21c210dc0390692 0x11d4438422988b2 0x3c2cb82290436) (w 0xd2402286471c7e 0xcc08a80650072 0x3c0628036801f 0x1c2a007c0390c8e)) (q (w 0x14dc21286d109de 0x4423a8f6e806f 0x2ebc0cd810f018a 0xb5475783eb006e) (w 0x38fc08a8065001e 0xcc01c864708fa 0x3e1a48045014e 0x3abc1f581fd03d5))))) (q (q (q (q (w 0x11400782d50692 0xce5ff89b88023 0xcc4f3810113f9 0x235c42b8a871106) (w 0x395c3a688d311a2 0xce24f85170796 0xcc31b848d0925 0x43c05780db1cca)) (q (w 0xf9c3ae87670b1a 0x8742138f750302 0x17c13f827104fa 0xfac5d7819b0022) (w 0x11f400782d51d5e 0x2cb2008c0450692 0x17a2019c9e51892 0xe542cd40378306))) (q (q (w 0x29e30d88668073 0x279a06dc48f0091 0x2ffc4f989fd0b7e 0x45662489e48203) (w 0x7ae0eb869518c9 0x2f5210dc6971bc1 0xdda10ec5c309f2 0x7b446942299cf6)) (q (w 0x39c20f6cad307aa 0x1cd439c84d5028e 0x320c71283768553 0x33f43e788de8593) (w 0x32609580c885bf 0x271a095c5451779 0xf6c79d433b87aa 0x106e35d8f5e87d7)))) (q (q (q (w 0x11061e5837507d5 0xde41ba817d1a89 0x1d345358358891b 0x27246ef89fc891f) (w 0x170c19d83c88927 0x13e65f68cfe8677 0x2b4c4698805159a 0x165e4c289d30a5b)) (q (w 0xe0230dce0f10c1 0x161c2b943818706 0x194e6328d088c6b 0x196639a878712d5) (w 0xeea38ec183022d 0x31f446b47cf89de 0x21c604d8ae09033 0x219a43bc09d0c39))) (q (q (w 0x21dc05f82f71a22 0x137c3ca87810f62 0x1cd42b0826d02a2 0x2a1c53a85471aaa) (w 0x137e19e8e5a84db 0x21de3b285910805 0x181a43cc5110945 0x1d2245acdaf1876)) (q (w 0xf2c5e246938d26 0xc0c30a890891bf 0x1ea41c88393120e 0x2aa40f9888b0ff2) (w 0x2b4c1708b4d11a6 0xcd415d81d707aa 0x70e0e18232866b 0x1fc6d787051cb2)))))) (q (q (q (q (q (w 0x150c1a781ad0102 0x219a0d6c58f008a 0x399a30cc54f0c32 0x16aa382c05f049e) (w 0x1cba474cbd516a2 0x31743b28cf70682 0x23d635d863a91d7 0xe247bc6491955)) (q (w 0x241e1ea832905c2 0x1b9247bc59111ed 0x354427146e585c2 0x2e14620490981ce) (w 0x244676b8ee0921f 0x2eea494c6411af5 0x128a495c2d50c9a 0x17c24a2c53b0c9a))) (q (q (w 0x25d64b089699912 0x1a462ed86910e69 0x2cea4c0c69517a9 0x21562df8b3510aa) (w 0x261e5398825102d 0x15ca4c6ce811b51 0xebc4c6499581aa 0x24c41f78376931b)) (q (w 0x28946fd4997827e 0x1d644cb807f04b6 0x263418781c504e2 0x33c663814f018a) (w 0x1d0c1d783470622 0xebc3a1425b875e 0x15cc27786da84e3 0x1c842b749978ade)))) (q (q (q (w 0xebc39187d109de 0x15ba391c2711bf6 0x24244ef47d189de 0x1c8c419871b12fa) (w 0xfba12dc27104b6 0x22dc4c742718106 0x1d943974723938e 0xd2454a48338682)) (q (w 0x1d2414b874c9213 0xbc0188df4852f 0xbfc0a88c4a805f 0xc60e880031af2) (w 0x26863a68a6b1881 0x25162c980451289 0x5365d682970299 0x26ec4e5893712f9))) (q (q (w 0x1354131891c9353 0x16ac39d81bf0872 0x21bc462836506c6 0x14ec2ce42639022) (w 0x24422cec60d0c16 0x8c2369c6d30da2 0x192c2c780410386 0x69c2c987268387)) (q (w 0x1a9429c87069357 0x1c2c2728676935b 0x65a272c6cb0d4a 0x15da0cbc0611976) (w 0x26d66a189af89de 0x22324dbc4490e69 0x27c44e0854d17a2 0x1ec48849b99306))))) (q (q (q (q (w 0x3a44751407b80fa 0x167a03ec33d17d2 0x34124dec71b1aee 0x1b0c3c18849108e) (w 0x31044878ac310c2 0x260c4f880e70a9a 0x259449d8a0d13b2 0x2141f383770236)) (q (w 0x133431981f10cfe 0x1ac432d81650852 0x11f423c8911137a 0x15bc18784430082) (w 0xcf466384e90e06 0x2232042c07d09de 0x1c6c04249bd91a6 0x1e603c807a810b))) (q (q (w 0x1e4221862f0109 0xc4418780cd03be 0x1f427784e9067a 0x1c6c79a89b880f7) (w 0x1f427489b501a6 0x8aa03dc07b0746 0x2b42042c64105aa 0x1af450649b58a9a)) (q (w 0x191468d859e9373 0x191619e83b9198e 0x1d7c0cf8e510841 0x270c38d86fe9387) (w 0x11e4322847d1222 0x1c0c221856f0082 0xc3c66381df00f2 0x13b44e6807b0772)))) (q (q (q (w 0xcf403e84ef09d2 0x27c4522846680f7 0x92019c9830066 0x19426289110192) (w 0x3264489850b01e2 0xcc2dd85b709d2 0x2bc06c827f03be 0x1ec19e8311061e)) (q (w 0x1d7c3ae871b0772 0x21344f240259572 0xce0578f35022a 0x263409f807f0ef1) (w 0x32401a85b48193 0x110c23480331822 0x1cc4187827f1932 0x31407f844f00f2))) (q (q (w 0x1c6c1dc807b019e 0x1d7c19e8025001e 0xcf41dc83111572 0xcf416a8efe8067) (w 0x65c51240358772 0x9601280350066 0xa8c019c3e71221 0x1b5c48840359cbe)) (q (w 0xf9c1ba40c98daa 0xb6c03f82a481e3 0x4563b38f6a81ff 0x354a152c25706f1) (w 0x3aca16dcdbd1562 0x277c4f58d3f0a4e 0x39f41bb444f8012 0x32e065807888f3))))))) (q (q (q (q (q (q (w 0x13a64d2885f12f5 0xfba322cbb10e81 0x1de61bc837502fa 0x19f2426c1851221) (w 0x37aa42fc6790a1a 0xf2c2498a050676 0x284454187368677 0xfa2249c37d0796)) (q (w 0x37aa4c6c3ad076e 0x70c77749a58202 0x100439789a50b16 0x28144c6833b1cfa) (w 0x35c41be83cb0926 0x1bb435d86811daa 0x5dc0c286f30dde 0xfa61bc83e88677))) (q (q (w 0x10064dd86811e59 0x2a0c20083411405 0xf2c1f483e7084e 0x5f437986ef0d76) (w 0x324461f43e982ee 0x19c41f4440185d2 0x1b3448886a50676 0x1a8c60b866f0d9e)) (q (w 0x1a8c3658a050d96 0x1ddc2258a308677 0x9c6040827087d3 0x7e2225c0e71341) (w 0x297439a44938c2e 0x1b3436789108ce3 0x1bbe28985e88ddb 0x2ce2379cd6b1631)))) (q (q (q (w 0x22ae07383331156 0x191240cc8191641 0x6241fe46458782 0x1436286843e931b) (w 0x25023a2c75f0e89 0x1af45d549418686 0x69c2c98610934b 0x69c3b384269387)) (q (w 0x8863fc8220938b 0x6624e9c71b1209 0x113c4be41998e36 0x275662689d2889f) (w 0x1e215cc4690571 0x4ac4ea40ad815a 0x38b438d8b9b0012 0x11146f989d293ab))) (q (q (w 0x1a0438d89d50aee 0xef47438d930d46 0x2a943aa8743172e 0x218423347559602) (w 0x1d0c783857293a7 0x279e2a689ea93ab 0x27ce4f5854713bd 0x267a4fec4ad1ced)) (q (w 0x81a4b8c97112e6 0x7a410f42a7854e 0x1c3a1858f1cf6 0x395c0c341e9829e) (w 0x292c66889130bd2 0x11144a5421f8276 0x298a4cfc56f12e7 0x87a013c0271afe))))) (q (q (q (q (w 0x25cc2bb80270026 0x96c3aa899f0b1e 0x253a013c1e90eae 0x9e4c580270eaa) (w 0x2bfc7ad87210ae5 0xc341e141e9804e 0x2bfa10fc16104fa 0x7a42b780270e42)) (q (w 0x3d8c5a94027829e 0x1b4c31d41e98c6a 0x25ce196897a861b 0x28124bdccd50c55) (w 0x267e38d898b804e 0xdf45078ba10e6d 0x281e4cf80270e36 0xf22505c3291395))) (q (q (w 0x3b243b5c2dd0ed6 0x1d942228a0f134e 0x53c5a980270e36 0xfdc22e8078945f) (w 0x2a45178f4712b6 0x2d4c3978f5b1d5a 0x281c0a785870c6a 0x334544807887ef)) (q (w 0x256c390831100fa 0x28ee2b68310945f 0x11fc4368f590b71 0x19425c81a9125a) (w 0x27342bb892700f2 0x1ac414d81e31476 0x28bc3b741a98082 0x281c013814f07ee)))) (q (q (q (w 0x163c2c581a88537 0x281c4ad829b0e5e 0x9c38d814f07ee 0x2804237818a8353) (w 0xbc1498be51242 0x25f419680e7158e 0x1114206402f85c2 0xe6c017858f0ade)) (q (w 0x2b3454388831e02 0x234c46888d7100a 0x283c5028a3513ae 0x8ca017c02713ea) (w 0xb3c02281dd83ba 0x1b6c0548cf700f2 0x15cc22f8ead08b6 0x162c397876f0ade))) (q (q (w 0x9c0d489a7005e 0xbe0a7871b07ee 0x165c0738b811395 0xd3c4be834b141e) (w 0x1c6c0178345134e 0x2fe4500402f804e 0x6a65078f1913ae 0x640138b5313ea)) (q (w 0x9c358802f0c9e 0x252017c71b029e 0xb542c581c30106 0x192c1a58a5b0ec6) (w 0xd3c1a281e8812b 0x161c3b0872f029e 0x7a6017864b029e 0x15cc756845f0db5)))))) (q (q (q (q (q (w 0xe5444a42938ade 0x75c58e429b9d1a 0x29ec4b5439585c2 0x2eb414b896887ef) (w 0x29cc54d887d1706 0x11fe4298a7510ae 0x3cda2cbc1d70535 0x163c013857301a2)) (q (w 0x22561e0831090db 0x165e19782e10b2d 0x19da490c1231465 0x2d82496c8e31a02) (w 0x12a449649698b86 0x4660248118925b 0x69c3d9871d16c5 0x253c506471d869a))) (q (q (w 0xee401287408f67 0x1cd42ac8622939b 0x201478645598e26 0xfac4b888d305be) (w 0x2a4216fcf5105c2 0x1c9a159c3dd0566 0x5d4786472781ba 0x281e75989de92e3)) (q (w 0x266a517c50b087d 0x55c152499b834a 0x35544c2415782be 0x3ca0afc97712f2) (w 0x5409f40138026 0x25e04b8078802b 0x1e2054c0a900f1 0x31403c40f38276)))) (q (q (q (w 0x31e0638078818b 0x1e2061c0c300f1 0x4c403c4135826a 0x1e606680788263) (w 0x24e2066ce5d004d 0xa7c395413b8d96 0xa7e1748d0a827f 0x1812395c2e1191d)) (q (w 0x22a40d646058d9e 0x38144778916835b 0x188c0e883e891df 0x7e21f4c8450c4a) (w 0x1c5c2ae47d98fb2 0x9b46a9455d8e26 0x357c0ca426d94ea 0x1b0c1eb874a832b))) (q (q (w 0x214c4128ae092f3 0x28ee5398bac9467 0x2ea251ec1611449 0x12a22aec1d10aba) (w 0x6413c8233008a 0x3cac512821f0786 0x9c436856f0ae6 0x87e2c78ee9069e)) (q (w 0x15bc3a187cf0e7d 0x1c723e7c7570b0e 0x161c52d88a90092 0x29162c78e0090db) (w 0x2cc2b38e1501f5 0x1f8444840b381c2 0x1f8638d89ba81c3 0x2422310c6211a29))))) (q (q (q (q (w 0x15c2525c1a70ece 0x1d9c2804a558b12 0x190416a8dad0e16 0x297e3f089c094bb) (w 0x13641f4896b1d31 0x376a26cc05909c2 0x7643154a638eb6 0x2bea53dc7950436)) (q (w 0x29fe2f785f109b6 0x122e2b7848b1d8d 0x2a0e31f85310e0d 0x1c2a545c5931b19) (w 0x77c0424a8d8da6 0x29e17580a6951f 0x1b4c48882cd0e11 0x2a463b386d31ace))) (q (q (w 0x223254ac5c904d9 0x27fa550c29f1696 0x7a404a4aa98d16 0x4e41bb4ab1829e) (w 0x1c6c1a84ab387ce 0x394a554caa90e62 0x2aee3b382d50a76 0x466522864b0231)) (q (w 0x1cba55ec01916a5 0x1a12560c7610b0e 0x2b4646288d3175a 0x2cf456fcb670e91) (w 0xcac199896e95eb 0x2bee1748a4692df 0x253a580c19f1221 0x2bec4b64b0b801a)))) (q (q (q (w 0x1e3450083f90576 0xe1446288cb100a 0xe2c1ba87e09197 0x13ac2b7496d86fa) (w 0x2e2257dc0650c0e 0x170c3804b1b8b92 0x30400181048e03 0x293e09c8a4e820b)) (q (w 0x16dc2dd850b1221 0x19e2527ca4f1262 0x114c48d4b238d96 0x272c16e85969663) (w 0x2d3606885709667 0x3c621c3cc9b070d 0x23145834b518e36 0x17bc2f886e30f8e))) (q (q (w 0x379c53580e48dc7 0x214c5648c408f8f 0x186e30d835894d7 0x1d0c3f784ef1975) (w 0x10d23f7c75716a6 0x1d5c3e78b530822 0x11c38d88b48823 0x14ec3b086490b22)) (q (w 0x20c2888e9a916b 0x41c2e84b63994a 0x1cbc29d8b6311ee 0x192438d88b50b22) (w 0x41c6604b638ec2 0x1cbc29d8b630aea 0x22d42c886490ec2 0x33040868610820f)))))))) (q (q (q (q (q (q (q (w 0x1644324872f116a 0x23da2bac7610a76 0x1cbc650810d1bd2 0x22d42c886490ec2) (w 0x2462083c575020e 0x15d4083806309de 0x41e32487610a76 0x373a086c9311221)) (q (w 0x1f8450289cb1196 0x2a468980148aeb 0xde477c88b100fe 0x15d41ba848d0ef2) (w 0x9d414083150882 0x1ac435c805f04fe 0x1c00440158d02 0x110656f86e8800f))) (q (q (w 0x1252246cb590db9 0x15cc2b780d1144a 0x15d677b8008892b 0x2342274c4e913b9) (w 0x26c42245918c3a 0x12ca45acaed0ad2 0x210445a84d1089a 0xa5c360816f142e)) (q (w 0x231442b87490e9a 0x1a5439a88bf14e6 0x22fc41284d18b5a 0x3acc39a48b58ce2) (w 0x2bac50a48cb8d2a 0x22d446549198d3e 0x24044af892f0d2a 0x28144f98eb313d6)))) (q (q (q (w 0x281245ac9df0d7a 0x257e4688a871196 0x277c4a788b50e92 0x19245ac71b0012) (w 0x1e3a4f9c27d02c2 0x16d250ac61705de 0x307256fc1f10bd2 0x2bae1f28f1d097a)) (q (w 0xd62576c6411405 0x315a5acc5ab126a 0x53c4b2442f885e 0x2db42ab85c912ae) (w 0x19046d64957950e 0x250e196894296c7 0x163c4a14b6790da 0x15e5b3805714b6))) (q (q (w 0x258c4a1ca87057d 0x163c2c58af892c7 0x296c325834b05aa 0x29840e5894715f3) (w 0x25943fb896300ae 0xff202bc95712a6 0x2241c583cf0862 0x15e02b89510116)) (q (w 0x2265438a1f129d 0x1c8c4f4800d02bd 0x1fdc543838b0e62 0x22c59180088117) (w 0x155c6a489f91aaa 0x1fdc543838b05c6 0xca4180408b87e6 0x10fc2bb815f815e))))) (q (q (q (q (w 0xe2c33c867d0d9a 0x8d40448aa90fee 0x1a0440783cf122e 0xff61718a87143a) (w 0x10c61ab858f19e9 0x1e34218815f0ae5 0x2c8437688d90bce 0xe2c17182f10cf2)) (q (w 0x2c8c3fb83cf07e6 0x1a0448b82350112 0x2aa41fe82e3103e 0xf3c4078a87143a) (w 0x2aa40458b2313be 0x1a0448b82350112 0x203c5438a1d079e 0x277c6aa89ea8113))) (q (q (w 0x53c38d8a870716 0x53e03681288117 0xafc4a7415f959e 0xcb45b843fd950e) (w 0x245c052815e8863 0x1f0414783db1292 0x187c3ce87810fd2 0x203c171802103a2)) (q (w 0x13846068a7100ae 0xe2c39c8bbf0cb6 0x88a0afca871c0a 0x7c42898dd704b2) (w 0x1840318adf0b76 0x118425486051e06 0x15dc2b980190b16 0x6c0af8305015e)))) (q (q (q (w 0x22c3fb82e306ae 0x2aa41c5868107fa 0x4120afca871c0a 0xb8c5c88305065a) (w 0x155c40787f70716 0x75c57c898e887f 0x1fa43d8843f0396 0x23e44e3879d0f02)) (q (w 0x22402b8bbf02be 0x303453883fd0116 0x196c1c5873909c2 0x57e5438e051552) (w 0x72c0eb8af91321 0x192c5228972887f 0x10fc5c8832b1322 0xe2c1fe815f1392))) (q (q (w 0x57e04580890fee 0xff6178896f19c1 0x21b41fe88c31325 0x1c6c2c387f714b6) (w 0x2244e5815f0116 0xafc4e7443f8e36 0x22621f8089150e 0x19e45a98abd0a19)) (q (w 0x381478086810cfa 0x1cbc1ed8917046a 0x203c543838b064e 0x1d94045843f0b0e) (w 0xc02044c15f0112 0xe2c1718089055a 0x57c04585870fee 0x322c0d98bf48113)))))) (q (q (q (q (q (w 0x47c490408b8b4a 0x203c48b8abf047e 0x224485893b00ae 0x24ec4858a1882bf) (w 0x10fe2fb848a857f 0x365a245cacf122d 0x381440782e30116 0x22e543838b0e72)) (q (w 0x245c55f814f0541 0x2dc433812902de 0x381440782e30ab6 0x2a1c56b838b0e72) (w 0x1fa4082828f0b92 0x1e043ce87c10f62 0x203c1718bbf1752 0x3814270801f00ae))) (q (q (w 0x2a1c1c5873902a6 0x196c3fb838b060a 0xb8c5438e051552 0x24ec6888dfc820b) (w 0x15c43381050162 0x3814270801f0112 0xc14543873902a6 0x4163fb82e30716)) (q (w 0x15c3d88bbf0f01 0xe2c39c8e0509c2 0xcb4060414f950e 0x4142ad809f029e) (w 0x1ce40a9801f1722 0xb8c1c58305150e 0x309c6b8409f8fee 0x69c2998c250e1e)))) (q (q (q (w 0x44c2c98048820b 0x308c554414f821e 0x2662150c6811406 0x1bb40eb870d05aa) (w 0x173c63a815f1412 0x138413582a113e2 0xe2c70287390d02 0x27c0108057150e)) (q (w 0x22449d84f30102 0x27a0afc7670a66 0x2bb44cc42a183ae 0x4a2150c0890542) (w 0x1f043bd88670aa6 0x843c087990c3e 0x8b46d381650d3e 0x1a046d68abb0082))) (q (q (w 0xb5449d87670396 0x10a4731450d9332 0x156e49d80210ef6 0x280c5dd81ff0b79) (w 0x201446987530d76 0x4a40b280e31222 0x13342e6855b0f7e 0x2bc4cc82d50396)) (q (w 0x6cc130850d0e76 0x203c5d983db122e 0x2e3c18080bb13ca 0xa843fb89830172) (w 0x15c044809f02be 0x156e543838b05c6 0x1dec2d2861510cd 0x1cec2ad879919ba))))) (q (q (q (q (w 0x245c0d982610a1a 0x203c5438bb307b6 0x17b404f802100ae 0x2e449d82a102be) (w 0xb8c18080bb171e 0x2244c187f70716 0x75c0448983065a 0x5b421840b9813e)) (q (w 0x1e043e0880f1766 0x1ce4270826b00ae 0x845438e050716 0x27ec2d08c0d013e) (w 0xe2c39c8983187a 0x283454380890172 0x122a05cc9430112 0x294094806d02de))) (q (q (w 0x203c1718b03051e 0x1e743f487810f82 0x1ce427080570042 0x2a1c702826b0716) (w 0xf2c24440a5813e 0xd941938767034e 0x17640a48c0713f6 0xb8c17883570282)) (q (w 0x203c3fb838b0e62 0x2ee0448943141a 0x187c04580a510cd 0x1e64044893b05c6) (w 0x27c135802100ae 0x38141c5873909c2 0xf6c48b81b3150e 0x2a1c1c587390176)))) (q (q (q (w 0x15e05c809f101e 0x292045c5890b31 0x52430f88670b4a 0xf3c48b8abf0366) (w 0x27c40782e313a2 0x15c702838b0e72 0x293a02bca870112 0xf7c57f409f99ee)) (q (w 0x31c0ee8064814b 0x193c1a78ee9008a 0x72c1be84068173 0x221c45f86250e6e) (w 0x4a60998a4e8177 0x2a8a0a4caa300c9 0xcf43d5415f8b0a 0x986771868683bb))) (q (q (w 0xaf2135c33f1389 0x1c6c4b2428b8516 0xa863ab8742851f 0x31fa203c45b0add) (w 0x1ac0268051051e 0x1360338069009e 0x180a027c13100c9 0x69c4d58db30306)) (q (w 0x2442028c0450692 0x108c387819f0a66 0x176c62940678ece 0xa40fd867880d3) (w 0x1ae31b80fe8053 0x8c411981fd1cd9 0x12ca0fdc41701ff 0x2244b8428f908e))))))) (q (q (q (q (q (q (w 0x288446988d1100a 0x3a453544178fc2 0x19346d64489996e 0x13863aa8a028917) (w 0x19dc3ae8a530775 0x1d743a086cb0d46 0x1de2270c4e10d46 0x12ec032407f80fe)) (q (w 0x95c1278135025a 0x142617585088a1b 0x23c0ae809318a1 0x18d42c3853b1942) (w 0x1a047c7610012 0x1e00485870eae 0x3562049c71b125d 0x24ea0aecda91502))) (q (q (w 0x69c54540938126 0x166635d8a208ab7 0x16f662083190e99 0x181634084a70cf5) (w 0x29cc4128b1909a1 0x1a543388735117e 0x13404985c90a8e 0xdac0a3816c89a3)) (q (w 0x2e0c4ba463786c6 0x3cda33dc093052e 0x2702343c3b91aea 0x5fc377472385d2) (w 0x207e2a688aa8ddf 0x3c236fc5930dbd 0x60c30748f98746 0xd1c65781170dee)))) (q (q (q (w 0x183e0ce87610b2a 0x2812110c22111a5 0x1d544d389931666 0x12438e860f0def) (w 0x144c2f5460f8b2a 0x3445481068a27 0x1de477c8374820f 0x1c6c30786ec9243)) (q (w 0x24be00b8d008c1f 0x15dc2b9858b0951 0x1b3c2c581c29277 0x25452d834b05aa) (w 0xec61d88064812b 0x265a094c3b30251 0x12a45b285bb0d56 0x9c05287210ade))) (q (q (w 0x29638d80090eaa 0x15bc49684a91901 0x1b3e052871b0012 0x24447bb84c31901) (w 0x1c6c60e83e507ce 0x15dc50d80a89287 0x245428784ef14b2 0x16ec7478b6515be)) (q (w 0x244a18063097a 0xa545bf49158e36 0x28147268ce30316 0x29dc44185251202) (w 0x28042378805150e 0x234c46888d511ae 0x26ec44683db1c1a 0x14b407389cb122a))))) (q (q (q (q (w 0x24367858f12fa 0x29438d89f513ae 0x27d40d4804d0126 0x27fa0d4c0a50e36) (w 0x222c54383411bc6 0x38d446988d11396 0x1c6c554888d0a06 0x14fc2c7809e852b)) (q (w 0x72c2bb856f06fa 0x2a1c31284450e6e 0x234c468888b081a 0x2aa438d8b9b0012) (w 0x264c0eb89a68d9f 0x222c31281cb0a7e 0x27fc4808ad09287 0xdd4540853f134e))) (q (q (w 0x250c462873706fa 0x1b3c3a687490796 0x24c554871b1736 0x378c67b46cf809a) (w 0x15dc2b787290b1e 0xdf44ff8445149e 0xf24445840d150e 0x24141ea88d311a2)) (q (w 0x1c6c00486cf1396 0xa5614a87e11552 0x29140e1804115b1 0x296c558834b05aa) (w 0x27c4ce41c38c96 0xdf42bb856f0b1e 0x2a1c05d84450e6e 0x234c4688a73081a)))) (q (q (q (w 0x2414a81c3120a 0x2aa438d8b9b0352 0x27d4052871b140a 0x58449d41c38e36) (w 0x3ae409985bb149e 0xa5638d800901de 0x9bc386871f0e15 0x1a9c45886790a02)) (q (w 0x89476083c884df 0x140c38380950d02 0x249c06887210e4a 0x1404254893b0ade) (w 0xa543f083db014a 0x9bc75c871b0012 0x133a112c1c30352 0x16d433b8f67125e))) (q (q (w 0x2414a822515be 0x8960e181a90e36 0x34475d8417134d 0x19d449d8065124e) (w 0x240f884bd0952 0x1bb435d80a50e36 0x2960d481c3044a 0x9dc13c830f0a05)) (q (w 0x1c94394871105a2 0x243f0856f0e42 0x18c29e86a70e36 0x12a40d486cd014a) (w 0xdea052c1c3044a 0x19d40528139149a 0x6a40e182250dda 0x70c11286cd15be)))))) (q (q (q (q (q (w 0x2e6456f40a58352 0x15bc22d80788353 0x3a44188830f03c2 0x25f429689cb0682) (w 0x162c14980630aea 0xa0a0e1c71b0012 0x1cbc4b6840f0612 0x33dc054834d0496)) (q (w 0x293c222801908b6 0x1cdc73e856f0ae6 0x70c4d38eef0ed6 0x162c14980631736) (w 0x222c3588a0f005e 0x28d44688a8711a6 0x1c6c0138009014a 0x34e200cc71b1316))) (q (q (w 0x27c2b940278682 0x10ac39b837d133a 0x2944cf8aa90b16 0x1c3a017c71b0012) (w 0xac488853110f2 0x1f8473e8ab30356 0x1d8c52d80470a06 0x17c031802f05a6)) (q (w 0x1c6c004858b0526 0xae05280190c92 0x3cc385827f1859 0xbe29884730a22) (w 0x3cc1258e391859 0x320c017849b08b6 0x14c41388207035e 0x1c6c004858b0106)))) (q (q (q (w 0x6a42b7402f8c92 0x22a42818a5f005e 0x162c149802b035a 0x2405280190c92) (w 0x784490402b8e36 0x3d6c0548da10496 0x15bc2b98ead08b6 0x242c5829300c6)) (q (w 0x9c052802b0e36 0x2942c580190056 0x1aca00cc71b0012 0xf2c29f86bb1502) (w 0x1c6c3a68f510e92 0x34e40668914804f 0x1c6c004858b0682 0xa7c19989928057))) (q (q (w 0x1c6c01388d3100a 0x25f400c802b0fc2 0x1f438d80a50aea 0x24052858b1546) (w 0x11478640278e36 0x234416288050112 0x3d4426183db11a6 0x15cc48a8f350fc2)) (q (w 0x9c46e864f0ade 0x29400c80950b16 0xae066871b0012 0x293c67b86491489) (w 0x1f8473e8573122a 0x334013802b0a06 0x2942c58aa30032 0x272a013c71b0012))))) (q (q (q (q (w 0xae4d38a05120e 0x882017c1290761 0xbc1f5874d0e36 0x642b980af0056) (w 0x24052858b1546 0x25f2015c0270e36 0x272c38d805f8a5a 0xac32781ad0113)) (q (w 0x1c6c00480a5004e 0x272c2a1805e812b 0x1c6c05280950ede 0x343204ac02b004e) (w 0x25401783eb043e 0x162c55180190056 0x9c38d8009014a 0x15d402f89ca8033))) (q (q (w 0x1c6c05280270032 0x7c437689388033 0x23dc45c84a9132a 0x2f0c6528587008e) (w 0x9e38d800916a6 0x3ba4083860f0471 0x242c38b53004e 0xd1445c40278e36)) (q (w 0x343258ac1011e 0x1c6c0048587004e 0x27cc24680a8804f 0x2bac33c84bd0592) (w 0x6c5b28ef30f2e 0x9540138635000e 0x2f0c00486011222 0xaac467402b8e36)))) (q (q (q (w 0xa041308b2b1a26 0x3aec01584ef00ca 0x1f84300891104aa 0x18d400389a703a6) (w 0x1c6c5e1800916a6 0x52017c019004e 0x9fc18783270682 0x1c6c27780650502)) (q (w 0x78424687f0802b 0x2d9403c84bd00ca 0x26544fb80150036 0x2d4c31a8007005e) (w 0x1c6c5e180090b0e 0xf1200ac019004e 0x77c4ad8da3091a 0x2d944198079097a))) (q (q (w 0x18d40038abd0036 0x161c4ca80271786 0x6e1a2871b0012 0x6c2778f131b3d) (w 0x161c5a98995068a 0xb7a00dc71b0012 0x21dc05c8cf7149e 0x2bc2c3892d11c6)) (q (w 0x5400d89a70c6a 0x1ae413d82810d02 0x1c0048b5309de 0xbe00c80270e36) (w 0x19bc1558b2b1e55 0x1ae4140802f0dba 0x161c5a9800709de 0x9c38d8bc30012))))))))) (q (q (q (q (q (q (q (q (w 0xdfc158402f8032 0x21dc4e58329123e 0x2d9401584a90fc2 0x6c4d382e1005e) (w 0x2bc5a98027002a 0x1c6c00480190c6a 0x234c554840c802b 0x2af44758905140a)) (q (w 0x11142c38635000e 0x645a980151d5a 0x118a003c71b0012 0x3cc202831b07ca) (w 0x11140f482a7185a 0x9fc13a837516a6 0x1c34089970502 0x161c00a8ead1eb6))) (q (q (w 0x2400c863516a6 0x13457440078e36 0x24c34240098126 0x1343ca4015809a) (w 0x6e0268a308033 0x16a013c04d0f31 0x1343ce402b809a 0x16e0268780805f)) (q (w 0x17e049804d00e5 0x1ce049804d0f05 0x23e02680930f41 0x256049804d0f49) (w 0x27e049804d142d 0x1dea052c0930ee5 0x24c3bb40a98126 0x336049877c8173)))) (q (q (q (w 0x1dfa002c0930009 0x24c67241298126 0x6b604987e68353 0x33320d7c0931911) (w 0x33720e1c093009a 0x24c42241d3809a 0x7c60498c8c83d3 0x62a037c04d00dd)) (q (w 0x28aa0c5c093009a 0x322a103c093009a 0x134637421f8126 0x13427e42218126) (w 0x13473842258126 0x134049811c8473 0x24c0268d36823b 0x9860498d108497))) (q (q (w 0x9be049804d1239 0xe7a138c0930581 0x1342f0427b809a 0x24c0268cb88507) (w 0xa560498c6c8527 0x2a153c0931619 0x134457400b809a 0x236049808c8563)) (q (w 0xb0602680930af1 0xb16049804d10c5 0xcd2124c04d0491 0x239a164c04d0126) (w 0xaa216fc04d0126 0x13466d42a9809a 0x13434943098126 0x134131431b8126))))) (q (q (q (q (w 0x24c0a642638126 0xc60268030829b 0xe0210dc04d0435 0x1341364335809a) (w 0x24c23f426d8126 0x13404983e886f7 0x13404989fc8703 0x24c0268ad0873f)) (q (w 0x24c02683868763 0x24c0268a7e870f 0xfa60268a7a878b 0xfae049804d1529) (w 0x1362202c04d1d79 0x3182206c093009a 0x13415f440f809a 0x24e0498508809b))) (q (q (w 0x181a15fc92d16a5 0x144c46a8a7714da 0xafc35d8f4d0e92 0x1c6c2018a051402) (w 0x161c3b280070f9e 0x3c8215fc71b1326 0x15ba20bc56f145e 0x233c7a685131e42)) (q (w 0x1f3c3b28587082e 0x19540af871b000e 0x161c3b2872f0e36 0x243a0afc2bf0416) (w 0xafe4f5897d01ce 0x27fc05d82df134d 0x155c2f68655140a 0x362c53988d11736)))) (q (q (q (w 0x1c6c51a88d31116 0x283c2c387650e5e 0x269a05dc15f0f9e 0x264c4ff8a1310d6) (w 0x222c05d8877140a 0x57c51a88d311a2 0x2a205dc71b0f9e 0x329c18180270162)) (q (w 0x75c4448a870fee 0x57c4308c4082bf 0x185c30a839d0736 0x75c2a683950ca6) (w 0x280450289eb0d2a 0x39c17080071202 0x269c193834d12fa 0x2ec3e783410e36))) (q (q (w 0x2ec1a5871b1326 0x1d0c51e84108177 0x15cc3ab87ef0e7e 0x1f44032415f8b0e) (w 0x16cc27c897c8697 0x234c56688051396 0x104605d871b120a 0x15cc05780391409)) (q (w 0x10444d382e10652 0x2ec0af89cb07aa 0x269a05dc5870e36 0x57e3aa8a05120e) (w 0x1c194c71b13d5 0xf2c1bb87e08823 0xc0418f894d06fa 0x105e17087ff1016)))))) (q (q (q (q (q (w 0x39c20b88691881 0x269c38d83fd12fa 0x2ec057841114b6 0x161c2b98cf70e36) (w 0x15cc057815f1396 0xff638d80bb0b0e 0x57c1fe886d1395 0x2ec2c38573015e)) (q (w 0x15340ac415f8e36 0x192c1a28ac087fb 0x105409e85ea868b 0x2bbc57d834b033e) (w 0x1d840038e91076a 0x4f62c389950176 0xfc1a5ca791881 0x192478b89d7015e))) (q (q (w 0x27ac2c38833027a 0x25f419980e7000e 0x57c1a2899313ee 0x268205dc71b0176) (w 0x25f407380bb05ba 0x1c6c0af89f713d6 0x1c6c37b40bb800e 0x272c1648992827b)) (q (w 0x57e095890113be 0x1c6c09e894f134e 0xffa09ec0bb000e 0x236408b878d0312) (w 0xaec4d0890501ba 0x272c16e8993065e 0xd164a7804913d6 0x23421dac08f0031)))) (q (q (q (w 0x277c16e874d07d6 0x1d54502890113d6 0x1c6c09e8347068a 0x165407a80bb000e) (w 0x44c1be898c827b 0x172c05782a10526 0x2cdc2b38a070b8e 0x27ac480859508a6)) (q (w 0x236442b878d13be 0x1d3406e80eb11a6 0x272c16e8ac31342 0x4ac38d89eb13ae) (w 0x253c1a780070176 0x25f209ec13d001a 0x4f44f582dd0896 0x27aa09ec0070e36))) (q (q (w 0xa86003871b0896 0x277c4a7895f0e99 0x27fa1a2c71b000e 0x57c4bf89a71b22) (w 0xd143ab85431326 0xa844be8107129e 0x2ec38d89cb05ba 0x62083c13d000e)) (q (w 0x346445a413d814a 0x165438e415f8682 0xd1605d8bde8543 0x23141b488cb1615) (w 0x2cdc42988571592 0x275c5028a0708a6 0x57c003812b0e36 0xd3e1a280bb020e))))) (q (q (q (q (w 0x16b42d5888d0551 0xaa643788c511a6 0xaa2150c2a1020d 0xffe4f58a05140e) (w 0x22ac0578ba50fc1 0x28144c9897d1aa6 0xda44308a7513d6 0xd141a780490542)) (q (w 0x2ec095871b02be 0x253a0afc107000e 0x36c0248adb09a2 0x15840578445168e) (w 0x27ac480812b1aa6 0xd345038a0513be 0x311a06dc20b18ba 0x1241818481039a))) (q (q (w 0x3745658117015e 0x1ffc6208c030b56 0x214c42e8ac9104a 0x2404095848901b6) (w 0x25f40d3834d0b2a 0x27ac4ef8a071a7e 0x253a06dc32b0416 0x100c00689d71bfe)) (q (w 0x25f42ca80db1326 0x281c0cc89a71a7e 0x1c6c4f589df140a 0x1c08387650176) (w 0x38b471e400d82be 0x4ac2938ab90fc2 0x2d443b280070176 0x346918b9b0eaa)))) (q (q (q (w 0x2e6a006c71b020e 0x38ec3ac871b18b6 0xf6c61787e08177 0x316c5a840db8eb2) (w 0x36c3ac87550176 0x2ee003871b13ce 0x1f0206dc39305b1 0x16ac0938439019a)) (q (w 0xdfc4f585c11a0e 0x36c00c80c10602 0x3a44e587ad1a9e 0xc7418f81bb01d6) (w 0x282c61085571092 0x41e0748260819b 0x1c6c06689cb113a 0x1ea440287f9000e))) (q (q (w 0x23444fa88dd158e 0x234c4f388d90f1a 0x1c006871b120a 0x33605d871b05ba) (w 0x33412d85b31351 0x1c6c48288d3100a 0x2cd45ac40cd8176 0x277c27185bf01d2)) (q (w 0x2b3448089f513d6 0x220c468884911a6 0x4ac38d890511ae 0x1d540068007129e) (w 0x234c066812b0f52 0x1c38d80bb120a 0x1f8412d81988177 0x23a205dc0bb05d2))))))) (q (q (q (q (q (q (w 0x3362e18a871092 0x464468826d13bd 0x240415f874901ea 0x2a1c06686308233) (w 0x1c6c05d8a050b86 0x62446f415f8d76 0x23442f8874d1ea2 0x170c08c815f10fa)) (q (w 0x1c05d871b140a 0x27d43b183410a9a 0x277a08cc00d0e36 0x274a0afcaa905b6) (w 0x344ee8977019a 0x34e42c588a90a9a 0x19e2066c1190682 0x1a0424581999502))) (q (q (w 0x2bc0af80cd05b6 0x1d8c38d8f17061e 0x4641a08d390b16 0x11243f040cd8d76) (w 0x3341be83a30e72 0xd0469c858b0202 0x3400380bb0232 0x234c1d18816819b)) (q (w 0x218456681751092 0x261407384671342 0x162c08088a90a9a 0x2ec08c83411a72) (w 0x2f4a0afc00d000e 0x234456380e707d6 0x57c0668749121e 0x4644548d390b16)))) (q (q (q (w 0xac14740cd8682 0x1a6c0a3843309f6 0x1ce42d685ab0d3a 0x2a1c0808b6f0e6a) (w 0x36c44be41199092 0xe8c24c415f8e36 0xd6405781191e2e 0x277c1bd8acd0aca)) (q (w 0x253c48089f507fe 0x404502854d07e6 0x2ec46e80cd000e 0xaa2066c71b001a) (w 0x21845668a75155e 0x1c08080cd1672 0x2814006854d07e6 0x39fa066c0bb0e36))) (q (q (w 0x234c7a889f50746 0x1c6c4308acd1092 0x163c4be4119801a 0x33408c846702be) (w 0x1c6c2a688dd140a 0x33600383290176 0x38ac3c280b71269 0x27d429489010ce2)) (q (w 0x1c6c4a7869513be 0x334208854d05c2 0x3400380bb0202 0x119c33d41198902) (w 0xf8c430887d11a2 0x15346db88670f52 0x32fc22787e082bf 0x1c6c08c88a909d2))))) (q (q (q (q (w 0x334208854d05e2 0x3400380bb0202 0x5d614b80948233 0x2cea0e6c87f0cf5) (w 0x277c4eb8d3f06f6 0x1c6c080811913ea 0xfcc00380bb001a 0x46606684110a9a)) (q (w 0x3164181839d0181 0x1fe43d780a9036a 0xa5c0e68319012a 0x6d607482e10e9a) (w 0x30343808c851939 0x234446b8a871106 0x35046208d2f036a 0x170c0af854d00ba))) (q (q (w 0x1c040a6415f85c2 0x2a1c43f88d30e72 0x170c0af8861159a 0x19dc3e888ce829b) (w 0x19c432886bb094e 0x22a44a7869516c2 0x25f42c7814d13ae 0x3342a683f30176)) (q (w 0x170c48081190aae 0x3438d89f50822 0x46469e8b388233 0x27d42e18cbf0fc2) (w 0x10442a6800d0e36 0x93403240cd819a 0x2ec06689b28233 0x5360b28126819b)))) (q (q (q (w 0x226066871b0111 0x1c6c07484e313bd 0x158a0afc8d3159a 0x1ebc02d80bf0046) (w 0x57c09387bf0f82 0xddc49883ef02ca 0x16b42d5811b09aa 0x234c42b808901ea)) (q (w 0xdf43f0812b1092 0x234454381010e72 0x3405d80cd000e 0x276c1a38b728257) (w 0xe5c1cc812b1346 0x2e3439c8af106fa 0x2ec00381011c66 0x234c42b8089001a))) (q (q (w 0x40656988d1150e 0x241a095c5b30111 0x163c00389a3055a 0x2372003c12b0112) (w 0x4ac00385c315e2 0x2b4c4688a870202 0x27d4066871b1396 0x2ec502800d0e36)) (q (w 0x1eec00c40078e36 0x2267bc8998801b 0x9a05dc7d70129 0x16c42d7821f0b8a) (w 0x4065818a10819b 0x1cd2095c9b91411 0x5540e9415f9552 0x9366d08930836b)))))) (q (q (q (q (q (w 0x4aa12dc1df03b9 0x3440b1412b96a2 0xa3e420809e84db 0xa86356845f1801) (w 0x2892156c3b91a35 0x1e42b942bf9dd2 0xa3e14784b285b3 0xe7a16dc5d90be1)) (q (w 0x1d1216ec23f0476 0x2d2c64b43298776 0x442195c333053e 0x27a088c19d1c92) (w 0xaec6ae419d8d82 0x1b0c15943418d2a 0x17a40bc81168567 0x8c20bccc3b006e))) (q (q (w 0x20b2117c22f04ee 0x5ec08b4005800a 0x14c4251411782e6 0xf3c6db417388ee) (w 0x8261a4820882f7 0x961dc80250e8d 0x297a104c0d10411 0x397450142778a06)) (q (w 0x1f4205815c868b 0x28943548be901aa 0x39745718ecf18b6 0xcfc2a0415d9a46) (w 0x4a609487d8868f 0xd3605b80bd0279 0xd3e2298a7d1945 0x21421b4c1af0be9)))) (q (q (q (w 0x23821c9c0430056 0x29dc43f83870d32 0x621c3c865159a 0x7d4534439f8496) (w 0x5142d643ff8d86 0x234c42b85cb0aca 0x2cda201c8d11092 0xdda208c4550b8e)) (q (w 0x113418d4135826a 0x29d44698b370aca 0x2a18dc861159a 0x200407d400b9156) (w 0x151c58d4415863e 0x17c40c983ea882f 0x26c0a281268857 0x220c2b5842a8137))) (q (q (w 0x234c46888d710ae 0x3914386442b8ba6 0x26418f44398cf2 0x114e049884e889f) (w 0x36e2231c0a91085 0xb9c093447387b6 0x11fe0c88b5c824f 0x122e20e86fd0841)) (q (w 0x2992246c2d51b81 0xd2461444998eba 0x12ac2e385aa8967 0x135602f87f2899f) (w 0x3b226cc0071405 0x2a140bb81a51556 0x14e43b38e791d22 0x8d430240ed8a66))))) (q (q (q (q (w 0x23141b185ab0e76 0x1f243d48813104e 0x136c11c44e98e32 0x17bc39a87390352) (w 0x21fc46288d31706 0x36b40bb86d28353 0x5de16a841f150a 0x8e616a84e500f9)) (q (w 0x1921d2c3a500c9 0x15bc2b9845f0196 0x1396365870a89b7 0x7e20a8c15104f5) (w 0xbac18e44fb9be2 0xb544e244fd9be2 0x142617d87368a07 0x23c15845118c4a))) (q (q (w 0x3a446f642b187ba 0xf760d3858915de 0x6a289ca8905b1 0xf9401945278d3e) (w 0x12dc260804e8067 0x954127850d1222 0xca2127c677009f 0x1c2a194c7671832)) (q (w 0x373a25bc7090bfa 0x101c16c44c19552 0x101e20384da85b3 0x3442b8849508c1) (w 0x79a230c0610b12 0xe8c18a8311067a 0x143620785f489b7 0x12c2294c1d10151)))) (q (q (q (w 0x34c51f446388c6 0x27604e844e8a7b 0x36fa227c00713e1 0x1afc31e453f8036) (w 0x12bc255813c8a83 0x6341ec83fa827b 0x150e60980648957 0x15342b1cdef0af9)) (q (w 0xa5617082948ad7 0x1d220e2c1c51165 0x2522bac8d30762 0x6fc054826f046e) (w 0x6fe1748bb306c6 0xb7633482dd0ccd 0x33606685c10b5d 0x332174c0cf1129))) (q (q (w 0x8340d8457984de 0x49408f813c8363 0x1c48589c11412 0x1ce039889e824b) (w 0x4f2106c24f0cf1 0x14d424f424f85ce 0x1c3e589c08b0f 0x1c19889d08b17)) (q (w 0x185430b82c48663 0x163e00389fa858b 0x1ce223fc39908fd 0x89445f887b07ea) (w 0x1b842158de70e9a 0xfd62a285d30cb6 0x17bc24184f70a7d 0x215c4418d3b09ae)))))))) (q (q (q (q (q (q (w 0x1d3424788d311ae 0x18b41cb8bdb0796 0x1c2e9890b07e6 0x123e2e988a48857) (w 0x18425e813b1405 0xfd4227848f0856 0x1b8423f8e3314be 0x27ec50889e50ba6)) (q (w 0xd2402043f5800e 0x1c4c1442b845a 0x13de003859e88ff 0x284229fc00713b1) (w 0x1c3b64595800e 0x16ce00387688b3f 0x1dc22f0c0071411 0x1c4e845e9800e))) (q (q (w 0x17f600389988bd7 0x2b921aac00706a9 0x1c4ac4601800e 0x181e0038ece8c0b) (w 0x2d52307c0071689 0x1c4c44631800e 0x18f60038afc8c6b 0x1bfa324c0070cad)) (q (w 0x1c316464b800e 0x193e0038f648c5b 0xd421a9c00706a5 0x1c4144351800e) (w 0xf4600383d08ca3 0x32b22cec0070b39 0x1c0454655800e 0x136003804c8117)))) (q (q (q (w 0x40232bc0070e45 0x1c0444101800e 0x1e0038f448113 0x19be446805711a1) (w 0x198233ac37f1e5d 0x16e422746618ba6 0x16d62da844e8b73 0x2f2a027c257009d)) (q (w 0x1b44541467b8b0a 0x5ce31f81728d0b 0x922104c58d0411 0x8c18440218042) (w 0x4632380108047 0x1fa124c6df0935 0x7c1a6407f81e2 0x3c62a384ce803f))) (q (q (w 0x27520a4c5850291 0x1844cd43098eb6 0x2ce2a580b2869b 0x41221fc505087d) (w 0x193411c41058ece 0x100e2a384028473 0xe0224dc5c910e1 0x104c0fd43819b16)) (q (w 0x1462c6805083f7 0x5da1ffc3e107fd 0x40184177867a 0xc62a6831a8003) (w 0x113a18dc4dd0819 0x1314227440d897a 0x12d625a844e8827 0x113a25ec4c3089d))))) (q (q (q (q (w 0x179c22744c38bca 0x12e625c844e898b 0x113a09cc139089d 0x4bc22741338266) (w 0x12fe25f844e825f 0x113a079c0f3089d 0x16dc2274137826e 0x113e2dd844e899f)) (q (w 0x131a265c5a10995 0x37e410644c78b42 0x137638a8620841b 0x20bbc64102ed) (w 0xa2c161400185ca 0x2e2a2800a8517 0xc6a131c71504c5 0x1c4c162405380a6))) (q (q (w 0xb162c483088587 0x68e0d18aa50e7d 0xd2421381610225 0xc2619785fc8227) (w 0xc6e2f086830f65 0x219c57082ef04dd 0x12bc2d5432f9092 0x492197c849065e)) (q (w 0x9ba092ca5f05de 0x1dd400482410aa6 0xb8c407884906c6 0x12be4688b2085df) (w 0x297a177c3cf05de 0x38ea282c5eb095e 0xd8c3ba865f0b4a 0xb8c1778505101e)))) (q (q (q (w 0x1a343098ac7127e 0x17ac52f83cf0d1e 0x111c235843a85df 0x48c137821f013e) (w 0xd94331823f0482 0x9c00d861306c6 0x27a1b2c68d0d1e 0x47c1da443b8246)) (q (w 0x1b1c32e85af0246 0x154c2bc43b58d8a 0x11ae33685ab0482 0x141638b85a906d5) (w 0x4962d681251c75 0x48c2d8871706d5 0xed42e2801b013e 0x1b14363865f0cba))) (q (q (w 0xa821dac849101e 0x13cc65d853f0996 0xd7404f82ef06ca 0x6c214812306c2) (w 0x17142bc80cd0e8e 0x19b4235823f0482 0xd4418d86130d02 0x1e8c424880f06ae)) (q (w 0x1a3c1da875111a6 0x163c56385e10d1a 0xd9a150c5eb079e 0x4942d3874706fa) (w 0xed415086630a0a 0x2b1c340880f1092 0x1784347868d0c26 0xf3c1ab858f06a2)))))) (q (q (q (q (q (w 0xcd421d41258bd6 0x12ba150c36306d6 0x12aa092c5eb024a 0x36c00d809f165e) (w 0x17ac563893f000e 0x1d3446c878d1bf6 0x1a34327858f0d02 0x2f840928a5f0d1e)) (q (w 0x178436386c506a2 0x1d44003882285df 0xdf404f83d9031a 0x17143a38dfb0036) (w 0xf120c6c5eb158e 0x2b1c340818d155a 0x17ac2f0868f0d1a 0xd440928a5f0b1e))) (q (q (w 0x16aa0c6c2ef17c2 0x1d2446888490a9a 0x30219ac5e1095a 0x6cc17f8305066e) (w 0x1fa4121800305ca 0xbc1be893f0f62 0x17143a38dfb00b6 0x1fe43d1866d066a)) (q (w 0x12b43a488d311a2 0x184c5638681031a 0x17ac2f0868f0d1a 0x2f840928a5f0b1e) (w 0x1ea2060c2ef06a2 0x8f410f80cd024e 0x1ea2066c06d0cda 0x3342d18c35049e)))) (q (q (q (w 0x24fc3e085c50c26 0x17146fd805b004e 0x234c52f85e1158e 0x1d4446887a31092) (w 0x2d042c740cd87ae 0x87c01341278bd6 0x1c0ac800101b6 0x37ec2f58ac7127e)) (q (w 0x1fe452f85e10c26 0x1d4446c878d11a6 0x3345a085eb07ae 0xf5c3a888d71106) (w 0x1a0409282ef0182 0x1784347868d0b1e 0x3062f5835117c2 0x33649f8c7b0b1d))) (q (q (w 0x4960c38913099d 0x3362f5864f0199 0x37620c3c58d1545 0x2a740c6c93f000e) (w 0x93e057821f8c9e 0xd4c32081fd0619 0x11ec09c80f30156 0x11742da844f1996)) (q (w 0x136412785770952 0xecc066847f030e 0x1d1c1be8dfb1cf6 0x46c6d5874c819b) (w 0x56c5ce424f889e 0x3d042678bf10922 0xbbe03a84e70952 0xbbc52f83cf049d))))) (q (q (q (q (w 0x1d1c1be85770ae6 0x3d6426742ef8bd6 0x113a17fc0751732 0x63a19ac5b51e4e) (w 0xdf42f5847f0662 0xd4c069818c86a7 0x234c46c87f90f1a 0xf3c1be858f0e9a)) (q (w 0xbbc05785eb14be 0x30406682ef8e8e 0xd445f0831b0d02 0xd4e32b8e3c8183) (w 0xc6c1a88ae30181 0xd761ab86568183 0x644418d830bd5 0x1d4c0f888d70932))) (q (q (w 0xd862c78ac71c76 0x4742f583831929 0x7c405480190932 0x2524563854b0a92) (w 0xd8436286c70cbe 0xd8a08ec3db0d02 0x2234468880f165e 0x1a0408e824107b6)) (q (w 0x476347868d0c26 0x203c491800d06d5 0x59446988d10ff2 0x3635d86d30ea6) (w 0x2240f981c1187d 0x1d745b141c18bfa 0xdfc46088d283e7 0x7040f985eb124a)))) (q (q (q (w 0x7444a48547001a 0x184c56380030482 0xe49f83db06ae 0xd5c2f586751249) (w 0xe2400c400d87b6 0x203c6ad80a506c6 0x70646988d112aa 0x20444058c9f06d5)) (q (w 0x27c0f887a90e32 0x248a0f8c01b0032 0x75c0f8838914de 0x1b1c0f985fd0112) (w 0x7043a986bb0d8a 0xf6c3098ac7001a 0x26c2001c003127e 0xf6c08e80030cbe))) (q (q (w 0x1a3c34686130d02 0x4763ae873e8007 0x3041ae800309b1 0xe2f083510636) (w 0x8f40e881f70f3d 0x1d745f541c18c26 0x360c1cf874883e3 0x234c08e85eb1bce)) (q (w 0x1a042a287a910fe 0x1a34309858f158e 0x178418d83510d1e 0x24c40e2411d8182) (w 0x37ec49f41c586f2 0x1a041a8800314be 0x3ef 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,762596454446163486473525157912),(1,128657893728315),(2,1463706165060976644),(3,12886376505),(4,856686849345768623773202079748),(5,3579051185407789309956),(6,864723567605334058),(7,905329640121639065),(8,72846303955395498699202713),(9,10940039319),(10,940872212884411088938564042756),(12,1747438439814627332),(13,1769956437951479812),(14,145140366901257),(15,25692477869176789232009237),(16,22971509232241996432949276),(17,3136257265096450080786),(18,1139537712271237289),(19,1783467236833591300),(20,1071985916011389090),(21,1842014031989407748),(22,574473698879504697858763071641),(23,1823999633479925764),(24,188572418924629),(25,113262651236539),(26,7600927858111322349730),(27,123160269275287),(28,37781330218940710731005972),(29,1071986469458518211),(32,13423018121),(33,12396644407632502292552),(35,11275534473),(36,13423149193),(37,131954281685163),(38,2877989338365145890834),(39,1058457525413044379),(40,77379554449546670981324953),(41,7221349935676132313804946601607186),(43,229256563482677),(45,1805985234970443780),(46,22951829571),(47,222656339492894),(50,13691617436),(51,4888650044064751854962995279298734),(52,1531292598487629901),(53,39881687943916750231799607849148293256),(55,7768472397364107674757903923093508),(57,201765618565150),(58,128657827389637),(59,37782326334113491792052244),(60,959373385405841557),(61,8744797139563191902377),(62,959378883769442473),(63,103366643761311),(66,72846303896839356083912868),(67,77380144655278989490118816),(68,12080971833),(69,123709622001747),(70,61151384105179070044934180042745036828),(71,213860246470686),(72,4058770143806306730046),(73,218257487716356),(74,217708537167902),(75,13020446739),(77,1270046982769172501),(78,1396149973103583251),(79,215509513912350),(80,4169446090902021226537),(82,1751936541212688388),(83,229255355711523),(84,1787965338231652356),(85,1269911),(86,873787398487720084),(89,3136252768093288423432),(92,1769950939722170372),(93,162183199965214),(95,10182836931263069331474),(96,128657893728340),(97,873787398689071253),(98,873797844385079445),(99,959373384130699413),(100,131407411994782),(101,959373384130732181),(102,626470506366906326725047050330),(107,62129588224062),(108,116558635663509),(109,96717644530288698027581469),(112,13171227496598783426568),(113,1396146674166128665),(114,188021991530521),(118,72846082607973014214877320),(119,1085498367852109997),(120,1558304301049880653),(121,873801142919979098),(124,72846562344937562890952873),(126,1531274456948449348),(127,574474000668197213549538648200),(128,208924121587772),(129,15638012073),(130,72846340934455337573286041),(131,213861655568388),(134,927844889881985178),(136,557138306830746684840423358600),(137,5192831706968963724325364685807766),(138,8892344075503913148573),(139,7969822189595540005000),(140,1058458074095050908),(142,128657893728306),(146,70730425444587573009924186),(147,1585390227022381081),(148,19948973304261590514810884),(149,16108044399),(151,87421711769690),(152,873801142919995547),(153,102814874558554),(154,7158192487895150117023),(155,873787398823305306),(156,102815008776282),(157,1085496718316355740),(158,264946674236677399775751061508),(159,1157557611157397679),(161,231452701147158),(164,1013427027637010588),(166,10404679761800655495186),(167,68008866511834724789567636),(168,188186231035255650212670251012),(171,1058448727709327517),(172,53881573220405),(174,9335110964320407085237),(175,208922913775708),(179,29231214808626033813761762493379106538569716686866),(180,10625756950164750401559),(182,1270064574820999191),(184,210029672808479),(185,8892371093803075444872),(186,217728938524702),(187,633898146602650122576448626857),(188,574471886302535611694217109640),(189,441402795623931954),(195,117111747322009),(197,58488567395540523074212964506643144708),(198,1387214250426466324),(199,96717644530287598717304857),(202,14094609544193367048216),(203,1139510222869733529),(204,1071986469458215077),(206,1765473183785664542),(209,9445872508951267123353),(212,126941823182454236417261572),(213,1008894837821505688),(214,279803768318201326599764410372),(215,23576414872910430543773720),(216,35187660742693),(218,237712598388891330330898038788),(220,11363464596172608692259),(223,3501351763108159193041977684792165654222487556),(224,15532640424363985068067),(225,4259921471263128717446973829466474688438009860),(226,1053945679448416410),(227,102266125508775),(230,1039985090027615546174521720856),(233,237712598388891330329757057028),(237,10773132750418941878306),(238,869297544567791780),(242,846779545558491290),(243,94569275629730),(244,216060678782980),(245,127244054709397895025958953),(246,4362510358),(248,1139543212715155643),(249,76473450493255292494028969),(251,128657893728308),(252,1324083581899038754),(253,636371306413488170488107966600),(256,8523323606392395554974),(257,95668787273890),(258,1058472919582498986),(259,2804202359321729925138),(260,7859218305039585222809),(262,1071986469458370715),(266,89462576903015238763577379),(267,6166585413865649138679527527186440),(269,1747458785141817348),(270,4612194984565418975305),(271,105565196353556),(272,7017939052736485233372188291481618),(273,1071985917353828522),(274,124825723423315117371703326),(275,563003284097818649),(276,1139522868662984858),(279,8560118007651766681736),(284,596758131850810791253706711209),(292,70125999509340898132000936),(293,213862461562910),(294,918837140468916378),(295,909776606913331259),(296,1400688210837250107),(297,1058459173606678686),(301,869297544567791779),(304,213861655527428),(305,69787005325048476216286045645643931652),(309,72846082535912671397937305),(310,7859159740101682217113),(311,225328059175747842285173432324),(312,33852800929542432855785502),(315,123157786034344),(317,188186231035255650212670308356),(321,307038147393944822736010575876),(325,14094681601788478849064),(327,32039412254177979615526942),(328,25703366678),(329,279798025736176287515788148740),(330,51176981723553700291199112420845043716),(331,3129391),(333,37781330218940710731005988),(334,209460723499033),(335,170428262187033),(336,427409774403366899146186689352014795980804),(338,1058449279075770522),(339,213860581916676),(340,1039907415326193170289894260740),(342,139103321989301),(344,7748821340807896200923446633545732),(345,508966135480573993),(348,1071984270165729319),(350,11215908654132681343016),(351,9335119983615833448601),(352,500954132431615664096874949251403910184964),(353,12618018844564837859332),(354,1139543211977121945),(355,1071985916682657967),(356,34155290719936711938613252),(363,864788446912544936),(364,972894630990749858),(365,1585335794820972573),(366,60149798141751235799932432834730622980),(367,126035128862781461175377924),(372,1139511872942481561),(375,5132046388158065612964200736833626),(383,8633990565534805172314),(387,11806425149669892284448),(388,11274821689),(390,8892375605648435757214),(397,16108044397),(404,76473450484242045321355424),(405,508965585724710937),(407,567608768436472929937999857195331885563908),(408,12886147129),(410,111063157874778),(412,382846104058011673),(413,1085498917742534847),(416,37783101119885884734767145),(418,139103993381057),(419,7859182273494592553113),(421,3357559636739643047944),(422,77380107905920324603486365),(423,3984879570974465622036),(424,16913350765),(425,837730010407780411),(426,105565532782744),(428,22951927878),(429,948299853193923863182257569851),(431,594281344819634415148780257416),(436,7139648365034403725626511999598616),(439,58337681405927365620785305),(445,103065538245065311424872472),(448,118790096345335697382801426),(451,466886184728587094631211111160173962665988),(457,237708971168674597677161480196),(458,486442641329135657),(463,33551639439835496391606276),(466,61662338099345284341719196),(469,563003285440020500),(472,126941823245512879752257540),(477,139101912703165),(484,68726725001276),(488,14228717637),(489,170428664815647),(494,8892344070555104092313),(495,140754468823227),(500,960749069052707266935260413956),(501,15385147557460670873604),(502,3383406),(506,9298244509867460689985),(507,1535786851125076009),(510,53882177200181),(511,508937547574272041),(512,3615931167705336840230),(513,210562584322077),(514,237712598388891333078536126468),(515,972894630990676130),(518,129206375243866),(519,188186230407953749620159610884),(520,186923084324941),(521,129206240960602),(522,18740416464556734418157576),(523,563012081935884361),(525,210022761496762),(530,70126220865768382243831944),(533,574464631640673654163245416612),(534,199019188805706),(535,229252805451826),(536,32439149994006),(538,77380587588830130530107572),(540,5192893617573557370556499038159016),(543,1013432526000758983),(544,62129789599792),(548,3121211),(549,6107414553),(551,13557252186),(553,185272138883076),(555,11953868503918762827842),(560,626468692572298988416612409497),(561,222852783929093840212819329028),(562,116561924366530),(563,22951976985),(568,1468227909583437895),(569,3615931166055868022809),(572,918840439607877786),(574,70126220802706440843501704),(575,1245208),(579,6815701749346197538292087801585689),(580,414381199201837075),(581,72846525257771540408631456),(582,77380144799395826833367193),(583,563003285440045116),(585,1324112719359836199),(586,76473229033234569377570969),(587,62129655603248),(589,12765709898993914519571),(596,13624737989),(597,11806353092076122865695),(601,77378373745322217379700889),(602,113813212455002),(603,72846562344937564032196784),(604,112713566543962),(606,129206509461594),(607,113813078171738),(608,1711496509650378811),(609,123710025097306),(610,123710024704090),(611,927853687049044059),(612,103912238317630),(615,14899429466),(616,563012081935884292),(618,167680758104094),(619,193520556679237),(620,230),(621,7121285485099551572116),(622,93090940984534540164202549),(623,869297544567824553),(624,139104396075201),(625,22951927830),(626,72846488553457669969150128),(628,323987861916653463633709441021870200021042),(635,123159866572952),(636,188037292630041),(637,13135405898148362911783),(638,13135477955743474712611),(640,123159329726664),(641,72846082535912671599206553),(643,8855500134100294574284),(644,14020088505350134079525),(646,58487999406361230857413571786869768196),(648,114861087508179586424184885),(649,972894631259185314),(652,1603350193397932105),(655,1585335794821341257),(659,14499703851815465615364),(660,14647012061240331747332),(661,1062978720179380399),(662,532505),(670,959370086871015577),(671,1638472),(672,13577312604388931936303),(673,8781713157804315213980),(684,14021128846213328314451),(685,1085491218744877209),(686,1878047777616207907),(689,53881573097494),(693,53882177077270),(698,15495828030699826749444),(700,57491078436757225186048059149425852420),(707,70125999495830099249889416),(709,102264782733394),(711,1835104),(712,14130768960998177652786),(714,2064508),(715,562985691710398505),(716,25637543995),(717,2287666511907509387284),(718,77380144799411771362508952),(719,141304157438144),(729,141304157569248),(730,14899822682),(732,122059347935322),(734,210029672882233),(744,123709353566356),(752,1917034),(756,141303352131776),(757,1572928),(761,2547774),(766,1376296),(767,72846340749793457857699976),(768,16175194211),(769,9445746397715535241369),(770,140754468479082),(771,1139542662959595707),(775,131953879056552),(780,229255355588658),(781,50583239704644),(782,15385147558010427162674),(790,105565196886077),(792,7859177769894965215396),(794,11585393046780497068058),(795,777511577262194832877031866391),(798,12885368885),(801,6863004042621630111892),(802,9445872508402115453085),(804,72846082666530256543350977),(805,1008923427942727861),(807,1572927),(808,13422469189),(809,4612172440176251281444),(810,1917027),(811,1523763),(812,4612172457769242632233),(816,563012082338537545),(823,8389091381),(824,4612172457770786373706),(829,8302034749398321799328),(834,9445818463007362638025),(835,1139539911294492825),(836,13577312605488443564077),(840,1711436585058869325),(856,138554573168874),(857,1071985916682657962),(873,132507192058014),(876,959377234703098004),(877,112161730027669),(881,871547570758234784240178470937),(882,4362510361),(886,132507192090782),(887,131406673731739),(889,62129588314134),(893,8892398120349648748704),(896,14020088499305101828141),(897,1040442578087477443),(898,1139541563380555949),(908,237501088940082),(915,65289410719595254227607575),(917,3136225748696628109331),(918,77380144655277889911382176),(930,1139540463197888700),(935,210014103412795),(954,11584848046354197815322),(956,864794495098929322),(963,3121509),(964,29622077164319030540410921),(965,27808430049859721188638745),(966,3547457),(967,227055728476210),(973,12544222866021097578525),(977,3416427),(979,233103042428978),(980,231453774987314),(981,869297544769216676),(983,3252501),(985,1966192),(987,3449113),(988,3547417),(990,3219739),(995,45084339068953),(996,235302065684530),(998,3219749),(1001,3186983),(1003,3252519),(1004,1819479540909793314),(1007,3449129),(1009,3186987),(1010,1711436585461260333),(1019,3416373),(1020,3449141),(1021,267415602438437107638873694244),(1022,53881573171225),(1023,3547445),(1026,3449143),(1028,22951927833),(1030,3383611),(1031,3416379),(1033,3547451),(1034,3219773),(1035,115465181766875633651769426),(1036,436899746759057467),(1038,196269000269892),(1039,50031738822681),(1040,23690100758),(1042,3383643),(1043,3514715),(1045,3219781),(1047,22951903251),(1048,3252551),(1052,3449161),(1053,3481929),(1054,3514697),(1055,918840439003775129),(1060,3416411),(1062,122609372487854),(1066,508960090314416201),(1067,3449173),(1068,25636487233),(1069,210474592166844187422956601364),(1071,129758144356522),(1075,229254751731762),(1077,1603350194001715241),(1088,34156139337732942207516704),(1089,3514721),(1090,563010433809350718),(1092,3416421),(1093,3449189),(1094,3129403),(1097,3383659),(1099,3481963),(1101,977384485380456601),(1102,1396151622773940246),(1107,62129789829200),(1109,45083936497689),(1110,1711436585461522509),(1115,1387144423317872681),(1117,10441091348295003054098),(1118,918838790139060378),(1121,11363757331797856657449),(1126,3383361),(1127,9298240007917838893258),(1133,9445818464107142906029),(1138,1711436583582261277),(1142,11437846119086717026326),(1143,4612172441275964235818),(1144,8855509141296394911912),(1145,1603343596932210761),(1146,1044962120431878255),(1148,869297544567799967),(1149,210014305083454),(1150,12101501004952929599496),(1151,27918213227),(1153,72846340749790159054356616),(1155,68723839246356),(1156,77380144655278988214927513),(1158,25636511791),(1159,7382720534),(1160,13825851550),(1163,11585118262331840045098),(1164,563003835665784909),(1165,195720318378052),(1170,25637159098),(1172,8892389116447317893286),(1173,8892402623947866644649),(1174,76171182144862936817533125),(1176,103366643802266),(1177,12986944717192318984224),(1178,3652793136153727483908),(1179,170428664864793),(1182,8892402629444485013660),(1183,1474612),(1184,6936791016167085154457),(1186,8892344063958369771673),(1188,6577340475),(1189,7584178244),(1190,170428262187030),(1194,1896074272699867186),(1198,131945355190313),(1200,1720568578212331599),(1203,25692699261632521009700884),(1204,563010433809391707),(1205,1603340845535633449),(1212,210014304739375),(1213,563009331613106212),(1215,508965586127536169),(1216,1711436585461620827),(1219,15237857384424547246162),(1226,118761551470749),(1232,6107414550),(1234,508966138702069819),(1237,8301940162808614428822),(1238,77380144857965714686615757),(1239,130306423758996),(1242,6107480126),(1243,68726725247035),(1246,3440699),(1247,3615976216347537866802),(1249,9445746390018148540569),(1250,72846082535912671599263897),(1254,9445872503451561664681),(1264,1085491219281576092),(1265,105563922063512),(1270,195726291075108),(1271,13624737991),(1275,123709353795737),(1289,1878102211830980715),(1290,227054654545955),(1295,1711436585461358645),(1296,25636487227),(1297,869299194237984922),(1298,139104127639708),(1299,3383607),(1300,138554573168797),(1302,25569402987),(1305,1535778056575819802),(1307,71637525696214962529476771),(1308,1071985916615409820),(1309,3383327),(1311,846776247090618516),(1312,918840439003709588),(1313,382840057213919257),(1315,1396149973103820825),(1316,3481957),(1317,8892344059559786389657),(1320,1531305793096949842),(1322,1013427027301310612),(1323,1630365194897940522),(1324,1071985917487964323),(1326,596759038729724008855957414057),(1327,1523770),(1329,139104396075233),(1331,12765583798204147130397),(1332,495430047629721638),(1336,1711436584387829820),(1337,3383679),(1338,3416405),(1339,3481969),(1344,11476992165),(1346,77380144655277889508679840),(1347,3416445),(1350,72846488539946319787458718),(1351,596756921522908011636685324451),(1352,72846488539946320928448670),(1353,1139515171880214682),(1355,3383358),(1356,25636511823),(1357,27716632655),(1359,122608432963758),(1360,3959881753),(1362,139104396091548),(1363,25636249679),(1364,15704498285),(1365,113262516822174),(1370,37782326334113491792052260),(1371,2924606),(1372,140754468479157),(1373,8892393616748611903657),(1377,62127910543433),(1378,208915598680141),(1379,5),(1380,3383639),(1382,3449175),(1385,3129409),(1386,3137917),(1387,1711436583582212125),(1390,1139516820946329748),(1392,1558296054712672282),(1393,16980517057),(1395,14228742341),(1399,8892344072205176938656),(1400,1711436584052072501),(1401,208915598762076),(1402,508967238280683561),(1403,15200369347456217153556),(1408,1013423178809458849),(1410,16980082797),(1411,1711436585126076501),(1412,139104396083425),(1415,180324806451208),(1416,1603340847549096009),(1417,959370086870974617),(1418,13577312604388260913200),(1419,13577312605488510935113),(1420,25636511851),(1422,486442641329111076),(1423,210563725279268),(1424,25636118587),(1426,195720250826797),(1427,60480388087844),(1428,508966138702217252),(1430,186923151433748),(1432,1603340848153141321),(1434,1585329197751697481),(1435,186923151433796),(1436,22951903257),(1438,13577312605488510672937),(1439,1139541013624791229),(1441,50583239565337),(1444,242661940067096226279310377001),(1446,972894630655008921),(1447,1878069771338784859),(1451,1387144423384981540),(1452,57496047646921996804421348686383169540),(1453,3121505),(1454,563003285909766176),(1455,3121262),(1456,68726859595868),(1457,77380144857966264375058601),(1460,1724940787072729168),(1464,3959881750),(1466,15385354707098933878834),(1468,62129588412489),(1470,195719647174733),(1471,1657393389933281360),(1475,563012083211010128),(1477,3121217),(1478,68726725247041),(1479,11363464596172608577555),(1481,188021387845654),(1482,53881573261362),(1486,7084401006900703273116),(1487,12986944727637813682245),(1491,869297544567750809),(1492,229253677752355),(1493,508967238280806459),(1494,3129375),(1496,131957302050973),(1497,172627352576026),(1498,107606351922296704683540516),(1499,4612194985665668546608),(1500,1085498367852257482),(1501,72846562326919315621159088),(1503,208915598319661),(1504,563012083210747952),(1507,1058450378654703779),(1508,8560118009301033877541),(1514,1711436585126076507),(1516,62129789829168),(1520,1736788),(1522,22951804953),(1528,139104060276917),(1529,1396146674166276143),(1531,3121495),(1532,508967238280945737),(1533,9445818464106941358256),(1534,4612068861783069597721),(1537,22951977030),(1538,13577366650332568428592),(1542,1711436584387518493),(1543,193528073035808),(1544,8744810636617775857818),(1547,132507057873052),(1552,170428463489049),(1559,140754468479163),(1561,96717644530288698296016921),(1562,231452701007907),(1563,1071985916682657955),(1567,1396149973305196582),(1568,22951976982),(1569,486442641329258546),(1570,93090424349583742737989661),(1571,2767335909264548052996),(1578,1531277205324841037),(1586,15532644931812305838116),(1587,11363577187812761837597),(1592,3407934),(1597,3578961118364319522841),(1602,1585320401255899209),(1611,210014305083451),(1612,1080994218401947820),(1613,1585329197751541789),(1614,58487999436071791800262698384448749572),(1617,1603340846676647972),(1626,188023938105423),(1629,139101912670389),(1634,138554371817629),(1635,959370087072440473),(1639,1585320400450560032),(1641,22951403539),(1644,209463542431794),(1647,13893099706),(1649,208915598368813),(1653,1396149972701093913),(1657,1139543212849717450),(1659,98966449619093),(1660,130857723322443),(1661,193520556679200),(1663,170428664791065),(1664,130305551278274),(1667,1558295504352813082),(1675,1396151622371262502),(1678,71939609532131683140452521),(1680,25637543998),(1681,139103993340097),(1683,11806208975238511067165),(1684,869299194237984938),(1685,1139516821349032106),(1687,22951903263),(1693,1531292599292960836),(1696,188021991923785),(1699,1787954343518199842),(1702,11806208975238511042597),(1703,792374714829109685930913316909),(1705,1531292598890307604),(1706,1711436583985127484),(1707,1531274456545771587),(1708,1139513522209980564),(1709,229254751756307),(1713,139104395993269),(1718,25569173526),(1719,188022192857113),(1721,208915598417965),(1722,106115020071065),(1724,1387139475112747028),(1729,1585320400853147677),(1730,1585329197751640141),(1731,1396151622773940262),(1735,15532464787827211018276),(1736,140754468823221),(1738,3137883),(1741,9445746397714729656473),(1743,1067465274222354596),(1744,112162871140533),(1746,1062978718233223331),(1748,1139515171880214698),(1752,118761551470745),(1753,7969822190145497145480),(1754,27716886607),(1755,53882177175602),(1756,3615931167705135464473),(1758,1711436585126027349),(1760,77379554359467530467483801),(1761,195721459228708),(1766,99141657449598617896943640),(1768,562996687028002841),(1769,72846082535912671397879968),(1770,1711436583582310429),(1773,140754468872427),(1774,70124486750212318741995656),(1779,25636118559),(1782,959372836119945369),(1784,195720317820963),(1786,1396146674367512598),(1788,1071986469458370723),(1789,139104060137653),(1791,563012082002993225),(1793,170428664815654),(1794,1711436585125765173),(1797,810737553594581141),(1798,4698128406),(1800,1585335794821455952),(1801,170428262187046),(1806,70124745022643199228035208),(1812,4612172461069388365874),(1813,4612172461069723934770),(1818,68726725025851),(1822,495449840583925810),(1823,70126220762172394527023240),(1824,13356212885382383886434),(1826,864788446912536744),(1830,170428262039574),(1831,27918188603),(1834,72846562344937564031951017),(1840,8707921659766498492578),(1841,1013427027838517396),(1843,1139541563380416668),(1844,68726657818669),(1846,103915929772194),(1847,1085494517682479270),(1849,170428664717347),(1850,139104395993275),(1852,72846082585455016682102953),(1853,139101912670395),(1854,112163139592379),(1857,102761830983068566870712357),(1859,140754468872373),(1860,846777897163497635),(1861,1139539911093215405),(1862,3440702),(1864,112163139592373),(1865,14094897792715420344381),(1866,13135613073079688339529),(1870,9445818463005819003055),(1872,235851754373152),(1880,1135019818724311220),(1882,105565935427742),(1887,954852741670437013),(1889,139104060276923),(1894,2974053),(1903,77380144857966262831407275),(1907,139104060276929),(1909,959372836052836505),(1913,129758144225455),(1915,117111478722713),(1920,1711499815500619836),(1922,10182981076687983411221),(1927,1058448727910678691),(1933,9335110950575706284185),(1934,129758144315567),(1935,8301940156211544694937),(1947,139103993036956),(1948,8892344072204908503199),(1953,486442641530585138),(1977,58337681405931763935813792),(1978,7969853728537095381128),(1981,8892344068356080902325),(1989,239462111712264469002336358348481760792121526676840466)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2473765 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15942ea80230acd 0x8c6c7423d8b1e 0xbdc17c82f3017a 0x1d344698857047a) (w 0x193c0fb82e505ce 0x1c5c06085e10d1e 0xc52f81f1023a 0xe34083510636)) (q (w 0x2b1c02e8c8504dd 0x34a2060c53f0b1e 0x10ac042411d846a 0x2c2418d408585aa) (w 0x7de001868106a2 0x244211ec32d08fd 0x4e41bb42418e5a 0x14cc261860c85e7))) (q (q (w 0x4e426284ce85f3 0xd460cf86d28637 0x2b8452f811b06f1 0x151c5638849065e) (w 0xd7607984ce865f 0x172c08f8a330ac1 0xd86099844e823f 0xb21b2c75f0c21)) (q (w 0xb540418531151a 0x1634393402d8c9a 0x3a7442683288107 0xea4552853919be) (w 0xca63b383bb077a 0x12f41c1c4c30b69 0xed625e86768713 0x297c5f0813304d9)))) (q (q (q (w 0xdf417e838b0756 0x39f452f43ab8792 0xf161e583db083a 0xda21dec3bd0965) (w 0xa046e043699a5e 0x36f45f043d7859e 0x297c09682f304da 0x1c0d38a8700ae)) (q (w 0x4b649f832d08fe 0x192097c12f099d 0x1d7c1b2834d09da 0x30c209844e84db) (w 0x30e09982a502c6 0xf5c35a84ed06c9 0x3dcc35c41638ebe 0x182c30481fb0a6a))) (q (q (w 0x36cc7ba81830c8e 0x1140d385931356 0x22245438510865b 0x145c27784a4869b) (w 0xabc16786eb0d72 0xf2c61b80290466 0x22343a686bb14be 0xd3445188d10e92)) (q (w 0xc9c7158be10b1a 0x24fc17087b30d02 0xa63588595008a 0xc6441884710b05) (w 0x2eb43a6890d012a 0x1c4c43088d11532 0xbec4168bb486cb 0x2c1c5628c0d0056))))) (q (q (q (q (w 0x22245438bbf0e6e 0x2b1c340802906ca 0x1ecc2ca8481127e 0x20b422b86288053) (w 0x30342a7802b05f6 0x219c5df8737158a 0xd967158889150e 0x163c26c86470051)) (q (w 0x138c1048be08053 0x1d342f08319144a 0x107643088d11632 0x27a214c1a10185) (w 0x1b9c0f4851d0d86 0x34bc15780e90dd6 0x2b3453b8ddd09c6 0x252446988d50c8e))) (q (q (w 0x2b1c2a2888d09b2 0x1ecc0618a5f0b1e 0x219a215c1a1008a 0x1224018884916b2) (w 0x2b1c2a385bf083a 0x10ac2c7848105c2 0x2cfc355820917c2 0x24fc3408327144a)) (q (w 0x1c04480290f66 0x107643388fe8053 0x40c119442b85c2 0x61c03282cf04fe) (w 0x10ac022854517c2 0xa42f08bb10caa 0x24fc0448007064e 0x58c35840298f66)))) (q (q (q (w 0xcb426c4103834e 0xa42c981031a46 0xa60448007064e 0x14fc3d9821d0b1d) (w 0x133414741638b2a 0x129c53988cf175a 0x1aec36186c10c2a 0x2d847148671117e)) (q (w 0x196c2ca87b30e6a 0x2b242de421d8a9a 0xf8c4d0428f94e6 0x243c36186c1013e) (w 0x41c312432d8036 0x1cdc00c82fb065a 0xa3c44388bf177e 0x2b1c10e85cd0b9e))) (q (q (w 0x41e2ca82e10f66 0x2c543f686c30579 0x11440da801b17f2 0xbec1ce862b1946) (w 0x22845df87350e6e 0x163a147c887117e 0x2bc2b88589166a 0x1fe43d9839b060a)) (q (w 0x1cd44648883118a 0x62196c6810b2a 0x2b1c047804d016a 0x18941828617016b) (w 0x1cdc462888b0ff2 0x23c5638019073a 0x23242928ea08877 0x2efc19681af0bbe)))))) (q (q (q (q (q (w 0x1144223843b00aa 0x1a0422283d10ca2 0x165429f87b301ea 0x1baa196c08f10e6) (w 0xa2c00d88a30a42 0x18ac1cd839d1112 0x2b1c340832d12f6 0x1fac04f85950a7e)) (q (w 0xcb63d98a99011e 0x10ee389882f03d1 0x1ea42a785510099 0x74439b88c50876) (w 0x243404f832d05f6 0x29cc5648bad1532 0x16543588107051e 0xb843d98ac70d02))) (q (q (w 0x76400d428f8a7e 0x289405b8141069e 0xf44621865503d2 0x9b42c4808b17c2) (w 0x163c0d3875f07ae 0x1a0404485250a42 0x24fc17087b3158e 0x9b600380290a7e)) (q (w 0xcb62c788210be9 0x3a40a081af1a46 0x1c4c32a81e9144a 0x3d404f8ac707e6) (w 0x1bac0ec828a8877 0x292453b88d30c4a 0xc1222bc7a70f52 0xa2c13380551e0a)))) (q (q (q (w 0x29cc3ff88a30dd6 0x189444388911112 0x153c2a880b903a2 0x9b421d84570a8a) (w 0x23c04f87ad0fd6 0x1ecc56380f50d02 0x24fc014828f05c2 0x1c1f980890416)) (q (w 0x370459f85e088af 0xabc143875f14ae 0x29dc58b86e70b1e 0x243446888d50f46) (w 0x2a62143c6810d86 0x11ae28d86c116d2 0x18941828cd303d1 0x1bac15e81b104ce))) (q (q (w 0x1f543e9826d0fd6 0x29dc1928df103f2 0x222c3fc8805159a 0x2eb407588d311aa) (w 0xa1c235845707c6 0xb843d98ac70d02 0x24fc014828f0a7e 0x1c1f980890416)) (q (w 0x3ac074804c8053 0x244412982048363 0x2a1c284862a83f3 0x81646988d11116) (w 0x8ca11ec23d127d 0x1143268ddd04fe 0x2a943ae83bc84a7 0x220c607426d85aa))))) (q (q (q (q (w 0x190436988d70e1e 0xf2c2c784d90e9a 0x109c20f81890336 0x22411e802905aa) (w 0x24ca147c327000e 0xc6448485810312 0x29cc441874d0796 0x231445f88c9159a)) (q (w 0x1a04147837d0e6e 0x163c13685950a7e 0x8f401482d504a6 0xa3e19380070112) (w 0x2e7c59285d90385 0x29cc44185810bc2 0xf8c352888b159a 0x22fc464831907c2))) (q (q (w 0x1cdc1e483c5118a 0x3d41f9837d0832 0x9b42ca8ac70d02 0x94c2c7853f08a2) (w 0x8f4014893f05aa 0xa3c19380070112 0x305c32a834c851f 0xf2c3a683ab11a2)) (q (w 0x38442fa81890916 0xc9634083270906 0x178466781c1011d 0x6460b840f0152) (w 0xeac07580e9004e 0x38341cd839d11a6 0xf2c1e4874d136a 0x1a0407a83f30916)))) (q (q (q (w 0xc942238451158e 0x16542c782e1051e 0xc9c16a82530a7e 0xa4044826d127e) (w 0x18920e0c007047a 0x222c01385510a52 0x19542ba8e690f52 0x68416d8c170bc2)) (q (w 0x2b1c34081c10312 0x111c228826d0b2a 0xb54129858f0a7e 0x8f4014893f05c2) (w 0x62619380070112 0x27c0e0c46f0b01 0x1d3414b801b0632 0x29cc51d8bbf181a))) (q (q (w 0x21f443d8acd150e 0x1654563818910fe 0x163c29f845104da 0xa449f82d504a6) (w 0xc9c0038089047a 0x2bbc5a680648313 0x1d9c0d3858907ae 0x94c22283d10312)) (q (w 0x8f4014800705aa 0x88a0c4c3270112 0x3441f885710546 0x1adc73e81850de2) (w 0x2bbc301861100ca 0xa3e0d387670b12 0x2aac11580131cd9 0x61429986f90226))))))) (q (q (q (q (q (q (w 0x2bbc37d861100ca 0x1d9c1eb8a4b034e 0x1362009c2d5138a 0x44e2fb870f0c82) (w 0x13a42b0885704c5 0x297c08984cf0b92 0x33141d3815b0676 0xdf41e58595158e)) (q (w 0xa3c5f080130116 0x292c4e2876707ae 0x62416a825304da 0x224014893f05c2) (w 0x44e11e8327000e 0xcc4df85c905f1 0x44c60b83c70caa 0xa3c5f080130116))) (q (q (w 0x69c52589c507ae 0xc9c16a82530ece 0x9b42ca893f05c2 0x1c044823d0052) (w 0x23f404f40138312 0x2e401e83e107c6 0xbec0e882330792 0x153c2a886290396)) (q (w 0x19043d4888b1072 0x2b1c19384d90aea 0x22e2c7853f05c2 0x44e1f083e30385) (w 0x2efc5628c0d0e96 0x29cc44188c70762 0x221c4478a491116 0x3d41f985e11236)))) (q (q (q (w 0x165449f8ac70d02 0x9b4009858f0312 0x1c044823d0052 0x297c5a780c28313) (w 0x1d341be838b11a2 0x305c0d083c50792 0xb5434081890d4a 0x163c2ca893f064e)) (q (w 0x8f4014826d0026 0x82009c0070112 0x188c315861704d2 0x1440fd8f728053) (w 0x60c0c0867b00ca 0x103403240519b66 0x68633b80ef0313 0xb600880810059))) (q (q (w 0xed2040c1890ced 0x24340d741898daa 0x70e5398db51476 0x1fb403682bd1809) (w 0x1f9428f801b081e 0x70c45f887b1142 0x326c5ad8c0c80db 0x1a6c2eb88808387)) (q (w 0x27c3f9801b0516 0x28ec3f2890d00be 0x21ec5438a731b6a 0x149403685f510fa) (w 0x2b1c07a820b0386 0x6ba036c7b30a7e 0x24345d687490d82 0x2eb40ce87488387))))) (q (q (q (q (w 0x1b0c0ce422b921a 0x244473e8134833b 0x12f4209840d0066 0x98e2958df90cee) (w 0xfcc044806d0b1d 0x165449f823d000e 0x16545c387b280db 0xf440578a5484db)) (q (w 0x9941f48305088a 0x1fcc15e80550736 0x29dc02f808f0dce 0xf841f1888b0ff2) (w 0x1cd444288c5118e 0x9b428d85210d2a 0x224105800707e6 0x24fc1708ac7047a))) (q (q (w 0x1b42ca853f0f66 0x16545af87e480ab 0xa2c1f184d484cb 0x22fc539890d0e96) (w 0x1012136c737176e 0x2b3432884831806 0xe743a488d3040a 0x2b1c28d826504da)) (q (w 0x165434a85ed0a7e 0x82c1f98695114e 0x16543d9893f0112 0x15602a800700da) (w 0x98c52f83db11dd 0x1a5433c8235020e 0x4ac26c85950f66 0x4c00380550d76)))) (q (q (q (w 0x12f40194055927e 0x41e4468a5e80db 0xd8c1b48237081d 0x34bc6a085f5190a) (w 0x1d1c1be8c9b0a9a 0xb8456380f507e6 0xf6c29f8525127e 0x234440788d3159a)) (q (w 0x1ecc44688d71106 0x8de0fb89a4840b 0x297c11e8205000d 0x17b402a80130c0e) (w 0x297c32d823684cb 0x113c37785b4846f 0x8dc2f0840d0cee 0x181c13287470776))) (q (q (w 0x4c00385ed0a4a 0x8de02a853f0f66 0x113c2da817f03f1 0x5fe0c4840d1cc2) (w 0x4c003875f0e7d 0x15602a82370b1e 0x1d144e185350775 0x4c39f41f98ebe)) (q (w 0x15140c38be0846f 0x178432a841c84cb 0x3cdc136c93f05c2 0x18402287b303f6) (w 0x9940038647046e 0x8f402a808909b2 0x8de00980071dce 0x2d7439c8ad50385)))))) (q (q (q (q (q (w 0xdec2b2879b05fa 0xfcc5f085450ba6 0x24fc11e80f5000e 0x163c11b85950f66) (w 0x133c08b89108387 0x41a08bc5c30312 0x22fc35d8a7304c6 0x45c39a821d16c2)) (q (w 0x1a54323847d02f2 0x163c0e1858d09b2 0xb840098007064e 0x22402a8045127e) (w 0x8dc2ca87b3047a 0x297c10e8262820f 0x1aec53984d9111a 0x1c39a8b61117e))) (q (q (w 0x165449f82e10026 0x16543d98695046e 0x30c52f4117846e 0x2f8446885c9111a) (w 0x3dcc0328209025a 0x136434a864703f6 0x45c6cd86090a6a 0x26ac6d981810306)) (q (w 0xc9c08381a70b26 0x22402a8045000e 0x8dc2ca87b3047a 0x1ecc2a2826c8187) (w 0x1444d541078186 0x8243238045034e 0xd9446840518b1a 0x2f84028858f0e92)))) (q (q (q (w 0x4ac26c8655020e 0x1c19380c303ee 0xb84563823d0112 0x165402a8481127e) (w 0x15c7274051846e 0x30e1f3836e80ab 0x41e56287870a31 0x19da08bc1d90c49)) (q (w 0x19bc49f412d8826 0x170c5d681cc82f3 0xca0c1c8d30b1e 0x19040c18a4b020a) (w 0x3d41f987a909b2 0xb84028854d05aa 0x1c044823d127e 0x19520e1c17914be))) (q (q (w 0x292c1b6803310be 0x22400383270a06 0x7360288013047a 0x3034380869f1939) (w 0x235c5438b4f1106 0x2b3469785bd11a2 0x170c2a68ac70306 0x297c0e181cd0b1e)) (q (w 0x8f407a83f302f2 0x19520bcc007127e 0x297a0c1c59509c2 0x7cc0f886bb1c7a) (w 0x60c2a6893f05c2 0x4c02881790b2a 0x5e626c80070112 0x1d9c75882f90065))))) (q (q (q (q (w 0x23441e58d208307 0x60c73e8a5f00ae 0x292c1948595127e 0x8f428181a702f2) (w 0x1c02883270112 0x70c5b184d88387 0x14404480130ece 0xdec69d41c3800e)) (q (w 0x7c652e8676839b 0x195430081fb89b2 0x1440098089000e 0x9b601684d884cb) (w 0x8f4044800704ca 0x1d32132c0510026 0x7ec00341138226 0x7ee02880130112))) (q (q (w 0xe6c1ce88830a19 0x3ac3a683c911ae 0x2eb40ba428f8632 0xd340e888d10152) (w 0xa3c2c0846f0c4a 0x174445808b08a2 0x1ea42a8853f159a 0xb842c78ac70aea)) (q (w 0x7cc38585950a2e 0xb5449f83f30c82 0x7ec2f084d903ee 0x8f407a8089000e) (w 0x9940e180510026 0x6140be85b88117 0x30a0bac19b1212 0x15439b8a5f06fa)))) (q (q (q (w 0x129c0ba875d0b2a 0x234454387a30cce 0x7dc26c86d30e92 0xb5449f823d0bc2) (w 0x5e4044800700a2 0x15604586bb04ca 0x22c02a86cb09b1 0x4c11e826d00a2)) (q (w 0x1e044800700a2 0x4cc096893d01e5 0xcc17989108027 0x1461d181890a56) (w 0x11fa02ac20d1445 0x1ec66385fd0666 0x103433e4089864e 0x30e74480788117))) (q (q (w 0x131a0bac6010cf1 0x5c49e8a5900c2 0x25340fa81b082f3 0x234c30a8805187e) (w 0x5f61ed888d1292 0x29640ab850b0c19 0x2cc20abc533127a 0x14fc5f083d1103a)) (q (w 0x7920cdc1f70bc2 0xe8c18a8311067a 0x79625e85b48387 0x16e2f1805b10e9) (w 0x1eca0f9c45b0e05 0x1eca0fdcae316f2 0x61c29f423d8856 0xee46f641fb83f6)))))))) (q (q (q (q (q (q (q (w 0x2dc4041820484cb 0xea43078a5f046e 0x181479b8a250832 0x2b8c03081fb0bc2) (w 0xea40bf408384ca 0x18c0308f37144a 0x7ee5bc85e080c3 0x20c0c3853f00c2)) (q (w 0x297a030cae30f66 0x139c2da408386a6 0x8162b985770bf2 0x8de0d3858915dd) (w 0x1c1dc80890e8d 0x9b618485ea8113 0x2b2147c3af198d 0x15dc22e831303be))) (q (q (w 0xdf465d8bb30236 0x23444078a5f198e 0x9b406985eb15a6 0xa8e1938331051e) (w 0x2ac22742db81ba 0xb6c1e682a31342 0x15dc25485eb14be 0xcc40698ef7051e)) (q (w 0x12e403c40ab864e 0xa8e2f48742851f 0x15ca16dc45f0db1 0xf3c4d042fb89ee) (w 0x15dc222891a85fb 0x8ec13782ee860b 0x2ecc1b1805d036e 0xb6c1be8d170a7e)))) (q (q (q (w 0x1d1c32b8a5f099a 0x2b1c0558dfb17e2 0x14b423f80d307aa 0x203c4698acd100a) (w 0x17842f58ad311a2 0x65c0f3889a80bb 0x36c42bb8d01002e 0x72c4f6419781a6)) (q (w 0x65c2c68b130ae2 0x1743578aa50e7a 0x11fc06981f71d0e 0x2b4c469888b0a5a) (w 0x93a02ecd630bd6 0x12ac52f819105ba 0x2b1c1be83af07f6 0x17a43a1858f07aa))) (q (q (w 0x129c0fb86550156 0x1e8c46c878d01ae 0x17ac1ea88fb11a2 0x17409587b30bc2) (w 0x79e27c847e832f 0x2014566819713ee 0x1743d988fb11a6 0x1762f085eb07aa)) (q (w 0xdf40c788cd1035 0x11fc6fd874714be 0x163c35185eb0156 0x59a0c7c05d14c6) (w 0x6dc0c8825f0182 0x2ecc1b183fb07f2 0x203c441878d063a 0x23640748805159a))))) (q (q (q (q (w 0x2dc446988d111ae 0x297c16d837d1642 0x37ec5f887470cae 0x193c0c780d30b1e) (w 0x17ac0558a630d46 0x3642055c05d0cb6 0x2ac02e80c18bd2 0x17e425485b48157)) (q (w 0x39c4d085730aee 0x2684206833482cf 0x3cdc1d78cbb01ce 0x2ac327816701aa) (w 0x59e23f805d1b22 0xc5418881df06a9 0x5220c7cf3701aa 0xb640c783bf0782))) (q (q (w 0x17405581670b0a 0x19202ec0ab13ee 0x12fc1c140ab8a26 0xcd417f856e82cf) (w 0xa8c5528746831f 0x113c03a84ce8323 0x63e0c7857280eb 0x24fa0cbc0750aed)) (q (w 0x1742f5847f0dca 0x8146d280c6849f 0x12a433e40c7881a 0x150427e81b0840b) (w 0x2014445853f08d6 0x23ec46a8a7711a6 0x23440fb86190f66 0x23ec4698805063e)))) (q (q (q (w 0x97e17087b30bc2 0xa54180814b07f5 0x18543fc878d01d2 0x36dc46988d903da) (w 0xdf473d80c70e9a 0x155c2308f37144a 0x24fc1708ac701ea 0x1c1ef8589092a)) (q (w 0x166a063c5eb00ba 0xdfc17085d1015e 0x97c063893f14be 0x17ac127864f000e) (w 0x106a063c05d127e 0xb1412741ed94e6 0xafc76140c7818e 0x6dc094425f830e))) (q (q (w 0x2b1c4bf8a57051a 0x23ec46886190f46 0x201444e80e90bc2 0x4ac47d8a6911a6) (w 0x193c2f580070bc2 0x17449f82e10f66 0x399c0f687f484df 0x5241bf8273031a)) (q (w 0x2bc0688a5f1e6e 0x93c2c485d104be 0x17449f85eb018e 0x68c30841ed84de) (w 0x31c0f6875b0a76 0x113a063c24f0b12 0x56c0d1c5770952 0xb8c0bd415b82c2)))))) (q (q (q (q (q (w 0x17ac49f8a5f0caa 0x17845bc858e82c3 0x17a41ef853f0f66 0x17421a417b818e) (w 0x220c2e082c083db 0x235446b881914ee 0xf3c5908525136a 0x14fc3d98a5f0b1e)) (q (w 0x5040ad8ac70bd6 0x1d0c39f8681144a 0x5ec06385e903da 0x15bc06884f682f7) (w 0x7b609980750aee 0x93e32081fd0c75 0x5ec0f68aa50199 0x24fc32a83fd018e))) (q (q (w 0x1bb2066c05d0bd6 0x113c009c0130272 0x17410f41ed881a 0x12a409d84d8843f) (w 0xecc10f80af0aee 0x334351874706fa 0x46c0cb40cd82f6 0x203c552863501a2)) (q (w 0xf3c59088d105de 0x17ac49f8a5f06fe 0x31c02e818f09ee 0x9da09dc0cd02f6) (w 0x42c51c86f50466 0x15dc2b784f70212 0x2e74139827d040a 0x1a8c3a3815b0786)))) (q (q (q (w 0x5ec063805d1bb6 0x582084c13b019a 0x42e066810900ba 0x36dc4688b7502e9) (w 0xb8c1bf83cf1642 0x1a8c2f5893f14be 0x3340bd805d0216 0x33ec02d40cd8212)) (q (w 0x193c3a6405b8be2 0x42e25483348213 0x1a8c3a381ed1cf5 0xdda09dc3df0bd2) (w 0x4920adc1910266 0x61c2bb8cf71c16 0x56c73d83b308be 0x642092c13b00ba))) (q (q (w 0x61c2b98e7b01a2 0xe4402d415b8b1a 0x4941e58c3301b6 0x56c23f83370326) (w 0x17ac56385570e62 0x31c2c7805d127e 0x23643c688d71106 0x36e0ac85ea80b7)) (q (w 0x24fc084805b0a9a 0x16e066865500ba 0x16343828df9080d 0x14b40ac847f0c02) (w 0x4ec2f4854d0d46 0x17ac066805b07be 0x16e063805d127e 0x632092c41303e5))))) (q (q (q (q (w 0x297c1bf8573015e 0x163402e893f0bd6 0x31ec469847f0ff2 0x31c2c780cd1642) (w 0x16c52f837f079e 0x16e02e893f0bd6 0x4a202ec6971621 0x36460840c78c2a)) (q (w 0xf444a540cd9d7e 0x4ee02d85e10f66 0x328a072c0e508fd 0x1b220adc6810396) (w 0x95c09a407380e6 0xd7409982a4826b 0x10342098e7b00ca 0x289404041618b6a))) (q (q (w 0x10c14986ea8103 0x4e4267417b8436 0x1b5c36a81879222 0x6343828160831b) (w 0x1a641c986e882c3 0x2442046c08d0526 0x1b540c6818f898a 0x4cc086418d8dae)) (q (w 0x20426284c30766 0x4360c6870502c2 0x2bc3a3815b0629 0x234c44588570ace) (w 0x56e2a283af0e9a 0x334c0b0c0a507d1 0x2b3461a85670822 0x100c236888b10ae)))) (q (q (q (w 0x4343a689b511a6 0x1514563815b127e 0x2eac3e3819c82b7 0x250429087cd08fe) (w 0xbc40e5802103b6 0x39320c6c20b0282 0x2540d887d70926 0x29cc5138de712f2)) (q (w 0x64630a861714be 0x6344a083311a99 0x221c40d8ca30396 0x195c62186170322) (w 0x15145618a5f0bd6 0x185c0be418d8416 0x2b0c32b826d1886 0x63452f85fd0a8a))) (q (q (w 0x56c3a38f370d02 0x14fc3d98be10ca2 0x46c1b3417d80b6 0x131446885b9101e) (w 0x8d435d89110e9e 0x103404580811e3a 0x32ec1e083bf0312 0x36440be837d0e7a)) (q (w 0x19440ad8a5f0bd6 0x16c29f87b317c2 0x2cdc02983e88103 0x221c4298835014a) (w 0x1c52181910e56 0xdfc2a28ac3158e 0x185430b8a5f127e 0xb8c2a2885b017a))))))) (q (q (q (q (q (q (w 0x297c2f5893f06fe 0x16c29f8be102b6 0x1514621863d00a7 0x56c52f893f05c6) (w 0x22e02d853f17c2 0x14c05e8283137d 0x2b1c2f6873110b6 0x24fc1bf82e30a8a)) (q (w 0x2f840ad8a5f0bd6 0x1a5c34c805b0a7e 0x24fc4ae863d0116 0x19440ad8a5f0102) (w 0x4ec29f87b317c2 0xc9c6a6405380b6 0x72c1038021062e 0x1cf43118ca30c2e))) (q (q (w 0x6fa010c2f10d02 0x2b1c32b8db701d6 0x1d34468880f14be 0x3644010874706fa) (w 0x1e3444589b508da 0x264057841111b2 0x1d3446988570ace 0x297c5f082fd0a8a)) (q (w 0x24fc61a81608043 0x159c20880990042 0x47c236888b10ae 0x1d3417e89b511a6) (w 0x56c52f8ac300a6 0x1ecc2f58ac70276 0x2f8429f85450ca2 0x8632784d900b6)))) (q (q (q (w 0x1b6c23a84590b0d 0x38fc0e2827f018a 0xd0c51f8045061e 0x212c0bd40538c8e) (w 0x356c623857e8103 0x295c23f81bd01ce 0x2b343d487a300a6 0x35c46988d10bfa)) (q (w 0xebc24088fb12fe 0x2f842a285e1158e 0x1ecc09586550c9e 0x37ec010805b0bd6) (w 0x151411e405389b2 0x178432a893f17c2 0x1ea2029c05300b6 0x15143a788d30cae))) (q (q (w 0x2f84095865514be 0x14e029805b0bd6 0x171c683809b0ad1 0x23c3de808108aa) (w 0x20636186c1033a 0x72c18f87150c49 0x11fc0678d5901d6 0xd5c04083d91ade)) (q (w 0x22e0a08545158e 0x35bc19382e908fd 0x1a040a080810116 0x17b41d78dfb1e6e) (w 0x17ac56383570902 0x222c02d8be10a8a 0x234c566880510ae 0x235453b88d11092))))) (q (q (q (q (w 0x1ecc26c810d0212 0x202045c02100a6 0x17ac56384810806 0x215c3d98be10a8a) (w 0x29dc468884911a6 0x20142f583d311aa 0x42404588d3127e 0x842f684d9021a)) (q (w 0x20602d835700a6 0x2cf42fe8f1b03cd 0x1ecc2f58dfb0d02 0x20145668a77075e) (w 0x14c42c88d311aa 0x232045c0810bd6 0x234c42b84110806 0x1ecc5f088d514ee))) (q (q (w 0xf4c2408ac70bd6 0x23646988050bd6 0xb240ac80e9018d 0x2b1c327889d1b0e) (w 0x1c404cc5450bd6 0x234c40287b3011a 0x2f842a288d11752 0x14c01085ed021a)) (q (w 0x22c3a4893f00b6 0x151407240718102 0x1c426c408197c2 0x22e30a81b080e3) (w 0x2361988f1f0611 0x1ea447686170115 0x2f842a288050cae 0x7bc726408b80b6)))) (q (q (q (w 0x185402581b10462 0x1143238e670c2e 0xcc4184808d0f52 0x151452f85eb0cae) (w 0xc9c402805b17c2 0x234c045863d127e 0x1b0436184d9124a 0x1c402980210d76)) (q (w 0x349c0b4408b8f66 0x862063c2b5060e 0x4a415d8b3d0c3e 0x1e4c3e2801d018e) (w 0x6ec30a80e903d2 0x29a43d488ed19fe 0x1f7c1e78ac70cae 0x235453b88d3100a))) (q (q (w 0x297c3a788d90f1a 0x8424085ed0bd6 0x22c02d8be10a8a 0x71a00ec7b300e2) (w 0x12c118823303c6 0x128442f806a8097 0x12c33c867d15ce 0x11451284d90c8e)) (q (w 0xcc4184808d0b26 0xc9c2f5805b000e 0x14c0108071003a 0x133a010ce75003b) (w 0x190421c404b93c6 0x172c091839e80a7 0x8ec33280090b62 0x3c436286c70542)))))) (q (q (q (q (q (w 0x195c52f8ac70106 0x351c3df40098a8a 0xd8c0dc816d047e 0x380c63388b70eea) (w 0x24fc003837f113a 0x204c41380091ac6 0x1c643e488030fea 0x297c2a288670f1e)) (q (w 0x17ac00e80210cae 0x1784327805b17c2 0x2600e8a630caa 0xb9c0118e830c4d) (w 0x861d78740803b 0x1782035c64f0e95 0x8a038c7b31632 0x1bcc6c188670146))) (q (q (w 0x6cc5f0858f0a8a 0x19a448d86250d12 0x222c53b88830f46 0x234c46888d511ae) (w 0x1ecc2f5865500e2 0x178409581f700b6 0x2406040718012 0x30d404c407180e2)) (q (w 0x2f843d988050a8a 0x424469893f00b6 0x1d243d986c300e2 0x5646a782c28117) (w 0x24fc563800705c2 0x360c6c2864f0a8a 0x1ecc004858f0bd6 0x1fe4038805b17c2)))) (q (q (q (w 0x235c44188d3159a 0x1c604588d90f1a 0x2b82045c1d50c49 0x23642485650136) (w 0x22e309868f0115 0x18ea04cc0db127d 0x1aec6d4807f1d6a 0x18fc3358667046a)) (q (w 0xebc598853f188e 0x2b1c038865705d6 0x16c5f084e30146 0x1ea43d1835908d2) (w 0x234c468888b159a 0x16c5f085eb15a6 0x178400480030132 0x16c5f085450caa))) (q (q (w 0x29d4046400389b2 0x10345f8407f8a8e 0xc35186cb19e6 0x355c049408d80e2) (w 0x23426c40938e2e 0x1a8c00984ce811b 0x8a47798a9e8133 0x1c435180130132)) (q (w 0xc35181ed0006 0x356c7c5409980e2 0x2d5c6228d4f1766 0x1fe4407878d02ea) (w 0x234c46888d9046a 0x297c1bf874d001a 0x24fc00382e10132 0x1a8c32d864f011a))))) (q (q (q (q (w 0x2f842f580710006 0x27445d400d80b6 0x151c201856500fe 0x234c402885711a2) (w 0x2bc1938310811b 0xfbc0b28565011a 0x49c08d8a931262 0x215c42488830b5a)) (q (w 0xebc46988d111ae 0x297c2df854715a6 0x17ac2c78be10c9e 0x34004805b05e2) (w 0x180467c85aa811b 0x23440ac80999092 0x24fc56985bf0a8e 0x26e2f5858f17c2))) (q (q (w 0x151c4a4809911a1 0x163c5f085bf1642 0x16c04d808d0bd6 0x1c400186a30012) (w 0x3843124003801a 0x3623482488013 0x32641dd8335135d 0x348c39f87430502)) (q (w 0x16e001875f185e 0x3102038c2ad0005 0x348c001408d81d2 0xfa405b82608133) (w 0x25742498e128137 0x26e04d85668147 0xc3af81030e7d 0x7e46918102816f)))) (q (q (q (w 0x42c2b940c18006 0x7a431140c78ade 0x13c0f9813081b7 0x30dc79b8d2b06ee) (w 0x2e2027c0030752 0xcc69540b98aa2 0x3cdc1b084bd0ce6 0x38600183a90e8e)) (q (w 0x2ed2072c1e5030d 0x3c60eb896b09ae 0x288c74580d909b5 0xc1d48bc70006) (w 0xf2c08e8a568207 0x261a085c8fb0d7a 0x1fa086c5470b7e 0x16fc5d6822b0f7a))) (q (q (w 0xc1d4842880ff 0x48e5128606823f 0x49e00180250689 0x23d2094c2650005) (w 0x13dc063413188d2 0x76418140c781c2 0x4ee0f4801b0162 0x29dc071819d162d)) (q (w 0x8ac46988d5100a 0x2e3c02c83a081c7 0x38c40a81e90276 0x181c79b86810282) (w 0xfcc39883570752 0x163c3d98ac70006 0x86c071405985c2 0x299c06f826103d2))))))))) (q (q (q (q (q (q (q (q (w 0x219c02c8a5f0862 0x1ecc56387f71092 0xe0202cc58f05c2 0x1a040a080e3022e) (w 0xc1d486071e6e 0x37e170858f0f66 0xc0c6bc82690af1 0x17bc07b85a30602)) (q (w 0x10c446b88830bea 0x17406f8a5f111a 0x16438985550aa6 0x1ecc29282e1158e) (w 0x21243fb88890b1e 0xc3af89cc80b3 0x18a40e5808480bb 0x1e9c2008a4903de))) (q (q (w 0xcc21140df8c82 0x2f842a2856281c7 0x3de23f80e705c2 0x16c2a68c2f0105) (w 0x26432a812b01ee 0x174001893f0ebe 0x2f841e88f428107 0x45c2c480b6822f)) (q (w 0xb8404c81f70caa 0x176041805d127e 0x20c02e85930181 0x2b344de8a5e80bb) (w 0x2f8442a84e301c2 0x2182041c58f0f66 0x1c0638c4100b2 0x11fc0738083127e)))) (q (q (q (w 0x9400140598a7e 0x373202cc05d00b2 0x234c13088390f22 0x38452f888d1292) (w 0x20c2a2885501d2 0x2b1c1058be107a2 0x163c3d9853f0a4a 0x11041448a688107)) (q (w 0x1d1a04cc3e10d86 0x2684196816b0876 0xc30b86150362 0xb8404c854d1586) (w 0x14fc2928127127e 0xda205bc7b30b1e 0x219c430887d1936 0x15345618099016e))) (q (q (w 0x14fc292800307e6 0x24fc170858f0f66 0x27a04cc0f5024e 0x3a4222888b01b6) (w 0x11ac2bb88d301d6 0xa1c068888d16e2 0x1d1c79b8a5f0d02 0xeec003809901c2)) (q (w 0x3d40418061024e 0x2b1c3d9800300b2 0x7ec29f805d0b1e 0x1742c787b30a7e) (w 0x297c03f80e080b3 0x218456688d3111a 0x1fe5f0858f0f66 0x7a42d58d950455))))) (q (q (q (q (w 0xea440b4083926a 0x252443788d314be 0xc2df80830f52 0x18da041cac70f66) (w 0x384c3df80a3051a 0x201440780a90faa 0x234430b861503d2 0x22341ed894911a6)) (q (w 0xb8404180e114be 0x11fc007893f000e 0x138c404857b01d2 0xc5f0854500fe) (w 0x164240858f158e 0x13c52f407f80ba 0x268435d83cb07b6 0x2dc452f404f921e))) (q (q (w 0x39c02780e10112 0x128a027c00308fe 0x194283822f0c72 0x1842c68209144a) (w 0x1fc0278349008a 0x191c02e858f0006 0x3c23f404f80b2 0x1bcc11e80e7127e)) (q (w 0xc5f085450f66 0x6dc6fa893e80ff 0x154462380250112 0x11fc0738b3917ca) (w 0x18a2012cac70006 0x19422282cf1792 0x1842c6820906be 0x19a40128349008a)))) (q (q (q (w 0x201456687a3085a 0x2c6446988d11116 0x163c3d980030256 0x195403f86470902) (w 0x16402781f70bc2 0xa012c4d900ba 0x96012804f95c6 0x17f40eb812b164d)) (q (w 0x94027865503ee 0x20c6014059927e 0x16fc42a80310912 0x48a018c54505c2) (w 0x2c23f8031023e 0x16427087b30c1e 0x942fe8ac70006 0xc65f0893f0b1e))) (q (q (w 0xc1d48b050729 0x6bc43f8c9a80bb 0xcb4566838707c6 0x2b0c0d88c411342) (w 0x163c563853f0a4a 0x1407840618a9a 0x222c5668883011a 0x3c2002c8d311ae)) (q (w 0x2184566888910fe 0x8ac41581e9011a 0x1630a8617000a 0x1fe00183a90e8d) (w 0x2b1c03084810009 0x1a0430a86170b1e 0x15341ff805d00fe 0x13843d9860f01c2)))))) (q (q (q (q (q (w 0x1c00183f300b2 0x24fc17080250bfa 0xcba002c0310aae 0xadc22a87a31c82) (w 0x2c6424b894b11a2 0xc00283b90b7e 0x2f842c780250bfa 0x42a018c04f0f66)) (q (w 0x16658f86251d9a 0x102c32280cd0041 0xc3c18a80d91526 0xee402c81cb174e) (w 0x73c23140218006 0x234458f89551ab6 0x35c28e852311a6 0x297c1ed89a5192e))) (q (q (w 0x4ac01880210cae 0x2b1c002804f0f66 0x2f842c780250bfa 0x8632a85e103ee) (w 0x40c42483cb18e1 0x2b7408d833f15c2 0xc5f085bf0386 0x151c086885314a2)) (q (w 0xee45f0858f0b7e 0x38400280030042 0x22ac23f40318042 0x942a286870bfa) (w 0x84001803114be 0x19a2010c00517c2 0x1eac3d1840b023a 0x16458c81cb11a2)))) (q (q (q (w 0xcac52f40318d7a 0xc42f080250bfa 0x178432a8ded08fe 0x13c3d98ab903ee) (w 0x1401080030772 0x17f432b8cea8063 0x234c402802507b6 0xc40ae8a5f111a)) (q (w 0x11fc00280210006 0x1600280210252 0x151401283950bf9 0x2f8449f865503ee) (w 0x8600180051a46 0x1ecc02d854d0141 0x181452f82e3009e 0x8461785fd127e))) (q (q (w 0xc002875f004a 0x8a001c00500e2 0xbe40c740058bba 0xb3403281a5022a) (w 0x14ec5dd89ad11b6 0x863b386cb0c7e 0x82011c65501ed 0xce43c5853f0b92)) (q (w 0xc170859503ae 0xc61d380e2804b 0x6940188bfd14bd 0x1c3c60b83d10a66) (w 0xb543208b631256 0x8c36580250bfa 0x11fc6e885eb0ece 0x1c2ca893f17c2))))) (q (q (q (q (w 0x104c1ae40238006 0x2ee423240258b6a 0x2514252847515ce 0x164c31f86cb008a) (w 0x11140068b94809f 0xb843d38a490c52 0x18fc2a285fd03ae 0x442f5400d8a76)) (q (w 0x34022817302b2 0x194a006c5450b26 0x75c4b3811705ee 0x7dc5f085450b2a) (w 0x46001853f0caa 0xf1473e80df14bd 0xd24525848d0306 0x17243b381a705aa))) (q (q (w 0xb840ac89bf0bd6 0x341e880110bfa 0x151449f85950046 0xc32a81f717c2) (w 0x165c2f5400d800e 0xc2ca855b0c9e 0x13e29d804e8023 0x8c02780110bf9)) (q (w 0x45a008c00d127e 0x16543c48b490e66 0xc29f8be10a8a 0x1a841cd87fa809f) (w 0xfdc034405b83ae 0x185402d801f0d3e 0x16544b3804f0c2e 0xf4429f8be10a8a)))) (q (q (q (w 0x11a4494404f8006 0x20dc18e848503de 0x297c01e80571006 0x1c3c01980ff0a2e) (w 0x12344d68105078a 0x69c16a83491496 0xb8436585950ece 0xf60018641127e)) (q (w 0x18540ec8069003d 0x56414d8857186a 0x193c2f580391d1a 0xb8402785fd007a) (w 0x4429f83d1000e 0x24fc2ca8023001a 0x360018be10a8a 0x460998c170025))) (q (q (w 0x219c5df8ad70039 0x222453a8a870aba 0xe6c0ec86528027 0x177405e8076803b) (w 0x176c48c401f873a 0x3600684d88047 0xe616a834904a5 0x215c31480050ac9)) (q (w 0x1b2c13140059116 0x21f44688112807b 0x2c1bd861d18aa 0x163c2e98ac70a8a) (w 0xe6c00182e10b2a 0x75c170801f156a 0xfcc2ca858f0ba6 0xe4016400b8006))))))) (q (q (q (q (q (q (w 0x163c2e98b42805b 0x11fc01cc0030b2a 0x24fc00585fd005a 0x2e5f0800d09b2) (w 0x174c01c85450399 0x24fc00185950b1e 0x2f8400583d107e6 0x123c2ca400b801a)) (q (w 0x18b4016c0030b1e 0x17ac006859517c2 0x2e003800b0006 0x26a006c19d0dcd) (w 0x1fdc53a801309ba 0x1cd456b88890ab2 0x2b1c54388ad0d2a 0x2c3d98be1127e))) (q (q (w 0x2dfa009c0030b2a 0xe604f819d154e 0x13e5df88ad0035 0x16e1cd81d918c9) (w 0x6c1c0854b00d1 0x2314445885700b6 0x243400f8039009e 0x24fc56382e1175a)) (q (w 0x234400185950d2a 0x2c3d980131146 0x1c1a005c00717c2 0x2442009c53b0c7e) (w 0x1b4c0b98bbb059a 0x16142ad8f39008e 0x9a40e9401f8c7e 0x13e0aa862516fa)))) (q (q (q (w 0xc629981a50061 0x395202ec4ff00e5 0x19043408aa90d96 0x5c414b807280c3) (w 0x29cc2a687491536 0x140433b40699592 0xbd4153886680e3 0x1a0401e8aa880e7)) (q (w 0x1de209867e807b 0x4c385813f1c89 0x1b2c33c863f0a76 0x1c2414c82d680ff) (w 0x10e2041c67911b6 0x20c31f85011dbe 0x2aa436586790cee 0x12c30440898d02))) (q (q (w 0x26616584b68097 0x133c06580370159 0x1a140d0820d1bf2 0x1c1a01bc1250d96) (w 0x8dc73e407180e2 0x7b204dc767091a 0x4423c80a18d4a 0x1ce0e880728147)) (q (w 0x44051806d089d 0x2b6350852680db 0x1ada05bc0030d71 0xc2ca40bd8006) (w 0x31e001859e8183 0x3312065c0030b65 0xc49640cd8006 0x37e001810081a3))))) (q (q (q (q (w 0xfd2070c0031451 0xc0b140e38006 0xe001821c81d7 0x16b2078c1ef1c25) (w 0x3de412822502de 0x565d680150e91 0x30207fcbd500d9 0x1b22080c93f0cde)) (q (w 0x30340568899196a 0x234446482970e92 0x21bc4248827159a 0x153433b84a70b56) (w 0x1a2c01e86cb0b86 0x304563868103ee 0x153407b40ad8dc2 0x1d341e580a30b86))) (q (q (w 0x196c07f88bf14e6 0x2b1c00a40a38dc2 0x24fc05680a30bc2 0x1cc6e140158182) (w 0x5446988d11116 0x37c5628c0d0032 0x17847348655158e 0x24fc06080ad0146)) (q (w 0x27c2a780b8802b 0x1b141708bad0f1e 0x370c14b874903a2 0x231445f888b14e6) (w 0x28c2f08655002a 0x13640808a5f015a 0x163c49f80c1158e 0x303400d822a802b)))) (q (q (q (w 0x1ecc5df8ac7158a 0xf8c18e40738182 0x2b6361819d09f6 0x2b43738bf30579) (w 0x6c42be40ad8fda 0x1c4c30b846b0173 0xffc3128bb5085e 0xb8405681d712d6)) (q (w 0x222c4028acd14ee 0x1cc46988d111aa 0x6c01587d3105a 0x2efc5628c0d0032) (w 0x1a541f98ac70aae 0x38a2039c0c10f66 0x40f480a90a9e 0x6b407380e90bb2))) (q (q (w 0x13ec37583210a46 0x1fac17086950516 0x2eb404a87d7011e 0x2c41b440019532) (w 0xe7438981e9035a 0x75c0f586250606 0xb841158bad0002 0x29cc44182971532)) (q (w 0x2014566805b14ee 0x22fc464888b0ff2 0x155c03988c5118e 0x1a541f9858f158e) (w 0x2c00a80c10f66 0x14040294001927e 0x1b2c295867700e2 0x1a042e18037002b)))))) (q (q (q (q (q (w 0x1cdc5788a5f0bc2 0x2344543805701be 0x24fc00584d90212 0x30431685eb0b1e) (w 0x287a01bc001018e 0x30449f87b31716 0x600080370bd6 0x245a01bc66f14bd)) (q (w 0x230c1ed87f5101a 0x18433c85fd046a 0x14e36580c10d02 0x17f432080f10109) (w 0x14c32981cb03ae 0x297c02b838b1006 0x24fc060802100da 0x1a457b40538002))) (q (q (w 0x12a41708577015e 0x7c2fe81d70cee 0x196c060868100c2 0x305a02bc6cb0dc2) (w 0x19045b1870f0062 0xc6365876705aa 0xa5c5d6805d0b05 0x15345398ac90e92)) (q (w 0x2bc52a847e80b7 0x85c1818445007e 0x221c3ed87f512d6 0x1fb413080e900b6) (w 0x74563801b0032 0x3040eb8653073a 0x16e2a6839505c2 0x16c2e684510cb1)))) (q (q (q (w 0xc42fe801f0a7e 0x14c02b810114be 0x30400586e109b2 0x196c1f98001127e) (w 0x30401b893e8063 0x244401982c6806f 0x14e18d83890192 0x222c4028a770159)) (q (w 0x1f5411588d311aa 0xc2e685cf0036 0xfcc563820b05c2 0x3043d98695003a) (w 0x11ac1f180b480af 0x20145da8303063e 0x234c074888b0ff2 0xac1158261105a))) (q (q (w 0x18542e6801b0032 0xffc1ca80030c2e 0x75c329839d05c2 0x14c2a680570bfa) (w 0x136434a801d006e 0x2c2ab80310f66 0x449f80c1158e 0x3042248e048007)) (q (w 0x34740334031927e 0x308473e82750796 0x2d8c23f8bfb017a 0x2c04d82d50c82) (w 0xde0008767127e 0x154413882150099 0x1b141ca8bad0a9e 0x134c333866b0d8e))))) (q (q (q (q (w 0x224c4638af3036a 0x21ac32988871492 0x1b4c01b85fd03ae 0x13640188a5f0636) (w 0x7dc00e865507e6 0xb7c46888030fba 0x2b1c2f680c10bc2 0x1b840058557127e)) (q (w 0x4f411040318002 0xe7417282e7104a 0x21ac3298b1d110e 0x297c01b85fd03ae) (w 0x1aec26c86c50202 0x15343a68749052e 0x7dc00e86550062 0x178416f88d11006))) (q (q (w 0x2b1c00085ed0182 0x760058557127e 0x234400e8b190f65 0x155c00185e105be) (w 0x24fc0608ac70016 0x150a001c0010bda 0x1b9423f401d81de 0x30448380af0ba2)) (q (w 0x17ac000893f0016 0x4cc03a40018006 0x2e36580828007 0x902016c02d17c1) (w 0xc63b383a705f2 0x244201bc1ff1205 0x67202bc31b0712 0x1c000405b8036)))) (q (q (q (w 0x6a2003c2f10003 0x77c055405d8b86 0x1c32030c00103c6 0x19e3408aa90dda) (w 0x1c6aa81511aa5 0x42c282d880db 0x176003805c80e3 0x1ce278828f0aed)) (q (w 0x2aea03ac9f70001 0x7e000801f00f6 0x449583511ba5 0x67c262859c8107) (w 0x13bc21240858ece 0xb3416980651222 0x1b4c5488bbb019a 0x9d425b40958c7e))) (q (q (w 0x7f436981c905a2 0x1c426280610292 0x16144fb804b132a 0x186000853b0c7e) (w 0x26e36980f91221 0x367c26282791519 0xd54025845f0c62 0x27dc2b7814903c2)) (q (w 0x18fc2c2899500e2 0x192025c0010a76 0x19dc04d840d025e 0x139416886cb0312) (w 0x26c06281108153 0x251471f817308ea 0x18fc2c98343008a 0x2f2055c0010a76)))))))) (q (q (q (w 0x1142ff84a509de 0x429d85930686 0x18e031817e815b 0x4365807b03e1) (w 0x35408c80788163 0x19e40968a811482 0x21a05ac00100c6 0x88c00b8259006a)) (q (w 0x15dc3b38e63034a 0x3546ba82fb0712 0x1a9460b86a71d22 0x436580b1016a) (w 0x7fc32181c6802f 0x27bc127892900f2 0x1b2c33b8679025a 0x71c49440358002))) (q (q (w 0x15dc6808223087a 0xd460b86a701aa 0x133a01ac0010d96 0x24a40ff8911026e) (w 0x19dc09689ef049e 0x1f203cc6cb0312 0x37b4000406380c6 0x192406789e0810f)) (w 0x24440c084c5021e 0xb3416982f90842 0x1d9c19f826b034e 0xbd8002)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,180),(1,1053950627250675802),(2,573056277273037410917616432237733340151826),(3,53),(4,32644612943661404952756232),(5,633898146602668158418320621736),(6,14463904740580815929374),(7,905329640121639065),(8,1085496715363180634),(9,77380144857966264375320777),(10,5192893616969057549255435152261307),(11,596758131850810790703950938202),(12,1747438439814627332),(13,1769956437951479812),(14,72846562344939212091383964),(15,8892371098751280423105),(16,72846451641951273736478810),(17,68726054101069),(18,1058467970773434458),(19,1783467236833591300),(20,881445951772531728233001189404),(21,1842014031989407748),(22,123159529922620),(23,1823999633479925764),(24,596755108134192088946195013722),(25,113262651236539),(26,596758131850810790703481036890),(27,72846340961464289745772680),(28,118488825292099363151396894),(29,1071986469458518211),(30,72846303896841002398097498),(32,13423018121),(33,12396644407632502292552),(35,11275534473),(36,13423149193),(37,596756922703630247739950170202),(38,2877989338365145890834),(39,7220805243570705087369415689216004),(40,71335294367415394142429274),(41,8671010169865423511642),(42,71939794188725254859743413),(43,1058469620040974426),(44,477901379124454090846539366436),(45,34156249923595400655372292),(46,15495828025201866047492),(47,222656339492894),(48,596756922703630247739950178394),(49,4787230568103583613797983812132954),(50,13691617436),(51,77380144722825285305606253),(52,227056668196955),(53,25637159022),(54,63145226128561261550905080257827930116),(55,7768472397364107674757903923093508),(56,123709353959586),(57,584372081517362849107011715162),(58,15101239449),(59,1071985917018062938),(60,596758434229920723839311224922),(61,8744797139563191902377),(62,959378883769442473),(63,596758434229920725488645963944),(64,188030716674079),(65,72846304040963891619397801),(66,72846082621483811620454490),(67,117110941909145),(68,633898146418151156090863067245),(69,195720250761257),(70,22951976979),(71,213860246470686),(72,4058770143806306730046),(73,14648246068981929500676),(74,596757829619409930791941292168),(75,13020446739),(76,596759038729728524551756046505),(77,596758434119240251700875174046),(78,1396149973103583251),(79,215509513912350),(80,1085496716571402330),(81,72846451470793592074502241),(82,1751936541212688388),(83,229255355711523),(84,4888645093211547503724278865797210),(85,72846488535439421155385497),(86,596758736424486644598147719321),(88,72846451641944676599603369),(89,3136252768093288423432),(90,4827797864400555517883552005161050),(91,131957301805228),(92,12617942284472160731170),(93,162183199965214),(94,4888617851578178999797914690191450),(95,10182836931263069331474),(96,124),(97,64382458077957500022628501),(99,17248813248),(100,131407411994782),(101,17248944352),(104,8855509141298811044037),(107,62129588224062),(108,116558635663509),(109,14500744182781242916868),(111,25502244924),(112,16108069021),(113,1085496717846675521),(114,1058467970773532762),(117,1080987069293887579),(118,72846082607973014214877320),(119,1085498367852109997),(121,873801142919979098),(126,1531274456948449348),(131,563003836001263689),(132,3129536),(133,115465772085203996467142763),(139,954873079413882930),(146,8671010163268890681434),(149,16108044399),(152,1044962118283944007),(154,71031550094847359164178591),(156,102815008776282),(158,264946674236677399775751061508),(161,231452701147158),(166,10404679761800655495186),(167,68008866511834724789567636),(171,633898146676455130863257477283),(175,208922913775708),(179,123708951257178),(184,210029672808479),(187,633898146602650122576448626857),(188,72846562340419668203036763),(196,1062978720179544154),(197,58488567395540523074212964506643144708),(199,1013432525530710106),(202,14094609544193367048216),(204,1071986469458215077),(205,128657089167452),(209,959376682128670810),(212,126941823182454236417261572),(213,1008894837821505688),(216,351317057905901591),(224,188021790547990),(226,1053945679448416410),(238,869297544567791780),(249,1040448625468580035),(251,1917037),(256,8523323606392395554974),(257,95668787273890),(259,2804202359321729925138),(275,563003284097818649),(284,596758131850810791253706711209),(292,70125999509340898132000936),(293,213862461562910),(294,918837140468916378),(295,8892402627246200004771),(296,1400688210837250107),(301,869297544567791779),(304,213861655527428),(309,72846082535912671397937305),(310,12886278201),(317,188186231035255650212670308356),(328,25703366678),(331,3129391),(334,209460723499033),(335,170428262187033),(340,1039907415326193170289894260740),(344,7748821340807896200923446633545732),(345,508966135480573993),(348,1071984270165729319),(355,1071985916682657967),(377,855787295844065370),(380,9445818456958437687386),(386,1603398575265251435),(390,8892375605648435757214),(397,123707608784986),(408,12886147129),(416,37783101119885884734767145),(419,7859182273494592553113),(421,3357559636739643047944),(423,3984879570974465622036),(426,105565532782744),(429,948299853193923863182257569851),(445,103065538245065311424872472),(466,61662338099345284341719196),(484,68726725001276),(488,14228717637),(494,8892344070555104092313),(501,15385147557460670873604),(502,3383406),(518,129206375243866),(522,18740416464556734418157576),(523,563012081935884361),(530,70126220865768382243831944),(543,1013432526000758983),(548,3121211),(549,6107414553),(551,13557252186),(553,185272138883076),(563,22951976985),(565,62129655373897),(569,3615931166055868022809),(575,1245208),(579,6815701749346197538292087801585689),(585,1324112719359836199),(589,12765709898993914519571),(602,113813212455002),(604,112713566543962),(606,129206509461594),(608,1711496509650378811),(609,123710025097306),(610,123710024704090),(612,103912238317630),(615,14899429466),(616,563012081935884292),(620,230),(621,7121285485099551572116),(623,869297544567824553),(625,22951927830),(635,123159866572952),(641,72846082535912671599206553),(649,972894631259185314),(661,1062978720179380399),(662,532505),(670,959370086871015577),(671,1638472),(685,1085491218744877209),(693,53882177077270),(709,102264782733394),(711,1835104),(712,14130768960998177652786),(716,25637543995),(730,14899822682),(752,1917034),(757,1572928),(761,2547774),(766,1376296),(781,50583239704644),(792,7859177769894965215396),(804,72846082666530256543350977),(805,1008923427942727861),(807,1572927),(810,1917027),(811,1523763),(816,563012082338537545),(840,1711436585058869325),(857,1071985916682657962),(873,132507192058014),(881,871547570758234784240178470937),(886,132507192090782),(918,77380144655277889911382176),(956,864794495098929322),(977,3416427),(980,231453774987314),(981,869297544769216676),(983,3252501),(985,1966192),(987,3449113),(988,3547417),(995,45084339068953),(1004,1819479540909793314),(1009,3186987),(1022,53881573171225),(1026,3449143),(1028,22951927833),(1031,3416379),(1039,50031738822681),(1042,3383643),(1053,3481929),(1054,3514697),(1055,918840439003775129),(1060,3416411),(1067,3449173),(1089,3514721),(1090,563010433809350718),(1092,3416421),(1093,3449189),(1094,3129403),(1099,3481963),(1110,1711436585461522509),(1118,918838790139060378),(1138,1711436583582261277),(1144,8855509141296394911912),(1145,1603343596932210761),(1148,869297544567799967),(1158,25636511791),(1160,13825851550),(1165,195720318378052),(1170,25637159098),(1173,8892402623947866644649),(1176,103366643802266),(1179,170428664864793),(1200,1720568578212331599),(1204,563010433809391707),(1216,1711436585461620827),(1219,15237857384424547246162),(1232,6107414550),(1238,77380144857965714686615757),(1243,68726725247035),(1250,72846082535912671599263897),(1271,13624737991),(1289,1878102211830980715),(1290,227054654545955),(1296,25636487227),(1297,869299194237984922),(1302,25569402987),(1307,71637525696214962529476771),(1308,1071985916615409820),(1309,3383327),(1315,1396149973103820825),(1317,8892344059559786389657),(1322,1013427027301310612),(1323,1630365194897940522),(1327,1523770),(1336,1711436584387829820),(1337,3383679),(1338,3416405),(1339,3481969),(1344,11476992165),(1346,77380144655277889508679840),(1347,3416445),(1351,596756921522908011636685324451),(1355,3383358),(1356,25636511823),(1359,122608432963758),(1360,3959881753),(1364,15704498285),(1371,2924606),(1378,208915598680141),(1379,5),(1380,3383639),(1382,3449175),(1385,3129409),(1401,208915598762076),(1402,508967238280683561),(1408,1013423178809458849),(1411,1711436585126076501),(1415,180324806451208),(1420,25636511851),(1423,210563725279268),(1428,508966138702217252),(1430,186923151433748),(1432,1603340848153141321),(1436,22951903257),(1447,1878069771338784859),(1477,3121217),(1478,68726725247041),(1481,188021387845654),(1487,12986944727637813682245),(1493,508967238280806459),(1494,3129375),(1501,72846562326919315621159088),(1504,563012083210747952),(1507,1058450378654703779),(1516,62129789829168),(1520,1736788),(1531,3121495),(1532,508967238280945737),(1533,9445818464106941358256),(1547,132507057873052),(1592,3407934),(1611,210014305083451),(1617,1603340846676647972),(1635,959370087072440473),(1644,209463542431794),(1647,13893099706),(1649,208915598368813),(1663,170428664791065),(1684,869299194237984938),(1705,1531292598890307604),(1709,229254751756307),(1718,25569173526),(1721,208915598417965),(1744,112162871140533),(1756,3615931167705135464473),(1758,1711436585126027349),(1761,195721459228708),(1769,72846082535912671397879968),(1770,1711436583582310429),(1779,25636118559),(1788,1071986469458370723),(1791,563012082002993225),(1806,70124745022643199228035208),(1818,68726725025851),(1830,170428262039574),(1834,72846562344937564031951017),(1847,1085494517682479270),(1849,170428664717347),(1852,72846082585455016682102953),(1864,112163139592373),(1865,14094897792715420344381),(1866,13135613073079688339529),(1909,959372836052836505),(1915,117111478722713),(1920,1711499815500619836),(1927,1058448727910678691),(1935,8301940156211544694937),(1981,8892344068356080902325)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2473765 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x13c22285ed0c95 0x42ab86131236 0x31603e8000809f 0x2c02025c0610095) (w 0x39e46e98cdf0556 0x63a030c0011d22 0x3dec32440cd8986 0xf7416680cd017a)) (q (w 0x305c38640bd8002 0x7f454740f18dda 0x25a403940f78002 0x14dc22f870b0d76) (w 0x8e4554807d0002 0x3dc16a864100f6 0x13ac32540738002 0x144c062407d8002))) (q (q (w 0x61432440f98002 0x3a4429c8bfb0da6 0x3c1ee8a4b0a06 0x43b382d50c82) (w 0x4061be808681ff 0x3c7c0558c170159 0x18a055c0010c82 0x133a031c00100f6)) (q (w 0x103412640ad819a 0x2081c44f00ae 0x4408141059dee 0x1a0403f8aa88207) (w 0x40e081800080ff 0x2086c33f0001 0xcf4000410f8686 0x44e0ef80008223)))) (q (q (q (w 0x208ac1e10001 0xe8c00041198616 0x47e1d68000823b 0x205fc007017d) (w 0xc5400041238622 0x4a65118000824f 0x2067c0cf0001 0x35400040d381a6)) (q (w 0x4b61db800081ab 0x2097ca850001 0x331c00041338f56 0x4ee6d08000826f) (w 0x209fc83f0001 0x18c400041419d22 0x54677580008293 0x20aac64b0001))) (q (q (w 0x1c13d41599426 0x57645e800082b7 0x2007c00f0001 0x1ec000416189be) (w 0x58e47c800080f7 0x20b2c1dd0001 0xd1c000416984d6 0x5b6694800082d7)) (q (w 0xaa20b7c25b0001 0xf740004173800e 0x5ee00381a882eb 0x20bbc1770001) (w 0x8e4000417d89b6 0x3b6076800082ff 0x20c0c5130001 0x30c00041838a7a))))) (q (q (q (q (w 0x15602a80008187 0xa2028c0510001 0x42c0004007800e 0x602c80008053) (w 0x5b202cc16102f9 0x4d2085c3e504aa 0x4d608e816307ce 0x4ec1bc8a810291)) (q (w 0x49a008c0a10022 0x2c2050c16d1502 0x35400e40b182fe 0x1546fc803302fa) (w 0x11d4079401d81de 0x18fc737830d0402 0x36409140558272 0x2a7c206815c81b3))) (q (q (w 0x142072c0e5089e 0x18cc221413b80f6 0x30c2b684bb0076 0x31403d80590302) (w 0xee08e811102de 0x7cc2da843f00f9 0x15b425c84f10886 0x31402c81810186)) (q (w 0x16608e811102de 0x1f608981fd1e1d 0x5e2056c9310159 0x35460b40c382ae) (w 0x76077801d02fa 0x15a062cbc700e1 0x12e42da40ef8216 0xc60d280308293)))) (q (q (q (w 0x133a0abc0af024d 0x5764988377153e 0x92a0b0c2eb0fb1 0x1aec15c41639bce) (w 0x2394671801882df 0x1720bcc0c1158e 0x4f202ec467159a 0x2a1c05382ed1ae6)) (q (w 0x23442e785a30f52 0x1f1c04f413d91a6 0x173400d847f0a9a 0x27e0608ac70b9e) (w 0x34c1e4837d0245 0x4340a88a5f07b6 0x30426c80b103ee 0x7dc36580b48163))) (q (q (w 0xf2205ac4d90d02 0x297c1ed80b50202 0x40606080b102a2 0xdf4365819902d5) (w 0x2d3c39c815f0d02 0x170c44688d1150e 0x163c26c80b10202 0x3040a88a5f02ea)) (q (w 0x130453880348163 0xe1449288d1150e 0x163c2f584d914be 0xd606080b1020a) (w 0xf24340801503ed 0xd409b864f06fa 0x2c426c8105018e 0xd603a80c1021e)))))) (q (q (q (q (q (w 0x31c26c80890791 0x17ac52f83cf070a 0x40606080350162 0xf24469888b009d) (w 0x17843278ad3171a 0x136408280890022 0x2c406380350bd6 0x460608ac70202)) (q (w 0x7dc00a863f0015 0x442e18b8d0d02 0x13642c780c70202 0x30401a80b10bd6) (w 0x13dc07c400b80ea 0x163c08880f700e6 0x17aa008c0c109b2 0x2c23f8011044e))) (q (q (w 0x46060858f14be 0x11fc00ac3331541 0x442fe8a5f0016 0x1c4429c80608023) (w 0xb5403d87671caa 0x24da01ac4d90c82 0x13e2f583cf0be6 0x297c005847f006a)) (q (w 0xc142f040358022 0x2d400b80af1112 0x291c40f84151006 0x195c1ed833301ce) (w 0x136400f853f007e 0x4452f800b08fe 0x297c02780350bfa 0x162008c00b08fe)))) (q (q (q (w 0x2a0402a401780f6 0xcc31c837706ea 0x117c29b8425093e 0x18fc0058047023a) (w 0xc2bb403589b2 0x97401a806501aa 0x1cd406f85d902b6 0x17841f98357158a)) (q (w 0x5c2c7803d0146 0x30456384d90022 0x160409887488007 0xa745668a7303de) (w 0x18fc00188c5117e 0x5c2fe833301ce 0x2c23f84d90022 0x9a413380088007))) (q (q (w 0x1cd406f85d902b6 0x6201ac0c1158e 0x1d241258b9f02a6 0x246c04580fb0b02) (w 0x2b345398a3b1106 0x22fc464888b0f6e 0xfc0838035118a 0x17f419980030a7e)) (q (w 0x28c2f08655002e 0x441ab84d9007a 0x11fc07383f30b1e 0x1740608ac70016) (w 0x163c005847f07e6 0x17aa001c0c1158e 0x11fc00180358a5a 0x72c0ab40038016))))) (q (q (q (q (w 0x222c3db8dc301f6 0x17ec0c0404f8182 0x1cb412380650292 0x59c019891106ea) (w 0x474056876701e6 0xe9202ac31b0062 0xbe42da8409096a 0x136409982010986)) (q (w 0x16618d80310ece 0x12d4261862f0a29 0xabc019853917f6 0x454004816d00ca) (w 0x15402c81cb1502 0x1b4c0188333007e 0x5c32a831b0bfa 0x2c23f8053007a))) (q (q (w 0x7c29f80110ece 0x26060800309b2 0xc626c807b02ed 0x178436580c30039) (w 0x2bc09381cb1b86 0x17f4199803f01f6 0x21a444487b90062 0x15340738b3910c2)) (q (w 0x7c08e853f0012 0x2c23f84d90ece 0x2606080030022 0x15da00ec4c90181) (w 0x8b41868119087a 0x244416581ff006e 0x7e26c864102ce 0x193c00e80f302b9)))) (q (q (q (w 0x27bc28785b4803b 0x74089824f0402 0x1b4c08181f7003e 0x7e26c804b0636) (w 0x379c04e81f50099 0xc8c7398b0f0382 0x20dc43088d101f6 0xfc0ac87b51006)) (q (w 0x10400f85fd06aa 0x193c073804b0a7e 0x136408185e10662 0xc008800b08fe) (w 0xe06080090bd6 0x2c008c44b08fd 0xe004864f0006 0x297c32b85911119))) (q (q (w 0x2606085450ba6 0x2bc004811d0245 0x4342a2837b165a 0x163c2e983f301ea) (w 0x2e060800317c2 0x11fc4048acd02f5 0x163c2e983f30016 0x304563800317c2)) (q (w 0x3c432a81168017 0x14e432484c500ce 0x47409681410cae 0x156c02480bd02d2) (w 0xc26c810d01fe 0x7e060800b0ece 0x24ac018c0850da5 0x2c26c801f0006))))))) (q (q (q (q (q (q (w 0x297c32b8472806f 0x11c19980950636 0x8432a80370bfa 0x2f842a2800b09b2) (w 0x8600f847f0006 0xb5407680310e1d 0x1d9c00184d90c82 0x212c74a84868063)) (q (w 0x9844448a751076 0xa7c6dc8803100e 0x1b8452f865707b6 0xccc01f80b30a8a) (w 0x2b1c060800317c2 0x2e4c2298486806f 0x221c4478ac9107a 0x66c59881170bb6))) (q (q (w 0x40c01e85e10caa 0x10401885fd006e 0x39c010853f07a2 0x2c2f6801f08fe) (w 0xc5f084d90dc2 0xb200fc0c1158e 0x2f842c785d31d26 0x29cc46488830182)) (q (w 0x174c0af8021917e 0x7c2f580e317c2 0xb6060858f0006 0x40c018ce3514bd) (w 0x130201ec0c10bd6 0x195452f865719b2 0x193c55b40498182 0x17ac0b1806a8097)))) (q (q (q (w 0x1560258622809b 0x72c1038201012d 0x29c6b9800480b3 0x234c4688a871ab6) (w 0x11dc23a80590212 0xc6c222844d0492 0x176c2ee80550abe 0xc5f085450bd6)) (q (w 0x17f429d84d90c7e 0x2e3406040058182 0x1954024800500ab 0x2ac03f803d0bc2) (w 0xb400f85eb09b2 0x3040018be10a8a 0x1e404c80cc800b 0xf626c86cb0c82))) (q (q (w 0xf4024c6811c69 0xf6060810314be 0x215c6ad80bf0acd 0x1ebc02688d311a2) (w 0x2f842a280270032 0x1eb405f4027958e 0x29cc2b382ed009a 0x231445f88570f52)) (q (w 0x176c2ee80271ae6 0x17840fb865500aa 0x3045f085450bd6 0xd8c4078c70804f) (w 0x17ac52f83850cae 0x12433c40558182 0x40c52f8055046a 0xf4432780270d96))))) (q (q (q (q (w 0xc26c80f5000a 0x304016801f0bd6 0x37543488018800b 0x660608ac71ae6) (w 0x62404d84c50151 0x7c34081f700fe 0xb429d84d90c7e 0x94414f40278182)) (q (w 0x5bc03540498182 0x2b3453983230afe 0x193c46288bf100a 0x244219814280ab) (w 0x13412580a511a6 0xbb417580550032 0x40c2f086551b72 0x18fc013804914be))) (q (q (w 0x2f842a287c7005a 0x193c2f5800309b2 0x11fc073801f0662 0x17f200ccac7000a) (w 0x17b4081803d006e 0x12c59840278a7e 0xf4401385e103ee 0x1423f80190a7e)) (q (w 0x2f8400f85eb005a 0x22fc03640058006 0x215c004806906ae 0x151c370858f02e6) (w 0xc5f080050b92 0x2b1c34f86a10d16 0x215c0b940198182 0x142e4854701fa)))) (q (q (q (w 0x1d9c00983d117c2 0x1b2c34083f30032 0x30400184d903ee 0x1b4c3874019958e) (w 0x4bc020819f01da 0x190408882d50a06 0x4fa00fc76709b2 0x4c353863f135a)) (q (w 0x4e3b384d90d96 0x46c73780330251 0x212406185ad0406 0x202440f886114be) (w 0x17f4166801308fe 0x151c365892b1776 0x1d9c0018be10b92 0x136431f80050016))) (q (q (w 0x156c00540138182 0x5143df814c804f 0x354c04985ad012a 0x29d44248d5b008e) (w 0x474430856b0106 0x162c40480e70ffa 0x4c32a802708fe 0x2f842e4854709b2)) (q (w 0x304002800b0006 0x13341034013958e 0x2bc067834f00ca 0x27140a785fd05a6) (w 0x51c08681a7003e 0x1cec23f80dd06fa 0x2ce4271808d0b5a 0x11b45648825118a)))))) (q (q (q (q (q (w 0x3f430d885310ae 0x151c009853f07a2 0xc5f080050b92 0x2e060800b0032) (w 0xfaa009c7150c45 0x2b4c4d088d101ce 0x140018be10c9e 0x304563800b0bd6)) (q (w 0x119a002c7b30007 0x14060898117ee 0x1434a80c08017 0x234c5d682b08033) (w 0x140608ac7118a 0x20405d8492803f 0x201456687a91c9a 0x39c36186c1003e))) (q (q (w 0x145f0854508fe 0x9c1488a20804f 0x18c32b8be10a8a 0x11fc073820b14be) (w 0x2c1a013c4d9001e 0x5c2c78be11ada 0x11fc073802701de 0x13640608019001e)) (q (w 0x17ac00c8030804f 0x72016c0c1004e 0x16a00ec4d9024a 0x37546b988ad175a) (w 0x2b1c00288c511a6 0x7fc70e40318182 0x2c1c2c78057058e 0x43c02286470032)))) (q (q (q (w 0x17ac5c580c109b2 0x6403e801d17c2 0x584191403789b2 0xcc402f80e719fe) (w 0x2b3401b808108fe 0x1b0c3608031100a 0x2f842f5820b0d76 0x193c016807d003a)) (q (w 0x13640028019004e 0x32401b847e807b 0x163c56684c51012 0x1d2c2e988d3004a) (w 0x745f0803d110a 0x9c327802d00fa 0x7606084d90032 0x17aa013c06309b1))) (q (q (w 0x64013802d9c6a 0x2e2013c0c114be 0x7c30a8617159a 0x2f8400c8545022e) (w 0xde00286c10d86 0x222c54380070e6d 0x176c2ee88d311a2 0x82c4428a21007b)) (q (w 0xdc06083db0032 0x195c0138be107a2 0x28e2013c01d14be 0x60c0d1811f06e2) (w 0x14b423f403781a6 0x9c09d85eb006e 0x39201bc4d9003a 0xdc06486d70272))))) (q (q (q (q (w 0xde26c80270276 0x177444580070791 0x82c6ff80310bb6 0x163c07785eb0032) (w 0x1e00280c10cc2 0x1c442803d0e95 0x19842c780ef0c9e 0x9c01b8be107a2)) (q (w 0x64105801d0a7e 0x2602003c0050182 0x7600280c10892 0x742c780750021) (w 0x4652f800707b6 0x445f085c9136d 0x304003801914be 0x2c038858e8023))) (q (q (w 0x136403e810508fe 0x11fc327844a8017 0x2c07580750076 0x136400380110032) (w 0x202423f400b8006 0x36f44628acd001e 0x29cc08480c10032 0x2c5f08dbd117e)) (q (w 0x4606080070032 0xe42b4849b01b5 0x24345d6801107a2 0x215c53b8a73104a) (w 0x231446388bf1116 0x2f842a385c91b7a 0x30400c80070016 0x17f2003c005158e)))) (q (q (q (w 0x11fa005c007002a 0x2e52f800b020a 0x220c043818b08fd 0xf2446b837d071a) (w 0xacc1ed858f111a 0x1c2358a5f0bfa 0x3040028ac70d2a 0x234c2cc80d08023)) (q (w 0xa7c05788050aee 0xfc0738333082a 0x14fc2fe807508fe 0x56001800707b6) (w 0x195c00a80110059 0x2c29f8a5f0d2a 0x163a005c0050182 0x10a004cbe10012))) (q (q (w 0x83c375862b08aa 0x6c4726831f0422 0x1ea453b8a150c2a 0x231c45f888b100a) (w 0x23c158801f1096 0xacc2a28bad1532 0xf6c00386950bfa 0x460608ac7000a)) (q (w 0xc7c09082110019 0x914074836b1c9a 0x338c3f180a50036 0x185c456817911ca) (w 0x2a1c4078a770c2a 0x234446a88050f52 0x242f6801111a6 0x1514159865707b6)))))))) (q (q (q (q (q (q (w 0x1a5400385fd0cb6 0x12040058be114be 0x260608ac7000a 0x6c4726820f063d) (w 0x201430a86171946 0xf6c00f81171116 0x14fc2358be10cae 0x1c34a85fd0566)) (q (w 0x24060800514be 0xdcc22740098016 0x23c425e84230cfe 0x38406489110356) (w 0x42c02881350196 0x240038053023a 0x11fc01a84d90006 0x2e26c8125020a))) (q (q (w 0x1b8c0a587c30329 0x15944b085f1011e 0x15140b882970e92 0x215c5668a731106) (w 0x2c1c46288bf1192 0xfcc077858f0ba6 0x3045f080090d2a 0x84583400d800a)) (q (w 0x17ac5f086950b1e 0x304002800b001a 0x1acc12a80568023 0x2f041be82f2802b) (w 0xaec00a86bb0192 0x1406080070bfa 0x28dc05b401589b2 0x1dc33f80f3081a)))) (q (q (q (w 0xc29582551262 0x6e26c86d709b2 0x3343bc82570049 0x9b41a0837d0036) (w 0x4400ac0150796 0x17f4005800d0bd6 0x140608009000e 0x261c08e864e8017)) (q (w 0x3042e1854d0e9a 0x26045a788bf11a2 0x1406080090d2a 0x4608e80c4801b) (w 0x20142228013148d 0x14bc4698887093a 0xcc3a68a9708ee 0x11c19980110796))) (q (q (w 0x1c2fe815108fe 0x342c785850d2a 0x1426c800b0012 0x1bc08440118182) (w 0x17f42ab80110bd6 0x2c0068481000e 0x4656380050182 0x445f084d10015)) (q (w 0x2e0028ac70182 0x2fe435d80d102a9 0x1a542c7866117c2 0xc060800b0a7e) (w 0x542f54011800a 0x1c2fe801101de 0x4600280c10012 0x282009c41717c1))))) (q (q (q (q (w 0xd2c4d080af0796 0x11fc01f80e70666 0x1c2fe811d02a2 0x24008800b0a7e) (w 0x27c0698a548013 0x1aec361839701a2 0x193c57a8b8d0792 0x17f423580090bd6)) (q (w 0x2c29f8695000e 0xc008800d0b1e 0x4400980050182 0x304002800b0a7e) (w 0x2eaa004c5e1000f 0xac42384b109ea 0x134c7808ce3071e 0x221406b8a87086e))) (q (q (w 0x325c1ed88d106b6 0x2400186550256 0x3045638019000a 0x84c027400b800e) (w 0x4ac58c8bd911a6 0x1400c800908fe 0xccc0008003000e 0x11fc00b80e70bfa)) (q (w 0x297c08e865502a2 0x6400380090016 0x712006c4d9000a 0x474007816501b2) (w 0x221a007c0070222 0x3c29f88f307da 0x297c095800d17c2 0xc00480050016)))) (q (q (q (w 0x17740ad400f800e 0x3045638af31e02 0x4600480070006 0x22fc44b8a730051) (w 0x40ea8011118e 0x2f8400785fd0046 0x297c32a83f3001a 0x6400480050016)) (q (w 0x2c7a000c0070182 0x1fa414282430366 0xe6411a802f0ef2 0x35cc7808a5706fa) (w 0x23442698a870f46 0x193c035888501ae 0x2c52f80010bd6 0x64002812b0caa))) (q (q (w 0xc0608ac70012 0x168c06b4001800e 0x325c1ed835b110a 0x1432a80010256) (w 0x1c00c80c10012 0x9a4594400b8006 0x3c042e785cd02b6 0x41f9865515e6)) (q (w 0x1400c80090016 0x1c00180c1158e 0x2e0028009145a 0x1ac442813d01ad) (w 0x195400585eb0c9e 0x2b1c00480010256 0x1c00c80050182 0x6)))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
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
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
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
  intro h27 h43 h44 h47 h50 h51 h52 h58 h59 h61 h63 h64 h110 h114 h123 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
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
  have u91 := (R u27 Z1322 27)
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
  have good : Claims4 f s2473765 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3572,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z937,(R Z4154 u51 51),Z937,Z937⟩,Z1614,Z2471⟩,⟨⟨(R u71 Z312 71),Z3761,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1103 70),Z1799,Z2753⟩,⟨⟨Z560,(R Z3927 u51 51),Z560,Z560⟩,(R Z1292 u58 58),(R u71 Z1988 71),Z2903⟩,⟨⟨(R u71 Z729 71),Z4028,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1483,(R (R (R (R u43 Z2195 43) u44 44) u47 47) u59 59),Z3327⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3617,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z990,Z1636,(R u50 Z2551 50)⟩,⟨⟨(R u1 Z379 1),Z3826,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1148 71),Z1849,(R u50 Z2771 50)⟩,⟨⟨Z592,Z3951,Z592,Z592⟩,(R (R u27 Z1346 27) u59 59),Z2023,(R u123 Z3084 123)⟩,⟨⟨Z777,Z4052,Z777,Z777⟩,Z1505,Z2276,Z3382⟩⟩,⟨⟨⟨Z162,Z3663,Z162,Z162⟩,Z1022,(R u65 Z1679 65),Z2680⟩,⟨⟨Z443,Z3874,Z443,Z443⟩,Z1187,Z1890,(R u63 Z2814 63)⟩,⟨⟨Z633,Z3976,Z633,Z633⟩,Z1414,Z2061,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z814,(R Z4087 u60 60),Z814,Z814⟩,Z1526,Z2331,Z3446⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3718,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1063 6),(R Z1742 u114 114),Z2707⟩,⟨⟨(R u43 Z478 43),Z3902,(R u43 Z478 43),(R u43 Z478 43)⟩,(R u57 (R u27 Z1220 27) 57),(R u6 Z1925 6),Z2859⟩,⟨⟨(R u70 Z676 70),(R Z4004 u51 51),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1445,(R (R Z2138 u44 44) u58 58),Z3307⟩,⟨⟨Z876,Z4118,Z876,Z876⟩,(R u63 (R u27 Z1552 27) 63),Z2353,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3578,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z950 u91 91),(R Z4159 u60 60),(R Z950 u91 91),(R Z950 u91 91)⟩,Z1619,(R Z2483 u110 110)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3776,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1116 7),(R (R Z1825 u44 44) u52 52),Z2757⟩,⟨⟨Z568,Z3932,Z568,Z568⟩,Z1307,(R u71 Z1997 71),Z2907⟩,⟨⟨Z739,Z4034,Z739,Z739⟩,Z1487,Z2262,Z3335⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3632,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z998,Z1640,(R (R u50 Z2566 50) u58 58)⟩,⟨⟨(R u65 Z399 65),Z3830,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1155 71),Z1853,Z2787⟩,⟨⟨(R Z602 u5 5),Z3958,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u27 Z1376 27),Z2034,(R u123 Z3088 123)⟩,⟨⟨Z786,Z4058,Z786,Z786⟩,Z1511,Z2294,Z3388⟩⟩,⟨⟨⟨Z189,Z3672,Z189,Z189⟩,Z1034,Z1698,Z2690⟩,⟨⟨Z453,Z3878,Z453,Z453⟩,Z1194,(R Z1901 u69 69),(R Z2829 u51 51)⟩,⟨⟨(R u6 Z642 6),Z3983,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1418,(R u57 Z2072 57),(R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4094,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1533,Z2335,Z3481⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3724,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u6 Z1074 6),Z1746,(R Z2722 u61 61)⟩,⟨⟨(R u43 (R u27 Z490 27) 43),Z3907,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,(R u57 (R u27 Z1229 27) 57),(R u70 Z1941 70),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u7 Z691 7),Z4011,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1453 u61 61),(R Z2142 u58 58),(R Z3311 u127 127)⟩,⟨⟨(R Z895 u114 114),Z4132,(R Z895 u114 114),(R Z895 u114 114)⟩,(R (R Z1582 u91 91) u127 127),(R (R Z2433 u107 107) u127 127),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3593,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z956,(R Z4165 u60 60),Z956,Z956⟩,Z1625,(R Z2487 u110 110)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3783,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1126 7),Z1836,Z2761⟩,⟨⟨Z575,Z3936,Z575,Z575⟩,(R (R Z1318 u89 89) u122 122),(R u71 Z2003 71),Z2911⟩,⟨⟨Z755,Z4040,Z755,Z755⟩,Z1492,Z2266,Z3351⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3645,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1002,(R u1 Z1650 1),(R u123 Z2629 123)⟩,⟨⟨Z424,Z3839,Z424,Z424⟩,Z1168,(R Z1874 u5 5),(R Z2800 u114 114)⟩,⟨⟨Z612,(R Z3968 u51 51),Z612,Z612⟩,(R u27 Z1381 27),Z2043,Z3158⟩,⟨⟨(R u1 Z795 1),Z4077,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1516,(R (R Z2302 u47 47) u61 61),Z3417⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3696,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1041,(R u50 Z1705 50),(R Z2694 u114 114)⟩,⟨⟨Z460,Z3882,Z460,Z460⟩,Z1202,(R u6 Z1912 6),Z2838⟩,⟨⟨(R u6 Z650 6),Z3989,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1422 u91 91),(R u57 (R u43 Z2080 43) 57),(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64)⟩,⟨⟨(R u50 Z854 50),(R Z4099 u60 60),(R u50 Z854 50),(R u50 Z854 50)⟩,(R u27 Z1539 27),Z2340,Z3495⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3739,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1089 70),(R Z1769 u51 51),Z2730⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z3914,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,Z1269,(R Z1952 u110 110),Z2888⟩,⟨⟨(R u7 Z703 7),Z4018,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1462,(R (R Z2165 u105 105) u110 110),(R Z3315 u127 127)⟩,⟨⟨Z899,(R Z4137 u60 60),Z899,Z899⟩,(R (R Z1586 u91 91) u127 127),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3548⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3613,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z977 u52 52),Z1629,(R u57 Z2505 57)⟩,⟨⟨(R u1 Z370 1),Z3820,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1139 71),Z1842,(R u50 Z2766 50)⟩,⟨⟨Z579,Z3945,Z579,Z579⟩,(R u27 Z1328 27),Z2016,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z769,(R Z4045 u60 60),Z769,Z769⟩,Z1497,(R Z2270 u107 107),Z3375⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3654,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1009,(R u1 Z1659 1),(R u123 Z2640 123)⟩,⟨⟨Z433,Z3861,Z433,Z433⟩,Z1178,Z1883,(R Z2805 u114 114)⟩,⟨⟨Z622,Z3972,Z622,Z622⟩,Z1389,Z2051,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z806 1),Z4082,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1520,(R (R Z2326 u110 110) u125 125),Z3439⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3712,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1051 u69 69),Z1720,(R Z2699 u114 114)⟩,⟨⟨Z469,Z3886,Z469,Z469⟩,Z1212,(R u6 Z1920 6),(R Z2853 u127 127)⟩,⟨⟨(R u70 Z664 70),Z3998,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1431,Z2122,Z3303⟩,⟨⟨(R u50 Z863 50),(R Z4110 u60 60),(R u50 Z863 50),(R u50 Z863 50)⟩,(R u63 Z1544 63),Z2345,Z3505⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3756,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1097 70),Z1784,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z550 u44 44),Z3921,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1277,(R u7 Z1968 7),Z2897⟩,⟨⟨(R u71 Z721 71),Z4023,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1479 u89 89) u125 125),(R u43 Z2185 43),Z3320⟩,⟨⟨(R Z921 u51 51),Z4143,(R Z921 u51 51),(R Z921 u51 51)⟩,(R Z1609 u64 64),Z2467,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3574,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z945 u91 91),(R (R Z4155 u51 51) u60 60),(R Z945 u91 91),(R Z945 u91 91)⟩,Z1616,Z2479⟩,⟨⟨(R u71 Z313 71),Z3762,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1105,Z1800,(R u50 Z2754 50)⟩,⟨⟨Z565,(R Z3928 u51 51),Z565,Z565⟩,(R Z1293 u58 58),(R u71 Z1991 71),Z2904⟩,⟨⟨(R u71 Z730 71),(R Z4029 u60 60),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1484,(R (R (R u43 Z2196 43) u47 47) u59 59),Z3328⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3619,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z994,Z1637,(R (R (R u50 Z2562 50) u52 52) u58 58)⟩,⟨⟨(R u1 Z382 1),Z3827,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1150 71),Z1850,Z2781⟩,⟨⟨Z596,Z3953,Z596,Z596⟩,(R (R u27 Z1347 27) u59 59),Z2025,(R u123 Z3085 123)⟩,⟨⟨Z778,Z4054,Z778,Z778⟩,Z1508,Z2281,Z3384⟩⟩,⟨⟨⟨Z163,Z3665,Z163,Z163⟩,(R Z1025 u5 5),(R (R Z1687 u105 105) u113 113),Z2681⟩,⟨⟨Z448,Z3875,Z448,Z448⟩,Z1189,Z1892,(R u63 Z2815 63)⟩,⟨⟨(R u6 Z635 6),Z3979,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1415,Z2062,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨(R u65 Z821 65),Z4088,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1528,Z2332,Z3469⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3719,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1067 6),(R Z1743 u114 114),Z2710⟩,⟨⟨(R u27 Z480 27),Z3904,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u57 Z1223 57),Z1926,Z2862⟩,⟨⟨(R Z682 u110 110),Z4007,(R Z682 u110 110),(R Z682 u110 110)⟩,(R Z1450 u61 61),(R Z2139 u44 44),Z3308⟩,⟨⟨Z882,Z4119,Z882,Z882⟩,(R u63 (R u27 Z1553 27) 63),Z2354,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3579,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z951,Z4160,Z951,Z951⟩,Z1620,(R Z2484 u110 110)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3778,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1118 7),Z1826,(R u50 Z2758 50)⟩,⟨⟨Z569,(R Z3933 u60 60),Z569,Z569⟩,Z1309,(R u71 Z1999 71),Z2908⟩,⟨⟨Z746,Z4035,Z746,Z746⟩,Z1488,Z2263,Z3337⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3633,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z999,(R u1 Z1644 1),(R (R (R u50 Z2567 50) u52 52) u58 58)⟩,⟨⟨(R u65 Z405 65),Z3833,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1156 71),Z1860,Z2788⟩,⟨⟨Z607,Z3961,Z607,Z607⟩,(R u27 Z1377 27),Z2035,Z3095⟩,⟨⟨Z787,Z4059,Z787,Z787⟩,Z1512,(R (R Z2297 u47 47) u61 61),Z3390⟩⟩,⟨⟨⟨Z190,Z3689,Z190,Z190⟩,Z1035,(R u50 Z1699 50),Z2691⟩,⟨⟨Z454,Z3879,Z454,Z454⟩,Z1196,(R Z1904 u69 69),Z2833⟩,⟨⟨(R u6 Z644 6),Z3984,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1419,(R u57 Z2074 57),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z845,(R Z4096 u51 51),Z845,Z845⟩,Z1534,Z2336,Z3483⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3733,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u6 Z1076 6),Z1747,(R Z2725 u61 61)⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z3908,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,(R u57 (R u27 Z1231 27) 57),(R u70 Z1944 70),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u7 Z694 7),Z4012,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1454 u61 61),(R (R Z2143 u44 44) u58 58),(R Z3312 u127 127)⟩,⟨⟨(R Z896 u114 114),(R Z4134 u51 51),(R Z896 u114 114),(R Z896 u114 114)⟩,(R (R Z1583 u91 91) u127 127),(R (R Z2434 u107 107) u127 127),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3596,(R u65 Z31 65),(R u65 Z31 65)⟩,Z963,Z1626,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3801,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1127 7),Z1837,Z2762⟩,⟨⟨Z576,Z3941,Z576,Z576⟩,(R (R Z1319 u89 89) u122 122),(R u71 Z2004 71),(R u57 Z2926 57)⟩,⟨⟨Z758,(R Z4042 u51 51),Z758,Z758⟩,Z1493,Z2267,Z3352⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3651,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1003,(R u1 Z1653 1),(R u123 Z2637 123)⟩,⟨⟨Z425,Z3840,Z425,Z425⟩,Z1170,(R Z1875 u5 5),(R Z2801 u114 114)⟩,⟨⟨Z616,Z3969,Z616,Z616⟩,(R u27 Z1383 27),Z2045,Z3178⟩,⟨⟨(R u1 Z798 1),Z4078,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1517,Z2317,Z3432⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3707,(R u6 Z260 6),(R u6 Z260 6)⟩,Z1043,(R u50 Z1707 50),(R Z2695 u114 114)⟩,⟨⟨Z463,Z3883,Z463,Z463⟩,Z1204,(R u6 Z1914 6),Z2839⟩,⟨⟨(R u6 Z651 6),Z3993,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1423 u91 91),(R u57 Z2081 57),(R u63 (R (R (R Z3237 u47 47) u59 59) u61 61) 63)⟩,⟨⟨Z856,Z4100,Z856,Z856⟩,(R u27 Z1540 27),Z2341,Z3498⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3742,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1091 70),Z1773,Z2736⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z3916,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,Z1272,Z1958,Z2889⟩,⟨⟨(R u71 Z714 71),Z4019,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1468,(R (R (R Z2166 u105 105) u110 110) u122 122),Z3317⟩,⟨⟨(R u27 Z900 27),Z4138,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1587,(R (R Z2459 u47 47) u64 64),Z3550⟩⟩⟩,⟨⟨⟨⟨Z35,Z3614,Z35,Z35⟩,Z978,Z1633,(R u57 Z2506 57)⟩,⟨⟨(R u1 Z373 1),Z3823,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1142 71),Z1846,Z2767⟩,⟨⟨Z580,Z3946,Z580,Z580⟩,(R u27 Z1334 27),Z2017,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z771,Z4046,Z771,Z771⟩,Z1499,(R Z2271 u107 107),Z3376⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3656,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1013,Z1661,(R Z2643 u113 113)⟩,⟨⟨Z437,Z3866,Z437,Z437⟩,Z1181,Z1884,Z2806⟩,⟨⟨Z625,(R Z3973 u60 60),Z625,Z625⟩,Z1392,Z2054,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u1 Z808 1),(R Z4084 u51 51),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1522,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3441⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3713,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1053 u69 69),Z1721,Z2700⟩,⟨⟨Z472,Z3896,Z472,Z472⟩,Z1213,(R u6 Z1921 6),(R Z2854 u127 127)⟩,⟨⟨(R u70 Z667 70),Z3999,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1433,Z2124,Z3304⟩,⟨⟨Z866,Z4114,Z866,Z866⟩,(R u63 (R u27 Z1547 27) 63),Z2346,Z3508⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3758,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1099 70),(R Z1794 u107 107),(R Z2750 u125 125)⟩,⟨⟨(R Z551 u44 44),Z3922,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1280,(R u7 Z1971 7),Z2899⟩,⟨⟨(R u71 Z723 71),Z4024,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1480 u89 89) u125 125),(R (R (R (R u43 Z2191 43) u44 44) u47 47) u59 59),Z3321⟩,⟨⟨Z925,(R Z4144 u60 60),Z925,Z925⟩,(R Z1610 u64 64),Z2468,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3575,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z948 u91 91),(R Z4156 u51 51),(R Z948 u91 91),(R Z948 u91 91)⟩,Z1617,Z2481⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3763,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1110,(R Z1821 u44 44),Z2755⟩,⟨⟨Z566,Z3930,Z566,Z566⟩,(R Z1294 u58 58),(R u71 Z1993 71),Z2905⟩,⟨⟨(R u71 Z732 71),Z4030,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1485,Z2260,Z3331⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3620,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z995,Z1638,(R (R (R u50 Z2563 50) u52 52) u58 58)⟩,⟨⟨(R u1 Z386 1),Z3828,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1152 71),Z1851,Z2782⟩,⟨⟨Z599,Z3954,Z599,Z599⟩,(R (R u27 Z1348 27) u59 59),Z2028,(R u123 Z3086 123)⟩,⟨⟨Z781,Z4055,Z781,Z781⟩,Z1509,Z2283,Z3385⟩⟩,⟨⟨⟨Z187,Z3666,Z187,Z187⟩,(R Z1027 u5 5),Z1693,Z2682⟩,⟨⟨Z450,Z3876,Z450,Z450⟩,Z1191,Z1895,(R u63 Z2820 63)⟩,⟨⟨(R u6 Z638 6),Z3980,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1416,(R u57 (R u43 Z2067 43) 57),(R (R Z3208 u110 110) u125 125)⟩,⟨⟨(R u65 Z824 65),Z4091,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1531,Z2333,Z3470⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3721,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1069 6),(R Z1744 u114 114),Z2716⟩,⟨⟨(R u43 Z481 43),Z3905,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u57 Z1225 57),(R u70 Z1935 70),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z686,(R Z4009 u60 60),Z686,Z686⟩,(R Z1451 u61 61),(R (R Z2140 u44 44) u58 58),Z3309⟩,⟨⟨Z892,(R Z4120 u60 60),Z892,Z892⟩,Z1562,Z2410,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z952,(R Z4162 u60 60),Z952,Z952⟩,Z1621,(R Z2485 u110 110)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3780,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1122 7),Z1830,(R u50 Z2759 50)⟩,⟨⟨Z570,(R Z3934 u60 60),Z570,Z570⟩,Z1312,(R u71 Z2000 71),Z2909⟩,⟨⟨Z749,Z4037,Z749,Z749⟩,Z1490,Z2264,Z3339⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3641,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1000,(R u1 Z1647 1),(R u123 Z2625 123)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3835,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1158,Z1866,Z2793⟩,⟨⟨Z609,Z3964,Z609,Z609⟩,(R u27 Z1378 27),Z2038,Z3097⟩,⟨⟨Z789,(R Z4060 u60 60),Z789,Z789⟩,Z1513,(R (R Z2299 u47 47) u61 61),Z3412⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3690,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1037,(R u50 Z1701 50),Z2692⟩,⟨⟨Z457,Z3880,Z457,Z457⟩,Z1198,Z1905,Z2835⟩,⟨⟨(R u6 Z647 6),Z3987,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1420,(R u57 (R u43 Z2076 43) 57),(R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z847,Z4097,Z847,Z847⟩,(R u27 Z1535 27),Z2337,Z3489⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3735,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1077 6),(R u43 Z1748 43),(R Z2726 u61 61)⟩,⟨⟨Z501,Z3911,Z501,Z501⟩,(R u57 (R u27 Z1232 27) 57),(R u70 Z1947 70),Z2886⟩,⟨⟨(R u7 Z697 7),Z4015,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1456,Z2158,(R Z3313 u127 127)⟩,⟨⟨(R Z897 u114 114),Z4135,(R Z897 u114 114),(R Z897 u114 114)⟩,(R Z1584 u127 127),Z2435,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3599,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z973 u52 52),Z1627,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3803,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1129 7),Z1839,(R u50 Z2764 50)⟩,⟨⟨Z577,Z3942,Z577,Z577⟩,(R (R Z1320 u89 89) u122 122),Z2005,(R u57 Z2927 57)⟩,⟨⟨Z760,Z4043,Z760,Z760⟩,Z1494,Z2268,Z3372⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3652,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1004,(R u1 Z1656 1),(R u123 Z2638 123)⟩,⟨⟨Z427,Z3841,Z427,Z427⟩,Z1172,Z1880,(R Z2802 u114 114)⟩,⟨⟨Z618,Z3970,Z618,Z618⟩,Z1386,Z2048,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z802 1),Z4079,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1518,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3433⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3708,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1045,(R u50 Z1710 50),(R Z2696 u114 114)⟩,⟨⟨Z466,Z3884,Z466,Z466⟩,Z1207,(R u6 Z1915 6),Z2844⟩,⟨⟨(R u6 Z653 6),Z3994,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1426 u91 91),(R u57 Z2083 57),Z3301⟩,⟨⟨(R u50 Z858 50),Z4104,(R u50 Z858 50),(R u50 Z858 50)⟩,(R u63 (R u27 Z1541 27) 63),Z2342,Z3500⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3746,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1093 70),Z1775,Z2742⟩,⟨⟨Z527,Z3917,Z527,Z527⟩,Z1274,(R u7 Z1962 7),Z2890⟩,⟨⟨(R u71 Z717 71),Z4020,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2167 u105 105) u122 122),Z3318⟩,⟨⟨(R u27 Z903 27),(R Z4141 u51 51),(R u27 Z903 27),(R u27 Z903 27)⟩,Z1590,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3563⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3615,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z979,Z1634,(R u50 Z2547 50)⟩,⟨⟨(R u1 Z376 1),Z3824,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1144 71),Z1847,Z2768⟩,⟨⟨Z583,Z3947,Z583,Z583⟩,(R (R u27 Z1344 27) u59 59),Z2019,(R (R u123 (R (R Z3050 u91 91) u107 107) 123) u127 127)⟩,⟨⟨Z772,Z4049,Z772,Z772⟩,Z1500,(R Z2273 u107 107),Z3378⟩⟩,⟨⟨⟨Z141,Z3658,Z141,Z141⟩,Z1017,(R u65 Z1670 65),Z2678⟩,⟨⟨Z440,Z3868,Z440,Z440⟩,Z1184,Z1886,(R u63 Z2808 63)⟩,⟨⟨(R Z627 u69 69),(R Z3974 u60 60),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1412,Z2059,Z3199⟩,⟨⟨(R u1 Z809 1),Z4085,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1523,(R (R Z2328 u105 105) u125 125),Z3443⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3715,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1057,Z1724,Z2703⟩,⟨⟨Z474,Z3897,Z474,Z474⟩,Z1214,(R u6 Z1923 6),(R Z2857 u127 127)⟩,⟨⟨(R u70 Z670 70),Z4000,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1436,Z2126,Z3305⟩,⟨⟨Z872,Z4115,Z872,Z872⟩,(R u63 Z1549 63),Z2348,Z3509⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3759,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1100 70),(R Z1797 u107 107),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R Z552 u44 44),Z3923,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1281,(R u7 Z1974 7),Z2900⟩,⟨⟨(R u71 Z726 71),(R Z4026 u51 51),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1481,(R (R (R (R u43 Z2193 43) u44 44) u47 47) u59 59),Z3323⟩,⟨⟨Z928,Z4145,Z928,Z928⟩,(R Z1611 u64 64),Z2469,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3577,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z949 u91 91),Z4158,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1618,(R Z2482 u110 110)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3775,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1113 7),(R (R Z1823 u44 44) u52 52),Z2756⟩,⟨⟨Z567,Z3931,Z567,Z567⟩,(R Z1295 u58 58),(R u71 Z1994 71),Z2906⟩,⟨⟨Z735,Z4032,Z735,Z735⟩,Z1486,Z2261,Z3333⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3625,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z996,Z1639,(R (R (R u50 Z2565 50) u52 52) u58 58)⟩,⟨⟨(R u65 Z396 65),Z3829,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1153 71),Z1852,Z2783⟩,⟨⟨(R Z601 u5 5),Z3956,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1375,Z2033,(R u123 Z3087 123)⟩,⟨⟨Z784,(R Z4057 u51 51),Z784,Z784⟩,Z1510,Z2285,Z3386⟩⟩,⟨⟨⟨Z188,Z3670,Z188,Z188⟩,Z1032,(R u50 Z1696 50),Z2683⟩,⟨⟨Z451,Z3877,Z451,Z451⟩,Z1193,(R Z1900 u69 69),(R u63 Z2821 63)⟩,⟨⟨(R u6 Z641 6),Z3981,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1417,(R u57 Z2070 57),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨(R u65 Z830 65),Z4093,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1532,Z2334,Z3472⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3722,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1071 6),(R Z1745 u114 114),(R Z2721 u61 61)⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z3906,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,(R u57 Z1226 57),(R u70 Z1938 70),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u7 Z688 7),(R Z4010 u60 60),(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1452 u61 61),(R (R Z2141 u44 44) u58 58),Z3310⟩,⟨⟨(R Z894 u114 114),Z4121,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1563,Z2412,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3591,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z953,Z4163,Z953,Z953⟩,Z1622,Z2486⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3782,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1124 7),Z1835,(R u50 Z2760 50)⟩,⟨⟨Z574,Z3935,Z574,Z574⟩,(R (R Z1317 u89 89) u122 122),(R u71 Z2002 71),Z2910⟩,⟨⟨Z752,Z4039,Z752,Z752⟩,Z1491,Z2265,Z3341⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3644,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1001,(R u1 Z1649 1),(R u123 Z2628 123)⟩,⟨⟨Z421,Z3837,Z421,Z421⟩,Z1163,Z1869,Z2794⟩,⟨⟨Z610,(R Z3967 u51 51),Z610,Z610⟩,(R u27 Z1380 27),Z2042,(R Z3104 u122 122)⟩,⟨⟨Z792,Z4061,Z792,Z792⟩,Z1514,(R (R Z2300 u47 47) u61 61),Z3415⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3691,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1039,Z1704,Z2693⟩,⟨⟨Z459,Z3881,Z459,Z459⟩,Z1200,(R u6 Z1909 6),Z2836⟩,⟨⟨(R u6 Z648 6),Z3988,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1421,(R u57 (R u43 Z2078 43) 57),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩,⟨⟨(R u50 Z849 50),Z4098,(R u50 Z849 50),(R u50 Z849 50)⟩,(R u63 Z1538 63),Z2339,Z3491⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3737,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1086 70),(R u43 Z1751 43),Z2729⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z3913,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,(R u57 Z1234 57),(R u70 Z1950 70),Z2887⟩,⟨⟨(R u7 Z700 7),Z4016,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1457,(R (R (R Z2164 u105 105) u110 110) u122 122),(R Z3314 u127 127)⟩,⟨⟨Z898,Z4136,Z898,Z898⟩,(R (R Z1585 u91 91) u127 127),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3602,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z975 u52 52),Z1628,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z368,Z3806,Z368,Z368⟩,(R u7 Z1130 7),Z1841,(R u50 Z2765 50)⟩,⟨⟨Z578,Z3944,Z578,Z578⟩,(R Z1321 u122 122),Z2011,(R u57 Z2928 57)⟩,⟨⟨Z761,Z4044,Z761,Z761⟩,Z1496,Z2269,Z3373⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3653,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1006,(R u1 Z1658 1),Z2639⟩,⟨⟨Z431,Z3854,Z431,Z431⟩,Z1176,Z1881,(R Z2804 u114 114)⟩,⟨⟨Z619,Z3971,Z619,Z619⟩,Z1387,Z2049,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z804 1),Z4081,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1519,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3434⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3710,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1048,Z1715,(R Z2697 u114 114)⟩,⟨⟨Z468,Z3885,Z468,Z468⟩,Z1210,(R u6 Z1918 6),Z2845⟩,⟨⟨(R u70 Z661 70),Z3997,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1428,Z2117,Z3302⟩,⟨⟨(R u50 Z860 50),(R Z4107 u51 51),(R u50 Z860 50),(R u50 Z860 50)⟩,(R u63 Z1543 63),Z2343,Z3501⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3749,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1095 70),Z1778,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z528,Z3918,Z528,Z528⟩,Z1275,(R u7 Z1965 7),Z2891⟩,⟨⟨(R u71 Z720 71),Z4021,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1477 u89 89) u125 125),(R (R (R Z2168 u105 105) u110 110) u122 122),Z3319⟩,⟨⟨(R u27 Z909 27),Z4142,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1595,Z2466,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3616,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z984,Z1635,(R u50 Z2548 50)⟩,⟨⟨(R u1 Z377 1),Z3825,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1146 71),Z1848,(R u50 Z2770 50)⟩,⟨⟨Z590,Z3948,Z590,Z590⟩,(R (R u27 Z1345 27) u59 59),Z2022,(R u123 Z3083 123)⟩,⟨⟨Z775,Z4050,Z775,Z775⟩,Z1502,(R Z2274 u107 107),Z3380⟩⟩,⟨⟨⟨Z161,Z3661,Z161,Z161⟩,Z1019,(R u65 Z1673 65),Z2679⟩,⟨⟨Z442,Z3873,Z442,Z442⟩,Z1186,Z1889,Z2810⟩,⟨⟨(R Z628 u69 69),Z3975,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1413,Z2060,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨(R u1 Z811 1),Z4086,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1525,Z2330,Z3445⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3716,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1060 6),Z1730,Z2704⟩,⟨⟨(R u27 Z477 27),Z3901,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1215,(R u6 Z1924 6),(R Z2858 u127 127)⟩,⟨⟨(R u70 Z673 70),(R Z4003 u51 51),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1440,Z2135,Z3306⟩,⟨⟨Z873,(R Z4117 u51 51),Z873,Z873⟩,(R u63 Z1550 63),Z2351,Z3510⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3760,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1102 70),(R Z1798 u107 107),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z557,Z3924,Z557,Z557⟩,(R Z1291 u58 58),(R u7 Z1977 7),Z2902⟩,⟨⟨(R u71 Z727 71),Z4027,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1482,(R (R (R u43 Z2194 43) u44 44) u59 59),Z3325⟩,⟨⟨Z931,(R Z4153 u51 51),Z931,Z931⟩,(R Z1612 u64 64),Z2470,Z3570⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
