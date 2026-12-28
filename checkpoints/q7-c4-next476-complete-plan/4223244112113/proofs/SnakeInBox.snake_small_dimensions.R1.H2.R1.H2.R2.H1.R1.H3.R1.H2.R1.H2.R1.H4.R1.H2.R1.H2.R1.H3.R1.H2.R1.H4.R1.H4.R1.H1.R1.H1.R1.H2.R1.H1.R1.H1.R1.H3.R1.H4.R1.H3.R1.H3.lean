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
private def s1473399 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 12885426193) (lf 286739) (lf 286739)) (lf 7315234859) (lf 6241755211) (lf 17248755897)) (node (node (lf 1450129) (lf 15704342600) (lf 1450129) (lf 1450129)) (lf 3959840787) (lf 1531274456545656852) (lf 3522841)) (node (lf 981886983952629915) (lf 35738222026797) (lf 139103053717661) (lf 3473749)) (node (lf 93469629776035) (lf 106115691389105) (lf 7584194605) (lf 3539327))) (node (node (node (lf 565253) (lf 92369177608216) (lf 565253) (lf 565253)) (lf 8707709976289488486564) (lf 14832738501) (lf 25636487230)) (node (node (lf 46732801187861) (lf 138554169589866) (lf 46732801187861) (lf 46732801187861)) (lf 3825524759) (lf 14564368537) (lf 3309867)) (node (lf 10805813397) (lf 95509714830349899919622172) (lf 123710025212121) (lf 3408225)) (node (lf 810742502000967812) (lf 13624713411) (lf 7584211051) (lf 589829))) (node (node (node (lf 684626317392527492) (lf 119858042454056) (lf 684626317392527492) (lf 684626317392527492)) (lf 16040452263) (lf 16040714439) (lf 3162371)) (node (lf 2080579607) (lf 3825541145) (lf 122060489179290) (lf 3359035)) (node (lf 10671579287) (lf 139100905971869) (lf 23891640356) (lf 3391851)) (node (lf 31338833174565) (lf 4899528771) (lf 131407344681134) (lf 1187975))) (node (node (node (lf 1433745) (lf 116560715481146) (lf 1433745) (lf 1433745)) (lf 132504104607919) (lf 6107603027) (lf 3195149)) (node (lf 6789122479188201341064) (lf 1531963) (lf 105181121517887267174711324) (lf 3408201)) (node (lf 106113677893785) (lf 4228341791) (lf 131407411765419) (lf 3449251)) (node (lf 10994736881380318609451) (lf 58829174300739) (lf 9445818464107210014928) (lf 15033171975)))) (node (node (node (node (lf 1597573) (lf 14227767313) (lf 1597573) (lf 1597573)) (lf 7315234853) (lf 7315529805) (lf 68726792364093)) (node (node (lf 5570207763) (lf 123159530176596) (lf 5570207763) (lf 5570207763)) (lf 11363464596172608782372) (lf 120960776315028) (lf 3277083)) (node (lf 4093878299) (lf 33539064504349) (lf 9298167940976811278492) (lf 3408215)) (node (lf 3557072931) (lf 7121298999747529801888) (lf 8389500973) (lf 1089553))) (node (node (node (lf 1613957) (lf 10201137176) (lf 1613957) (lf 1613957)) (lf 4228243499) (lf 5436465223) (lf 25636487230)) (node (lf 117108257235091) (lf 4228177943) (lf 51133398278171) (lf 3375413)) (node (lf 14832345237) (lf 139101174472891) (lf 141302345490593) (lf 3375461)) (node (lf 2751782947) (lf 46734412161093) (lf 7584211023) (lf 14630469637))) (node (node (node (lf 1417361) (lf 138549740404776) (lf 1417361) (lf 1417361)) (lf 35737416622121) (lf 53331750412361) (lf 3227907)) (node (lf 253975) (lf 35737953443865) (lf 68725718605909) (lf 3178813)) (node (lf 14966579351) (lf 9298023808194401632412) (lf 7449665575) (lf 3375473)) (node (lf 10920724719606218145800) (lf 581699) (lf 1657386792662171696) (lf 12080021511))) (node (node (node (lf 1695879) (lf 131953878499386) (lf 1695879) (lf 1695879)) (lf 132504104607913) (lf 680003) (lf 3326221)) (node (lf 7969822190145161560200) (lf 11584825526706189451290) (lf 123709890977949) (lf 3539273)) (node (lf 7084274890716363292816) (lf 106115691405471) (lf 129758144315562) (lf 3391869)) (node (lf 129204227498147) (lf 120410416455883) (lf 9445818464106941382832) (lf 16107044871)))) (node (node (node (node (lf 1335443) (lf 15033171985) (lf 1335443) (lf 1335443)) (lf 12684992683) (lf 100344827939109294114947140) (lf 1711436585126035516)) (node (node (lf 10403094675) (lf 123159932829786) (lf 10403094675) (lf 10403094675)) (lf 11363464596172608667668) (lf 5570617367) (lf 3227941)) (node (lf 6241394717) (lf 35738221977645) (lf 123710025195679) (lf 3539287)) (node (lf 3557138469) (lf 9445602264933327044768) (lf 139104127639757) (lf 11274616837))) (node (node (node (lf 319495) (lf 128653061865496) (lf 319495) (lf 319495)) (lf 11879702699) (lf 7449731143) (lf 141304224686305)) (node (lf 117108525703317) (lf 1396149973103722518) (lf 122610379350219) (lf 3506485)) (node (lf 2214846487) (lf 139100906021037) (lf 9445746397716005191888) (lf 3506533)) (node (lf 319523) (lf 97926090784102505085681668) (lf 7449960495) (lf 15704342533))) (node (node (node (lf 1679517) (lf 116560312827956) (lf 1679517) (lf 1679517)) (lf 62126769446953) (lf 62128917192777) (lf 3482023)) (node (lf 86871553228934) (lf 101716973658265) (lf 68725987057749) (lf 3408193)) (node (lf 53330676293663) (lf 4362592315) (lf 196819963920422) (lf 3482023)) (node (lf 128104984289417) (lf 40136939708425) (lf 132507192074449) (lf 12885426183))) (node (node (node (lf 927837191354318982) (lf 119859653066816) (lf 927837191354318982) (lf 927837191354318982)) (lf 434227) (lf 1744981) (lf 3260687)) (node (lf 10404224882845128286226) (lf 103916399583387) (lf 139103053766861) (lf 3391821)) (node (lf 1335331) (lf 35738356260913) (lf 68727060930667) (lf 3506557)) (node (lf 129205167055019) (lf 120410416439491) (lf 2105577) (lf 10200743953)))) (node (node (node (node (lf 1089541) (lf 16107044881) (lf 1089541) (lf 1089541)) (lf 15906250925) (lf 15906480331) (lf 140754468831420)) (node (node (lf 29138736029715) (lf 128657893703776) (lf 29138736029715) (lf 29138736029715)) (lf 103366442524820) (lf 22951804950) (lf 3424553)) (node (lf 10805813403) (lf 68723839311901) (lf 53332555735073) (lf 3277149)) (node (lf 99517413499043) (lf 5570601027) (lf 1080994218401956012) (lf 12482723845))) (node (node (node (lf 1368199) (lf 102265856147496) (lf 1368199) (lf 1368199)) (lf 11745452199) (lf 16040730831) (lf 17248952513)) (node (lf 7822122132367603810436) (lf 3825639465) (lf 122060556427466) (lf 3424567)) (node (lf 10805829787) (lf 139101174472885) (lf 9445746397715736690848) (lf 3424615)) (node (lf 95668787273862) (lf 954875284410613892) (lf 132507192090799) (lf 16912449541))) (node (node (node (lf 647199) (lf 131953475846196) (lf 647199) (lf 647199)) (lf 106114751783085) (lf 132506252353741) (lf 3211529)) (node (lf 10330428900450345598996) (lf 12953526441) (lf 68725718556749) (lf 3391811)) (node (lf 123705863954589) (lf 4362592303) (lf 1630363545496281162) (lf 3473779)) (node (lf 8560118009301034123400) (lf 1477224663142154248) (lf 132507057856689) (lf 14227767303))) (node (node (node (lf 401425) (lf 138551351017536) (lf 401425) (lf 401425)) (lf 483379) (lf 12544200348022960848916) (lf 3277077)) (node (lf 120409073901723) (lf 103366643761306) (lf 123709890928797) (lf 3342673)) (node (lf 10699336765825203077155) (lf 11806208975238779568160) (lf 68726792478797) (lf 3408255)) (node (lf 1053944579064430763) (lf 1053955576194228418) (lf 1908921) (lf 12080021521))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12886089792) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288703013) (lf 7315497035) (lf 15638143161)) (node (node (lf 1712273) (lf 16107044936) (lf 1712273) (lf 1712273)) (lf 1482805) (lf 121510599237829) (lf 3162395)) (node (lf 1286173) (lf 35738222026781) (lf 9298167940976811344076) (lf 3490133)) (node (lf 1351717) (lf 106115691323553) (lf 68727060930637) (lf 1105925))) (node (node (node (lf 1122437) (lf 98966247473176) (lf 1122437) (lf 1122437)) (lf 3288719403) (lf 15906480325) (lf 3129406)) (node (node (lf 83417800140907063963435012) (lf 138554572243056) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4228276263) (lf 15101272217) (lf 3178801)) (node (lf 12684894365) (lf 106115557187765) (lf 123710025212065) (lf 3440993)) (node (lf 810742502202318980) (lf 111063963566275) (lf 7584211051) (lf 1089608))) (node (node (node (lf 756683911430455428) (lf 123156577386536) (lf 756683911430455428) (lf 756683911430455428)) (lf 16040583343) (lf 16040845519) (lf 3187075)) (node (lf 2080579607) (lf 35737953542185) (lf 1810525) (lf 3391803)) (node (lf 12819095707) (lf 7084401006900703232156) (lf 23891312676) (lf 3441003)) (node (lf 31339370061861) (lf 5302198343) (lf 1974385) (lf 10201653272))) (node (node (node (lf 1695889) (lf 119859250413626) (lf 1695889) (lf 1695889)) (lf 106114751766697) (lf 5704933443) (lf 3244301)) (node (lf 7969714099905612644488) (lf 34638576115739) (lf 123709890978005) (lf 3424585)) (node (lf 123705863938201) (lf 516143) (lf 130857723322570) (lf 3187075)) (node (lf 102816082665643) (lf 12175256455500821782594) (lf 9445818464107210014896) (lf 15033491552)))) (node (node (node (node (lf 1204359) (lf 14228267092) (lf 1204359) (lf 1204359)) (lf 7315365933) (lf 6241755205) (lf 208915598770268)) (node (node (lf 1812127763) (lf 128657088397396) (lf 1812127763) (lf 1812127763)) (lf 11363464596172608782356) (lf 118761551593620) (lf 3211553)) (node (lf 6241361947) (lf 68723570860085) (lf 9298154428528259072156) (lf 3424599)) (node (lf 29140078370853) (lf 9445602264933595545776) (lf 139104396091627) (lf 1187973))) (node (node (node (lf 1105927) (lf 116558433779736) (lf 1105927) (lf 1105927)) (lf 4228243495) (lf 7449747535) (lf 17249050865)) (node (lf 99516339626131) (lf 1396149973103820838) (lf 1558296054712647754) (lf 3391797)) (node (lf 14832607389) (lf 103916399665325) (lf 123709890961617) (lf 3391845)) (node (lf 3154452519) (lf 5167980613) (lf 7584210991) (lf 14630821978))) (node (node (node (lf 1679505) (lf 102266661453876) (lf 1679505) (lf 1679505)) (lf 62125695688745) (lf 62128917192783) (lf 3260675)) (node (lf 87421443301523) (lf 106115288703145) (lf 51133398294557) (lf 3277117)) (node (lf 14966841503) (lf 9298023808193998979228) (lf 24025874502) (lf 3408241)) (node (lf 10920724719606218129416) (lf 647239) (lf 1657386792661942320) (lf 12080701492))) (node (node (node (lf 1433759) (lf 138550948364346) (lf 1433759) (lf 1433759)) (lf 7084346957107568115856) (lf 679955) (lf 3162383)) (node (lf 1269787) (lf 11584834533905444192282) (lf 121510733455565) (lf 3162443)) (node (lf 8264866511433774596240) (lf 105565935485086) (lf 130857655943338) (lf 3416479)) (node (lf 129205167038635) (lf 120410282221763) (lf 9445818463007429755056) (lf 16107233392)))) (node (node (node (node (lf 1597587) (lf 15033573472) (lf 1597587) (lf 1597587)) (lf 15906218155) (lf 14027432139) (lf 141304224522429)) (node (node (lf 10403111059) (lf 128657491050586) (lf 10403111059) (lf 10403111059)) (lf 103916265447573) (lf 22951903302) (lf 3309861)) (node (lf 4093878293) (lf 35738221977629) (lf 123160269275294) (lf 3359067)) (node (lf 88253503491431971867082756) (lf 9445602263833815416992) (lf 139104127639725) (lf 11275378728))) (node (node (node (lf 581639) (lf 131951596797976) (lf 581639) (lf 581639)) (lf 11879702695) (lf 12322920481182758551622) (lf 141304224686273)) (node (lf 117110136316053) (lf 1396149972701069334) (lf 122610379350171) (lf 3522869)) (node (lf 4228128799) (lf 139100906021021) (lf 8302034753247350751392) (lf 3539301)) (node (lf 385063) (lf 117111747289283) (lf 909391) (lf 15704563818))) (node (node (node (lf 1679533) (lf 119858847760436) (lf 1679533) (lf 1679533)) (lf 91880723694654925561987088) (lf 101553901283135817486237712) (lf 3514795)) (node (lf 1253401) (lf 12416622761) (lf 53332555767837) (lf 3440961)) (node (lf 53330676293661) (lf 4362592303) (lf 16175145129) (lf 3359091)) (node (lf 8560118009301034123428) (lf 1477224663142154308) (lf 132507192074417) (lf 12886007872))) (node (node (node (lf 1187857) (lf 123158187999296) (lf 1187857) (lf 1187857)) (lf 3959857203) (lf 46734814781461) (lf 3293455)) (node (lf 10404368998033204142098) (lf 105015911211163) (lf 139103053766813) (lf 3490127)) (node (lf 2617548835) (lf 35738356260897) (lf 8389501035) (lf 3539325)) (node (lf 129205167022243) (lf 129207314800843) (lf 2105561) (lf 10201735192)))) (node (node (node (node (lf 73733) (lf 16107315312) (lf 73733) (lf 73733)) (lf 12684992677) (lf 14027432133) (lf 140754468700348)) (node (node (lf 46732801122323) (lf 131956428636256) (lf 46732801122323) (lf 46732801122323)) (lf 101167217803412) (lf 188021991850006) (lf 3457321)) (node (lf 10537361557) (lf 68723570810925) (lf 193520556802128) (lf 3342685)) (node (lf 99517413531813) (lf 5033746499) (lf 1135037413930401964) (lf 12483338298))) (node (node (node (lf 1630343) (lf 105564391079976) (lf 1630343) (lf 1630343)) (lf 12819226795) (lf 14966972619) (lf 17248821441)) (node (lf 7822230220957683957892) (lf 3825639449) (lf 122060556427418) (lf 3473719)) (node (lf 10805829783) (lf 139101174472877) (lf 9445746396616225063072) (lf 3457383)) (node (lf 95668720124038) (lf 116561924366468) (lf 131957436268750) (lf 16912523388))) (node (node (node (lf 647215) (lf 138550545711156) (lf 647215) (lf 647215)) (lf 132503030849709) (lf 1008921229322190992) (lf 3227913)) (node (lf 10330428896601853558792) (lf 12953526425) (lf 68725718556701) (lf 3178821)) (node (lf 106113677910169) (lf 4362592287) (lf 1630363545496281130) (lf 3506547)) (node (lf 8560118009301034107016) (lf 1477224663142137864) (lf 141303419314385) (lf 14228185172))) (node (node (node (lf 663569) (lf 14227767368) (lf 663569) (lf 663569)) (lf 417827) (lf 1531274456545771540) (lf 3375385)) (node (lf 120409073868947) (lf 104466155389082) (lf 139103322218701) (lf 3375445)) (node (lf 11208532131) (lf 11806208975238779502624) (lf 68726792478765) (lf 3441023)) (node (lf 1053944579064422562) (lf 1679437) (lf 1777849) (lf 12080783412))))) (node (node (node (node (node (lf 1204357) (lf 589841) (lf 1204357) (lf 1204357)) (lf 4094042157) (lf 5436448837) (lf 140753059381432)) (node (node (lf 1812111379) (lf 16912449608) (lf 1812111379) (lf 1812111379)) (lf 33538661834789) (lf 121510330671253) (lf 3195163)) (node (lf 2214830107) (lf 68723839311931) (lf 8265136760400524181660) (lf 3539285)) (node (lf 29139809902627) (lf 106115557171377) (lf 68727060930605) (lf 1089543))) (node (node (node (lf 1220741) (lf 102264782405656) (lf 1220741) (lf 1220741)) (lf 3288719399) (lf 15906611405) (lf 25636487230)) (node (lf 83418980732527781374738436) (lf 4228276247) (lf 123159866671256) (lf 3211569)) (node (lf 14832378013) (lf 106115557187757) (lf 123710025179345) (lf 3490145)) (node (lf 1368103) (lf 1613893) (lf 925807) (lf 14227767301))) (node (node (node (lf 9887797121271134814212) (lf 128654135607336) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 8781505959783715651750) (lf 8781650092566125297862) (lf 3195139)) (node (lf 204823) (lf 35737953542169) (lf 53332555817045) (lf 3440955)) (node (lf 14966579355) (lf 9298023808194401697964) (lf 195720318058532) (lf 3457387)) (node (lf 10920724719606218145828) (lf 5302198343) (lf 62129722499121) (lf 11274616839))) (node (node (node (lf 1302663) (lf 123157785346106) (lf 1302663) (lf 1302663)) (lf 132503030833321) (lf 5704933395) (lf 3260685)) (node (lf 7969822186296669536392) (lf 11584834534455804051498) (lf 123709890977997) (lf 3457353)) (node (lf 123708011454621) (lf 516127) (lf 130857723322538) (lf 3219847)) (node (lf 129204361732267) (lf 12175328513094859710530) (lf 8892402629997261095088) (lf 15704342535)))) (node (node (node (node (lf 1335431) (lf 14630469649) (lf 1335431) (lf 1335431)) (lf 11879686315) (lf 7315497029) (lf 208915598770236)) (node (node (lf 5570256915) (lf 131955623329876) (lf 5570256915) (lf 5570256915)) (lf 11363446580124630417428) (lf 120960574849172) (lf 3277089)) (node (lf 2214830101) (lf 68723570860077) (lf 9298167940976408625308) (lf 3473751)) (node (lf 3020234789) (lf 9445602264933595545760) (lf 132507057873101) (lf 10200743941))) (node (node (node (lf 73735) (lf 119856968712216) (lf 73735) (lf 73735)) (lf 7449468967) (lf 5302214727) (lf 17249050849)) (node (lf 117110136283283) (lf 1396149973103820822) (lf 1558296054712647706) (lf 3424565)) (node (lf 1302559) (lf 103916399665309) (lf 123709890896033) (lf 3424613)) (node (lf 3154452519) (lf 5704851525) (lf 909419) (lf 15033171973))) (node (node (node (lf 1286277) (lf 105565196386356) (lf 1286277) (lf 1286277)) (lf 35737416605737) (lf 53331750395977) (lf 3416479)) (node (lf 83573018345606) (lf 106115288703129) (lf 68725718605901) (lf 3350935)) (node (lf 8191210140627843104918) (lf 1564735) (lf 24025874470) (lf 3441009)) (node (lf 128104447402121) (lf 13356253318) (lf 1657386792527724592) (lf 12482723847))) (node (node (node (lf 1695903) (lf 12885491776) (lf 1695903) (lf 1695903)) (lf 8855234388183685070992) (lf 6107586627) (lf 3211535)) (node (lf 50031738724379) (lf 105016045559979) (lf 139103053766869) (lf 3244363)) (node (lf 8265006124671624773776) (lf 105015844126878) (lf 1941613) (lf 3441021)) (node (lf 102816082649251) (lf 129206375243971) (lf 679987) (lf 16912449543)))) (node (node (node (node (lf 1597603) (lf 15704342545) (lf 1597603) (lf 1597603)) (lf 11879686309) (lf 13758980293) (lf 139104127525053)) (node (node (lf 84672462880915) (lf 131956025983066) (lf 84672462880915) (lf 84672462880915)) (lf 103915996881045) (lf 22951903254) (lf 3375401)) (node (lf 6241361941) (lf 68723839311925) (lf 122610177917086) (lf 3391835)) (node (lf 95119098552483) (lf 1597507) (lf 139104396091597) (lf 12080021509))) (node (node (node (lf 1122439) (lf 138548666662936) (lf 1122439) (lf 1122439)) (lf 12819243183) (lf 14027448523) (lf 141304224555201)) (node (lf 117110136348821) (lf 1515577) (lf 121510733373595) (lf 3359031)) (node (lf 2080595991) (lf 106115557138605) (lf 9445746397716005191840) (lf 3359079)) (node (lf 96218610196643) (lf 112163408068740) (lf 909359) (lf 16107044869))) (node (node (node (lf 918828892453732484) (lf 123157382692916) (lf 918828892453732484) (lf 918828892453732484)) (lf 91882494582086001678942224) (lf 101553901350691461298487312) (lf 3547567)) (node (lf 18143619768341) (lf 12416622745) (lf 68725987057741) (lf 3522881)) (node (lf 53330676293657) (lf 4362592287) (lf 16108036264) (lf 3391859)) (node (lf 8560081976655523119240) (lf 12101424440460528091144) (lf 141303419347177) (lf 589831))) (node (node (node (lf 139273) (lf 128655746220096) (lf 139273) (lf 139273)) (lf 3557187619) (lf 51132995510293) (lf 3178773)) (node (lf 120407194837147) (lf 104466222637226) (lf 123709890928845) (lf 3178833)) (node (lf 2885984291) (lf 35738356162593) (lf 7315742797) (lf 3359103)) (node (lf 837765199746654370) (lf 129207314768067) (lf 2105529) (lf 11274616849)))) (node (node (node (node (lf 172037) (lf 16912449553) (lf 172037) (lf 172037)) (lf 15906218149) (lf 14832771277) (lf 139104060407996)) (node (node (lf 29139004497941) (lf 138553498501216) (lf 29139004497941) (lf 29139004497941)) (lf 103366241058964) (lf 15101272277) (lf 3522857)) (node (lf 12684861595) (lf 68723570810909) (lf 193520556802080) (lf 3318163)) (node (lf 774711505958748292) (lf 11880072519325024026691) (lf 1135039063399170220) (lf 12885426181))) (node (node (node (lf 40134926082057) (lf 11274879016) (lf 40134926082057) (lf 40134926082057)) (lf 16040452267) (lf 16040714443) (lf 141303419248833)) (node (lf 1237015) (lf 4362543145) (lf 999920078253801626) (lf 3506487)) (node (lf 12819112095) (lf 139101174472861) (lf 7315431461) (lf 3506535)) (node (lf 1384489) (lf 1630279) (lf 131957436268718) (lf 1187847))) (node (node (node (lf 9961593105864873607174) (lf 105565599039546) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 106114751783081) (lf 1080978823360118928) (lf 3326217)) (node (lf 10330428900450345598984) (lf 12416524441) (lf 105180088500219139439820828) (lf 3227973)) (node (lf 123705863954585) (lf 516155) (lf 131407546245323) (lf 3539315)) (node (lf 1400875) (lf 1663051) (lf 141303419314353) (lf 14630469639))) (node (node (node (lf 1187977) (lf 14630469704) (lf 1187977) (lf 1187977)) (lf 417811) (lf 1531270608053633044) (lf 3424537)) (node (lf 837756402579759250) (lf 1548349) (lf 139103322218653) (lf 3391829)) (node (lf 11476967587) (lf 11806208975238511067168) (lf 8389533805) (lf 3473791)) (node (lf 1417261) (lf 5436448843) (lf 17248887001) (lf 12482723857))))) (node (node (node (node (node (lf 1335429) (lf 1187912) (lf 1335429) (lf 1335429)) (lf 4094009381) (lf 6241787981) (lf 2072701)) (node (node (lf 3422724115) (lf 119860995244116) (lf 3422724115) (lf 3422724115)) (lf 33538661834773) (lf 120960776315076) (lf 3244315)) (node (lf 1946378261) (lf 33539064504365) (lf 9298167940976811344028) (lf 3359063)) (node (lf 2751766563) (lf 106115557105825) (lf 8389501005) (lf 1187845))) (node (node (node (lf 1351813) (lf 105563317338136) (lf 1351813) (lf 1351813)) (lf 7449485359) (lf 8707854109071898132676) (lf 25636487230)) (node (lf 99516071190675) (lf 3422871575) (lf 1794139) (lf 3260721)) (node (lf 12684861589) (lf 106115557187741) (lf 123710025113761) (lf 3514795)) (node (lf 2751782947) (lf 5704818755) (lf 7584211023) (lf 14228168788))) (node (node (node (lf 1286289) (lf 131952670539816) (lf 1286289) (lf 1286289)) (lf 1450033) (lf 1712209) (lf 3219847)) (node (lf 188435) (lf 31339638497305) (lf 68725987057755) (lf 3522875)) (node (lf 12819095703) (lf 9298023808194401697948) (lf 195720318058532) (lf 3285391)) (node (lf 10920724715757726105608) (lf 598087) (lf 1657386792662171728) (lf 11275395112))) (node (node (node (lf 1433735) (lf 128655343566906) (lf 1433735) (lf 1433735)) (lf 132504104607917) (lf 745555) (lf 3293453)) (node (lf 7969822190145161576584) (lf 11584834534455804051482) (lf 139103322218715) (lf 3490121)) (node (lf 123708011454617) (lf 106115691405487) (lf 1071986469458493610) (lf 3375485)) (node (lf 102815948431523) (lf 12175328519692063703115) (lf 9445818464107209818288) (lf 15704580202)))) (node (node (node (node (lf 1597575) (lf 14630920282) (lf 1597575) (lf 1597575)) (lf 11611234469) (lf 7315628109) (lf 208915598639164)) (node (node (lf 10134659219) (lf 138552693194836) (lf 10134659219) (lf 10134659219)) (lf 11363464594523139899412) (lf 990910679573102740) (lf 3522851)) (node (lf 4093911069) (lf 68723570860061) (lf 123710025195727) (lf 3490135)) (node (lf 3557105701) (lf 9445602264933595480224) (lf 132507057873069) (lf 10201636888))) (node (node (node (lf 188423) (lf 123155503644696) (lf 188423) (lf 188423)) (lf 7449600047) (lf 7449731147) (lf 17249050817)) (node (lf 99516339658901) (lf 1396146674166186006) (lf 1558295504352788506) (lf 3473717)) (node (lf 2214846491) (lf 139100906021045) (lf 123709622460577) (lf 3457381)) (node (lf 335911) (lf 5704884293) (lf 7449960527) (lf 15033475168))) (node (node (node (lf 1417373) (lf 12080185396) (lf 1417373) (lf 1417373)) (lf 62126769446957) (lf 62128917192781) (lf 3449251)) (node (lf 86871620378758) (lf 12953526453) (lf 53332555767885) (lf 3375425)) (node (lf 1318945) (lf 4362592315) (lf 24025546790) (lf 3457393)) (node (lf 97318121808009) (lf 13826056326) (lf 132507192107241) (lf 12483354682))) (node (node (node (lf 1695919) (lf 116561118134336) (lf 1695919) (lf 1695919)) (lf 8855301943827497320592) (lf 6107586579) (lf 3244303)) (node (lf 50031738707987) (lf 105016045559963) (lf 121510733455517) (lf 3342667)) (node (lf 8265006124671490523280) (lf 1581121) (lf 7584194667) (lf 3473789)) (node (lf 129204361715875) (lf 129207314784459) (lf 24830951474) (lf 16912539772)))) (node (node (node (node (lf 873787397950718084) (lf 15704662122) (lf 873787397950718084) (lf 873787397950718084)) (lf 12685025453) (lf 14832738507) (lf 140754468831452)) (node (node (lf 1220629) (lf 138553095848026) (lf 1220629) (lf 1220629)) (lf 103366442524836) (lf 188021991850006) (lf 3408169)) (node (lf 6241624093) (lf 68723839311917) (lf 1843297) (lf 3440987)) (node (lf 99517145063587) (lf 5033730115) (lf 139104396091565) (lf 12080685108))) (node (node (node (lf 1237127) (lf 98967321215016) (lf 1237127) (lf 1237127)) (lf 16040468655) (lf 14966989007) (lf 17248952545)) (node (lf 6641530511650192507012) (lf 4362543157) (lf 122610245001371) (lf 3408183)) (node (lf 4228112407) (lf 106115557138589) (lf 9445746397716005126304) (lf 3408231)) (node (lf 92370185240710) (lf 116561454579844) (lf 132507192090831) (lf 16107217008))) (node (node (node (lf 385055) (lf 128654940913716) (lf 385055) (lf 385055)) (lf 91882494649641645491191824) (lf 132506252353743) (lf 3383707)) (node (lf 10330320810210796666888) (lf 106115288604825) (lf 68725987057693) (lf 3547567)) (node (lf 87045020344130017658339344) (lf 532543) (lf 1925227) (lf 3424627)) (node (lf 8560118005452542083208) (lf 1477220814650114056) (lf 132507057856721) (lf 1105992))) (node (node (node (lf 270353) (lf 131954281152576) (lf 270353) (lf 270353)) (lf 3557187603) (lf 1531274456545771588) (lf 3227925)) (node (lf 120409073885339) (lf 104466222637210) (lf 139103322218709) (lf 3211601)) (node (lf 2886000675) (lf 11806208975238779568176) (lf 7315742765) (lf 3383707)) (node (lf 1053937981860438178) (lf 981897982156300482) (lf 1908953) (lf 11275477032)))) (node (node (node (node (lf 303109) (lf 16912621692) (lf 303109) (lf 303109)) (lf 15906349229) (lf 15906513101) (lf 3129454)) (node (node (lf 46732801155093) (lf 131957099724906) (lf 46732801155093) (lf 46732801155093)) (lf 846777897163456660) (lf 123709622493337) (lf 3162411)) (node (lf 14832345243) (lf 95507501207548606221221916) (lf 193520556703776) (lf 3375457)) (node (lf 810740302977712260) (lf 13356277955) (lf 1957999) (lf 12885991488))) (node (node (node (lf 79791760533807327459983364) (lf 116559507521576) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12819226791) (lf 14966972615) (lf 1157563658807279808)) (node (lf 1677910035) (lf 4362543129) (lf 120960977551514) (lf 3522871)) (node (lf 14966595743) (lf 139100905971885) (lf 23891640388) (lf 3539303)) (node (lf 26940786663461) (lf 4899528771) (lf 131957436039342) (lf 1105937))) (node (node (node (lf 1302673) (lf 12482838586) (lf 1302673) (lf 1302673)) (lf 132503030849705) (lf 696403) (lf 3178765)) (node (lf 119307817394325) (lf 864792845361676440) (lf 105181121531399715726917660) (lf 3375433)) (node (lf 123708011454623) (lf 4228341807) (lf 130307900137643) (lf 3252619)) (node (lf 10994736874783114616866) (lf 43435877294147) (lf 132506789224625) (lf 14630838362))) (node (node (node (lf 1319057) (lf 15033172040) (lf 1319057) (lf 1319057)) (lf 3959840803) (lf 12544200348022960848916) (lf 3490073)) (node (lf 981871590655615122) (lf 35738222026805) (lf 139103053717709) (lf 3424597)) (node (lf 11476983971) (lf 11806208974138999439392) (lf 7584194637) (lf 3506559)) (node (lf 3020251173) (lf 5167996997) (lf 17248886969) (lf 12483436602))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa6a452c0b30915 0x2b424548a7832e 0x22ae1d085629153 0x182c456c64f0ed9) (w 0x22c6336805c915f 0x17432287650cd9 0x6c40d988b38006 0x22d61f883a28367)) (q (w 0x183245bc3ad10fd 0x22ee2be88b9862a 0xbda45ec35d0c41 0x164402a48bf8646) (w 0x1cd42a548c18b26 0x19ac3b186f49187 0x231e0c18540918b 0x197a464c7770d69))) (q (q (w 0x232e02286410ec6 0xfd42b448cd8006 0x19063208002919f 0x1982468c5a10a99) (w 0x234e02286478c8e 0xfbc02a48d58cda 0x236611f818091af 0x15ac10f841900a9)) (q (w 0xccc46048db8aca 0x237e278805491bb 0x232e00181911195 0x1bea461c6571185) (w 0x1aac14548e18cae 0xf1c43f48e38c9a 0x22de45b888891cb 0x11ec473c8e10e0d)))) (q (q (q (w 0x23ae04f88e9892a 0xab2476c1af0555 0x194439748ef818a 0x12ea479c53f11e3) (w 0x52c25d48f581f6 0x25c23d48f785ee 0x23ee3a8873a91f3 0x31c0d948fd8d76)) (q (w 0x106430b48ff8192 0x240e3bb86949203 0x152482c419097d 0x1562483c4190426) (w 0x15bc2ad49098ae6 0x24360f9856a9217 0x1b6e37587630db5 0xde4487c0d50559))) (q (q (w 0x1aa436786b90516 0x1dd43bd86570c9e 0x105c480491184e2 0x244e23085ee9203) (w 0x15248ac3ad0a85 0x122c14c812b0842 0x1ddc39a49178912 0x153c48dc6a91233)) (q (w 0x9c415c81af051a 0x9cc1858288923b 0x248619c8392923f 0x11f223cc4790f49) (w 0x1d843bd492388c2 0x124a493c70b124b 0x194c37349298796 0x7c00e828c8dcf))))) (q (q (q (q (w 0x1b0632b86c09257 0x131c307492d85ca 0x24c63bb8774925f 0x1bf2499c8f10d5d) (w 0x1c9c35849358ed6 0x24e61468703126f 0x24ee39787510e01 0x194c381493d88fa)) (q (w 0x250619d8054927f 0xb644a1c26903b1 0x1ace32a86b2928b 0x18824a3c4e30975) (w 0x1cda4a4c6570eea 0x1a540e3494b8c9a 0x150a35ac6b50cae 0x1abc4a6c6510e5e))) (q (q (w 0x248a4a7c021003e 0x1da2491c021003a 0x13fc30b49518ed6 0x2556268848092a7) (w 0x17bc35487770ea5 0x1a6e328869a92af 0x11f24acc3050c1d 0x8400e895b88be)) (q (w 0x257e19782f692bb 0x258632b87750c45 0x1aa24b1c5530f69 0x1d94342496592c2) (w 0x154c0d787908d0b 0x1a0e3b1868292cf 0x18824b4c7290a85 0x1c9c33f496b924a)))) (q (q (q (w 0x25b62cb80548cff 0x1ed2395c76b0e55 0x6c4b383db08a2 0x1dac35549678042) (w 0xc8636483208d57 0x1b42215c42b0c3d 0x23843ba46c98d56 0x25be327872291c3)) (q (w 0x15324b8c9310e3d 0x16942a549738b4a 0x1bfa4bbc3c712eb 0x22b43564979915a) (w 0x25f62ca896c92f7 0x25fe010801f0a85 0x183a4c0c93d1229 0x24c4394498392f6))) (q (q (w 0x1a663b08698930b 0x1a724c3c5b30c3d 0xce430d469d8caa 0x262e2be860a9313) (w 0xf6c3c8845112c5 0x7c00d8967038e 0x1b8637086970042 0x1abc328872f0a89)) (q (w 0xce42b687950522 0x1ee430d861705fa 0x7424084c309a2 0x1c82148c021003e) (w 0x25fa240c6fd0ed6 0xc2c173472f8e5e 0x259e191829692c7 0x2556010801d12a9)))))) (q (q (q (q (q (w 0x152a4c6c57d0c19 0x2464394498f878e 0xa6410d829a9323 0x1e1c00c80b3122e) (w 0x25744708622922f 0x265625089938f4a 0xd5c4ca89171325 0x264e062878d05aa)) (q (w 0x193637e864d0dc1 0x114437f896f0a35 0x1e943d0895d09a2 0x238430f46e18942) (w 0x1e942d2895d0dfb 0x1ed437082d5122e 0x18bc31c87ad0f72 0x1e74062878d0c76))) (q (q (w 0x1ddc38346e19326 0x2656473849292df 0x1eb41e3845f0522 0x128425187a50f42) (w 0x193414849978c0a 0x128c3d287a10f5a 0x1e3416a89970942 0x19443974291818a)) (q (w 0x245c3d2895d0e02 0x264c3ce86e10522 0xa46062878d05aa 0x124a326c7610e15) (w 0xf1c3118651924e 0x1cbe1ab86228dc3 0x74138894f0519 0xa461488795003e)))) (q (q (q (w 0x245e32b87350a9d 0xf1c4bf89910a9d 0x24c43b3494f8f42 0x124a4cbc60b1327) (w 0x26661e386570e0e 0xa4614882a1129d 0x1882150c94d0e01 0x89c1be494d86ae)) (q (w 0x266e1ae8622929f 0x762372c7510dc9 0x10944b6499d8482 0x167c30f496d824a) (w 0x10f421a85e8933f 0x237e27988de9343 0x268e30b86190676 0x237c02a833d0c35))) (q (q (w 0x26964d185970b2a 0x166a4d3c4210771 0x26a6212805509fa 0x22f24a0c33d1281) (w 0x183c3b386570eea 0x1864280897c9357 0x16544a949ad8c36 0x254e31989ad1282)) (q (w 0xd161a3804f0689 0xd1e1d084150771 0x18921dcc7630dd5 0x24ec23b462586a2) (w 0x1cb2375c3ad0a7e 0xeb4457c53f115e 0x26be04f828a9277 0x11ea4d8c3150c1d))))) (q (q (q (q (w 0x182a4d9c771127e 0xf1c24949b58ae6 0x19063218640936f 0x14fa321c34d05e9) (w 0x27c23d49b9875a 0x1124dec45f1377 0xbfc1bc465f8cbe 0x256e04f895a937f)) (q (w 0xab24e0c09d0515 0x230c3a449c384e2 0x27161e384510b8e 0x1724e3c0c5092d) (w 0x1d9432248d591aa 0x125c1e880da8c8b 0x27262b7853e87a3 0x272e155896b0d71))) (q (q (w 0x185a4e6c2790bdd 0xd5c15649cf8c56 0x274e2b9860c93a3 0x27562ba83af0a7d) (w 0xab24ebc1af0a9d 0x19024ecc0c5069e 0xeac29f49db88d2 0x277e2d6854c93bb)) (q (w 0xd741c783290ffd 0x11442e649e1869a 0x279622885c693c7 0x1722456c8ad0e59) (w 0x70c2e449e7837e 0x17c1b683908387 0x27a6040807f00c2 0x274a4f5c5a30c3d)))) (q (q (q (w 0x1d4c4e649ed915a 0x25e430849ef8cae 0x25e622f84d108f6 0xf1c4f8c5ad0a95) (w 0x195c394854093e7 0x195436a49f58eea 0x1b561a886228cab 0x187a4fbc3f90981)) (q (w 0x186a4fcc5a313ea 0x117c23d49fb89ce 0x27e62b789f893fb 0x146a4ffc96f0d51) (w 0x117c23b4a0188a2 0x281606284949407 0x1ca4503c6570e0e 0x282e1d684769413))) (q (q (w 0xa2a506c2510b91 0x281c37d49ff93fe 0x27c14c87fa940f 0x117c4744a0f812e) (w 0x3a2474c0bd012e 0x1f0447480cf05aa 0x23a603f807d00be 0x1252508c1af055d)) (q (w 0x284e35e86530e1e 0xad416e87f71422 0x344138808f01d2 0x1fc03e805f0f82) (w 0x1fec05e880b08be 0x284447587f29423 0x23a43fd80bd08be 0x1472474c80b0986))))))) (q (q (q (q (q (q (w 0x23ae38386570e3e 0x28460628155092a 0x1af40d783570561 0x31424a870f0ca6) (w 0xb3c3f987f71006 0xad422f82d505a6 0x285e0c78542942b 0x286604f8a0713f9)) (q (w 0x28543fd8a1b88be 0x26564ca89fc943b 0x1ac4329870313f9 0x9c4405818f051a) (w 0x38c16e80970fee 0x28543fd8a1d0fe6 0x130c03f807d056a 0x183a329c8e91016))) (q (q (w 0x27f45078a1585fa 0x207c32b86fb0ece 0x145450284e70e0e 0x130c031805f0a26) (w 0x194c07387f308be 0x202c03e88e900fe 0x239c23b45218a42 0x194e1e383ad0926)) (q (w 0x1dac3aa470788be 0x1d4c2f748e78e12 0x1c9c35e48e98cae 0x6c42a64a0f8e1e) (w 0x287e17b87fe943b 0x18c02f85210a25 0x167c2b188168a43 0xa2449989149443)))) (q (q (q (w 0x1d8439c4933831e 0x1ae2512c77b1447 0x289e3bd86b98ec2 0x28a61ab872f0556) (w 0x15324a5c94b0ea9 0x27c1464a2b835e 0x28be2b6853e945b 0x187a518c56d0ac5)) (q (w 0x1ce43278a338ef6 0x28de2d2861e946b 0x122a51cc18f0a81 0x186251dc097074a) (w 0x12b251ec2fd0ada 0x9c41444a3f81d6 0x290e0c782889483 0x187a522c9510e41))) (q (q (w 0x264c3074a479326 0xd3417e86231493 0x20403f83910726 0x29362df85629497) (w 0x293e3ba87770e91 0x1acc1444a518b8e 0x1fdc307818f0ee6 0x200c1c782d905fa)) (q (w 0x1fc311872f069a 0x294e13882b50102 0x1fda52ac3151491 0x15f440d855313ae) (w 0x193c3b387390c16 0x193e3ba877b0cae 0x294c40182cf0ff5 0x1452327c64f0e5e))))) (q (q (q (q (w 0x18c02f851309c6 0x240c3a945218a42 0x182a3a9c5ef038e 0x195e39a86570ece) (w 0x27da481c30b0c1d 0x182a4fbc01301f6 0x1c9c3924a538ae2 0x25c64b8851c94af)) (q (w 0x152a52cc59f0bcd 0x1c3452dc7510e76 0x297e1e38a5d8926 0x1c8c3b0870b1409) (w 0x206c228851b0e17 0x27cc40b4a6188ce 0x1dfc4cf85e70b16 0x1c3c3a887270e76))) (q (q (w 0x2041e384930e1a 0x119c530862b0106 0x204c26187f3100e 0x12c28285090942) (w 0x172530c80f008e 0x23fc155466f8cde 0xbf430c4a63855a 0x28f651e837694cb)) (q (w 0x20403f82cf1241 0x299e50782ac9243 0x31415f8a0506ae 0x29ae2d28a5e94d3) (w 0x11da536c56f0a81 0x1fcc40383ad140e 0x119c24e84a31016 0x281e530880f0986)))) (q (q (q (w 0x1c0e38189370515 0x1d3a49bc62d0a71 0x29444f54a618ea2 0xd4450f4a518b46) (w 0xf745104a1f869a 0x1dd4255861f13d6 0x182c3b387770e26 0x18dc40d859d0afa)) (q (w 0x119c40f80490096 0x12c26185090a72 0x1484041807f008e 0x25d2389ca07101e) (w 0x287a510c5a5146a 0x1dfc256862301d6 0x1c943b587270e2a 0x201c228851b0e42))) (q (q (w 0x206c30984c308ce 0x203c31788030c56 0x1c9638984f71026 0x1ddc38f8a01100d) (w 0x1d5a50fc72f0eea 0x24962f7861f124a 0x1fec13884670b4a 0x1fc4f04a6f9242)) (q (w 0x29bc40149e18102 0x205a50fc80f143e 0x167c2f3858b0b5a 0x201a40bc0830102) (w 0x1d8439c854b078e 0x205c30f8a6f8ef6 0x1c942618a1f1036 0x1c4e38984f71026)))))) (q (q (q (q (q (w 0x142a392c8fb0e19 0x281c3898505126e 0x20c03f80470096 0x167c2b2450b8a42) (w 0x24de2be89b88e27 0x1afa4dcc57d0b8d 0x1ae415646bf8dae 0x43c28e4a078eda)) (q (w 0x1b8e3b086e2943f 0x195e2be865712e9 0x9c44d882b7140d 0x63c48e4a7186ae) (w 0x296e52d877c94e7 0x187a33ec7610cf9 0x29d638787270efe 0x1bfa396c7610e59))) (q (q (w 0xf1c32b46ff8ec2 0x195e40f84c3100e 0x179a53bc2510b99 0x1dd43974a798be2) (w 0x29ee3b387758eee 0x29fe2b68a7d8c16 0x167c041808114f2 0x2a0453f85e49503)) (q (w 0x29fe2cf80830102 0x292c40383c70c9d 0x29fc40186390bd2 0x193e04180810b3e) (w 0xf1c3278a350a95 0x206c261881f100e 0x1c1c403464f8cae 0x193c276880b0986)))) (q (q (q (w 0x3544fe464f8a16 0x292e39284928caf 0xa22150c2a108ed 0xa42464a7f84e6) (w 0x239c2494a81804a 0x49c4be4a838bde 0x264429f4a85804a 0xe841fc4a878a96)) (q (w 0x23ce47987589513 0x152a335c7630cd5 0x252e1e385ef1296 0x239e4e688e71409) (w 0x244a4e6c11d097d 0x282a479c3ad11e6 0x217c431891388c2 0xa42454a0b90c2))) (q (q (w 0x1d542f74a8b804a 0x9e41a782aa8eab 0x107c22d4a8d857a 0xa5c09380b8951f) (w 0x14c1a14a918536 0x13f402a4a9380a2 0x13fc02a4a9589f6 0xd441bb4a978a02)) (q (w 0x210c44d886504a2 0x25ae4b587389533 0x183a54dc3650c45 0x1db439184d7143e) (w 0x4744808054943f 0x2a7625d84b9043e 0x166254fc4ed0c36 0xb9a550c051009e))))) (q (q (q (q (w 0x1532551c27906ba 0x236a552c7610e72 0x2a9e17d82f5023a 0x2232554c467110d) (w 0x3e40a64aab8afa 0x4640b54aad82be 0xc8c1c64aaf8272 0x91c17e838a9563)) (q (w 0x16942be85c90c1a 0x91c0d281d89567 0x1d3c39d85c90a9a 0x2ad60f982f48e77) (w 0x187a462c8c500b9 0x83c17a4ab78b5a 0x2aee4c9860c9573 0x20aa55ec9271409))) (q (q (w 0x131c3054abf818a 0x2b0e28c85cc9583 0x2ea562c17f05e9 0x1862563c0910236) (w 0x15f44478ac98652 0x17b45024acb8ada 0x2b3e17e82f4959b 0x1b72568c1f105e9)) (q (w 0x191c35246dd8ebe 0x19140014647808a 0x109409280548c8b 0x186c1c5838d0432) (w 0x1262569c3290c32 0x31415d82af141e 0x16944464ad584e2 0x1d3c4dc4ad78c72)))) (q (q (q (w 0x2b5c30f877d0ea2 0x2234447888908a2 0x21ec31c862f0c76 0x1d263a48ab28e9f) (w 0x1cd43b587770ed2 0x22341e389750e6e 0x2b4c447887b0aa6 0x1e9c40582d90e9e)) (q (w 0x2ace09f83909373 0x1d224e2cacb1389 0x1cd43a887770ede 0x16942be89750e76) (w 0x1cee39c854a8e6b 0x128c3ed80410e69 0x21ec1e389c51112 0x223c2d289b90c0a))) (q (q (w 0x202c16c874f15a6 0x107c2f447358f4e 0x14bc2f547498bc6 0x1dde4cf87488edf) (w 0x1dec1e387610e75 0x167c43d87770e77 0xc9402a82690e92 0x2234134838b064e)) (q (w 0xb643a789b90e6a 0x221a39ac80b0f4e 0x1da44c6474f898e 0x119c24947778ed6) (w 0x11438e86669373 0x271625c88868ccf 0x27604e831d0515 0xc7418d84d50089)))))))) (q (q (q (q (q (q (q (w 0x183a565c60d0c16 0x7da569c4d7063a 0x19ac02e4ad78426 0x2b660f582f48cd7) (w 0x15256dc8c10c31 0x186a56ec58d0b1e 0xbda4b6c61912da 0x78c1224adf828a)) (q (w 0x15ec2bc804495c3 0x19b43b286611596 0x15e656985af00ba 0x1d022bdc1190719) (w 0x1d8435646618ed6 0x1ab62af84be8cdb 0x23ba3a0c7510e89 0x7ac2b447458576))) (q (q (w 0x178c21c85ea8ea3 0x110c21b85e88873 0x1ce44bb887a8ecb 0x188439cc77b0ec2) (w 0x1cd444685a5069a 0x130c26389c492ef 0x1de43b587690c16 0x25b41c947698c46)) (q (w 0x5ec0dd49c58652 0x128c02081d903b6 0x271444787691112 0x10e4302856d0eca) (w 0x9a431c85531342 0xd343d382d912ee 0x202c1b3836900e2 0x271239ac7350fb6)))) (q (q (q (w 0xb141bc47698c66 0x834137497782aa 0x65c0cd81f684df 0xd1e01483469343) (w 0x2b1a4e2c4151511 0x1fc5574a89804a 0x67e013819e955f 0x6820cec0270339)) (q (w 0xa41dd41a1804e 0xed601483b48777 0x6da0ddc0390375 0x1fc0b641b78072) (w 0x68e01381a282db 0x6e2068c03701a1 0xdc06641b98072 0x33e01b80ce819b))) (q (q (w 0x1020b5c07f02d5 0x1fc0b74041806a 0x5a603f816882df 0x9b2135c08104d5) (w 0x9405d426d8102 0x2e601280b88177 0x117205bc025016d 0x20c22d445d8106)) (q (w 0x10e01a804288b7 0xf3a1dbc029076d 0xec1e643cf8076 0xf3601489a68077) (w 0x24824d3c083151d 0x20413749218c5e 0x2a3e167896684df 0x28a563c62f1591))))) (q (q (q (q (w 0x1ec22940a3803a 0x115603d845488a7 0xec200dc01b007d 0x7c0c9403f8042) (w 0x94e03c82528327 0x55a052c01d0149 0x1e412a415780ee 0x95e03c825684ab)) (q (w 0x26921d8c5a1131d 0x1fc4b646338c66 0x6ce01881b292db 0x244247fc02f11fd) (w 0x192400149118576 0xe32580028c93 0x112325c6650089 0x19a402246638cc6))) (q (q (w 0x1996338805c808b 0x5e202ec67300b9 0x1b641ce41798d1e 0x10463788410873b) (w 0x17ba219c6f30865 0x1d5c2f746698eb2 0x19ce3ad85ee8ce3 0x1c3a2f7c75d0bdd)) (q (w 0x1c9c219468f8e4e 0x1a0636b86808867 0x5e2363c6d70d8d 0x1dac36141798dae) (w 0x1b5e3b587148d87 0x10421cec76b0739 0x1dac3aa44118ed6 0x19c63b086708db3)))) (q (q (q (w 0x196a34fc7630d3d 0x1d7c33b465b8ebe 0x1a463af86908cef 0x1a9a324c75f0c91) (w 0x1d1c00146a78e8e 0x192e3a3864a8007 0x172332c7470cc9 0x1b3432e405d8e3a)) (q (w 0x11636680448cbb 0x5a01bc037002d 0x1e0c00b406980d2 0xae01580168d9b) (w 0x5a01ac035002d 0x19400b40398072 0x19e033801680cb 0x5a378c7bf002d))) (q (q (w 0x1f7c00b46f38f82 0x1c563e780168e1f 0x5a38ec7c7002d 0x1f2c00b47278f86) (w 0x1d563eb80168e8f 0x5a3abc7e7002d 0x1fbc00b47598fc6 0x1d763e980168eb7)) (q (w 0x5a3afc7db002d 0x2c03840178fd6 0x3600680708017 0x6a007c00f00e1) (w 0x10200dc075005a 0x8c021402d8046 0x10e118826e8083 0xaa038c0190d99)))))) (q (q (q (q (q (w 0x8c01a402b8f0a 0x9be3c486f0806b 0x1c3a366c78b0de5 0x1e6c38a46f18f56) (w 0x1c3e3c9871c8de7 0x1d1a38ac78f0e4d 0x1e8c3aa471d8f2e 0x1d1e3d987568e4f)) (q (w 0x1d6a3aac7af0eb1 0x1e7c3ae47578f76 0x1d6e3d3875e8eb3 0x150200bc7b7002d) (w 0x84c2b5475d831a 0xfd41d1475f8ac6 0x9cc1618a428ec3 0x12c41da84868ec7))) (q (q (w 0x6723b5c3f507de 0x1e0e14d82990436 0x1d7c02a47ab815a 0x247a3d9c4b109de) (w 0x1d7c2ce47bb831e 0x14407e47bf8ac6 0x1eec4bd860c8f83 0x1eaa3e1c30b0afa)) (q (w 0xecc3df47ab8022 0x131c42947c78742 0x262c306830b10aa 0x148427587b28f97) (w 0x122c09484868f67 0x1f4e062882c8f9f 0x20823e5c57d0f95 0x3a23ebc2bd057e)))) (q (q (q (w 0x1f402047db8082 0x1f7e2d088988083 0x144a3f1c14901a1 0xa6a3f3c06900ca) (w 0x144a3f5c027004a 0x110c2df87ef80d6 0x15f42b9889e934b 0x2b26397885c9487)) (q (w 0x144a565c5730a7d 0x3f2571c06300be 0x266c5644ae5828a 0x2b9e4cd88249593) (w 0xe8a574c149019d 0x7d2575c43f0876 0x1bc21d856b0ebe 0x2bbe56e856295db))) (q (q (w 0x2bc611e82410301 0x12fa0b5c13f02d5 0x1262579c4850742 0xcdc14c4af5818a) (w 0x112c46a4af7816a 0x7cc5534af9889e 0xd3c182837695f7 0x2bfe13c82aa95fb)) (q (w 0x12523b1c2ff0ec5 0x1a144584b0188ce 0xd444b287628d0b 0x133c1d784769607) (w 0x2c1e13986d8960b 0x2c1c584c7791335 0x192c3464b0b88be 0x2c3e2b68616961b))))) (q (q (q (q (w 0xe8c21184210c2d 0x1b643bc4b119202 0x230258ac99b1627 0x2c5e30b861b067a) (w 0x2c2c44384671629 0x15dc3ae4b1584e6 0x1924376866307ca 0x1cac21686d904fe)) (q (w 0x188c17186d89633 0x2c64249868f0efe 0xebc1d380ed01de 0x1b5c23b84ad0956) (w 0x13142308b09126a 0x1e543e487f910a6 0x2c54428883710aa 0x22c08280f085c7))) (q (q (w 0x1bfc5054b158262 0x1a2458a84ad0e2e 0x10a4098822f0cca 0x146c28e86230c3e) (w 0x1c843bc8493092a 0x13143fe87cd0e12 0x2184432886308c2 0x9d432486869417)) (q (w 0x125409a86d901e2 0x8bc34280f09633 0x187c28e8133085e 0x25bc3bf871f0c46) (w 0x28404d8b190d1e 0x27f425684ab074e 0x282c49a86d708ee 0x212c43184c508c2)))) (q (q (q (w 0x21843cc87cd0ffa 0x1d8a171c2e310ca 0x34378442f8d52 0x203e407800f0016) (w 0x282e36b8b190959 0x2c6646089410c31 0x2c6e58b850109fe 0x2c7603d80770a3d)) (q (w 0x2c7e36c87790c45 0x3bc4664b2188ce 0x2c9613c86709647 0xd743118b278ef6) (w 0xdea595c4671653 0x162c42c82511586 0x186c30b82fd0ada 0x191c12b4ac38986))) (q (q (w 0x29400186788c8f 0x69c06283090007 0xaac1568a7f051a 0x11a4235835d0572) (w 0x1dec33686b90ce2 0x214c0c782731336 0x2cac3d487dd1082 0xd7c46a47dd88e2)) (q (w 0x1f741714b2b86c2 0x16b449242e385c2 0x24961ae82ac8fbb 0x3cc05286770d0d) (w 0xde40828085025e 0x41614582e712ee 0x1812476c2b911d9 0x289c57f4b2d85b6))))))) (q (q (q (q (q (q (w 0x266c1ae82b9035e 0x2cc632a8780965f 0x11ea599c62312ee 0x197a59ac09f098a) (w 0x6bc4ef4b378772 0x62e0c582889673 0x113428d4b3b860e 0x2cf622385e6889b)) (q (w 0x6b459fc1a91165 0x2d0e23686d89683 0x1aac2a18a3b0519 0x2d160c78a3b8e56) (w 0x234a528c45114a1 0x2d1e2a188b1081a 0x1132237c46f0c91 0x11943204b49899e))) (q (q (w 0x24e44dd446388c6 0x11cc2a14939813e 0x9cc59d4473851a 0x2d2e36387809677) (w 0x27325a6c4611625 0x108c1da80550742 0x87c2768a81091a 0x12fc0488ae4939b)) (q (w 0x273409380551202 0x185c10f8a81153e 0xb9a4e6c4ed0c36 0x3ac3118a9f9696) (w 0x2b8c1a184bb13c2 0x87c17e82e1008e 0x2786276861b0c2e 0x27325a5c43b1389)))) (q (q (q (w 0x278613982e113c2 0x2c5c27884f31631 0x22344fc888b1633 0x63c581886f0c66) (w 0x185a4fcc7a71016 0x20fa54ec61b153a 0x243a4f0c9e113f2 0x1c6c270490f84e6)) (q (w 0x147428f8407008a 0x1f6a270c7b9103a 0x243c41a84a105b6 0xd7404b881f029e) (w 0xa34184830709c2 0x19b435c8a5714fe 0x63c139877b0efe 0x21244478b0310f2))) (q (q (w 0xc1e42482b91336 0x9cc1a882ff0209 0x1de4361877b0cda 0xc1a082c7810caa) (w 0xc1e17184a713c2 0x63c51c85b5168d 0x1f6e01e83da89c3 0x41e145810705cd)) (q (w 0xe6007800b0071 0x21407982230d09 0xb9c172828b06ee 0x19b4139835105fe) (w 0x19543bc86c30ef6 0x28414542238f02 0x243e13983090d0b 0x9cc4f0c45f0ce1))))) (q (q (q (q (w 0x10424fcc61f0ef6 0x133c1ef857f089e 0x1a9c32583a704aa 0x3cc34386890c92) (w 0xa2c02d808502ea 0xddc17382e514fe 0x9cc1a882ff0446 0x1e0432a87790d86)) (q (w 0x88e3bd866d121e 0x95617f815106f1 0x88a1efc45f0929 0x129c53f82550322) (w 0xd443e287910fea 0x19543bd866d05fe 0xd4431182b70f02 0x7a42b242239076))) (q (q (w 0x171c1258af884ab 0x15b42a0424b8b92 0x1a9e1d685468823 0x266a487c0eb0975) (w 0x1cb42a04b479262 0x10ae215851a969f 0x89e113822d0389 0x196c0d4801b038d)) (q (w 0x71e58387788353 0x23a2116cb0b060d 0x1504394830788be 0x9cc0c789a30ada) (w 0x226232dc8130f5e 0x2c0c4394b518b5a 0x196e421865b16a7 0x204c32d89cd1111)))) (q (q (q (w 0xb8c170822d113a 0x1e5c20889a2845b 0xeb41eb44118ff6 0x2d562d288588cb7) (w 0x168c2e481bf15fd 0x10442b6885910ae 0x1e5c4d186331632 0x24544274b578ff6)) (q (w 0x94451e8a0c96b3 0x2d6e1408640947b 0x197c29f8671072e 0x215c08189d50ab2) (w 0x1e5c2b6858b12fa 0x1fe43e487fb0f2a 0xebc46a4b5d8e5a 0x5440a982490852))) (q (q (w 0xde41bb851b1406 0x186430b82fd0986 0x2d640c3818d16ba 0x1f243ca8a3d10b2) (w 0x213437f872d0ff2 0x926326845f0926 0x19c432f83a716b5 0x215c08189d50a7e)) (q (w 0x1e5c2b6858b12fa 0x1fe43e487fb0f2a 0x85c59e49d58e5a 0x185c26188df0a36) (w 0x1fec3cb89d50c32 0x2b0c57c851a93ab 0xdf442b830302a2 0x9442d585a306ee)))))) (q (q (q (q (q (w 0x61c0c689d510b2 0x1e54124859f16b2 0x1de433087f90f92 0x1e0432a877f14ae) (w 0x1df45308b57109a 0x188c3bd872d0d72 0x70c208418788be 0x1dec3be872d14c2)) (q (w 0x216442b85a30c42 0x268c3198b190ada 0x21320c6c7fb0f2e 0x61c0c681c3857a) (w 0x216c42a883706ba 0x61c4e68850830f 0xb8c11687fb10b6 0x19b43dd418785c2))) (q (q (w 0x19444c3418d8eda 0x92647d8668845b 0xb8e232809b08f5 0x240c208c9610ecd) (w 0x1aa24eac4d10ca3 0x24b659d8201125a 0x2c7a51ec6830cbd 0x1a240794ac388be)) (q (w 0x2cec145864b010a 0x6144664b3d84e6 0xa3a5abca7f1676 0x13542264b59831e) (w 0x1dc452b851c889b 0x24b6139892c96b7 0x276569897b0139 0xb9c09a84d51679)))) (q (q (q (w 0x254436182ad1206 0x1dec3bc866d0d72 0x129c139830b0c46 0x41a5aec8090f4a) (w 0x1db43b3866d0d82 0xc2c5ae810795a6 0xf42294b5d84e6 0x77c2b8851f01ba)) (q (w 0x16409a812f014a 0x1bdc33b86a100ae 0xc2c0834059967a 0x199c02c410784e6) (w 0x21458e88d30cc6 0xa2c17382e5030a 0x1b0c52b892b14fe 0x1de43bf867d0cda))) (q (q (w 0x135449686230ef6 0x9cc18589030c1a 0x4be0c68059820e 0x1ac0dc418d894e) (w 0x10ec0c185130302 0x63615c818c96bf 0x3cc4e9805703bd 0x199c32586a10d12)) (q (w 0x7fc0ba808509aa 0xa2c48182e705ca 0x19b44a886c314fe 0x41c311877b0ef2) (w 0x1e443fa82730616 0x2d86006870e820f 0x12fc3878b5f051d 0x2bcc04b80a90976))))) (q (q (q (q (w 0x2bce2508489090e 0x2bcc5afc2bb1041 0xb9426180eb03ba 0x2544361890305ce) (w 0x188c3bd87790cda 0xd740c6883f020e 0x129c13981870616 0x192c38c41079616)) (q (w 0x19b4362418d89ba 0x42c08a82e70516 0x1834207892d031a 0x1044139830b1206) (w 0xd7415c88110f5a 0x129c0c381071086 0xf0c1ec41079616 0x22c07944118892))) (q (q (w 0x131c328408b826a 0xd744b287ba826b 0xd7409a44dd830e 0x24b642188410e33) (w 0x1376083818709ba 0x13723a7c4d10e9d 0x41c0c3892d0572 0x3c006871c820f)) (q (w 0xde226ec7fb0016 0x116a496c30502aa 0x162430649658826 0x24b2585c30d15e7) (w 0x9e4492492d86a2 0x1d762c4875c924b 0x146c0ab84091619 0x6bc15980c90a3a)))) (q (q (q (w 0x1fe43ca827906ba 0x9e416088ee961b 0xc341878b0d06ba 0x2544307860b12b2) (w 0xd841af88b0961b 0x92e2d5824a96c7 0x2d961e385b50a95 0x22c40ef85b31439)) (q (w 0x2d941258452943b 0x147c3048a1d00b6 0x22c0ab82e705d6 0xaac15989df057a) (w 0xd7413c87c9035e 0x1a0c46986f70d16 0x1fe426b865f0d3e 0xacc06484d50f2a))) (q (q (w 0x16e1ae8279035e 0xc34306820105c9 0x9e41ae805b0403 0x16bc1f0855880b7) (w 0x1904458860903be 0x69c0d582e705d6 0x2bfc06080bf0116 0x1a7c02d82c1055a)) (q (w 0x804469865f0d06 0x135426b827906ba 0x19845308a57161a 0x1ae451189510d86) (w 0x1dec3bc877d0efe 0x215441b84a71336 0x61c3fc87c90f2a 0x295c586405b820e))))))))) (q (q (q (q (q (q (q (q (w 0x1dec3bc877f0d72 0x16c42984c71336 0x61c083883710aa 0x9cc18489c080b7) (w 0x46c04880b6817f 0x55c332868c820f 0x61e0a284be82af 0x4120d3c03d07ad)) (q (w 0xbfc4bb424b8586 0x61c25c42eb86a2 0xc262c085c8830f 0x12fa186c5a510ed) (w 0x2d0c32043d795ca 0x234a1f0c0a50cea 0x2fe16380bf1676 0x124a2d7c9610d9d))) (q (q (w 0xadc082460988be 0x199623884a7020b 0x28a4145817707c1 0x3bc07682e5056e) (w 0xbfc1a886c305ce 0xbac332884104e6 0x1de43c0866d0caa 0x1f143c886230ef6)) (q (w 0x2124317883b06a2 0x3be2388b2f00b6 0x188c1118b4d1081 0x18bc41d835104e6) (w 0x2cbc42480ef107e 0x11a45ab40ef80b6 0x77c36c85710fd2 0x2cf432f82e90d3e)))) (q (q (q (w 0x13541b0835f163a 0x16430681850132 0x24ac1458b3b1206 0x25443618a57123e) (w 0x1dec3bc877f0cda 0x9cc163809d1336 0x18e423880ef0616 0x263202cc4a700b6)) (q (w 0x25bc36f409d8616 0x122404b8b58830b 0x9cc41984a10447 0xd8603d8af886bf) (w 0x1834261857d06bd 0x1de433689511206 0xc2c02c899b0ef6 0x16602d863901de))) (q (q (w 0xd7e3bc89510f95 0x16431c87191129 0x28dc1f0c05b01de 0x3bc02c83e106be) (w 0xd7e234849280b3 0xb1c1ae8135025d 0x296c4c3412f88e2 0x88a1e2c5b3078a)) (q (w 0x209c48184a10986 0x1de4125866d12a2 0xd7409a86230ef6 0x11c41858273025e) (w 0x2aaa02cc0ef00b2 0x4be481860d09a2 0x4ba111c97b0515 0xc2c311877912a2))))) (q (q (q (q (w 0x221c1618b5c825f 0x18e44ea813510de 0x16c02c835d025e 0x1ddc3bc405981de) (w 0x412097c6230616 0x188c31c883b08e2 0xd7409a812f108e 0x41602c80ef00b6)) (q (w 0x13444818b470ecd 0x164082883f025f 0x16bc54c405981de 0x21cc1a882ff0586) (w 0x210c170862f0c56 0x416336828a81df 0x210c44d82b90f85 0x16402d80ef113a))) (q (q (w 0x3bc31c8b5281df 0x16602d80591086 0xd7a077c4ed0911 0x6141e94135877e) (w 0x92e2618488830b 0xed21afcb5b1205 0x15c61d083e1882a 0x1996164815506f9)) (q (w 0xd84469857f0b99 0x1e542d585a91162 0x7221b0c7f90f92 0x234c32c801b0356) (w 0xd842e5844f15f2 0x1a643fc87c90f2a 0x19943be8a610ef6 0x5441bb83010606)))) (q (q (q (w 0x195441b825106fa 0x6ae1a886230f02 0x16a4458857f11a5 0x11444f185cb0b56) (w 0xc0c18081510356 0x1f243ca837706fa 0x298441b82510ff2 0x188c3c086550efa)) (q (w 0x213442a81c306a2 0x18bc3158859106e 0x6ae02c805b10b6 0x70e28d8a450c15) (w 0x25cc2be89e70a81 0x1bfc32b83de8603 0x1cb418043038c9a 0x16943be8a611446))) (q (q (w 0xd861ae86230ef6 0x1c8c50f844d0cbd 0x6ac1b088588b53 0x183a1b0c059106e) (w 0xdda187c4d7061e 0x150c2a681bf0382 0xb26164892c8383 0x15942b181e911ad)) (q (w 0x16b442b88ab0e3a 0x121c3fd87970b3e 0x128424480b10152 0xe940e088230986) (w 0xb2441184a1090e 0x131c2b6885110a6 0x256430684c309a2 0x1cb451189510caa)))))) (q (q (q (q (q (w 0x188c3bd87790f02 0xd441828855106e 0x6ac1b08639109a 0x1be202dc05b00b2) (w 0xbc24b41ab808a 0x13dc30d41c18066 0x1fc041853886c3 0x2b6c19d8a948b57)) (q (w 0x13dc24445cd962e 0x20c290853a8caf 0x13dc247452180fe 0x196601280290f4e) (w 0xf4a290c5210b55 0xeb44e443a98752 0x1ec03c85ca8b57 0x19d647886688ccb))) (q (q (w 0x27aa345c09708f9 0x1732346c9c9130a 0x29b22e6cb1709fa 0x138c2444699831e) (w 0x196e01e865a8d3f 0x20fa367c21f0685 0xb144d7471988be 0x1e4649f86728eef)) (q (w 0x6323e1c6c70ee5 0x7fc0ef47cb8216 0x99c2f348d782ea 0x25de23084ac925b) (w 0xa324bdc4590a75 0x123a4c6c8e90d52 0x3a24d7c0250052 0x3c01b49c182ce)))) (q (q (q (w 0x9dc1454037801a 0xefc24b40998132 0x8ac15743bf88d2 0x22e40c9422b855a) (w 0x199c352869304a6 0x102c112811711a6 0x19942e4820702e6 0x25cc180860b0c1a)) (q (w 0x29842a0853f12fe 0x1df43968a2312a2 0x16942be877b0ef2 0x2bca112c5a50c3e) (w 0x62446542538636 0x172613a86708603 0x204c006800b0ea9 0x1a4e33a853e8ccb))) (q (q (w 0x5a201fc3ff007d 0x1dac25f46a5827e 0x1a7c27181070976 0x19d633a86988ed7) (w 0x22e234cc72b0e95 0x1d2e1ab8271140e 0x2b5a465c18f169d 0x275617b82f90476)) (q (w 0x278e17b821105f5 0xbdc17d82110695 0x238e47186b693cf 0x1b6435b49eb855a) (w 0x2876396853e940f 0x117c04f870308f9 0x29162308b349453 0xcc4199842300a9))))) (q (q (q (q (w 0x2734276861b0c2e 0x154211861694b7 0x29b61988333152e 0x1a04156837301b1) (w 0xdce37d87051192 0x1c1619f834100a9 0x22ce1e483cb1165 0x72406e83750561)) (q (w 0x1c4434d86810d7e 0xf1c01e89c70e1a 0x153a06ec1af018a 0x2a6624b83758e4a) (w 0x2aae028804f0b35 0xb54572c0b30531 0x6460c8854095e7 0x147257cc43b097d))) (q (q (w 0x23a43b34b0d829e 0xebc1d388cc965f 0x1c3c49987a2919b 0x2400380050aa6) (w 0x153c0618b40966b 0x2cf60c7870e9677 0x28125a0c4810a39 0x27fe22f809f13fe)) (q (w 0x2d1e339868f138d 0x17f42994b4d878e 0x63c48a4b4f8a6e 0x91c2238a5896a7) (w 0x7241ed854d0ada 0x1a6c37288fb0a7e 0x2bfc35b86bb0e56 0x9a40ed41c9835e)))) (q (q (q (w 0x235252cc023004e 0xd5c1554b578266 0x2d6e276848c96b3 0x130c2688a810eb5) (w 0x2d760048007000a 0x14725b2c1f10ac9 0x641178a1f16ae 0x9125abc7890f0a)) (q (w 0x44c4fe425d84ba 0x4344fe4b67822e 0x4365b383790222 0x44620284071405) (w 0x139c378846108f5 0x2400380050986 0x9c167829a880b 0x1b2c18f4407804a))) (q (q (w 0x53c1af431f8c96 0x1b2e35f82ae86bf 0x19425b4c39707c5 0x1ebc203871d16ba) (w 0xd740048007000a 0x128c4e046518f36 0x8c15a82bb0f1e 0x8c4e04b6b804a)) (q (w 0x89400b49c1804a 0x24003800516db 0x2dc6245875a96df 0x143028b6f166a) (w 0xa40128009000e 0x1aac3dd4b358616 0x9e406282ad0d6e 0x1c002870f16d6))))))) (q (q (q (q (q (q (w 0xb6416d87150012 0x2cd40048007000a 0x18ec5b5835d04f2 0x31404f89ea966b) (w 0x127425187a70e2a 0x240038005166a 0x2dac185835d04f2 0x27ac203879693d7)) (q (w 0x1962203c79b0ca2 0x1c002875b093a 0xb6c4e046518012 0x3940ad80d09383) (w 0x8c00282db01d2 0x130c38349eb804a 0xf1c5414b358c36 0xd7413c8ac296d7))) (q (q (w 0x27343d3879b16df 0x1d5c317878b0de2 0x140038009080e 0x119c5b587a2880f) (w 0x101e203879b04f2 0x1c3ad849f0cb1 0xbda32cc0050012 0x1e2e256834d01d6)) (q (w 0x945ad479b8c46 0x2d743d74b6b8052 0xd9406082ac96bb 0xa3418386a88183) (w 0x27c15d8271031e 0x29662a98a58860f 0x1edc183879305b2 0x101c547871d044a)))) (q (q (q (w 0x1c0028009004e 0x1ede25189c0860f 0x296400b857d0a7d 0x1e8c1d68b530f26) (w 0x1c74183878f05b6 0x240138407151e 0x2db2183c007000a 0x1c00282d914b2)) (q (w 0x134450147938012 0xeb43db87af1383 0xa3404f878f0f46 0x1e4c38782b9031e) (w 0x1cc4399893f0d66 0x2a3c38e8271060e 0x140048027080e 0x232438f4307800e))) (q (q (w 0xf1c56a4793855e 0x9424e848a8f6f 0x1e4c5004b738052 0x29640eb8017034a) (w 0x1c002802705b2 0x2cfa3c9c0230012 0x104424a83bf0112 0x36c06082af0456)) (q (w 0x19f435c86e30c9a 0x3143c487850032 0xc6c5ab4089807a 0x10ac30786230c3e) (w 0x1c8c3b6877b089a 0x17dc3c9870f0112 0x3143d182710986 0x128438a82bb0f5e))))) (q (q (q (q (w 0x2a3c38e8b731516 0x1c0028009004e 0x101c183875b1502 0x22600380050012) (w 0x1afc15686d70f15 0x119c24a87090e22 0x286c3ad8b6b0de2 0x1c00282bb018a)) (q (w 0x1e8a060c2710012 0x1e3c25087a7166a 0x9c547871d0182 0x130c00380050012) (w 0x306194862f0c36 0x122c2618a1b0f4d 0x9406089eb0e2a 0x9c547871d0052))) (q (q (w 0x1d5c194862f0c36 0x1400380090112 0x118450c4089880e 0x1d5c316861a8183) (w 0x1c00282fd062a 0x23244e8422b8012 0x1e9c04f828b0d52 0xadc0148025091e)) (q (w 0x1e7c18a80c504e2 0x1c0c4de43078112 0xc1c2618b71013e 0x9c415b8029004a) (w 0x1c0048757062a 0xa6044879f000a 0x1ac44b7867f07a1 0x117c514828b0d52)))) (q (q (q (w 0x12743d387a3013e 0x143ab83150052 0x1e7c15b8009000e 0xa606282710112) (w 0xadc11583730809 0x31413880890f3e 0x27fc0148651013e 0x1e7c15b80290ca2)) (q (w 0xf7a014c2710112 0x27c06c867b12de 0x2243cf8155056e 0x119c53440d9818a) (w 0x3643ad8b6b0de2 0x9c40048007000a 0x2243cf80290f5e 0x8ae35c88ee81b3))) (q (q (w 0xc540148b330f5d 0x1c00480d90eae 0xc1e044879f000a 0x191445883c315e9) (w 0xa2415783bf02e6 0x19b435c864d0132 0x9c43c487850032 0x2d744d84173818a)) (q (w 0xadc3d181730eda 0x3643ab83150052 0xd4c00280070012 0x2243cf830706aa) (w 0x36609d80d08053 0x8c00280e501d2 0xb7459e413b804a 0x1c00289830512)))))) (q (q (q (q (q (w 0xc5413882b70012 0x26bc26180890f3e 0x1d5c014878f0276 0x14238849f0cb2) (w 0xa43c78009000e 0xc1e17b86f282e7 0xc6e15b834f137d 0x1a121b9c3c30925)) (q (w 0xc541bb43bf8626 0x6bc50382aa8787 0x1e9c22f8271056e 0x4ec16e870f02e6) (w 0x14014878f0946 0x1e7c1ab8009000e 0x6fc1e1413b8112 0x1ae432a82890556))) (q (q (w 0x1dec3c081738cda 0xc541ab8271056e 0xf0e121836a837f 0xde418d82fd060d) (w 0xadc0048007000a 0x240a183c0890f3e 0x4e4183431b89a2 0xf460a7816d027a)) (q (w 0x5e60bc831103c1 0xc44144820306ed 0x62e188818a83c3 0xab405e83d101c5) (w 0xadc02680250046 0x1e3c13880890f3e 0x172a101c13b0052 0x17ec070431188a2)))) (q (q (q (w 0x5b4068837781c6 0x1340128023000a 0x22409d80290f1e 0x940a3837687a3) (w 0x4f4014878f0046 0x1dec397437787a2 0x1e7a202c6b907a3 0xc1a203c0890e5e)) (q (w 0x4e420387810caa 0x2f4070814f02da 0x1340128023055a 0x17ec1bb8357056e) (w 0xa43c780890f3e 0x253a026c2710276 0x234c07088b1029e 0x78431380bd0192))) (q (q (w 0x4341ef83731692 0x1a3c52b86d30ef6 0x1af435c89350d56 0x1e8c22f804d0d6e) (w 0x642fd84a10f4e 0x1e243c280250046 0xa43c78271056e 0x1ebc044879f06ae)) (q (w 0x10143cf40198276 0x195410140238112 0x6401184070f02 0x66044879f06ae) (w 0x8e23084c908f5 0x1faa014c4c90c1d 0x13600c8797056a 0xa72086c4c30a61))))) (q (q (q (q (w 0x1ae4158413b865e 0x6bc397877b018a 0xb4c16a870f0e2a 0x140038009009a) (w 0xa6c044879f06ae 0x643cb8025004e 0x1e06283de800b 0x1b62004c5c507b5)) (q (w 0x1b4200cc27d08ca 0x4cc311402592a2 0x1362218562804f 0x16dc2b140898972) (w 0xd6c46a413387e6 0xc1e2d686208407 0x26e21b9c3c70cb5 0x24f45a94377878e))) (q (q (w 0x1db445c43db875a 0x162418b860c880b 0x10462a98604880f 0x117c1edc09f07b5) (w 0x123e31a85cc88cb 0x89e0d682270a99 0xc022e2c1690a6d 0x189a180c3af074e)) (q (w 0x1424745cd86b6 0x18d60948298891f 0xa6414e82d30339 0x3fa32cc1290ca3) (w 0x165c30c465b823e 0x19f621285988cf7 0xfda33fc20f03e9 0x108c1da43f7882a)))) (q (q (q (w 0x1ac600288dc8d0b 0x236a35ec0051181 0x1402a46d1800a 0x1b4e002890680ab) (w 0x18ca381c00511bd 0x144a04633800a 0x1e2600289528f0b 0x26a23c5c00512f9)) (q (w 0x144d6478f800a 0x1e5e0028a908f27 0x2a9a3cfc00515b9 0x1454a47a3800a) (w 0x1ebe0028a968f4f 0x25b23b4c0050ed1 0x1403447eb800a 0x196002806480d3))) (q (q (w 0x2bba3d9c0050f65 0x143f348c1800a 0x19e00280668fcf 0x2c5a46dc00515f5) (w 0x1401c48dd800a 0x237e00289a28073 0x2a72483c0051631 0x1458d493d800a)) (q (w 0x253e0028ada9283 0x1c1201bc005006d 0x145364705800a 0x160028a5a92a7) (w 0x14724b6c127016d 0x146a4bec15309a6 0xaaa227c44f099e 0x2a0a267c271056e)))))))) (q (q (q (q (q (q (q (w 0x2c38a498384e2 0x1c563f9800d001e 0x2844be848113f9 0x26a657c84ba9347) (w 0x26b605680b501fd 0x26be00c827b0c91 0x151e010801f0a8d 0x1474224810f11a9)) (q (w 0x2772087c44d0a36 0x1cb42a144498b0e 0x1af41a0861a937f 0x185c199878a8683) (w 0xcc430c49d18c36 0x13f43d3878b13bb 0x11b423744fd93a2 0x1094095805488db))) (q (q (w 0x11a42358b3a88df 0x230c24984990b66 0x1524f5c91912de 0xbdc17d812b0422) (w 0xbe425b85689437 0x87446c87a29453 0x87c02a48d98aba 0xcac196805494b3)) (q (w 0x2962536c29714b7 0x296614d8297024e 0x2e2540c1f30ad1 0x2a2e09483cd0026) (w 0x15621f0c8ab07c1 0xcbc17a4a918ade 0x2a5e112881a952b 0x2cc2444a9d903e)))) (q (q (q (w 0x39c04780d0954f 0x1f402f8adb81d2 0x154c0ec4add80fe 0x6940d787f705b2) (w 0x23ba577c08100fa 0x92257cc6d90d6e 0x1cac3844afb84f2 0x2c66268893a962f)) (q (w 0xeb42e386990a7d 0x3ec25f469988a2 0x18b4112881e9637 0x9601283789667) (w 0x114a59ac45f14bd 0x15cc2a041ab8356 0x2cf607d82f89677 0x142e30b84e70a15))) (q (q (w 0xeb429f845f1411 0x1fcc403850b0ada 0x148424e880b0946 0x28261fa84b88a17) (w 0x142a59fc35711dd 0xc14306450b8c5a 0x2ccc31b881a9693 0x22e4465876c9667)) (q (w 0x9c44718b3e9197 0x2d4e15f809f062a 0x2d5e22f8a6b100d 0x2af622f8abd0fe5) (w 0x2d761e389eb0dbd 0x154c40387f706e6 0x1fcc3de80730f0e 0x2af430f859f0bd2))))) (q (q (q (q (w 0x20c0408b571036 0xf7451840739666 0x39c04780ba8f0f 0x1fc03e804701d2) (w 0x1fdc0df872e808f 0x18c26e804705ba 0x2b72023c06100be 0x11c4251804705aa)) (q (w 0x11e039850b103e 0xc64047c4db0c1d 0x200c31d85208f7b 0x11e03984a3008e) (w 0x11c405849d0a41 0x1ce00880fc808f 0x148618a82710515 0x207c0238637152d))) (q (q (w 0x283c57a40478a16 0x19341e8450b91de 0x29be53786269463 0x76254bc3570b4a) (w 0x23bc0d287f305ba 0x1f415b8271099e 0x185a55ec6b90102 0xd5c5374add8b16)) (q (w 0x76c0bd81d894df 0x1012599c08100fa 0x29f2202c357157a 0x2ccc0dd4abd898e) (w 0x10143fd82d303b2 0x1794315856d103e 0x29bc2cf85530bd2 0x1f40308a971036)))) (q (q (q (w 0x25e203ec0830102 0xa5c405809705fa 0x204c36687ab0f06 0x1016024819d008e) (w 0x11c1fa8ae30971 0x17d420246cd8c9e 0x2a92202c56d0d9a 0x25e6310877b035e)) (q (w 0x2ad43ff4a6f8b3e 0x183254bc2fd060a 0x203c2028a9714f6 0x11c409856d157a) (w 0x101602f806100c6 0x1b341da85f7090d 0x17a44038b191016 0x204025864f080a))) (q (q (w 0x203c1b7836b0106 0x17c0308063157a 0x11c409835714de 0x1fdc2b688cb0ff6) (w 0x12c2ce859b00fa 0x1792024c81f0092 0x1b36537840594f2 0x1241ab80830102)) (q (w 0xdf2465c07d0fee 0x19543058a770a32 0x1df43c0895114c2 0x206c39782510ef2) (w 0x1fdc15e83571196 0x11c409881f00fa 0x15f4366881a84a3 0x20440f804904a2)))))) (q (q (q (q (q (w 0x1f43fb83570106 0x206c31588168093 0x12602482518b4a 0x12428cc35712f1) (w 0xa5a024c07d0fee 0x274c2a082fd0306 0x2c64403407d8ae6 0x207c31c85e70ada)) (q (w 0x167c2d282511036 0x11c40980830102 0x1882041c0491006 0xd3417e82519492) (w 0x20403f83910726 0x28b448d854c8d9b 0x9c40c78aef102f 0xb6c26e87f70fe6))) (q (q (w 0x1b3415a82cf05b2 0x894268881b0c72 0x204c030805f00c6 0x20c0248803008e) (w 0xe4c19489e88d9b 0x207c317808100fe 0x204e02488030d9a 0x6bc138818f102d)) (q (w 0xb6416d87f70fe6 0x248426e8813056a 0x18c04186cd103e 0x124401806100be) (w 0x18bc31c8a9c8107 0xe4a366c0491006 0x9e416787ff0646 0x119c4c18a830ff6)))) (q (q (q (w 0xed41d084b9101e 0x1fc030804b090e 0x17c289864f0102 0x1b341e3804700c6) (w 0x12440180831016 0x9c43a24047900e 0x1c4426e86bf0097 0x27a457a834d0646)) (q (w 0x18c2fd83910726 0x20403f806100be 0xf1c02384a10fe6 0x202c02488030d9a) (w 0xaba023c8070106 0x1b6438440498d6a 0x1aa44648afe80bf 0x18e13882ae80c3))) (q (q (w 0x67203fc32f0c39 0x18e4596408182fa 0x193e365873e8107 0x183235ac357099d) (w 0xb4414d46cb8616 0x249c31146cd8166 0x230c36f47458932 0x29023f9c3c707a6)) (q (w 0xca430d47f7856e 0x1ffe1ef888e8ff7 0x1d6201cc00d0071 0x11c006800b001e) (w 0x19fe0be867e9007 0x2bb201fc397007d 0xb0c0c543978886 0x55e03b81568317))))) (q (q (q (q (w 0x1d2a403c2bb13fd 0xcc459474b856e 0x37615e80dc9017 0x282a180c01f0601) (w 0x144283481388ce 0x1bc2de45038a06 0x46c02a45078b76 0x15dc0c845bb808e)) (q (w 0x16f613888068323 0x162403c2bf167d 0x11c01c40598506 0x1d5a40bc2410073) (w 0x11c006800f0016 0x207e40584929037 0x23ba459c8e311dd 0x117c06282bb1426))) (q (q (w 0x6144db48c384e2 0x117c1e383ad08a2 0xf2435f8a629197 0x117c54185ef0796) (w 0x16840bc828891c7 0x1924350854d0312 0x19bc02e80c711fe 0xd3c1a9835507be)) (q (w 0xf2435988fb0e12 0x19a436c88e30796 0x9c422f89830bde 0x49c1a5405d856e) (w 0x5545a089ba82f3 0x47c210850c86a7 0xd561a384c10972 0x1d3c44484c91121)))) (q (q (q (w 0x11c00580368b43 0x214449b884e806f 0x24c07e474f90b2 0x246e2be88688127) (w 0x20e2490c04f0a19 0x2cbc3054937831e 0x21bc268857d08be 0x212a4bcc87310ee)) (q (w 0x117c37549e984f2 0x282e1e38a8693ff 0x15cc5434a13875a 0x16b428c4a2d878e) (w 0x29be4c986d49483 0x23640334a779692 0xfbc07b80fb00aa 0x2a1a53dc04707ea))) (q (q (w 0x4dc24d4a878b5a 0x291c4da4a978c46 0x1b643bc8628953b 0x18944c98b48954b) (w 0x2bb60ee855a95c7 0x179a577c56d0dd5 0x11c29381650f3e 0x178c106826a9667)) (q (w 0x2d061128858967f 0x2d261ae82790565 0x299e1ae827914cd 0x70a21ac43512c9) (w 0x17a42f184470ada 0xf2c2c481aa8387 0x183c28d83af0226 0x280c4fe84930c16))))))) (q (q (q (q (q (q (w 0x1bfc326895114ae 0x117c3bd87790efe 0x17820d5c4d10e0e 0x2524b2c56d088e) (w 0x50c25d4b57828e 0x2dc62d6885696d7 0x2daa5b9c0f705f1 0x5040494b6b8296)) (q (w 0x13a407a84ba8127 0x3d602383ef00aa 0xec40a0c7250931 0x18e42084b75878e) (w 0x1df451b441185b2 0x82c4694b7791f6 0x183c30588b10222 0x261c2da851b143e))) (q (q (w 0x1c8c30f84d11536 0x18bc4834b798ef6 0xd0430b4907808e 0x1c144a74341808e) (w 0x2dee02384f109e6 0x34005800f0de5 0x93c1844b7d808e 0x158c11e81f4849f)) (q (w 0x13ac25f43098ad2 0x16944b5897296ff 0x2e0e4d786629703 0x11c27a84f900a9) (w 0x6160c28496970b 0xdc4089866b0641 0xa342188137040a 0xabc11381c50512)))) (q (q (q (w 0x1acc2a6854f0556 0x1ccc48c88c90d3a 0x6bc0c785430e52 0x52c56f42058572) (w 0xc8608f8092844f 0xdc6023800f16c1 0xb3605782cd0531 0xa7e10f821d053d)) (q (w 0x1172218c04714b5 0x1a7629a8539083a 0x62a399c35710ed 0x9d632288d304ea) (w 0x1c1430c821d0539 0x86c0d04645808e 0x13bc275805494b7 0x50c32d4adf808e))) (q (q (w 0xc7a32dc2f905ea 0x11c358431f8416 0x1af602386bc8d63 0x152368c0470da1) (w 0x11c0164055808e 0x1b4e02386d2805b 0x18ca381c0470e05 0x11c3c24633808e)) (q (w 0x1e2602387888f0b 0x1e3a3c5c0470f15 0x11c3c9478f808e 0x2a160238a848f27) (w 0x1e8a3cfc0470f3d 0x11c3d347a3808e 0x1ebe02387ae8f4f 0x3a3b4c0470ed1))))) (q (q (q (q (w 0x11c005400f808e 0x36023800c8017 0x236a460c0471181 0x11c46e48db808e) (w 0x237e02388de91bb 0x24f24e6c0471399 0x11c4a0493d808e 0x253e023894e9283)) (q (w 0x254a382c0470e09 0x11c0024953808e 0x123e023848e800b 0x13f24e8c04713a1) (w 0x11c53644fd808e 0x29660238a5894db 0x11ba50dc0471435 0x11c46c446f808e))) (q (q (w 0x23663618aa2808f 0x15227ec63109f9 0x1525b0c3330662 0x1e6a5c3c327064a) (w 0x50c07f4b89898e 0x176c29a4b8b85f2 0x7be0f7800c8bb7 0x1c125c6c9570ec5)) (q (w 0x186c30b8b8f8b2a 0x2e4e0cb82969723 0x277a5cac62f1281 0x19f24efc5ad146a) (w 0xa5c30c8989043a 0x13fc382467d8672 0x2e3c5cbc6190c2e 0x1a942984b8f8f26)))) (q (q (q (w 0xcc456c46a58a76 0x2e6e3bd86229733 0x12e407b83ef00a9 0xcd402a4b9d8976) (w 0x17541104b9f866e 0x2bc14c45d58bba 0x44608883a88bbb 0xe34131812500a9)) (q (w 0xbda131c2d90716 0x109410c8055023e 0x2e8610982f48753 0xea41c7812500aa) (w 0x2a0a1d4c4250c5e 0x144407a4ba388be 0x2e9602080e681eb 0x2e9e24f8b850911))) (q (q (w 0x256417384c3121d 0x2bb657682f4921f 0x9aa348c6910cc5 0x2ea62f485e10432) (w 0x2c8a5d5c2350bcd 0x10845cf40ed81da 0x1545cf85dc9647 0x23043cf83e0975b)) (q (w 0x26a44e284be87c3 0xcfe19f867a975f 0x19ca33dc63d12f5 0xf1c22f83d30dce) (w 0x25ee11f836a87a7 0x1e7c5b9c43116e5 0x23025d8c5650b1a 0x158a5d9c05507de)))))) (q (q (q (q (q (w 0x6cc1554bb5884a 0x3dc09382f8976f 0x228c34688a09773 0x2ef64c2853e9777) (w 0x6025dfc9df1141 0x2f0e0378bc18372 0x2f0625f82f31781 0x227a5e2c3c71105)) (q (w 0x16b452e4bc793be 0x2f2e44f8bc51793 0x2f364508b770761 0x216c102c2710409) (w 0x2f3e3f6881d1092 0x5425c83e90769 0x227c5e28a8697a3 0xb4c14b4a879486))) (q (q (w 0x2a1c5de8a3697a7 0x2f344514bd59486 0xb4c5c94bcd910a 0x2f565ea8bcc9727) (w 0x2f525ebc1af13bd 0xe945e8843b1502 0x2f464d482ef0c3a 0x21124c2c9850c45)) (q (w 0x150c5658857031e 0x2e6c5edc72d17b3 0x154c0378bc097bb 0x60c4df8b9a9783) (w 0xed420a8bc117bf 0x2f4400a834d074a 0x2f0622f8860882b 0x22325e8c1af1085)))) (q (q (q (w 0xec44274be188be 0x27244504be390ae 0x2f9613989629393 0x228a5f3ca430a7d) (w 0x2f9e5f389c99392 0xed402880fd1351 0x1b420a80150022 0x2fa64988306882b)) (q (w 0x3f25f5c05b10d5 0x8944344bed8236 0x52c0a184bc97df 0x2fce31e85e697e3) (w 0x2fd6121823b0ac9 0x223441f85a30a31 0x29a25fbc88b10de 0x15bc4514bf984e2))) (q (q (w 0x2f9a5fdca431142 0x2f9e311877b0e5a 0x2eba5fec1ed0301 0x441da805101fa) (w 0xb225ffc06b002a 0x2fd45ff4b319662 0x2dd60628b7497ff 0x10545b58bff0019)) (q (w 0x179c20d83b497ff 0x30045c985549803 0x2f3a601c0150be2 0x154c5f34bdd97ba) (w 0xe946018c0597ba 0xb8411a8243069a 0x345d782ef0c3a 0x2fd45ff841516d6))))) (q (q (q (q (w 0x105620a8b6b001a 0x2ffe02880530691 0xeea601c41b0bcd 0x4c3e04c078836) (w 0x18323e0c3b70776 0x1ac3e04c099486 0x1b1e36385ee9817 0x12fa5f6c09117d9)) (q (w 0x2e8a605c3471816 0x16c4304c0d878e 0xd1c5f8836c981f 0x60c4df4c0b9816) (w 0x30143118bd30ef6 0x88253cca790aaa 0x29e25efc05517be 0xbbc30e8c07074a))) (q (q (w 0xd341218235097e 0x29e660582e1068e 0x2f72468c1af11a1 0x17c42f3826b151e) (w 0x14c25c8443033a 0x154c1db83bb001e 0x2fc4603834d074a 0x302c53c82e1068e)) (q (w 0xd341d28be7082a 0x12fc177861c94f3 0xd1e605834714f2 0xa6253cc41b08b5) (w 0x16b445042d185a2 0x1bc4e284b897bb 0x2cc659886d497cf 0x2fc62448bed175d)))) (q (q (q (w 0x2fc2602c06f0a25 0x1b044b14bf1893a 0x24dc42546c184e6 0x258e602836c926f) (w 0xdb45f38bf116d6 0x1a25f3c34716d6 0x2f7a5f8c9c50742 0xdac11a80670766)) (q (w 0xbcc5b5834d074a 0x2ebc07d82ef01ee 0x2f7e1a38be7082a 0x1542f8892d17a9) (w 0x1f9c22184370766 0x1ca2602c3a50a26 0x206c3a38acb17d2 0xd9c602850f001e))) (q (q (w 0x18745f884b917be 0x2ebc07d82ef01ee 0xe941a38b6b17ce 0xc1a1a3c415069a) (w 0xec443b44159626 0x2dd44464bdf90da 0x2dd6445887b1056 0xf1c5f3ca2513e1)) (q (w 0xf1c0d34be9860e 0x302e3c88a02834f 0x30464508b391091 0x220442281a71061) (w 0x2c21d8b1a834f 0x23d45f884b89827 0x3056512830697e3 0xd1a60bc2430ac5)))))))))) (q (q (q (w 0x15c425c4c1997ea 0x30645b5836c9837 0x12fc17985689833 0xd1e60c83470ae2) (w 0x3f260cc4310539 0x22ba60ec11f0286 0x307426048af97f6 0x22bc5dd4c1d8026)) (q (w 0x2eee21083ba915f 0x1bc1b64c1f868e 0x50c4e284c09843 0x10841da4c2380da) (w 0x18e44964c25868e 0x271460e8c24925b 0xed2613c34700de 0x30762108571183a))) (q (q (w 0x309e6138c2306d9 0x258a5d5c2431755 0x307c2718c270296 0xc144264963868e) (w 0x30741a34c278616 0x305c0a5836c983b 0x258c1a38c1d0962 0x258e221800e86db)) (q (w 0x20925f1cbe310b1 0x1b46104c17818a 0x4a4095829c983b 0x30a627480549843) (w 0x12c42b184430b7d 0x1857 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1703885825068828578298268649308164),(2,1153060607526346949),(3,22951927833),(4,99136086663492746806173704),(5,113261375897747),(6,113261375938718),(7,113262785314974),(11,1080970574069645424),(12,27985092627),(13,145140366901257),(17,1531292598890307604),(18,14056711752231344865312),(19,25635856415),(20,1711436583985127484),(21,106663500726279),(22,1245321),(26,106663500726409),(27,113261375897751),(28,113261375971486),(29,1630402),(31,1459212463790161989),(32,1376393),(33,131954281685163),(34,15089778950057228369924),(35,586854610503392973041473765539),(36,16926806333680657260265480),(37,170428463489049),(38,1062978719642673354),(42,13691617436),(44,123156577083445),(45,123157383282747),(46,34155290643368918720233476),(47,23019012146),(48,1391646373677826086),(49,1396146674367512598),(50,106663500832914),(51,106664373272722),(52,113812473921682),(56,106663500726277),(57,837759151493054619),(62,14021128878653820608619),(63,1139540462862295221),(64,94569476980901),(65,1085495068042207385),(68,8707921669664318021834),(69,1270064574820999191),(71,1711436583582269469),(73,102265051635863),(76,11363464596172608577555),(78,1711436585461309493),(81,10182836931263069331474),(82,10182981046451145187346),(91,810733705035423890),(92,954848893111279762),(93,954862087519248530),(95,7971749568271073798052581579292676),(96,414381199201837081),(102,10201784466),(103,10604445847),(104,10604437650),(108,10805764242),(110,369335305981206553),(118,15121510078609214046209153087049875460),(119,1139531116745236628),(122,8670983144969795371167),(130,15532428756830967447572),(131,98966449619093),(134,9445746397715736690781),(135,3925101312243605753475342567640764150993436676),(136,12545263197534684782662),(151,563003285439995957),(153,1085497268340744399),(154,22951829571),(157,1139513522209980564),(160,24092655638),(171,193137990638882247014594314246),(180,864779649745649816),(181,1008928922883293336),(182,1008911880453079196),(183,1008911880453062808),(185,71953004475806366127747357286844481577),(188,9298023808193998979221),(194,3025626356195428696086),(195,120960977551519),(197,11363487112521276825641),(198,1947341606001797778061369811271684),(200,195720250826797),(201,10773132750418941878306),(206,94569275629730),(207,98967322140834),(208,98967590576290),(209,98967590600869),(211,12102118047035448705092),(212,983013854359826791564545646616),(213,115759259418575661149847556),(217,23576488628359877917540356),(219,11275657378),(220,11678318759),(221,11678310562),(223,1724947381122146345),(224,22951903239),(225,633898146676441593120836821084),(227,210561980129333),(228,5192893567699168426239620892925960),(240,792374714829109685930913316909),(247,1058459173606678686),(256,114859537981652103437107245),(257,12961514582984054673821333534338498564),(258,37479209426485447112130566),(273,14056689230934203318292),(274,1024113),(275,122608164495519),(277,1896049531741945881),(278,5503574086),(292,24092753970),(293,118761551200349),(295,1657386792661819437),(296,563010432735363132),(297,208915598319661),(298,1071986469458256035),(299,11216124835161333678124),(302,71938207566063035659657382),(305,77379406835057286410895529),(309,864788446912544936),(310,1080961229026328744),(311,106663500726289),(314,4382515672016318803437522207894360869488869380),(328,188421),(335,1067454278904684692),(336,414377900465750052),(356,96718677692073663306997785),(358,869298094323507353),(360,846776247090618516),(369,1531274456545533971),(373,11806353092076055732249),(384,210470662604424519479910858758),(385,1896066026362380313),(387,25636462654),(388,8707921659766498492578),(390,131954281144384),(391,1711436584387567645),(392,13577312605487772540976),(397,14020088499304699224117),(399,2210970833029067331860461986643972),(400,121508518387863),(415,1153060609002479789),(416,1153060608600146101),(418,1135012671898730676),(419,8707912662465063198911),(425,29319845709415372709863449),(426,9298167941526634266821),(431,5940414595020385378357),(432,1153060607929000124),(438,8707912661913830940858),(440,7600842277073078861864),(441,1477227411920986137),(442,23018913830),(443,22951977033),(459,1058468521871622306),(462,15384953893329838833731),(468,76473302842717866900816059),(472,196820165550153),(474,13691822274),(475,14228693186),(476,3187019),(477,14228750533),(479,93090424349583742737989661),(481,131404525985950),(482,647241),(486,121510263562434),(487,1687751),(488,3440705),(489,382849953691107378),(491,67405731997307390244651154),(493,3136315827835799674905),(495,22951927830),(496,1085498367852191900),(507,981897982089142466),(514,1085498367919390896),(515,208915598417965),(520,132505648242857),(522,58829375520818),(533,1720568578212331599),(535,1855518784564404265),(536,112162871140533),(537,15827801855187573358662),(538,15034097867),(540,9445818463007429746864),(548,195721458982985),(550,1585335794821341257),(551,1585329197751640141),(553,12396716465226540220488),(554,12396716473473078771788),(557,123159329751244),(558,131955422773452),(561,14351949740946371952644),(562,382846104058011673),(566,14647124667723489001476),(567,130306960498860),(569,881506398395621404264207106084),(572,102766516501106982958301189),(576,2892117),(583,139103993340097),(615,1396151622773940262),(622,927840490963058740),(624,484580535116017071708273308581172393066500),(638,139104395993275),(641,1135030266232520916),(643,16108085482),(645,315286062534901785),(652,7382507561),(656,11363757335096391540756),(675,23891640325),(696,1663173),(700,517249969158873018266992701427225173475332),(701,77378373754336014710841499),(720,1008926177526521949),(724,1039986903416344957671581024260),(725,1603343596932210761),(727,2629694),(733,112161730027669),(734,46733271146521),(738,5192853998656006542512838547832984),(740,231452701007907),(742,210014103412767),(746,77682376290325531360313508),(749,596757527166580597898155270304),(750,846777897163399321),(759,28991701042),(772,22951927878),(786,210014103412795),(793,139104395944129),(794,995398884091404445),(800,14351864145614343290884),(801,103366643761215),(802,9445872488607349317780),(803,2271818061839579567226941136306180),(804,14647012050793696116740),(805,14794631044877875544068),(806,3449175),(807,1616823055907340310),(808,846776247292018836),(809,50583239802953),(810,3547457),(811,1139534415280119956),(812,8154307656826913833117),(813,8154442768665032343698),(814,3350793),(815,14315015698961427202052),(816,3416427),(817,14610163604140780027908),(818,8265069193209423577184),(819,14942204997467551956996),(820,28454830130),(821,14351918195407746891782),(822,3449141),(823,14610172612439680614406),(824,28253503538),(825,28723265586),(826,4169446090902021226537),(827,3252501),(829,72846082657525256110481568),(830,77380587588830130597200053),(831,102266259726501),(832,3547417),(833,3186971),(834,15906414786),(837,1531305792627163204),(838,7584178244),(839,3514711),(840,10810134324956612395012),(841,59379131383858),(844,4169459615997507575881),(845,3481897),(846,77380107905923624212218016),(847,1013430327178862740),(850,633893310309008307953239031960),(851,1603340846676647972),(853,3416373),(854,8744815157811736830106),(856,1139541013624758459),(857,3547445),(858,170428664815654),(860,3449143),(862,139104127639708),(863,3547447),(864,15237573588926331265050),(865,3416379),(867,21139963954),(868,2629941),(869,1711436585125765173),(870,959366237774971033),(871,8744621485983115149468),(872,1071985916615409820),(873,130305752391836),(874,25636118587),(875,3416411),(876,27985068082),(877,2711877),(878,3252549),(880,5503524926),(881,3449161),(882,3481929),(883,3514697),(885,486439342995816521),(888,981891382267494490),(889,873800593164091450),(894,2793582),(895,3449173),(897,139103053766828),(898,139101912670389),(899,6174711881),(901,23690100761),(903,873790697559441448),(905,129758144053359),(906,927837191354384408),(908,116559507513384),(910,873797294629208116),(914,2941271),(915,106663500726344),(917,3416421),(918,3449189),(919,3129409),(921,131954281152575),(922,954869236425367636),(924,210570704724052),(925,25703596105),(928,3481963),(930,4698128406),(931,1053948976305422442),(932,9445818464106941358256),(933,563009331411722262),(935,13135162760952082833460),(936,1062978718233223341),(937,24785045562638677458583560),(938,1008912980031717472),(939,1135013769598091388),(940,873803891698974784),(941,954869784503271508),(942,195721458720809),(943,130857655943341),(944,1058466322244468931),(945,1387144423317872681),(946,9445818460807802511536),(948,9335137974922652352688),(949,71032693923599713257816216),(951,633898146602654643770208157857),(954,3383361),(955,93090424349585941761245209),(961,828761848514101396),(962,139101912703165),(963,130857655181387),(964,139104395894977),(965,139104396091548),(967,1067481769648562348),(968,22884794418),(969,1153060609002741948),(971,7822248249101095469202),(973,115465181766875633651769426),(975,132507057873052),(977,1071985916682657962),(979,139103322218668),(981,959367887847751827),(983,139103053717676),(985,8781708647608557986005),(987,40135731494937),(989,11363757331797856657449),(990,1711436583582310429),(991,9298240007917838893258),(992,954871435381424283),(993,3121467),(995,76171182144862936817508547),(997,1947341606001797778061369744162820),(999,118761551593629),(1001,119856968712215),(1003,92369177813049),(1005,12101424440460393652249),(1006,7181320242),(1007,1053965465691218016),(1009,14966513810),(1011,1008928925097934994),(1013,1153060609002537121),(1015,123160269275311),(1017,60478508834884),(1019,1387144423384981540),(1021,1153060607593291963),(1023,1540369625253904406),(1025,927847088032825408),(1027,170428664791065),(1029,21460130551753330342887428),(1031,981897980142665818),(1033,567647814387152170782995185821301432434692),(1035,131405465313438),(1037,1135020367473262716),(1039,846775771547755801591574298628),(1106,972894630655205529),(1107,828761848581218452),(1108,972894630655205523),(1109,1071986469458452675),(1110,3121509),(1111,1135039063196926020),(1112,14462598659850004201478),(1113,18740564065546316900671508),(1114,986402131136774339),(1115,123159530176581),(1116,1711436585125814325),(1117,1711436585461358645),(1118,25636487227),(1119,869299194237984922),(1120,1085498367852232860),(1121,46733405364249),(1122,12433456811741953523718),(1123,23892107372),(1124,3383607),(1125,62128917225545),(1126,1724175665335251888982071854546948),(1127,1062978719374139562),(1128,196820165550121),(1129,14499483139698522718212),(1130,1582216129875072045039775274549252),(1131,1342130966160039973),(1132,229252201406490),(1133,1071985916682657955),(1134,1153060608600146113),(1135,1153060608667246785),(1136,3137877),(1137,25691961315305077944139780),(1138,15033172039),(1139,5503410201),(1140,27716632626),(1141,188572754477088),(1142,1396149972902494249),(1143,1396149973103820825),(1144,3481957),(1145,486438793239928882),(1146,999920078253678739),(1147,8117553784117240520858),(1148,1531305793096949842),(1149,3481959),(1150,2941239),(1151,2877989334516116881412),(1152,140754468577483),(1153,1711436584052023349),(1154,1067474072664383642),(1155,139103993290945),(1156,1630371791967707210),(1157,1630365194897940522),(1158,1071985917487964323),(1159,63144699026110621330755484294800957490),(1160,14130498728526183047193),(1161,1531274456948449353),(1162,195718774595620),(1163,27716534310),(1164,3383655),(1165,1080966173539803194),(1166,315281113725829140),(1167,11363757331797856657444),(1168,9298167940976408625325),(1169,186923084324869),(1170,170428262187030),(1171,3137879),(1172,22951903311),(1173,1387139475112869893),(1174,8892402629995650359469),(1175,1711436584387829820),(1176,3383679),(1177,25692367161692399082029097),(1178,3416405),(1179,837768498012176421),(1180,227806659927695040259314450457),(1181,563009333223923785),(1182,1153060607727730907),(1183,3514709),(1184,1153060608600088769),(1185,72846340790327503503016072),(1186,8892375584755768672392),(1187,1013431976647631002),(1188,27716862014),(1189,60478643052594),(1190,25636487233),(1191,1153060608599883932),(1192,3416445),(1193,9445872493556225515707),(1194,1531292599292960773),(1195,20737310770),(1196,1711436584052072507),(1197,1531270607113986073),(1198,22817710085),(1199,1139515171880214682),(1200,3383358),(1201,1076482919575699614),(1202,9445818464106940571729),(1203,869297544769216676),(1204,27649409060),(1205,24092983358),(1206,851279295821291666),(1207,3383639),(1208,210562987032608),(1209,24025899046),(1210,24025899078),(1211,1558296054712672282),(1212,72543814273091454869438514),(1213,105565935427742),(1214,1585320400853147677),(1215,2916357),(1216,3136315827836806266900),(1217,5503500341),(1218,2924606),(1219,3129423),(1220,1153060607593291957),(1221,208915598811228),(1222,3025518258807913086996),(1223,24025874505),(1224,2941285),(1225,3137917),(1226,414377900465766420),(1227,210564866211932),(1228,27716632649),(1229,3129403),(1230,72241877839983394625495176),(1231,3129583),(1232,8633891473697612832933),(1233,3579082728198977789981),(1234,131957436186847),(1235,130307161989326),(1236,120960977592474),(1237,563010432735346747),(1238,8043739782374401204373),(1239,126045163792461872479911940),(1240,1711436584052072501),(1241,1715922041267961876),(1242,208915598762076),(1243,22951903305),(1244,22951977030),(1245,12544200348022960726041),(1246,1531274456545533977),(1247,28253388836),(1248,1531292599292960836),(1249,1396149973103845398),(1250,128656686538949),(1251,188021991850009),(1252,13135216819544397938756),(1253,495430047629721638),(1254,1153060607526346938),(1255,139104396083420),(1256,1153060609002799291),(1257,208915598762044),(1258,8744810636617775857818),(1259,24025546793),(1260,11437274092115052609561),(1261,14351940706808008589316),(1262,1153060608666984621),(1263,876582),(1264,28253528114),(1265,104466155413658),(1266,13577312605488510935113),(1267,76169411041232688092774554),(1268,102266661404723),(1269,124824173604042111316967428),(1270,196271215042620),(1271,27716632635),(1272,24025849926),(1273,24025849929),(1274,25703579684),(1275,70730351788226115544768659),(1276,60478844264501),(1277,1153060607929049276),(1278,186923151433748),(1279,59379802611785),(1280,1585329197751697481),(1281,186923151433796),(1282,22951903257),(1283,20871528498),(1284,1058467972988494019),(1285,60480387883076),(1286,13577312605488510672937),(1287,2810167),(1288,436899746893275161),(1289,60480387981385),(1290,208919893876828),(1291,195717633581097),(1292,414377900465627161),(1293,995407680587128986),(1294,28253716548),(1295,230905831235613),(1296,925766),(1297,3449191),(1298,3137895),(1299,3137847),(1300,71335294331400890841784490),(1301,24025874473),(1302,563010433742086212),(1303,23892697156),(1304,2809921),(1305,3440750),(1306,2941038),(1307,3129457),(1308,195720317935657),(1309,126038486647562444502089764),(1310,10441199443482421362692),(1311,1558330689396105298),(1312,7181180969),(1313,131957099831405),(1314,12544222869319833788441),(1315,3121262),(1316,210564866080828),(1317,24092753990),(1318,8855500134099086557358),(1319,3137905),(1320,508966138702209097),(1321,1711436585461702748),(1322,1724947382934183989),(1323,3514721),(1324,1067465274222354596),(1325,103915929772194),(1326,7382646854),(1327,7382646857),(1328,3481969),(1329,6287740115727710022882121526329348),(1330,140754468831293),(1331,188570204045334),(1332,45084339224601),(1333,7583973449),(1334,918837140670292132),(1335,25569009723),(1336,563000535318700054),(1337,38486464077844),(1338,2809966),(1339,68726725025851),(1340,123159329751237),(1341,586854611093760847591421329563),(1342,68726725247041),(1343,11363464597822077575204),(1344,1062978718233223331),(1345,5503500338),(1346,1139543212782231701),(1347,1080992561818894404),(1348,116560313409685),(1349,995412079103115413),(1350,1396151622572515366),(1351,106115422920868),(1352,1630365194897940554),(1353,923343489412317364),(1354,1139515171880214698),(1355,1720563079647379487),(1356,45084674670614),(1357,3129375),(1358,68726859587676),(1359,14130485216627722174490),(1360,131957302050973),(1361,172627352576026),(1362,60478642962482),(1363,990910679572979865),(1364,119860995194963),(1365,138554371817629),(1366,557140121141952939102823506070),(1367,123156108107928),(1368,77378373754335464955224224),(1369,77379480572492335677833375),(1370,1058450378654703779),(1371,3129451),(1372,855787295844180133),(1373,210564866211900),(1374,563009333559517249),(1375,116558433779735),(1376,1711436585126076507),(1377,5704761394),(1378,855787295844130979),(1379,139104060186811),(1380,25637159098),(1381,195721459228740),(1382,22951649305),(1383,104466155388989),(1384,1058450378654703791),(1385,1711436584387518493),(1386,38486464053273),(1387,1067481766225600674),(1388,1058450378654703789),(1389,7969822190145497145480),(1390,1153060609002922204),(1391,121510733455532),(1392,71938096872088344611627174),(1393,563010433809129531),(1394,959370087072440473),(1395,210019204399128),(1396,14966522007),(1397,122609439637699),(1398,109414797284651491606233195),(1399,1067403694926610505),(1400,131403384914083),(1401,117110606307481),(1402,22951804953),(1403,959372835851509917),(1404,369329258063347737),(1405,24092753979),(1406,11806479192865622130736),(1407,1396149973305196582),(1408,22951976982),(1409,35738087759913),(1410,1531277205324841037),(1411,229253677801525),(1412,3407931),(1413,208915598368813),(1414,193524851810396),(1415,140754468700269),(1416,1153060606586699971),(1417,25703366706),(1418,1270046982970499095),(1419,2924887),(1420,563009333559468105),(1421,990912328102273171),(1422,23623114769),(1423,5503434802),(1424,6107414578),(1425,995403832497774773),(1426,28253503547),(1427,25703366715),(1428,671803),(1429,1582216135013560243774555336785924),(1430,1153049062452764825),(1431,25569148978),(1432,4612122903329330503705),(1433,5192893617573520432040601749684385),(1434,7382671433),(1435,12212086874558538317828),(1436,24025849897),(1437,195721459228708),(1438,986391685037899923),(1439,5192893617573557357036902855041192),(1440,131953475952692),(1441,229254281846834),(1442,126038486647562444502089769),(1443,45084674768921),(1444,170428262039574),(1445,128657827389637),(1446,45084876095513),(1447,8597196170325365751968),(1448,128657893744736),(1449,562996687028002841),(1450,131953475838004),(1451,860274950338150547),(1452,1396151622371262502),(1453,1139531116543770772),(1454,99436842072599340905447428),(1455,756688304107593768),(1456,139101912670395),(1457,14462598669197799194630),(1458,1071986469458370735),(1459,186922681475101),(1460,12175256455500821782597),(1461,120960977461407),(1462,1080970574069645437),(1463,696379),(1464,128654940954676),(1465,8080592741425252483229),(1466,1080992567657693268),(1467,2941041),(1468,8519552970726865257224570285375492),(1469,9445872505652464279733),(1470,927843789497942074),(1471,986405430141468826),(1472,7583809574),(1473,69287733473291885396264490995736952836),(1474,123709890928812),(1475,112163139592379),(1476,945890769034245209017639723090),(1477,65893504672012992762839186),(1478,3025558794503295746089),(1479,1153060609002741941),(1480,1153060609002799285),(1481,103366241099939),(1482,139103993241793),(1483,1153060608667197621),(1484,1139539911093215405),(1485,3440702),(1486,8670969634721742938284),(1487,112163139592373),(1488,1067457577909444781),(1489,5704826930),(1490,7969822194543677874326),(1491,1013427025690697876),(1492,633898146676441610717519790248),(1493,9445818463005819003055),(1494,7527140877968797434009),(1495,1053963273782206618),(1496,72846562340426815028764842),(1497,8892402629446632571036),(1498,1071985918763180234),(1499,51509167028041400507450347241076817924),(1500,986391134141128853),(1501,14832795845),(1502,25703579716),(1503,138554169589798),(1504,116560715472954),(1505,932338592629686435),(1506,16107044935),(1507,131957099724838),(1508,7181320262),(1509,131957099724882),(1510,138554573144188),(1511,9297969753449839493178),(1512,123156577386535),(1513,103366241099940),(1514,138554573144132),(1515,876585),(1516,13135135721761327259716),(1517,15533212451343568969796),(1518,138554169589871),(1519,1612420620879749184),(1520,131955623329875),(1521,1612420623698919476),(1522,11585118262331840045082),(1523,25703571526),(1524,7181246526),(1525,9298167921732807360636),(1526,102265185853589),(1527,131953878605882),(1528,70730351792736861527957666),(1529,72846562344933714600403120),(1530,129758144225455),(1531,8855491114254508294228),(1532,45084339249177),(1533,138554573144173),(1534,842269348727128227),(1535,1135019818925662394),(1536,77380144857966262093365424),(1537,77380144857966262630260912),(1538,23021282594438161322426311664618821497637896945810),(1539,14228791493),(1540,1711499815500619836),(1541,414377900465750066),(1542,5704851506),(1543,8265096210409544024148),(1544,1612427220768587900),(1545,67405731997299143102152851),(1546,24092958782),(1547,102264782405655),(1548,918837140468826260),(1549,122060556427461),(1550,13893099706),(1551,8707912661914837622975),(1552,121508182917277),(1553,8634076146023091658911),(1554,8707912661913830965439),(1555,864790092890742843),(1556,1013431426891743404),(1557,72544257098549064202150062)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1473399,get4 s1473399 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1473399 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20943dbc1af0f6d 0x30b641c884b10be 0x16fa01bc147006d 0x15942b48c2f87e6) (w 0x20d2618cbf503d6 0x2eaa619c85b0096 0x308a61ac06f14f2 0x11140074c238296)) (q (w 0x17541108bab0ba6 0x13040a589628bab 0x15a45fa88ab05e6 0x177c2ea49638742) (w 0x130417982ef0442 0x8ec11a822085e7 0x30de28784448bab 0xbca61ac5f11869))) (q (q (w 0x13bc00a8013180a 0x138c61a836b09da 0x258c61183a1073e 0x307c56f836d184a) (w 0xb3c14c42f3868e 0xc94179819f073f 0x542a98c3506d6 0x121427189631846)) (q (w 0x30941a38c1f15be 0x307c27688af06da 0x258c1a384c3074a 0x227a179c36d184a) (w 0xf321a3c5a50b5a 0x2c07e436d89c6 0x219c1a88874879b 0x21ac1a8887892c7)))) (q (q (q (w 0xed421084b8980b 0x2b2c4334c1f8ae2 0x22842d688bc9847 0x3640724c2590d6) (w 0x308a06cc0e90f56 0xd7443540e986ba 0x308e4b5898e8f57 0x2fb261ac8850f56)) (q (w 0x9c44f44c39828a 0x30ee4db888493d3 0x30f625c8c39097d 0x159261fc1e90ad1) (w 0xd5c42e41ef83de 0x2ebc61c84889883 0x8944464c399836 0x21e411288769887))) (q (q (w 0x311e0cd8296988b 0x223c42d895b1069 0x19c0da81809893 0x345b641e583ca) (w 0x21a25b6c00b1036 0x15a2625c5a51336 0x223a626c563047a 0xd3c4374c439886)) (q (w 0x29a613c8a68989f 0x9e436c4c5188be 0xd3e1a7887698a7 0x20420c9c6910325) (w 0x26dc43d4691963a 0x315613c8a82963b 0x15ea62bc3c713ad 0xc5442e457b823a))))) (q (q (q (q (w 0xb9c11481de98b3 0x281441841df85d2 0xba64c7887e8453 0x316e1f9850f0971) (w 0x13262ec9a50971 0xfcc044404d87e6 0x312e625861e8113 0x21ac43284d110c1)) (q (w 0x188c2d6896298bf 0x22644e0888a92c7 0x127c55349c19142 0x31862ef8390893f) (w 0x21d442282c91061 0xb2643388a11132 0x30466088a251849 0x1b54612c30d0c3d))) (q (q (w 0x309c62c884a98c7 0x212c4d8885c98b3 0x2a32632c60f184e 0x16943124a8d835e) (w 0x25644c9862498cf 0x29be537895898d3 0xa7414b82d50171 0x31340448a4c98d7)) (q (w 0x27140368bec949b 0xa6a4e2cc3d175e 0x17c43524c6d8bf2 0x31c62b88c3c98df) (w 0x1cb432a8acb0591 0xb26608877b0f02 0x17e4636821b0531 0x31ce2d285189823)))) (q (q (q (w 0x31d6451884910f2 0x2db263bcc1115bd 0x31e6033806900ca 0x17dc63dcc3d0911) (w 0xedc2b883b50842 0xb261648ac898fb 0x30b23f7c06f0fdd 0x17c430b4c2d80b6)) (q (w 0x158c62685be98ff 0x2ff65fe800c9903 0x320e07c85110979 0x20fc4378a411115) (w 0x2bc411985e6990b 0x2b2a578c00d17fa 0x15cc43a49ed93da 0xbd41918c6e990f))) (q (q (w 0x1a92637c00d03da 0x154c31b819d151e 0x106c2878c6f18f2 0xed460f818700a6) (w 0x127c63e807f0ae2 0x1a7c05680b505e6 0x9aa352c3b7093a 0x17c42fc8c011562)) (q (w 0x2d740d34ab18aa6 0x22043d88831108a 0x2ac20d3c8150fca 0x61c289806f0886) (w 0x2d40b583b500a6 0x307c2b88a8117aa 0x1a9455382f30912 0xe9463e83b700fe)))))) (q (q (q (q (q (w 0x2b43528c1f0fce 0x5ae2fb83b70912 0x1a962188ab91831 0x5ac210848515be) (w 0x5ae63e82f3076e 0x602558c1f305f5 0x31402441e783ce 0x21d2024c2b9007a)) (q (w 0xd1c30f4ab986ae 0x30060da824496bb 0x306625f82f10ad1 0x2eca25bc4b705ed) (w 0xed40298051133e 0x63c2a187291262 0x1c3c1d2816b0e3a 0x31f42b88b1b0aa6))) (q (q (w 0x1c761798c7d156a 0x12dc4cfcb1b18f1 0x1c741798c7d156a 0x12dc56c8b9c896f) (w 0x12de63e82f30c3a 0x12dc63e85711831 0x1d1c5eb870e896f 0x2472387c5531636)) (q (w 0x16b40c78881078e 0x1c765ed877b0c3e 0x1c743bd8ab71089 0x2dc4516471d97b6) (w 0x25c38e884f10ae 0xedc5e785f70912 0x1c7617083a50aa6 0x2f5248ecb4b133d)))) (q (q (q (w 0x5ac30e83a50e3a 0x247238ec4b718fa 0x2bc2387cb4b0e1e 0xd2c0d18bc30c72) (w 0x154c1da80530836 0x12fc17880f7030e 0x5ac38e870f1696 0x20c20b5c4b718fa)) (q (w 0x30244e4470f8b7a 0x1dec3bc872d12a2 0xe940b583470c3e 0x5ae38e84b705fa) (w 0xd1c25bcb77131d 0x5aa38ec881113e 0x3a0b5cc1f18fe 0x2260c38089189a))) (q (q (w 0x78c11e8c0300a9 0x267e3978874923b 0x10de21b84430bcd 0xbd24e4c1e305e9) (w 0x2472516c437041a 0x9ac21b491d8462 0x117c4db4ad9801e 0x1e003882695e3)) (q (w 0x20fa5e1c3151265 0x1a62601c851031e 0x258c30f45a38b46 0x14ce2ed85328d33) (w 0x6dc2ef85d115c1 0x12741d9853b00aa 0x176e31b8553002a 0x187c4b1c5ad133d))))) (q (q (q (q (w 0x301c2fb853a95c3 0x143c00786370bb6 0xe8425f80f70a22 0x31be5c382f48bb7) (w 0x127c5e78bdb1465 0x179c2cf8c6f02d2 0xecc02a825b03c6 0x32261708637074a)) (q (w 0x1dec37f8bdb1891 0x2a3c2f3859f0c3e 0x312631b826102ce 0xf7a645c34b05e9) (w 0x25bc4748623054a 0x117c23e86fb1262 0xb543c18097190a 0x67462481691916))) (q (q (w 0x149c64483bb00a6 0x154c00a83a50bb6 0x3dc48e82f3189a 0x3c31b83a1097e) (w 0xa960b585110a1e 0x12fa2edc49d18f5 0xe8428885db0f82 0x22146028be88bb7)) (q (w 0xa942ed47c19142 0xa9631b861702d6 0x2e1c13385f90715 0x2b822edc0550c72) (w 0x2f3c5ed891d8ef6 0x10c42f88a2c980b 0xb842a98513180a 0xa9417983a50bb6)))) (q (q (q (w 0xecc02a81870112 0x5ac1d084bf01ee 0x24fc2d689c08bb7 0x1dec30f8bd90e62) (w 0x2a3c1708bcf17b6 0xeec029819d074a 0x2242ed8553002a 0x2706152816b0742)) (q (w 0x144c03785f115b1 0x61c15289c10aa6 0xeec029816b0742 0x219a152c9cf0bb6) (w 0x1441eb45db93da 0x1dec34c43d78776 0x30e234cc7c117b6 0x5ac1d08089054a))) (q (q (w 0xa9400983d70bee 0x20c2152c16b0742 0x211442b888b08ca 0x8c41c543d79102) (w 0x89439947c185ea 0xc8c16787c09383 0x22342de8832939f 0x2b661d28bd4945b)) (q (w 0x221444785a31139 0x22456c45a39142 0xa960b583a1054a 0x3a5eacbdf10e9) (w 0xa5a5efc50f0a22 0x168c4514c39859e 0x2e43c145a397f6 0x322624e85329893))))))) (q (q (q (q (q (q (w 0x2e8a645c4a1154d 0x223c646c3c704f2 0x12e2647c86b110a 0x5ac1d08c7f054a) (w 0xa9639d885e82d7 0x21b263fc05b0c3e 0x324642f883d151a 0x7ac1078c6d18fd)) (q (w 0xed445588cf0b3e 0x138c56f84850aa6 0x31b60b584210776 0x8845f582fd0bb5) (w 0x1a640cf805b04ce 0x31b450d81fb1822 0x12cc17983a50fde 0x12141da80150aa6))) (q (q (w 0xeec27184ed15be 0x22ba0cfc16b0842 0xe941b68bdf189a 0x67c0b584b10986) (w 0xe3c2ff838883f7 0x1fbc6158ad886db 0x67e0cf816b03f6 0xeea0fdc62f11bd)) (q (w 0x5ac210819f09da 0x263c1e38140833f 0x211c0d78bc68713 0x99c5c382208963) (w 0x15a425a89e28bb7 0x17fe56f81eb15be 0xa745f58a4718c9 0x83c007813906da)))) (q (q (q (w 0x167c2db85d30422 0x22ac4678c4d0ea2 0x2b7c24284c305e6 0x154c1da84e309da) (w 0x67c260816b0842 0xb6c557436d8ae2 0x99c5c3838f0716 0x1a9460245d38c72)) (q (w 0xb222e9c2e10ba6 0x29e42e080e3125a 0x3f4036806b0272 0x13041b685d30126) (w 0x13bc24182f3074a 0x138c2768adf090a 0x4c2a980410ae2 0x67c0b58421076a))) (q (q (w 0xe942ff88ae8127 0x24c27684c305e6 0x320445742c982d6 0xe8426080fd00da) (w 0xe941648c7d0026 0x24c27684ef0986 0xa6a049c19f02d6 0x115c61b419f8336)) (q (w 0x215c4d888748593 0xdb60d7883e85e7 0x21ea241c43118d5 0x1a722e9c88908a2) (w 0x5aa2f8c5f70be2 0x1302049c0931776 0xd2a0b5c00f01f2 0x8ec0fb45ff8436))))) (q (q (q (q (w 0x226234cc2f705f2 0x248234ec8431672 0x86c56f48ab80a6 0x19ac3518256915f) (w 0x1a8e2728c2884af 0x2d92467cbf515a1 0x105c28648df8b72 0x130456f86a30256)) (q (w 0x3ec47a89e305ee 0x3dc1f580549243 0x12321f5c4bb0972 0x265c3104a7995be) (w 0x159412085be932f 0x2a040f9818107e6 0x158c2208c80955f 0x32568c3f50746))) (q (q (w 0x2b6617d824501f2 0x2ce413888fd16b1 0xf1c4424b65835e 0x2f1e22f80dc9777) (w 0x9c44278c57106d 0x2fd660988f497d7 0x301643d84d110fd 0x26dc2a7845f06d9)) (q (w 0x30144424c13878e 0x30de1a386209853 0x188c30f85a50e65 0x215c59c883698db) (w 0xc2c13982e498fb 0x18840ee871298ff 0x1b16362877b05ca 0x1b12389c0b514f1)))) (q (q (q (w 0x1d043be4a798ada 0x325628884ba9927 0x219a64bc0ad0919 0x16cc2704c998b5a) (w 0x4e408c816889c3 0x1cac4a8807c9937 0x10b459b8b68993b 0x24242058207022e)) (q (w 0x2a7459d8acb13a6 0x19844a8877b0e5a 0x14fa08bc61f0ef2 0x183a103c3af0b0e) (w 0x80a565c4db16ce 0x83c04042038f7a 0xe945178092966f 0x23e18e808e945f))) (q (q (w 0x109a5b3c6a31739 0x16341f78c9f89ca 0x328e0f580549943 0x1532652c40f0a7d) (w 0x32820d6c1ad0b6a 0x328a653c58d0126 0x328e17b82f501ee 0xc3c5954ca98862)) (q (w 0x261c59586229957 0xebc204853e9657 0x9c33586f508a6 0x152a204c51d0a36) (w 0x2c1b844298852 0x1bd60f5856486e3 0xdf2656c34d1945 0x328a1bec07700f2)))))) (q (q (q (q (q (w 0x2b7c5ce4caf970e 0x1d7445684069963 0x16cc1e5854a915b 0x80e1ac82029967) (w 0x32de3b68cb59736 0x32b65c38cad0c45 0x88265cc2710ce1 0xcac13281eb0336)) (q (w 0x328622c8ca09977 0x15a25b9cb7300a9 0x15265ecb7307de 0x237c0b546358c6a) (w 0x2a46fc3f50266 0x1d525abc92116ae 0x2a0265fc75b09a2 0x48c29b4a8187de))) (q (q (w 0x330e1fa875e9983 0xb5e16b81670725 0x7a60ca81e90441 0x886432890310a9) (w 0x4cc00685b903dd 0x33161958c4683df 0x329a65dc58f1975 0x2e7c1c54ca788b2)) (q (w 0x331e13482cb0c7a 0x2bc2585cb0b1955 0x1c245784cab8c9a 0x19241e0839c9993) (w 0x118c1f386d904ee 0x62432f86630772 0x24541038253011e 0x9de1d6872b12a2)))) (q (q (q (w 0xf621cec3c715e9 0xee603d8075078e 0xf0642586d51099 0x4d41ecc8ff0931) (w 0x4d63268a230a9e 0x1cac4a884491615 0x16d4098810e87cf 0x263c24c860f0a3a)) (q (w 0x1934511895114ae 0x266c3bd87790efe 0xf1c2618adf03fa 0x187c08b8be6821f) (w 0x1e8440288810b5a 0x21941398854822f 0x1aac23986d88263 0xd9c1c741fd8e56))) (q (q (w 0x3c3324463970e 0x4745d7848c88e7 0x2b7430b878b150a 0x27f2332c4ed0f26) (w 0x173c2224be7812e 0x9842dc8b32888b 0xfa422284269667 0x111613988e8884f)) (q (w 0x1cda665c23b05ed 0x63c15c8b3903fa 0x33043c541fd84e2 0x18c44fd4cc18bae) (w 0x6740be8cbc999b 0x2a062c68a80999f 0xa62668ca850c2d 0x21aa669c1210246))))) (q (q (q (q (w 0x319e451887918ce 0x137e022871b09bd 0x15238dc2251135 0x2dec1a04c47988e) (w 0x3dc3568b7296f7 0xbfc13986c48d5b 0x253442e46c586a2 0x27843bd4cd5917a)) (q (w 0xf7c47f897293c3 0x8e40bf81ba99af 0x13c45b0861882ff 0x336e0f58b3c99b3) (w 0x14fa66ec107175d 0x186a66fc5410602 0x338635e84f30d62 0x1232671c4e71279))) (q (q (w 0x108c20c8c3d987a 0x186c30b832f0e0a 0x26c1804ce589da 0x21cc4ac886499cf) (w 0x1c4e027871299d3 0x1232044c3f50111 0x306e60d84bb17da 0x21ea23ac4750a85)) (q (w 0x2f044db4ceb931e 0x117c2224ced90be 0x1fd2222c87b109e 0x3244054cef831e) (w 0x33ce1dc880499e3 0x27ba5c1c3c91705 0x4ca4f7c76708be 0x165c4ee4cf58f3e)))) (q (q (q (w 0x4e45f649dd8e06 0x4e408c83cc99ef 0x4e647e89d68233 0x23f61e383cd951a) (w 0x314a5dac3ef1769 0xc1443b4cf997c2 0x182c307891b0afa 0x1b44108834899f7)) (q (w 0x23fe1e488fe8693 0xfcc3df4cfd8796 0x1a8c07a84b899ff 0x10f41d1806881eb) (w 0x1b043b343a38882 0x102e2058ca48883 0x1b0610d811d00a9 0x4c1f880fd0981))) (q (q (w 0x202453140fd80da 0x2a8430e43f18fb2 0x2860508ce68c3b 0xc8625c83210981) (w 0x9e4531c24913ad 0x45608a84de994b 0x21bc43d88fd107d 0x23f62d6888a89bf)) (q (w 0x2112673c5ad1101 0x16b422f83c7194a 0x340647e8ce71932 0x217c22f8afb1671) (w 0x2bee41e888110f6 0x11f2681cd011846 0xd744304115822a 0x1cac07483ad08fb)))))))) (q (q (q (q (q (q (q (w 0x2bec3d5898f0e6e 0x1222074cd031a02 0x251c24e8c8919ee 0x154c074894789c6) (w 0x2f661d68bd895f7 0x3a2571c57315c5 0x23f45714c898aa6 0x223c43788611116)) (q (w 0x24d408a8a0295c7 0x1de41f38c22822b 0x21ec47e861f078a 0x21843d288090fb2) (w 0xb040e443e79112 0x263a0e4c03d06ba 0x45c2d68a35946a 0x30c3354cf7894e))) (q (q (w 0x19345118499035a 0xc3c311865f0ef6 0x1ca43b3875d1616 0x20c40d389eb0756) (w 0x211440a87e50f62 0x43c02d8c8b078e 0x1f9440a8899078a 0x45c67b88670f62)) (q (w 0x154c57d8c89094e 0x263c64e8736834f 0x69c5ee8c348757 0x2bee51289d6834f) (w 0x30d61e38b0b9336 0x32262a98c530e32 0x322438487371825 0x117c6524c138aa6)))) (q (q (q (w 0x32264218889078e 0x21ec67bc1ab1335 0x304c3d0880510fe 0x317c3834c138b86) (w 0x304c680c86110be 0x21b46028a6e9a07 0x341622f84de980b 0xa5c04b81831301)) (q (w 0x20fa4c0c3ad0532 0x1c62652c981194a 0x1c661e38ca51616 0x39c56d81470719) (w 0x2d22652c1670946 0x117c13c81af140e 0x20a441e887b018a 0xb3c5cf8ca50e32))) (q (q (w 0x1aa2683c6370082 0xc2c1638a7f13d6 0x20fc4288c031056 0x34263d288090fb2) (w 0x63c47487291229 0x342e411882104e6 0x117c1b989990dbd 0x2b6c0a38c6086e7)) (q (w 0x59c25180e70a72 0x18dc2a9804105b6 0x300c024882a9333 0x12641f836d10a2) (w 0xdcc37d895b106d 0xeb422f8d0b11d2 0x26641b9c5530092 0x11d41474c6193d2))))) (q (q (q (q (w 0x9cc185818f1206 0x213c39487670d52 0x318441e887b088a 0x11d665385531a0e) (w 0x31861678b9f1301 0x212c13b873713ad 0x217c1e3822d18c2 0x20e44308bc10f9a)) (q (w 0x129c23a87990ffa 0x9de65385570aa6 0xd2427481630a69 0x58e16a84a30e32) (w 0x7241e6c3cd104d 0x2d1a0e4c3ad078e 0x58c0e4882104f2 0x137c6828c230b3e))) (q (q (w 0x58e1ae8637078e 0x324422f8c530d6d 0x340c13b816310f6 0x1a2a0b1c553034e) (w 0xb5425180e5126a 0x153c41280bd0e6e 0x3741e383ad1532 0x2f0442f885d035e)) (q (w 0x1040b1883910c2 0x69c68182770aa6 0x2144581886e82c7 0x43463241c9907e) (w 0xf4c251876d088e 0x117c4f483730ce2 0x154c0e48637075a 0x1114217884e821b)))) (q (q (q (w 0x154c086883d10da 0x26fc26c8cb6821b 0xeb445682a1045a 0x217c42e8937078e) (w 0x20e44308bc10f9a 0x58c08687990ffa 0x69c681855304ee 0x128463b8aa6821b)) (q (w 0x249c57a41638166 0xf1c61a88211336 0x251c2a9805b02c6 0x1c9457a41a7821a) (w 0x20e40b1882513ae 0x191c0e54277878e 0x1a54224875d15a6 0xb1c4f587290ece))) (q (q (w 0x1cda1b9c3c7007a 0xae44eb842f9476 0xdcc41284a113d2 0x16d413b884b126e) (w 0x1f344328a35078e 0x69c3cc87fd1072 0x4344a385530b86 0x289c15841a786de)) (q (w 0x6bc06282c11336 0x16c0b1882906ba 0x154c0d3883d10be 0x3620d3c10d128e) (w 0x36605982d50942 0xf3413c82c10a15 0x142a13bc3c706ba 0x20ec41082790fae)))))) (q (q (q (q (q (w 0x9de1ae83c704ee 0x21b443f8b311051 0x16c06c8277107a 0x2bec56442778082) (w 0x9dc41c885f078e 0x4344a381a70aa6 0xf1c5858848821b 0x154c086886b110a)) (q (w 0x1a4c3388a78821b 0x206467b889a834f 0x9de62182250f6a 0xf36086837397de) (w 0x227445188cb1109 0x4341e68475911e 0x142e0868554879b 0x191e1f784e50971))) (q (q (w 0x161c22a85b51189 0x1a4c1e9898f152e 0x9e438487370ef2 0x2f141d6822d19f2) (w 0x20644468be11106 0x4345f782250fd2 0x1c2222ac3cd0a2e 0x2f1441989c719f2)) (q (w 0x2a1a345c86917c2 0x8946218883075a 0x16042bf81148d27 0xeb44c78a0b0e6e) (w 0x1694442811588be 0x20743dc8517094e 0x1154447810d1146 0x2c6444d43cd879a)))) (q (q (q (w 0x11561128c431106 0x121a067c0cf0129 0x1606271857f893a 0x3f63b080fd079d) (w 0x325c056819f15bd 0x30fc6178348833f 0x2b7c5cf8a5903ca 0x2e4c2fb848709d6)) (q (w 0x3f40cf8c79032e 0x3f6169810d0e26 0xecc2ce8485053d 0x15c460f80930972) (w 0x3f6169810d01fa 0x2f341a383ab022d 0x43407e84a70e3a 0x3f628582d3079a))) (q (q (w 0x228a08bc4250b39 0x8fc0dd419f8b4a 0x2fec22a85a283cb 0x22140cf8114853f) (w 0xd263dc881d1146 0x226a1d5c22517c1 0x1fa440c8883021e 0x15c40c3410f8f6a)) (q (w 0x115627185811836 0x12ec3bc80eb11b1 0x2164087830b1336 0x2fbc1e68455044a) (w 0x288207ec0fd021a 0x228c442810f878e 0x2e4207ec10d01fa 0x436315833f0e06))))) (q (q (q (q (w 0x18bc1e6c2cf0cf9 0x18b46714455821a 0x223467c8cc88a17 0x4344348883021a) (w 0x25fc67e83de8b47 0x33cc675854b0a9a 0x1cb4371864d1446 0x152e2d288bd0ef6)) (q (w 0x16942a584b710bd 0x3f22a5c5a3096f 0x217a25bc4b70b46 0x168e02d88610e0e) (w 0x2b741e38c9914b9 0x16c2618bc110be 0x155431584b70b46 0x330430b45a381fa))) (q (q (w 0x18ac2d18ccd09ce 0x2e8a2d1c0fd0aaa 0x2ddc67546e3978a 0x1c964fc885e8e33) (w 0x2044462c11510fd 0x232c42748d98f5a 0xeb422887f29197 0x1c6446c88cb0e4a)) (q (w 0x1b8c44644518b4a 0x181c25384508dc7 0x168c2a989e90dc6 0x12e22d1c4b701fa) (w 0x27ec27387851202 0x14dc1f9845c8e4b 0x166408e8123097a 0x87c3928a930686)))) (q (q (q (w 0x139c4fd86171982 0x3f425b85a30c5a 0x47608e84ba8247 0x117641b8a0d1099) (w 0x12de42889ff109d 0x27122d1c3ad1815 0x121c08d80930d7a 0x13b42fe84890976)) (q (w 0x3f607e8123139a 0x48e44789ab10c1 0x21fa37ec6fd13f9 0x48a392c8651912) (w 0x38417e80970dfa 0x4408c808118d6 0x15a426083210b3e 0x2ed467a8309189a))) (q (q (w 0x2eb4028858d082e 0x22ac2618041094a 0x3f41678605059e 0x307413080368103) (w 0x4a41c6839301c2 0x38201bc1610256 0x130419081191512 0x33d45d984170b72)) (q (w 0x181425280370a1a 0xb6c61640379156 0x20407e8041006e 0x216c15c88e2806f) (w 0x1ee43f6881d1092 0x2092040c7ab13d2 0x2f0442589371272 0x4664f48c0f00b6))))))) (q (q (q (q (q (q (w 0x10742f5412385b6 0xc263cf850d02c3 0xc8609581250725 0xdc13482d90612) (w 0x58201bc0e901fa 0xc842864161884a 0xdc134832182c2 0xb64091403781fa)) (q (w 0x130c01b82b5059e 0x48e26f8860806f 0x217420bc1ab0e5d 0x33a2286c86b09bf) (w 0x2274444886513de 0x21cc52088988dfb 0x1ff428647f39086 0x29bc43748ab8f32))) (q (q (w 0x117c60548cb911e 0x323c60288d9875a 0x33da49bc8cb04f2 0x21924a3c79d1002) (w 0x1ff4430886b09be 0x170c01b89370f32 0x232c43040378986 0x26fe383884e9357)) (q (w 0xdc31c84c3126d 0x18e426189ab1156 0x207a455c5c3006e 0x1bfc32685c905c6) (w 0x188c3b685b506b6 0x21740d58c650c3e 0x1e643fe886b1782 0x23e414c435b9356)))) (q (q (q (w 0x22ac37e48f98bda 0xde01b86390986 0x37c5f681430719 0x46c05c46fd8532) (w 0x8dc2e0411b8122 0x104c1f485e10bd6 0x1bf45cf83ef0832 0x181425d84b9094a)) (q (w 0x104e31c80fd059e 0x1d9c2cf834d1291 0x9a430781c30722 0x223c4308c0f0616) (w 0x17ac2ae85e88387 0x9a41f783f308b6 0xf9e2688c0f07ce 0x2184428835f0385))) (q (q (w 0xd7422089028387 0x323c0e189bf1a02 0x323a0e1c0eb0c72 0xaec471435f87ce) (w 0x70a1f3c8350f56 0x104c25d84b906be 0x70e07e8639006e 0xf4c29f859f12c9)) (q (w 0x19a447883ad131e 0x884614835f88be 0x2c1c33887370eda 0x219442a813108be) (w 0x3f40e1889d1112 0x4c601b84130c72 0x303c04084d10231 0x1eec1ae80608103))))) (q (q (q (q (w 0x219442a884317a2 0xb6416d8081113a 0xdc2098131056a 0x1cbc1828a9e80c3) (w 0x13444378c4f04f2 0x25643e18aa28103 0x137a08cc947060a 0x3ac08c87990ffa)) (q (w 0xdc2e189ab0976 0x3ac040411980c2 0xdc08c8c5f0976 0x2c9c36a411980c2) (w 0x21ac447887908be 0x1b0208cc0610232 0x46c14c829b17fe 0x9e43638aa28263))) (q (q (w 0x222422f84bb01d6 0x22740308873060a 0xde01b811910ca 0xdca030c1051735) (w 0x2c9c30f4105806e 0x21ac447819f08be 0x227201bc037020a 0x242444541058e36)) (q (w 0x9e45038a8c8233 0x8860c189148387 0xb9e10087cb05cd 0x2544361844912b2) (w 0xafc47786b70e56 0x313c43d830504f2 0x1e94404886f1056 0x2e6c511835e86e7)))) (q (q (q (w 0x1112209c82906ba 0x1abc35488fb06be 0x309c209809f0516 0xadc15d88268827) (w 0x208a209c4130883 0x27a4209884d18a2 0x104e31b86050946 0x2bf2222ca6f104d)) (q (w 0x167c32a85e9048e 0x137e4ac8c690ee6 0x137c357c8d910d9 0xafc35744df84f2) (w 0x14ac222827909be 0x104c09884bb0986 0xdcc31b86050946 0x3f431b86050946))) (q (q (w 0x4c625380370a2e 0x92622f824906bd 0x2a6c0d944139052 0x11a42358cb30a9e) (w 0x1ae436c88fb0ef6 0xdb20d9c6b70d76 0x6cc15981a51286 0x11f413c83c7018a)) (q (w 0x1e94404882b10f6 0x9e42094445805a 0xacc2a4849689bf 0x1de41ae80c5117a) (w 0x19cc36c86bf0d1e 0xe422a4c45f0bde 0x90411f85e90a5e 0x7640ed817b0376)))))) (q (q (q (q (q (w 0x191c683452f84d2 0x111426f854913d2 0x128c016852f01d2 0x3f401b86370c0a) (w 0xe4c10e876e888b 0x76c0bd8a5b0342 0x34220d0c26903b2 0xa3a2a4c87b078e)) (q (w 0x1aa44ad86cb0a7a 0x117c47486fb0ece 0x14f604f830b04e6 0x75a098c4450261) (w 0x20e40d2872b0442 0x271c06e8a990e12 0x209401683c7018a 0x18dc302885f0946))) (q (q (w 0x11160d78a988443 0x21742978839018a 0x2f0442f83c70442 0xb40988861104a) (w 0x18dc07e86050946 0x129c1b94131806e 0xb5416e81c88443 0x218428b822110c2)) (q (w 0x126024887a8393 0xb3c16c82db13d2 0x117c57c41c98392 0xdce1ae82790443) (w 0x17ac2f4858f0b81 0x3f41b984de8c8f 0x32421b9c2b50c6e 0x1b6435b873706be)))) (q (q (q (w 0xdcc16a82dd13d2 0x72431b80fd08be 0x212a1b9c0370262 0x1c24169893512b6) (w 0xf1c06e89c71072 0x2174412885f075a 0x20e45e1885e81bb 0xb5416e884b13d2)) (q (w 0xdcc5e0885d01ba 0xdc09881c9056a 0x20f405f884e81bb 0x704494835f16c6) (w 0x884103897f19e6 0x1aa436f87090e6e 0x23a436c84130e52 0xf6c42f40bf88be))) (q (q (w 0x2f044258839104a 0xb6416d89e9017e 0xad40e480dd059e 0xdc07e86370262) (w 0x276206ecc43017f 0x1a2a098c279057e 0x69c54341c1844a 0x220c1828279075a)) (q (w 0x8941d58877069e 0x2fc5f780dd017e 0x69e25181c081bb 0x69c30282db0381) (w 0x37431d80bf01fa 0x128c59640bf806e 0x9e412440dd8c76 0x70631b8885034f))))) (q (q (q (q (w 0x3f40e08b2718cd 0x223c22f886b006e 0x69c1a441c1817e 0x129c0e0863b110a) (w 0x21ac01b851701fa 0xbaa01bc0bf111e 0x19fc2b440bf8b5e 0xafc41141a7989a)) (q (w 0xb7430241c18882 0x128c16a86048393 0x88625181c8840f 0x20ac4cd8a270095) (w 0x219a15fc85108fa 0xaec459434f8fba 0x11ac4ed435f813e 0xf1c09c8b4886e7))) (q (q (w 0x21ec41f836d018a 0x24f209cc8611056 0x10e422d43db8c56 0x186410b84138bd6) (w 0x13c427987030f16 0x18ac07e83db09bf 0x4743c540fd806e 0x3f427389fb0c2e)) (q (w 0x137a07ec0370c56 0x4763158add09ce 0xf6e43482730dc5 0xa6226fc8ff0a99) (w 0x2f041a7467f97ce 0x2f845028832869f 0x1aa61e584de8d17 0x152c22883db10b1)))) (q (q (q (w 0x3f401b84a70c0e 0x213c175882881fb 0x3f2175c87f10da 0x77a01bc0370a16) (w 0x16d431340fd810a 0x54440f43db86b2 0x1dc03c837e82a3 0x1344597890286ff)) (q (w 0x87c237445184e6 0xe861d083f688df 0x2da21fbc4851515 0x13b424343ff87fe) (w 0x7061b781c08a17 0x27122a5c4c50a35 0x14c35246af890a 0x176e02985da8d4b))) (q (q (w 0x2cca35dc367139d 0x134c4d145298a52 0x11e0f9804689a7 0x29ea322c0530c89) (w 0x18541d4455f8abe 0x18560078b6c8753 0x2d92360c3670f81 0x1e412b46c78586)) (q (w 0x1b8e4cc80dc84af 0x2d9a116c3cb0459 0x3ec5ab46fd809e 0x1ab635680548e37) (w 0xfc20d0c63d0341 0x25545bc43f18f4a 0x54603b81508c7b 0xab406480c7176d))))))))) (q (q (q (q (q (q (q (q (w 0xcfc3d38b90818f 0x170c1a3433f8c62 0xb3619b82cc8c63 0xd7a19bc3a9158d) (w 0x16c42bc435f84e2 0x56e0ad83908753 0x15e623483c91505 0x144a2d8c5530bc5)) (q (w 0x1a0c21d80f3025a 0x804075865f097e 0x2544361846b17ca 0x135c3bd87790ce2) (w 0x29dc1a884c3081e 0x22243d28a6f0daa 0x9cc253886f1012 0x11444728a828edf))) (q (q (w 0x21ca3e0c27308be 0x19c4228877b0daa 0x1f0e139876f08be 0x1f0c4328c5f06b5) (w 0xd6e30382830b86 0x23a444d87671175 0x25e422f827308a2 0x11461ad876f04e6)) (q (w 0x1bfc3b7c2e319bd 0x246c307876d0e5a 0x134c18a87fd0f9a 0x2184432885d18be) (w 0xd6e303835b08a2 0x21ec08e88fd131d 0x476141805b0aa6 0x21bc08e8a250da9)))) (q (q (q (w 0x221208ec35b111e 0x27845644451981a 0x47601b811d04e6 0x1cac29f84c3161d) (w 0x1c241d687070f87 0x21843158ced10be 0xdc1ad811d10d6 0xa2c0c48002823b)) (q (w 0x1d6a001c2b70fee 0x1ce4631435b801a 0x1f0c3844739911a 0x220c1d68af10e0e) (w 0x3c00687268f87 0x71c63147cb8016 0x4740e3c73908be 0x1e643e6805c8fef))) (q (q (w 0x217443488610ffa 0xd6a02ec11d0fee 0xf9a08ec00b001e 0x4bc3dc881d0fda) (w 0x14f444e412f84e6 0x18cc15f812f105e 0x52c0ad412f8506 0x9a42a987650a26)) (q (w 0x56e16d863900b6 0xafe13987c108a1 0x3404141815b025d 0x169438c412f8c66) (w 0x2d720adc12f111a 0xafc48386710ef6 0x56c22f812f04e6 0xafe5f7886a82b7))))) (q (q (q (q (w 0xafc4838271069d 0xdc02e812f02b6 0x17a44d385e280bb 0x144c0a58ab2825f) (w 0x18e416c82690eca 0xd3e507804a82b7 0x1de44a886c305cd 0xd4453b86d5081e)) (q (w 0x1e9444782ff14de 0xb9e139886f1012 0x21b21adc25f0b61 0x1a3c3bc8af10daa) (w 0x117c13986730db2 0xb9e28b84a705ce 0x68616c81a10821 0xf9e01685490aa6))) (q (q (w 0x128c2a9804115b5 0x152606e816705b6 0xf9e4478c4307ce 0x2a0c29e83c71051) (w 0xf9c2a4827308be 0x2caa29ec28305ce 0x15f43f487b51032 0x23c365825309b2)) (q (w 0x1b643b387791206 0x14f413983ab11d2 0xa0c28882e707ce 0xeae5788884811f) (w 0xb9c1f3808f08a1 0xdc02e85110506 0x11ac001408f84e6 0x19c415b88ef08d2)))) (q (q (q (w 0x18a43bd866d0d72 0x1e943ec88fd06a2 0x1892173c27310de 0x1de4578886d19ce) (w 0x117c33986d90d1e 0xbf4139858b05ce 0x185c10f83430206 0x18b4273861b0506)) (q (w 0x1dec5118cea8207 0x1812173c5a50c52 0x40c0e343e785be 0x1dec15d822a8207) (w 0x11f40b386291056 0x128c5ba41c78a76 0x9720e3c8fd038e 0x20f40ee834d034a))) (q (q (w 0x19d4485862912e6 0x1de457888810f96 0x18c434788fb0e82 0x1f0c33986690db2) (w 0x141c20f81c708be 0x40c48386330f0a 0x139c31686170c36 0x143c2888273011e)) (q (w 0x19c202ec03700ba 0x27a45d1408f93d2 0x2184141885f078e 0x71e509885e8207) (w 0x72202ec05d0205 0x5dc5a441038aa6 0x2c9404582e506e6 0x1e94444808104f2)))))) (q (q (q (q (q (w 0xc1435c83510fb2 0x103c32f868310de 0x101c30688cb061e 0x1e944448809094e) (w 0x1de436189510ef6 0x21bc44783050daa 0x20408687388103 0x178a040c05d10a2)) (q (w 0x23c3bd408b8ada 0x1b6450a88f882ef 0x2020e4c93512a2 0x434286408196de) (w 0x21943fe87990b86 0x1aa4249422b90c2 0x1dec3268a2307be 0x21a42d283570c4e))) (q (q (w 0x1ff43cc8bc10456 0x204425886110ba 0x154c0ad408180ba 0x5dc30f422b80b6) (w 0x8ac42c85a504bb 0xdc425885108be 0xb9648384548457 0xdb415984910a9d)) (q (w 0x1ae413c8c1302b6 0x11f4311877b1446 0x193458e8037111e 0xb9423e86230ef6) (w 0x147406a8ae68567 0x24c452b89fd07be 0x1d9c3b886ff0c9a 0x356268860f0eda)))) (q (q (q (w 0x117c06a88e7105d 0xc3e37f847a81ab 0x38430780971365 0x354392804109a2) (w 0xbf4647826908be 0x52409f838d0722 0xb9416780370296 0x3a206ac2b30c72)) (q (w 0x181425282cd19ea 0x18e417282cf02b6 0x35606a80370a26 0x1d9c0198cf30c79) (w 0x2a0c338893f0dce 0x1c9413c867311d2 0xacc22f80d50aa6 0xb9468082e5191e))) (q (q (w 0x354172827681ab 0x1ffc26f849281d3 0x8b43bd864d1446 0x20740cf845f0c3e) (w 0x354074888f0f72 0xb9406a82bf05ca 0x20602e80810456 0x76c0eb82330375)) (q (w 0x1dec655884e81ab 0x5dc31440e98782 0x3a60748850827f 0x16e42b6835b0245) (w 0x2b8c6218a770c6e 0x143c08e886f111e 0x2232091c0370a22 0xd44091810d05ce))))) (q (q (q (q (w 0x3a60748b6f10de 0x1dec20382030c45 0x193426c83c512a2 0x217c57887070e12) (w 0x1ff43cc87cd10d6 0x15b42d281c68247 0x139c316861710d2 0x21744308123021a)) (q (w 0x208a074c0e91096 0x214422f854911ce 0x89408a884e8247 0x129c091885916aa) (w 0x1e5407485110a2e 0x45601b88510ff2 0x193451183d90a9d 0x2ca41e2877b08d2))) (q (q (w 0xf1c3d288091336 0x5de2518ada8247 0x1d22091c12310f5 0x14a41c98b9f194e) (w 0x48a0e3c2610b72 0x2954397412396de 0x105a0ebc86f111e 0x200c239807104de)) (q (w 0x2c08e800f001a 0x9c447142039036 0x1fb440e8357056e 0x8ae44788790f72) (w 0x23f443d83571845 0x284144423390de 0x5460a8851c8143 0x295c4aa82e307b6)))) (q (q (q (w 0x1bfc32685c91262 0x26c43b687670ee2 0x102213bc4d108be 0x23a41b187230e52) (w 0x117c11682710ce2 0xa260d586230e0e 0x9dc3ce87d11002 0xd5c58f427789a2)) (q (w 0x167c46d42b384e2 0xb36311861f069a 0x9de13b82b310e5 0x2154426841710b5) (w 0xb9e3fc879510a2 0x11a4235866d0005 0xacc48884d70ef6 0x75c138872f06ae))) (q (q (w 0xc5444487d90f4a 0x117c13b400390de 0xb9c11585c30006 0xd344b040038b86) (w 0x18ac4ee89d083af 0x197a001c0810006 0xf6c2e6866b049e 0x1c8c3a6877b089e)) (q (w 0x8ae22f8a5d0796 0x216a127c3f502d5 0x336430b42779682 0xd5c15b80c685cf) (w 0x32cc1e483c184e2 0x1dec35c8a2312ea 0x21bc40487a5129a 0xf66001888d0b4a))))))) (q (q (q (q (q (q (w 0x32e21edcb171229 0xf461ec83d108be 0x10263268a2319ad 0xf2c51988010f3a) (w 0xc3422f8a5d0792 0xf44001887707b2 0x1e543fc840887a3 0x8aa1e5c3c90796)) (q (w 0x29741e5872312fa 0x213442c845f16aa 0x1f243ca885110aa 0xe00183d10ff2) (w 0xb0c1b6827116b1 0x3dc17d422b907e 0xf464f181f68797 0x8a611488d11041))) (q (q (w 0x1a621ecc1c90ef1 0x1026218805501ee 0x228220bca5110d9 0x113e451888514a2) (w 0x1c0c03f85910d59 0x2e6222ac19b08a3 0x11540ce821d1862 0x137e2fa829688ab)) (q (w 0x11561978b7b08aa 0x2b446268c2b06a9 0x144a1aac3f5149a 0x28240c3850d95d6) (w 0xd542ce81170846 0xfbc31a435587ea 0x2e7449084c105da 0x45c48242ed81f6)))) (q (q (q (w 0xfbc21845298b3a 0x1342898c81044e 0x3ec2948cbd05da 0xb4c0cd835518f2) (w 0x30c417a453b8102 0x67459b821d0436 0x320229dc0810a76 0x3ec29484c1009a)) (q (w 0xcac1f7835518f2 0x2ed402a404d8862 0x1945b585bf0156 0x7c41b5835500da) (w 0x46c17c82f703d6 0x13414b829d05aa 0x20400184550a76 0x31ac6188cce809b))) (q (q (w 0x2e4c17c80f70d7a 0x7cc008832f152a 0x31d4523860c86ab 0x3e41e18ab505fa) (w 0x24342cf89a5097a 0x2dcc2b681170832 0x7cc0cb8199199e 0x204001804d06aa)) (q (w 0x1b444d28b9c822f 0x2f4c195832d08de 0x9043d143558102 0x6041aa81b9047e) (w 0x1340f98117155e 0xdaa026c0810006 0x336c5cc806700ca 0x2cf208bc32f08a2))))) (q (q (q (q (w 0xd5659b819d0436 0xfbc04a8ae90981 0xa4e07d84310526 0x19c03480650405) (w 0x33d40288ca88407 0x21e2228c00f06d6 0x1dec22ac60f129a 0x124c384864d12a2)) (q (w 0x10842cf8761077a 0x89c17e8431176a 0x1b40c3816b0986 0x134086808108a2) (w 0x2ec225ec3f50006 0x2922294c5b903e2 0x223c113872f05fa 0x117c0b584c310de))) (q (q (w 0x114425e806d030e 0x4342e1820307ea 0x204001804d0a52 0x29c065809482d7) (w 0x254574871a8197 0x89c176409581f6 0x32c04a8295167a 0x4ca113c0fb00da)) (q (w 0x2c5fa82f708de 0x1152099c0fb06d6 0x1bec37f89310eda 0x2924397429593fa) (w 0x130c14a886f111e 0xfbc5d98c190b3e 0x25c09382fd0b1a 0x89c04a8bd314da)))) (q (q (q (w 0x3ec099806d0196 0x4341698cbb02d6 0x204001804d0a52 0x21e428c8848844f) (w 0x114622f899485db 0xa544378519107d 0x2ecc58d859f0986 0xa5c02983ef05fa)) (q (w 0x254055809714da 0x4cc03680fb0196 0xc245b542958a52 0x17e466d82f704d6) (w 0x2ac14a85f50526 0xd5403680cb012a 0x89c0b580fb0266 0x13408680810a52))) (q (q (w 0x2a0421840958006 0x16dc00680f905f2 0x2ae0f985291762 0x204001804d012a) (w 0x12e428687e6809b 0x1fc211841901f2 0x66c38184090d32 0x256040832f17a6)) (q (w 0x14c0278b370905 0x30da065c69905f2 0x25c4fe86fb1262 0x186426185f50f06) (w 0x2a5410e834d00fe 0x3dc6358b37033a 0x13404a8bf70196 0x2560408003065e)))))) (q (q (q (q (q (w 0x275410784df0c31 0x25407d8b3d0d32 0x204001832f009a 0x2fec268844e812b) (w 0x2f32065cc43020a 0xb4c22f87790392 0x32e62180cb18da 0x182c3b3893118d9)) (q (w 0x310c0658c7509a2 0x254065cbfb020a 0x30da04ac04d0006 0x5f454a834d13ea) (w 0x15b45508c6b0306 0xcbc026801100fe 0x4ce04a80030102 0x13cc381819918d5))) (q (q (w 0xc19781330022 0xc06580950102 0x25f45c14095809a 0x1dfc3268a570926) (w 0x15dc2ba877b0ef2 0x1fb4450872f0fba 0x117c43c87b9103a 0x13441ec899e8197)) (q (w 0x32e22f80cb0ae6 0xf241f189af0dd9 0x198458284930ab2 0x1dec3bc86ff0c9a) (w 0x1cbc5ee822d0fba 0x21e43dc87ed1142 0x231c14d413388be 0x1cb437f89fd012e)))) (q (q (q (w 0x4cc268860b0eda 0xe5410140cb8196 0xf7458d8b930c92 0x130c26c82fd0cc6) (w 0x18343de84070ab2 0x9ec4a886610c16 0x188420a877904fa 0x22741ab85ad0ae6)) (q (w 0x1f8440888731132 0x20425380cb0f5a 0x13422f82d30b86 0x32e0018095021a) (w 0x1b740c1803f0a89 0x46417e866317a6 0x19844c7860d080e 0x135c3968a2312a2))) (q (q (w 0x2a743bd877909aa 0x222c447861f0ae6 0x2024444886f11fa 0x43402680cb0f4a) (w 0xbb2065c003012a 0x6ac4cf411997ba 0x4ce2b987b1102a 0x182c3b3893115c1)) (q (w 0x4643f984d10266 0x25408685c3009a 0x32c64280cb0006 0x23844fe4003809a) (w 0xa22026c4d10c46 0x216440c87e90f6a 0x310c23a84d1044a 0x2560018907020a))))) (q (q (q (q (w 0x53c065c971186d 0xca41c58393069a 0x43631787fb0986 0x288c18182290d15) (w 0x30dc065877b0c9a 0xd3416d82d908be 0x1fec261810d066e 0x1c0c10c80950c5e)) (q (w 0x20431787fb03f6 0xdb44ef40cb8006 0x32c086c7351116 0x32e0018081012a) (w 0x204444d87df1189 0x181c06588890f5a 0x25414f8095094e 0x32e19b87fa812b))) (q (q (w 0xc04a82e508e9 0xa4450f831e8233 0x183c30583df0d22 0x182c2c3876d09a2) (w 0x1bfc4b787210eda 0x13444fe86fb126a 0xa0c1b782e10232 0x2041918299012e)) (q (w 0xb946218105059e 0x14fa04ac003012a 0x9a42a9859f0116 0x1c245e78b350e56) (w 0x18e44428c3b075a 0x6ac313408b88be 0xd3413780710b3e 0x3e465181ef0bc6)))) (q (q (q (w 0x12ec029858f064a 0xc8447a8a09173a 0x9a42a982d902b6 0x46631986390b86) (w 0x213c40287a10511 0x1c1c2e184d10faa 0xb84045c08b09a2 0x25400186330102)) (q (w 0x6542c785da8267 0x28243aa8b9d03e6 0xb640ad832111ea 0x18cc31c82690aa6) (w 0x32cc1b28256829f 0x6b43ae81c50556 0x210c5e8818f0572 0x1adc39b8729029e))) (q (q (w 0x9c436c88e90d2e 0x4cc42a87e1113a 0x170c1b7808108be 0x4ce04a80030c66) (w 0x287c3ae84e10c3d 0x288c1b2872b0efa 0x275c1f8873711f6 0x15e41e383c50366)) (q (w 0x1f6440487a510f6 0x20fc13888890572 0x4cc39a8851111e 0x25400186330102) (w 0x15cc509887e8267 0x226444e815b8b5a 0x204170810d0116 0x4cc00180950c66)))))))) (q (q (q (q (q (q (w 0x4364c088848117 0x2cdc37d81d705e9 0x434268811913fa 0xa6404b8a8f0c66) (w 0x46622f82cf0646 0x432099c9a1166d 0x4cc17a834d009a 0x1aec54786330232)) (q (w 0xa6404b80950c72 0xc16780810646 0x3182026c45f0116 0x53c0ce887f00a6) (w 0x22c54780950156 0x436040845f0006 0x2274086815b1131 0xc04a8633009a))) (q (q (w 0xf1c51189d6809b 0xd34311887b0ef6 0x1cd441f8b3705ea 0x2041918a8f009a) (w 0xe32001c08b0006 0x2cdc17a404d961a 0x22e3c889ba8103 0xb9a04ac2230c1d)) (q (w 0x87c1a5410d99c2 0x4ce5248c6c8233 0x53e41d8bd710e9 0x56e61b8ab71571) (w 0x21d20b5c2b71385 0x656426883b03fa 0x67615b82bd106d 0xc020d5c5191089)))) (q (q (q (w 0x14fc13883bf0f8a 0x15bc22e8a0d0a82 0x1dec336872d0962 0xd5c1be877d14c2) (w 0x6ac00c87810caa 0x6741a3815b0ef2 0x30544f84019829e 0x20e20ebc3570357)) (q (w 0x2f720f7c85d0a32 0x7ce310830705e6 0x7ee305857305e5 0x2f3a101c57310ad) (w 0x88e4478885075a 0x209c41d84651099 0x146441e422790da 0x8dc135422999ce))) (q (q (w 0xbe212bc5eb0bc2 0x205446a42899996 0x2efa149c7b10fca 0x167214ac849035e) (w 0x5a214fc051009e 0x14dc2988c830946 0xccc5b0841f1202 0x139c4fd82e70ff6)) (q (w 0x1b412741698c5a 0x2ac4032424f80d6 0xaae12780f91242 0x25613882b70129) (w 0x2532173c0f91929 0x288c4988bd5068e 0xbe2176c76d0ece 0xbce61881eb08de))))) (q (q (q (q (w 0xbcc5fd82ed0c15 0x1a8c50d8c430692 0x3e425d84c309ca 0xc0b48517094e) (w 0x75e1e381d68603 0xc0e3a387270eb2 0xf3a183c8b917c5 0xeec3df87610746)) (q (w 0x31e41fa8a0909ca 0x21e40eb88a08613 0xc1c5ea41d7910a 0x233c10d8aae860f) (w 0x2e74184800d008e 0x11e47a84b918b6 0x286c23784b50ad1 0x157c3df43219946))) (q (q (w 0xf0c1b58c3105e6 0x139435181eb0642 0x89444f42f3808e 0x130c25c83dd0ab2) (w 0xbb43bc860b0cc2 0x2fec1a389c1186e 0xc04621834905e6 0xc0b48517094e)) (q (w 0xbce112883285db 0x1a8c66d8ab50611 0x15b42cf89968603 0x18541a68c3119fe) (w 0x2e1c180836906ce 0xd2426184e50d46 0xc0625385171886 0xc0425d80f9008d)))) (q (q (q (w 0x11e176800302d2 0x1a4a176c02d03b5 0x5a46218349008e 0x11e25380030a2e) (w 0x1de45118951060d 0x223a0b4cb5d0ef6 0x19344a8860d0756 0xc06636877b0ef2)) (q (w 0xc1e4458af11101 0x1d3a086c62d0219 0x1dec22f872d1972 0xc02184cc4318da) (w 0x15ac2b683c3159e 0xc0602983ef197a 0x2dcc536821d1451 0xbcc16a83010862))) (q (q (w 0x1dec22f864d140a 0x7c41a48c6d0612 0x129c08686151886 0x11c288850f0a2e) (w 0x16f4414410d8006 0x2f8c3878a2d0b56 0xc065ba872d1446 0xc06180877b02b5)) (q (w 0x300430281d101c9 0xc0c006801905ba 0x2b6401a40198a0e 0x181407281d1039a) (w 0x645fb40e585ba 0x12fc17782f101ca 0x2ec18084a31622 0x2d8420c8b1b0fc6)))))) (q (q (q (q (q (w 0x185c17e8333065e 0xf3c288862d0c36 0x43428380030a1e 0xb5464e4019808e) (w 0x1934502830705e6 0x5a422f877b0ef2 0x310c5fd81d702b6 0xa2200cc10d0032)) (q (w 0x310c1a4813305fa 0x130c25984e70c2a 0x143c28b84a70032 0x6600180470a22) (w 0x39631d82db1949 0x5da086c1210725 0xe42099c2db02ce 0x128c56d855503a2))) (q (q (w 0x18ec06e82db02ce 0x5a613886d882b7 0x2814384872b0e9e 0xd2422f815b05e6) (w 0x185462183670d76 0x18ec28b84a70ff6 0x11c28785110032 0x964231415b8006)) (q (w 0x139427386a30c2a 0x6431d815b0a46 0xc023850f0a22 0x11e08a884a8033) (w 0xafa08ac64d060d 0x3a4023812305ca 0x66001801900ba 0x47438a8b5309b9)))) (q (q (q (w 0xdc20adc8031036 0x1f2c08e8715178e 0x11642e241779006 0x19a0e6c431065a) (w 0x23d40f681e307d6 0x14dc64d84ba83a3 0x5340ac89e683af 0x13f4490814d819a)) (q (w 0x3e431b85530442 0x216c1af883482b3 0xeb40c241ed911e 0x208c42780c5078e) (w 0x272a12cc271030b 0x61622f818504e2 0x21bc4288abf14e1 0xad40d281ed030a))) (q (q (w 0xbf410d860503aa 0xbe4223852b0b3e 0x9940f586470bc6 0x13f425d80f50986) (w 0x18dc2a98221005a 0x5641a680f900da 0x3d20acc0030032 0xc00c81590b1e)) (q (w 0x84c08c82f881eb 0x13a435182650bc6 0x154c27e863705ce 0x1b407a85c101f2) (w 0xbd207ac0190006 0x99421c82130232 0x115c0eb84e90d46 0x13f407a836b02b6))))) (q (q (q (q (w 0x6431b85530442 0x99432340f58006 0x3e425d86a30a56 0x117c4c0415980da) (w 0xfac3ad8727039a 0x1e5c0cd81970d46 0x18140ac836b1242 0x88427e80f505a6)) (q (w 0xc00c86370aa6 0x75407b85fe81eb 0x8f440b82fb05ea 0x12ea0acc06b00de) (w 0x4644e4415b9436 0x56c0c2c0f700aa 0x154c0ac835b0e92 0x88401684fd04be))) (q (q (w 0x3d400186370aa6 0x2e742cd41cd8032 0x75410e81ed8d46 0xf0c4bd835b0e92) (w 0x88401684fd039a 0x1ac00186370aa6 0x73600c80f504be 0x248403386a307d5)) (q (w 0x76c4bd81b50336 0x97c0e682d303b2 0xb427e80f500d6 0x6431b85530442) (w 0x117c37040f58006 0x4740e6c357036b 0x2aaa0eac8030f96 0x6144f382fb03e2)))) (q (q (q (w 0x154c0ac835b0e92 0x56627e863704be 0x61622f82591585 0x223c4288abf0e95) (w 0x15b4223818510de 0xd341e1835b0bd2 0x75412f802d02b2 0x88407a850f0a22)) (q (w 0xc27e86370aa6 0x9042f441598032 0xb4c30281d90a4a 0x14440ea825f02b2) (w 0x88401680f50a1e 0x6400186370aa6 0x1e7c363874681eb 0x200c007800d09ba))) (w 0x56c07c80f706e2 0x2ea43a485e308ae 0x2b3 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15034179796),(2,1153060607526346949),(3,1540336635878219840),(4,99136086663492746806173704),(5,113261375897747),(6,113261375938718),(7,113262785314974),(11,1080970574069645424),(12,16107921620),(13,145140366901257),(17,1531292598890307604),(18,14056711752231344865312),(19,25635856415),(20,1711436583985127484),(21,106663500726279),(22,1245321),(26,106663500726409),(27,122060489261242),(28,113261375971486),(29,1630402),(31,1459212463790161989),(32,1376393),(33,131954281685163),(34,15089778950057228369924),(35,8302021238048408633396),(36,7822230227554954543154),(37,170428463489049),(38,871587166030662049543693803612),(42,13691617436),(44,123156577083445),(45,123157383282747),(46,120410751844405),(47,23019012146),(48,2287666511907509387284),(49,1396146674367512598),(50,106663500832914),(51,106664373272722),(52,113812473921682),(56,106663500726277),(57,837759151493054619),(62,14021128878653820608619),(63,1139540462862295221),(64,855787295844139173),(65,1085495068042207385),(68,1062978719441445059),(69,3394583760614417907737),(71,231459681370194),(73,129758010237125),(74,4612100385331260858388),(76,11363464596172608577555),(78,1711436585461309493),(80,51177002013389432873733359235772841990),(81,10182836931263069331474),(82,10182981046451145187346),(85,8892389109849510027427),(91,810733705035423890),(92,954848893111279762),(93,954862087519248530),(95,3578961118364252413977),(96,414381199201837081),(99,767546400845667727402602725380),(101,1153060605781328059),(102,10201784466),(103,711653413721637011),(104,10604437650),(106,8560118005452407849096),(108,959366237707772040),(110,127558449897625),(114,1013416031648161928),(116,8302021238048811335732),(118,15121510078609214046209153087049875460),(119,1139531116745236628),(122,986404879513116841),(126,52178243255081260601996605983754985491),(129,1153054010254893209),(130,138554573062240),(131,98966449619093),(134,77378373745326615895974037),(135,925769),(136,12545263197534684782662),(138,231462902857834),(139,626468692350852486741131436194),(140,9298226471827102138524),(141,116558635663509),(142,954876382378442836),(145,1736763),(151,77380144857964064882147504),(152,170428664864793),(153,1013416029634896008),(154,15532509830971249524740),(156,954865386859462740),(157,1139513522209980564),(159,837768494120058942),(160,24092655638),(166,343042014896857780346639768720451398992018),(167,128655746728000),(168,58492968638808923219826197768918155268),(171,193137990638882247014594314246),(172,1569455793199127773763061553495803299782248300939306139794),(176,9445818460807668277424),(177,1049459123996237977),(180,27985068085),(181,1396151622773940246),(182,1008911880453079196),(183,1008911880453062808),(185,71953004475806366127747357286844481577),(187,64080669362920511837028504),(188,9298023808193998979221),(191,1400999),(195,120960977551519),(197,11363487112521276825641),(198,1947341606001797778061369811271684),(200,195720250826797),(201,1541591888941272553707278082113540),(202,8633941016591846776896),(206,98967321321529),(207,138554572243055),(208,72846340934447640119419016),(209,98967590600869),(211,1062978718233215141),(212,983013854359826791564545646616),(213,7181221950),(214,24025358377),(217,1400657970374770692),(218,5704851518),(219,11275657378),(220,11678318759),(221,11678310562),(223,1724947381122146345),(224,98966247579705),(225,45084339298345),(227,42540184507731616755210300618272317615),(228,126037305911864474783621202),(230,5704851521),(232,8191345281054136459435),(235,633893310382813304694974709912),(239,6369414459848786694579663816376346),(240,792374714829109685930913316909),(242,12819161250),(243,842268249215500451),(244,71335294173751263377039523),(246,623993416956678578024549408940),(247,864793394311708730),(249,945901047265106880822143320126),(253,14020579443897260810332),(254,58829576773673),(256,114859537981652103437107245),(257,1053941277240696884),(258,37479209426485447112130566),(259,1153049063056646297),(272,1153049063056547993),(273,9298113875237938364474),(274,1024113),(275,7084360464606572486720),(276,128654135328833),(277,11437936181185538957365),(278,671823),(281,128657089101908),(292,9445818460798540390450),(293,118761551200349),(295,8670969634170376511647),(296,563010432735363132),(297,208915598319661),(298,1071986469458256035),(299,633898146602654634422681567400),(302,102266661879890),(305,77379406835057286410895529),(309,864788446912544936),(310,1080961229026328744),(311,106663500726289),(314,4382515672016318803437522207894360869488869380),(315,138554572701748),(324,103366643802266),(328,188421),(329,579387977797812130688010534940),(330,138554169950332),(335,138554573168797),(336,414377900465750052),(338,210568959868986),(341,76170997605355808047456415),(345,5503459381),(351,138554572750906),(356,72846562295390820097409222),(358,210022493020323),(360,846776247090618516),(363,77379554359467530467483801),(369,1531274456545533971),(371,1013430877135790239),(372,196827614658656),(373,96722330575305450558390331),(374,8560118009301034107032),(377,131951596904472),(390,131954281144384),(391,1896066026362781716),(392,13577312605487772540976),(397,14020088499304699224117),(399,2210970833029067331860461986643972),(415,139104395993269),(416,1153060608600146101),(418,1135012671898730676),(419,16108044399),(423,188570405347353),(425,29319845709415372709863449),(432,1153060607929000124),(438,116559507521575),(440,927837192025522216),(441,1751945887061426180),(442,23018913830),(443,22951977033),(447,1441187618913452049),(452,7382573078),(459,1058468521871622306),(462,22951829529),(463,106115490029716),(464,119860593516741),(468,63140865375838991487669998701407944708),(472,196820165550153),(474,13691822274),(475,14228693186),(476,22012305425),(477,14228750533),(479,93090424349583742737989661),(480,93694629009482572821037060),(482,647241),(485,986392784549527709),(486,9445872508402115551413),(487,1687751),(488,70729171052472615656767642),(489,382849953691107378),(491,8634031088584394735722),(493,188571949015076),(495,22951927830),(496,1085498367852191900),(499,77379812717469553122410648),(501,8191345281054673428652),(507,121509256560789),(511,1486237360290619461),(514,1085498367919390896),(515,208915598417965),(517,23891517517),(520,132505648242857),(521,77380144848956865627390128),(523,7084058690443170029632),(531,40047719724170117953834380880804102340),(532,196819964010575),(533,1720568578212331599),(535,108509062263150321468850212),(536,112162871140533),(537,15827801855187573358662),(538,15034097867),(539,9445818463006825767088),(540,9445818463007429746864),(544,105563317280821),(546,45084674695190),(548,195721458982985),(550,1585335794821341257),(552,50583239704596),(553,12396716465226540220488),(557,123159329751244),(561,77378779596215884910551200),(562,382846104058011673),(566,14647124667723489001476),(567,15906611389),(569,1008919577906888800),(572,102766516501106982958301189),(574,116560715481151),(576,2892117),(577,64080595553430066884214930),(583,139103993340097),(591,1013430876733087897),(603,954862084297556020),(615,1396151622773940262),(617,436895897461628957),(622,927840490963058740),(623,141299862118564),(638,139104395993275),(641,1135030266232520916),(645,1139531116745236676),(652,7382507561),(656,11363757335096391540756),(660,8892389109849510027439),(663,5192893615759762731691893499175048),(665,72846377827951733141864608),(675,23891640325),(676,1085491218207719577),(677,1585320401255964752),(696,1663173),(700,548914),(701,9445602264933326889115),(703,123709823819972),(704,123709756711108),(720,1008926177526521949),(721,414377900465791026),(724,1039986903416344957671581024260),(727,2629694),(733,112161730027669),(745,1008922872347525201),(746,8707723493685574607012),(750,846777897163399321),(759,28991701042),(760,8855486617803720081568),(772,22951927878),(782,9335133493865227976861),(798,1039984493496931794094796177414),(800,14351864145614343290884),(801,103366643761215),(802,1153060604975882388),(803,633898146454972594341362909357),(804,14647012050793696116740),(805,14794631044877875544068),(806,3449175),(807,1616823055907340310),(808,846776247292018836),(809,50583239802953),(810,3547457),(811,1139534415280119956),(812,8154307656826913833117),(813,8154442768665032343698),(814,3350793),(815,14315015698961427202052),(816,3416427),(817,14610163604140780027908),(818,1153060609002791125),(819,14942204997467551956996),(820,28454830130),(821,14351918195407746891782),(822,3449141),(823,14610172612439680614406),(824,28253503538),(825,28723265586),(827,3252501),(829,72846082657525256110481568),(830,77380587588830130597200053),(831,12544632748019657965653),(832,3547417),(833,3186971),(834,15906414786),(838,7584178244),(839,3514711),(840,23624155153),(845,3481897),(846,1612417324492849248),(847,1013430327178862740),(849,123709890977964),(850,855786745685713044),(851,1603340846676647972),(853,3416373),(855,8634062631925674623125),(856,1139541013624758459),(857,3547445),(858,170428664815654),(860,3449143),(862,139104127639708),(863,3547447),(864,9445602263834016809135),(865,3416379),(866,15496328000625061617717),(868,2629941),(869,1711436585125765173),(870,959366237774971033),(871,8744621485983115149468),(873,130305752391836),(874,25636118587),(875,3416411),(876,27985068082),(877,2711877),(880,5503524926),(881,1085491220154163353),(882,3481929),(885,486439342995816521),(888,981891382267494490),(889,873800593164091450),(890,1071986469458370733),(894,8670983146620136677533),(895,3449173),(897,139103053766828),(898,139101912670389),(899,6174711881),(901,23690100761),(905,986405429537317021),(906,927837191354384408),(910,16108044394),(917,3416421),(918,3449189),(919,3129409),(921,131954281152575),(922,954869236425367636),(925,25703596105),(930,4698128406),(931,1053948976305422442),(932,9445818464106941358256),(936,1062978718233223341),(937,24785045562638677458583560),(939,1135013769598091388),(941,954869784503271508),(942,195721458720809),(943,130857655943341),(944,1058466322244468931),(945,1387144423317872681),(948,9335137974922652352688),(949,71032693923599713257816216),(951,7221379650771100442851810400665606),(954,3383361),(955,93090424349585941761245209),(962,139101912703165),(963,130857655181387),(964,139104395894977),(965,139104396091548),(967,1067481769648562348),(969,1153060609002741948),(973,115465181766875633651769426),(975,132507057873052),(979,139103322218668),(981,138550948364351),(983,139103053717676),(985,8781708647608557986005),(987,40135731519513),(989,11363757331797856657449),(995,76171182144862936817508547),(997,113261375897672),(999,118761551593629),(1001,119856968712215),(1003,92369177813049),(1005,12101424440460393652249),(1009,14966513810),(1013,1153060609002537121),(1015,15034212527),(1021,1153060607593291963),(1025,927847088032825408),(1027,170428664791065),(1029,21460130551753330342887428),(1031,981897980142665818),(1033,567647814387152170782995185821301432434692),(1037,1135020367473262716),(1106,972894630655205529),(1107,828761848581218452),(1108,972894630655205523),(1110,68723839180841),(1111,995415928467857573),(1112,14462598659850004201478),(1114,986402131136774339),(1115,123159530176581),(1116,1711436585125814325),(1117,1711436585461358645),(1118,25636487227),(1119,869299194237984922),(1120,1085498367852232860),(1121,46733405364249),(1124,3383607),(1126,1724175665335251888982071854546948),(1127,1062978717293699247),(1129,14499483139698522718212),(1131,1342130966160039973),(1133,1071985916682657955),(1134,1153060608600146113),(1135,72846488553452171605598395),(1138,15033172039),(1139,5503410201),(1140,27716632626),(1141,188572754477088),(1142,1396149972902494249),(1144,3481957),(1145,486438793239928882),(1146,999920078253678739),(1147,8117553784117240520858),(1149,3481959),(1152,140754468577483),(1153,1711436584052023349),(1155,139103993290945),(1158,1071985917487964323),(1159,63144699026110621330755484294800957490),(1161,1531274456948449353),(1162,195718774595620),(1163,27716534310),(1164,3383655),(1166,28187640000),(1167,11363757331797856657444),(1168,9298158932676165722259),(1169,186923084324869),(1170,170428262187030),(1171,3137879),(1173,1387139475112869893),(1174,8892402629995650359469),(1175,1711436584387829820),(1176,3383679),(1177,25692367161692399082029097),(1178,3416405),(1180,227806659927695040259314450457),(1181,563009333223923785),(1183,3514709),(1184,1153060608600088769),(1186,8892375584755768672392),(1189,60478643052594),(1191,1153060608599883932),(1192,3416445),(1193,9445872493556225515707),(1195,20737310770),(1198,22817710085),(1199,1139515171880214682),(1201,210022425952367),(1203,869297544769216676),(1204,27649409060),(1205,24092983358),(1206,851279295821291666),(1207,3383639),(1211,1558296054712672282),(1214,1585320400853147677),(1215,2916357),(1216,6936804533557734817865),(1217,5503500341),(1218,2924606),(1219,3129423),(1220,1153060607593291957),(1221,208915598811228),(1222,3025518258807913086996),(1223,24025874505),(1224,2941285),(1225,3137917),(1229,3129403),(1230,72241877839983394625495176),(1234,131957436186847),(1236,120960977592474),(1238,8043739782374401204373),(1240,1711436584052072501),(1242,208915598762076),(1243,22951903305),(1244,22951977030),(1246,1531274456545533977),(1251,188021991850009),(1254,1153060607526346938),(1256,1153060609002799291),(1257,208915598762044),(1258,8744810636617775857818),(1259,24025546793),(1263,876582),(1265,104466155413658),(1266,13577312605488510935113),(1268,12483723315),(1270,68726657941564),(1273,24025849929),(1275,70730351788226115544768659),(1278,186923151433748),(1280,1585329197751697481),(1281,186923151433796),(1282,22951903257),(1283,20871528498),(1287,2810167),(1288,436899746893275161),(1289,60480387981385),(1291,195717633581097),(1292,414377900465627161),(1293,995407680587128986),(1294,28253716548),(1295,230905831235613),(1297,3449191),(1301,24025874473),(1303,195728707903685),(1304,2809921),(1306,901193),(1307,3129457),(1308,195720317935657),(1310,10441199443482421362692),(1311,1558330689396105298),(1313,131957099831405),(1314,12544222869319833788441),(1317,24092753990),(1318,8855500134100026220746),(1319,3137905),(1321,1711436585461702748),(1323,3514721),(1327,7382646857),(1328,3481969),(1329,45084674768937),(1330,140754468831293),(1331,188570204045334),(1332,45084339298329),(1333,7583973449),(1334,918837140670292132),(1335,68725651284027),(1336,563000535318700054),(1337,38486464077844),(1338,2809966),(1339,68726725025851),(1342,68726725247041),(1343,11363464597822077575204),(1345,5503500338),(1346,1139543212782231701),(1348,116560313409685),(1351,106115422920868),(1352,1630365194897940554),(1354,1139515171880214698),(1356,45084674670614),(1357,3129375),(1360,131957302050973),(1361,172627352576026),(1362,60478642962482),(1363,990910679572979865),(1364,119860995194963),(1365,138554371817629),(1366,557140121141952939102823506070),(1371,3129451),(1372,128655746220095),(1373,210564866211900),(1374,563009333559517249),(1375,116558433779735),(1376,1711436585126076507),(1378,855787295844130979),(1379,139104060186811),(1380,25637159098),(1381,1711554783766814749),(1382,22951649305),(1385,1711436584387518493),(1386,38486464053273),(1387,1067481766225600674),(1389,7969822190145497145480),(1391,121510733455532),(1392,25637503168),(1394,959370087072440473),(1398,109414797284651491606233195),(1399,1067403694926610505),(1400,22951927881),(1401,117110606307481),(1402,22951804953),(1403,959372835851509917),(1404,369329258063347737),(1407,1396149973305196582),(1408,22951976982),(1412,3407931),(1416,1153060606586699971),(1417,25703366706),(1418,1270046982970499095),(1421,990912328102273171),(1422,188030716117074),(1423,5503434802),(1424,6107414578),(1425,995403832497774773),(1428,671803),(1434,7382671433),(1435,11476992165),(1436,24025849897),(1437,195721459228708),(1438,986391685037899923),(1439,5192893617573557357036902855041192),(1441,229254281846834),(1442,126038486647562444502089769),(1445,128657827389637),(1446,45084876095513),(1447,8597196170325365751968),(1448,128657893744736),(1450,131953475838004),(1453,1139531116543770772),(1454,25637552362),(1455,756688304107593768),(1456,139101912670395),(1461,120960977461407),(1464,128654940954676),(1465,8080592741425252499626),(1470,927843789497942074),(1471,986405430141468826),(1472,7583809574),(1474,123709890928812),(1475,112163139592379),(1476,945890769034245209017639723090),(1477,65893504672012992762839186),(1478,3025558794503295746089),(1479,1153060609002741941),(1480,1153060609002799285),(1482,139103993241793),(1483,1153060608667197621),(1485,3440702),(1486,8670969634721742938284),(1487,112163139592373),(1488,1067457577909444781),(1490,7969822194543677874326),(1491,1013427025690697876),(1492,633898146676441610717519790248),(1493,9445818463005819003055),(1495,1053963273782206618),(1497,8892402629446632571036),(1500,986391134141128853),(1501,16912449607),(1502,25703579716),(1508,7181320262),(1509,131957099724882),(1513,103366241099940),(1516,107603031832668792911732809),(1517,15533212451343568969796),(1518,138554169589871),(1519,1013432526403297454),(1522,11585118262331840045082),(1524,7181246526),(1525,196824662343731),(1527,131953878605882),(1528,70730351792736861527957666),(1529,72846562344933714600403120),(1532,45084339249177),(1534,7600900822769125843102),(1537,954862088324022309),(1539,14228791493),(1540,1711499815500619836),(1541,414377900465750066),(1544,128105252757652),(1547,102264782405655),(1550,13893099706),(1551,122060489138370),(1552,121508182917277),(1554,210022828605504),(1555,864790092890742843),(1558,1008908583193346200),(1561,11438116331772267429950),(1564,106115490029732),(1565,188033400799314),(1566,8117553797862142804154),(1567,1062978718233108643),(1568,105565599031354),(1570,138554572800064),(1571,7527118359970660556956),(1572,524942193923181557990433161362),(1573,25637552314),(1577,27985068091),(1578,5503500347),(1579,24025571369),(1580,864793395117137981),(1581,1058469622255935695),(1582,8855513638851594379466),(1586,14020390289414376366172),(1589,7822266263499604983954),(1590,25637552320),(1591,918840439607877802),(1592,990912327766720661),(1593,7583834153),(1594,1135039060378976380),(1597,8117553799512148492474),(1598,1612417321540059188),(1599,11585118262331840045098),(1601,8302025745497400500383),(1603,1053947874310463552),(1605,120960574726297),(1606,5704851515),(1608,1396221450084745288),(1609,3137899),(1611,990909029164687507),(1612,128655343607866),(1614,1878102211830980715),(1615,71334925378498971968291012),(1616,8892389113150192591044),(1617,8670956115124821655739),(1619,8892389117548641870029),(1620,8670956115124821647541),(1622,14094370938636744532155),(1623,8670956115125022998715),(1624,8670969634171584471212),(1625,2932815),(1626,571737517292488075962427269303512040783876),(1628,28253503541),(1631,67707668191693884584075357),(1633,1071985918628880557),(1634,842274297536159913),(1635,72846082585455016682102953),(1640,9445872508950931808405),(1641,101167217778845),(1642,210019607330926),(1645,8670956106328527184019),(1646,70730278001244871293337749),(1650,1153060607526346933),(1651,15704383560),(1653,196826809352276),(1654,188030716952634),(1655,92362533806097),(1656,21460130551749482052190212),(1661,14020606465495427686492),(1663,76171182144862937220243660)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1473399 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x56e03682ab0b81 0x6161b885191005 0x756351846f1741 0x61422b84390a62) (w 0x24840ac859f02b6 0x83410b82f48437 0x86e10d825984d6 0x85c2f1859f04a1)) (q (w 0x27dc66d879f05fa 0x139427486a30176 0x51c25d80e30986 0xdac03680f902ba) (w 0x128c111821b069a 0xc27e82e10c6e 0x51e07a80410032 0x1f2c08e846509b9))) (q (q (w 0x20d210dc71506e2 0x221442d884908ca 0x7540eb425f911e 0x56c0c284570872) (w 0x248412c81590b3e 0x158410b82f882b3 0x14ac5d486470b82 0x3e425d84c10d46)) (q (w 0xf9c0ac836b00da 0xc27e8637028e 0x31aa0a3c0f50032 0x32a42cd8aab043a) (w 0x5663a485e30862 0x2aac35180b90d49 0x115c21c85b703ae 0x9640ac815b02ee)))) (q (q (q (w 0x81c07a84fd1242 0xc00c8637028e 0x2cfc10981ec82b3 0x2ea422c843105f2) (w 0x1a8c2188cda82ef 0xedc5b580651942 0x5dc2e0824f0156 0x5641b5806d01f2)) (q (w 0xc27e8637028e 0x32d20a3c0f50032 0x1364384864d12a2 0x9bc3838af1078a) (w 0x47445680710056 0xdc4401800d0f96 0x14445ef800b1036 0x8a4436402b8a1e))) (q (q (w 0x14cc2728a1a80e3 0xc07c84a302ba 0x24840a380f9029a 0x6400184fd0056) (w 0x1bf43cf414d81ea 0x5de01d82c882b3 0x2b5c3698015001a 0x75c251853083ab)) (q (w 0x4640ea82f483af 0x18dc2f381591556 0xf4a0f6c0030056 0x47426e83ad04e2) (w 0x7b422384570f96 0x15cc55c411d8006 0x53412c811c83db 0xc00c84fd01ea))))) (q (q (q (q (w 0x1cc449f8a02823b 0x1c411983ad17b2 0x130c11181850b6e 0x167c2e8815b03ae) (w 0x51c1708637023a 0x6427e80f50056 0x24ec119411d8006 0x130c2b6815900e2)) (q (w 0xc31b8b4f0bce 0x1db43bd81f2829b 0x1c411983ad17b6 0xb9c26186a30dea) (w 0x4741b5834d0bae 0x13f401581470446 0xb8407a80190006 0x85c10682f8830b))) (q (q (w 0x6145a7814d0d46 0x88c1b580f9027a 0x3d4015814705c2 0x474001801909fa) (w 0x4f42fb8538829b 0x4740a685d106d6 0x3d401581470c6e 0x476001801909fa)) (q (w 0xdac1358cdb00c9 0x10c465485e711be 0x5360558ca702b2 0xcb435186d31905) (w 0xbdc4f182fb0bce 0x31220c2c0f904b2 0x180c4fb84830332 0x139427486a30946)))) (q (q (q (w 0x61409e8b4f0a72 0x120a0c2c63700da 0x13a435181f3843a 0x9640eb85e709ca) (w 0x5340c2836b1242 0x31aa0a6c4fd0c6e 0x1a8c59b81eb13ee 0x3e417382f909d2)) (q (w 0x2fa43a341858862 0x343e58ca906ae 0xdac0058803001e 0x53422c8457030a) (w 0x47427e802b028e 0x536001801901ea 0x10c40328cdb0d45 0x2ac6538761169e))) (q (q (w 0x56c1e785c1027a 0x173c04985d100da 0x10c404084828157 0x24840eb84e509d2) (w 0x5342e880ab06d6 0x18dc0158147023a 0x3d400c800309fa 0x96c35181d68057)) (q (w 0x19a040c6370bd2 0x6da055c8db0ec2 0x178c1228119158a 0x12ec07b805504b6) (w 0x38c1f3411983a2 0x13a4296852b0176 0x18dc49080d10232 0x20422c806b09fa)))))) (q (q (q (q (q (w 0x68c5fe40818006 0x1bc3b0858f00ce 0x2dc4310411980d6 0x6543bd876d1172) (w 0x1c411983ad17b6 0x178c08ec56d02b2 0x88c040834d046a 0xc27e82e10c6e)) (q (w 0xac07a80410032 0x179c23782f48103 0x75c35181e304b6 0x1cb45ec41478c6e) (w 0x541fc84b8829b 0x1bc0e88245036e 0x61426181fa830b 0x1c4119814d0eda))) (q (q (w 0x116460380ab0446 0xb8449081470bbe 0x3d400c800309fa 0x204015806f079e) (w 0xd3408e8baa8157 0x8cc0a68b9a823b 0x4742eb856500e2 0x2ac1a6823b0446)) (q (w 0x13f417086370102 0xac07a80190006 0x15941e5879e8103 0x5343bd40ab83e2) (w 0x88c038823315c2 0xc27e82e10156 0x47601580f50032 0x2a2405d81270511)))) (q (q (q (w 0x188a05dc7e301c6 0x2cf417e81479576 0x14942b683e70176 0x18dc2f485e30a4e) (w 0xc27e82230082 0xeec08c40bb85c2 0x2f641194119994e 0xbf459e811900e2)) (q (w 0x1bc1e7856d0c1a 0x21bc11588508233 0x15940a68070830b 0x1ae44a88119030a) (w 0x188c3bd87790e5a 0x8fc11d82230176 0x20408e834d046a 0x6400184fd05c2))) (q (q (w 0x284a040c02b01ea 0x5343bd862103da 0x16e411180710466 0x13f417080810b3e) (w 0xac07a80190006 0x3ec59b8c6a8103 0x2ee17b82f501ee 0x223c4428bdd1669)) (q (w 0x27b408a877a8233 0x1c411983ad15c2 0xbf405581158232 0x13c0f940bb8176) (w 0x178c2188b73167a 0x287448e41198e92 0x1c411983ad023b 0x2ec2948bab0ada))))) (q (q (q (q (w 0xac04080f50c6e 0x61600c800309fa 0x1c411989851229 0x10c45b985d50306) (w 0x14a40c284590bae 0xd3411a823b0232 0x20401584fd0176 0xc00c863701ea)) (q (w 0xbd417e811480e3 0x1c42dc823d0486 0xc27e80f50056 0x14bc208402b8032) (w 0xb2038c63705b2 0x18dc2a981a10442 0x143c288821a8103 0x115c0ac85e08177))) (q (q (w 0x3d605d82ab0436 0x4561f583e902ed 0x178413386a30b36 0x2ab410d84570bd2) (w 0x2ec49080f5019a 0x20427e863701ba 0x329c65740f58006 0x1b8c28881328233)) (q (w 0x594213805482ef 0x1a8c1f585370076 0x115c31b892d0126 0x14c27281148077) (w 0x22040fe883c822b 0x75408a8c6e82cb 0x2ab410d803b1556 0x5dc05d8921019a)))) (q (q (q (w 0x20402080f50232 0x6400184fd0056 0x99c35184b8819b 0x45623784b881eb) (w 0x53408cc165109d 0x5965118ceb029b 0xf5c0b2874315d9 0x3d421c856d022a)) (q (w 0x10f417082230b3e 0x2ec0ad821b0b6e 0x18dc040804102ee 0xc27e80cd0056) (w 0x15cc2ad40f58032 0x12208ac14d0e86 0x454024c85104e2 0x2e1c1eb82f503ba))) (q (q (w 0x3d42e78093193e 0x86c22b843d0b6e 0x88c0bb80bb02b6 0x3342cf80810082) (w 0xc27e802b05c2 0x74417a40cd8032 0x2e1c23185270a5a 0x3d61308bf308b2)) (q (w 0xf5c2d68a130231 0x18dc05580f50ada 0x20403585490092 0x6401580cd0006) (w 0x1ca448c898e8157 0x16e407ac11917b2 0x97c02480ab0b3e 0x33403585490102))))))) (q (q (q (q (q (q (w 0x6400184fd0056 0xe0c35185368157 0x115c28785e904ce 0x16b44618830819b) (w 0x33207ac0f516e2 0x3d42db81590076 0x5dc10d80bb0092 0xd9c04080410446)) (q (w 0x18dc055834d06d2 0x6400184fd05c2 0x154c020403b8056 0x1c2055c0dd01ca) (w 0x46c17c8b370aa6 0xb3c14c80ab005a 0xac01d8a8f0646 0x2cd2015c0030032))) (q (q (w 0x217c5be81c71932 0x1444167812310c2 0xdc07480470a1e 0x6431b802b00ba) (w 0xbcc41a40038006 0x18dc2a982208033 0xde1e389828057 0x159201dc62f0ff5)) (q (w 0x20a2023c1eb0b1e 0xbea02ec3ad137a 0xd5c43c407187a2 0x2ee59b82f88157) (w 0x5aa066c9011635 0x334c0b640e58d72 0x1e003886e81d3 0xb04062864f13ad)))) (q (q (q (w 0x21ca07ac3c7035e 0x25b42464115882e 0x13b4672861b000a 0x48e002850a8233) (w 0x209c43680f51075 0x21dc08a8874829b 0x5661698cc4822b 0x216a0adc5710ad5)) (q (w 0x21e444e8835017e 0x2a424540bf90d6 0x275c0c7842e82cb 0x494244417784e2) (w 0x92a0b6c16d0242 0xc5404a4185812e 0x5b60b68ada812b 0x186a0a9c15306f1))) (q (q (w 0x2a84367419592a6 0x220462b88448343 0x6de02080e08347 0x71e132819b03b5) (w 0x159c20d82310bc9 0x1b620e8c571076a 0x11c65841d586e6 0xfc36d83fe83af)) (q (w 0x78e4fe8888807f 0x7c64448af110fd 0x7ce44683b110f5 0x68630d81a10c2d) (w 0x20820fdc5d31119 0xc1448741fd94d2 0x88e0bd81ba8443 0x24d435580a108ed))))) (q (q (q (q (w 0x8a634784968143 0x2812115cc2118d5 0x1ae45cd423388ce 0x9161ab88070477) (w 0x26c45cd81730ee5 0x31920b9c31506ae 0x152125cac91326 0xa6453680b5043a)) (q (w 0x185c27d8704849f 0x186212cc62d0c32 0xbd212dc3390c5e 0x8c61358231046a) (w 0x1438286010531 0x1638980b500a2 0x1b64331846d0319 0x274c2058285063a))) (q (q (w 0x6240c88951136a 0x22520c6c72b1676 0x11bc5cb4191844a 0x18212fcae5154e) (w 0x13144474061862a 0x9862d08897113a 0x592133ca371135 0x130c12541658942)) (q (w 0x1dea125c0970912 0x396397835701ca 0x183c2018109063d 0x12b4255826b8c16) (w 0x1e7440084c708ce 0x9be3b687171336 0x5e64f1817905ed 0xa1643c84c910dd)))) (q (q (q (w 0x21c2155c45f1551 0x15cc44942c986ae 0xd7462042e5912e 0xbbe1a682f505cf) (w 0x1e2c610811f0175 0x18ac4e8832f0c32 0xbc656688068177 0x1cbc3bd86b90c9a)) (q (w 0xc0e41a88790603 0x1422182c49d0d3d 0x52407343078842 0xc7621187848613) (w 0x1b62043c0870db1 0x19e404380a3050e 0x82c089840d0c96 0x1184014860b08ee))) (q (q (w 0x17c2043c951126a 0x59c371813300da 0x2c8c245411381ba 0x118426283528417) (w 0x11c4414800310fa 0x76a143c84f10da 0x1e1c25542238446 0xb3c302431f9582)) (q (w 0x37606e863b020e 0x18217fc2ff1265 0xc861ab82b704e2 0x1edc38a84a102ed) (w 0xdc43e582b9078e 0x11cc2628706864b 0xa0c01a821b0266 0x34007800b0eb6)))))) (q (q (q (q (q (w 0xc94001880f0f96 0xc962a989448437 0xc2508af50e29 0x1cf434783770de2) (w 0x18141b883c713ae 0x86c26e82cf0c72 0x340058035064a 0xcb63e58039001e)) (q (w 0x1c5407a85ed138d 0xddc378800302c6 0xf1c2a7873d0d1e 0x6bc007800d0016) (w 0x86c26e832d0f96 0x2c01a832506e2 0xe601c800f001a 0x1f6c2cf84471751))) (q (q (w 0x81c38a81af0a9a 0xdc43ad83ad0072 0x2464007800d0016 0x58e38086e50df6) (w 0x23c40b18a1709b9 0xeb426484770e02 0x2c3ad846106e2 0x1d6a0b1c00d001e)) (q (w 0x3c006800b05fe 0x9e401c8803057a 0x86c19f84dc8437 0x58c3ab84fd0de6) (w 0x34007800b06e2 0x11dc3ba86fa82c7 0x58c23984c50437 0xeb401c880308c2)))) (q (q (q (w 0x3c006800b0eb6 0xcb600186f082c7 0x3c006800b02c6 0x1d6c138824882c7) (w 0x926007800d0016 0x3540c183db06ed 0xd412484dd05a6 0x1d6c0b18003101e)) (q (w 0x356007800d0016 0xcb40b1c4610435 0x18ac31b881b197e 0xeb401c880301aa) (w 0x34007800b0eb6 0xeb4264821a81ab 0x58a10dc4611006 0x70c3794249875a))) (q (q (w 0x18ac12484c313a2 0xe4401821b0eae 0x203c230855306e2 0x2c3ad80d50006) (w 0x137206ac00d001e 0xdc406c82bd02ee 0x200c01a83c70206 0x3c06a84a10072)) (q (w 0x13720e1c00b001a 0xd41b880d9037e 0x3c06a80391006 0x5b20dfc00b001a) (w 0x206c39781bf05ba 0x12840e1862b0c6e 0x3c006800b006a 0xd606a80391006))))) (q (q (q (q (w 0x200a06ac2710489 0x2c0201cc0390602 0xe438a416d9462 0x28c41ef4035806a) (w 0xd43e54039818a 0xd40878016806b 0x1f2c006800b001e 0x3653a8b008017)) (q (w 0x2e32007ca4b0aa1 0x55c28e403584e6 0x29a441441bf8856 0x249442e41c390be) (w 0x1c4435f8827018a 0x24353421b800e 0x2643681cb075a 0x60c00480bb10ed))) (q (q (w 0x36c04b821b0276 0x1cac34d86e50d02 0x1c243868711018a 0x20ec01e82b5000e) (w 0x21b4413886f05a6 0x12044894009859e 0x21c443684c51402 0x8ca06dc00310de)) (q (w 0x309209dc77b0c9a 0x209c09d862f0c56 0x1af40a7413b8c5e 0x1fc31780ef016a) (w 0x1af408a421b89da 0x1fc2b6821b000a 0x18ac43b80db09da 0x16317862d10e6)))) (q (q (q (w 0xb4c12785910229 0x13b403f856d000a 0x21cc315887701b6 0x16197862f0c5a) (w 0x122206dcb8b1529 0x4ec4384115816a 0x1dea002c62f000a 0x1184186861f061e)) (q (w 0x21bc04b8871098a 0xb5457282990006 0x18b41978873000a 0x7ea002c62b0c5e) (w 0x18ac316851b08f6 0xcbc16a8299012e 0x1dfc52b877b0dfe 0x1dec37f81e28277))) (q (q (w 0x36e19780da83c7 0x1a403380650015 0xa241b582f680cb 0xaac09d406781fe) (w 0x7dc35e807f0986 0x83c317806700d6 0x29c06d829702fa 0xa640578ae50006)) (q (w 0x25c0f1832f05aa 0x1af403f84c30c5a 0x18bc033806b03ee 0x36c14b817d041e) (w 0x2bc5728003014e 0x187c19782d50532 0x1af41f685630b3e 0x18bc033806b03ee)))))))) (q (q (q (q (q (q (q (w 0x5f4032820f00aa 0x2b9400180af01b6 0xb5414c80a7052e 0x109430d4067865e) (w 0x83c02a80670c32 0xc05780a701b6 0xb5457282970532 0x5f43284067865e)) (q (w 0x1ebc02a822b0252 0x186c212865b0426 0x1962034c32f0c32 0x244322404f809e) (w 0x13c4a7805513aa 0x186430d84250022 0x13b4001406b865e 0x186c0358069014f))) (q (q (w 0x2e43284069865e 0x8ac0be820f009e 0x1ebc10784de809f 0xcbc053865b009e) (w 0x93a027c06900ce 0x1a419780530bea 0x16ea035c04f00fe 0x2be24384890846)) (q (w 0x26b421185f30a15 0x50c2fa8299049e 0x1fc1978a9505f2 0x76205cc069009e) (w 0x2cdc2c881f70472 0xa5c127802d02fa 0x19c19786010bfa 0x1a4315862f0086)))) (q (q (q (w 0x36e08a86bc8087 0x166407fc423090d 0x1a403f862b01b6 0x13c03f80b90086) (w 0x17d4034404380d6 0x1694153800c809f 0x20b44198b811642 0x169400640398072)) (q (w 0x1ae443888d157e 0xd3400180398072 0x13c14c811b05ee 0x19c1978043000a) (w 0x2842021c0690c56 0x13e418889308ce 0x257c04886a50ca1 0x1fe0218011065e))) (q (q (w 0x2c6c64b81171695 0x18bc00180a711ea 0x10c009801100d2 0x36e1d688288173) (w 0x2e431580670071 0x1fc1a68069000a 0xe6037836a800b 0x180402983b50915)) (q (w 0x1405682990ca2 0x1a402180110026 0x4040674005865e 0x1d8c420404380da) (w 0x30445c2406790e2 0x1a6103849f0166 0x1fe167863b0c09 0x188a067c4671295))))) (q (q (q (q (w 0x30f2080c61f045e 0x249c580411595be 0x88c0ec41178c46 0x46e2a984a1005a) (w 0xb2c57b8b9f188d 0x2d427c84888277 0xed44548064816b 0x78e4cd886483b3)) (q (w 0x213a0fdc4611971 0x19340fd821b95e2 0x98c1a68b9b000a 0x18bc56384250652) (w 0x7ee39a80030a06 0x1df4530831110f9 0x224444a85a50c46 0xe4c123826903f6))) (q (q (w 0x98c282834d024a 0xca4563862f084a 0x7ee001850305b2 0x88e42a8a19105d) (w 0x8ae39589350edd 0x27f42b68a650141 0x21fa050c9350456 0x28c458e422b8e0e)) (q (w 0xc0fd82ab10de 0x78451e8b14845f 0x9c415b80e51246 0x14741fe821b06ae) (w 0x12ac348897d0a36 0x1b5c52b865512ee 0x1e0437f866d0c9a 0x1cbc3bd87790efe)))) (q (q (q (w 0x8e6383887c8437 0x1c1c43642458436 0x7ec15582e1048a 0xc2618503000a) (w 0x130c117822b045e 0x9c41ab8b2083f7 0x8be15586d88457 0xbe417a814306d5)) (q (w 0x91648988828287 0x92644182251109 0x2932127c27110b1 0xa9e35e82638ae2) (w 0x2d8431584ff13a1 0x2c409584888597 0x9e45038afe861b 0xe60368038861f))) (q (q (w 0x171a188c0c5022d 0x2332194c5a70852 0x2a0d4c6630352 0x1592196c5b70b72) (w 0x19ca197c3a1087a 0x8d413642298452 0x177211ac38d0726 0x43414c426d85aa)) (q (w 0x43619c878b0bb2 0x3141608a671409 0xcde21e83a08667 0x2e9206dc0db1055) (w 0x15cc422434982ce 0xd4e31584128697 0x13dc27382ab027d 0xb9c2f1859f06a6)))))) (q (q (q (q (q (w 0x1c143c28b61042e 0x185c30c812b00aa 0x7ec1a1413f8c56 0x12921a1c12b04ae) (w 0x125405e81b7836e 0x18a423e847b012e 0x1b6449f868f0ef2 0xe1c30289e90ce6)) (q (w 0xd0c563838504d2 0x17842cf82ab0986 0x38402143438c56 0x65c0e785c100ca) (w 0x10e11b829b034e 0x10c04b89fd10f5 0x124c05e83bd1622 0x4ac2618495136e))) (q (q (w 0x13c415589010c32 0xb4c002861709fe 0x18a43bd864d0dfe 0x18ac12d82e70b3e) (w 0x69c14d4043800a 0x5bc03680df0b82 0xb4c302804301d2 0xd0c12d800504ae)) (q (w 0x13fc20e85e1046e 0x24040b084fb09e2 0x1864095813f00a6 0xa62021c62b0c2e) (w 0x258c314406d85a6 0x2437581c2817b 0x9b414c806d0272 0x324c2ad4009800a)))) (q (q (q (w 0xbe40ee85ad0c52 0xf5c1c7834d183a 0x2c4c05e40df85be 0x286c4f482e701c3) (w 0x37c16d80e98072 0xe4c07440df8556 0x2f206fc2ab01be 0x19c41c782ef0ef6)) (q (w 0x7ec4f48c1d03f2 0x116c037800901be 0x130c2ca856d0c56 0x4a4092811f08de) (w 0xaac2c5878f0f16 0x10c2cb87af0e06 0x18a41ae8cec81d3 0x19c4339877b0d1e))) (q (q (w 0x4ae15581fb13d2 0xbbc09fc9e901c1 0x90c11e8289071e 0x4ac15580df0b82) (w 0x47c23785950ada 0x162c3c7878b024a 0x10c2cb87af0e06 0x18ac07485e90b3e)) (q (w 0x130c2b682ab0012 0x165c3d7870308de 0x37e021878b0252 0x3a641688f31051) (w 0x2082095c18f1272 0x213a045c12b0116 0x300c045885311e6 0x22e33488f10a82))))) (q (q (q (q (w 0x181400880d1036d 0xbe41c0836903ee 0x27a4118828905ee 0xeb451c883c81a3) (w 0x4ae33488f11816 0x23c40958c030a81 0x1b6439b8c7d0cd2 0x2426180d10556)) (q (w 0x11bc261856d0c56 0x1e2c0948125023e 0x1c0c3d782ab01be 0x10c2c585970f1e) (w 0xaac036813e8013 0x2413481fb05ce 0x1c0c2c5878f08de 0x1e2c09485970f5e))) (q (q (w 0x217a004c0df0086 0x382036c84b006e 0x27a417380030556 0xe945de80bc81a3) (w 0x15b417380d1091a 0xcf45c889d10b16 0x18ac004861b150a 0x20f2004c0430f16)) (q (w 0x218a021c84513e6 0x20c205ec87106a2 0x34643388450666 0x214c4168465110d) (w 0x58a06fc87d1082 0xb2c3c940e1898a 0x17dc004411f8c56 0x5340fe8838824b)))) (q (q (q (w 0xbfa094c9e901ea 0x209441088270882 0x27a409488231056 0x4a40e1886c8253) (w 0x89c10d82228253 0x13f44e884c30092 0xaac06f812905c2 0x13dc66886568093)) (q (w 0x12408f8c2d0f26 0x242a9862b024a 0x18ac33280028093 0x20f401a886c824b) (w 0x2e6a094c84f10be 0x49415582e7011e 0x4941558652811f 0x18ac04789d10986))) (q (q (w 0x26c34b81a88257 0x62c1df828d0142 0x8144ab83af031e 0x201443682710572) (w 0x1f543d0884f107a 0x34c2a986070256 0xb8409282ab0092 0x23c4e884c30012)) (q (w 0xf1c1ba40498c56 0x21ec41f8b1d035e 0x4942a982ab0092 0x27a433440498012) (w 0x19c431408f91f6 0x1aac047846710a6 0x119c01b408f8e6e 0x275c42088370137))))))) (q (q (q (q (q (q (w 0x12408f808f078e 0x23e0048553024a 0x21f46488467140d 0x12408f89e9011e) (w 0x12609280090aa6 0x20f2047c3ad01c1 0x5a435b40a1936e 0xad416d808a81c3)) (q (w 0x130c2b685d90ed2 0x242a9803b158e 0x23b4050408b824a 0x9c436c82710e12) (w 0x1b61ae806c8143 0x1b407085530141 0x2413880490116 0x20b2036c0490f12))) (q (q (w 0x119c43e884101ea 0x154c092808b8bda 0xae40bb40a18012 0x4ae06c804881c3) (w 0x154c02087890142 0x28609282ab0012 0xb3c19c810d0c31 0x25bc36a8cec821b)) (q (w 0x131448986fb1262 0xd0444c413f88e2 0xf1c3838bc90986 0x58e646885c82c3) (w 0x58c19f813f02c1 0x12400280a10c56 0x4fc05e86e0827f 0x2840928049000a)))) (q (q (q (w 0xa0413f81508093 0x288c3388a57035a 0x1b543bd877f0c9a 0x21fc41e87a110be) (w 0xb8c13a40bd90da 0x72c34b89350d56 0x234c32e824d0036 0x6e16186f70df2)) (q (w 0x1bfc32682e31025 0x114c2a587230e42 0x134c1d383af0036 0x213c0c782a1045a) (w 0x131405e82e10176 0x1f5405085c310fe 0x20142a9883d0f42 0x494024887d10da))) (q (q (w 0x4a200dc0d30012 0x6c05dc4fd067e 0x2402480a10aa6 0x12405080ba8037) (w 0x1b5205dc0090aa6 0x1438f885f1262 0x13140aa82870a3a 0x6c41480bb10fe)) (q (w 0x494024886d10fa 0x1e143f583928037 0x213a024c5950bb2 0xeb406d887d148a) (w 0x302c49f88b708e2 0x18ac08640bb8ce6 0x2ea05ec0090036 0x28405e8471024a))))) (q (q (q (q (w 0x131446e869c8177 0x1b6405d87370986 0x49406f801b0c56 0x154c05080bd08e2) (w 0x130c57740bb8012 0x9c401d8ac7109e 0x6c05080bb13d2 0x168c42740bb817a)) (q (w 0x185c4f484c300da 0x2ec16d8049158e 0x2400d80a10c56 0x5241a44049817a) (w 0xb6c09984a30dc6 0x6c00485530082 0x2ce4068406d8092 0x1b6439b806d0086))) (q (q (w 0x12427e848f13d2 0x242a9801b017a 0xf43a9401b8142 0x532024c1af0087) (w 0x12441280350f12 0x2842a9818f0572 0x208a01ac00913d2 0xd64f4803501ea)) (q (w 0x31415c8a07055d 0x6bc01a884f1052 0x208201ac9e90142 0x154c01a883d169a) (w 0xd600489e90142 0x300c1b682c70085 0x21ec41f882b10a2 0x2840048553006a)))) (q (q (q (w 0x1d4a01ac9e90036 0xdb4163803d04e2 0x20fc41588511806 0x154c01a811f10f6) (w 0xd600d80a10012 0x6c00485530271 0x18ac5c78035000a 0x1040954035806a)) (q (w 0xdda01ac0350aa6 0xf1c4eb873d0d1e 0xf643d8887107e 0x49400485530f12) (w 0x154c01e40438036 0x6e00d81250012 0x10c00d80350011 0xf1c1ba89b68013))) (q (q (w 0x704220884c8037 0x9c41618172806b 0x10e11f81b8807b 0x462024c70b0a3d) (w 0x186c2508b61019a 0x1b605380030246 0x1fbc2898b6b00e1 0x1c607d88f51352)) (q (w 0x121c050c3a50d19 0x25b430e40a789da 0x4403840b7816e 0x2845ad80b709da) (w 0x13b400480a70942 0x1b6036862d0172 0x1dec511898f1105 0x1b40048b5d068e)))))) (q (q (q (q (q (w 0x1b4004871c80db 0x1abc2f980ee80db 0x2732038c06d139a 0x1c4285806d0be6) (w 0xb4c453406d8006 0x16042718cdc80e3 0xd5c42640a1860a 0x2de15d882e814f)) (q (w 0xd1c05cca350491 0x1cda05ec06d0177 0x1f841748855031a 0x2bd2066c7ad1022) (w 0xa4a068c76d0c9a 0x19342248499026e 0x2a6c33540db8e5a 0x1f9431180db0b52))) (q (q (w 0xa4a06dc7b1102a 0x193422484990186 0x94c06d877b0e5a 0x30e1e380d115a6) (w 0x2a9c16888af0535 0x34616984a10166 0x4ec31c82690e91 0x20c42a9830110ea)) (q (w 0x167c05e800301a2 0x6cc06340db8b5a 0x2ae413882b70af2 0x20c4250808310ea) (w 0x1ec406d8b710186 0x16cc2da83c7102a 0x2f42a980030b5a 0x30e673806d17ba)))) (q (q (q (w 0x9a408d806f025d 0x154c16c84110c72 0xb7416980a080df 0x127431b86050006) (w 0x28605e85530006 0x2f630d8501129d 0xcc435887af0c2d 0x33c42a740bd817a)) (q (w 0x9f435c8a230562 0x188c590877b04f6 0x36e11d84ce818f 0x37e13882b91689) (w 0x3be3e386850ac5 0x19f444a824f019d 0x18bc4a08123068e 0x33e16d88830942))) (q (q (w 0x2a6a077c57101dd 0x15b4337860b1326 0x5c0b882550c92 0x11ac44a8adf1986) (w 0x1fa43da846708d2 0x216200bc4c31032 0x122c00b80b31306 0x16d40778165090e)) (q (w 0xf141e380bb0b3e 0x228c44184a1146a 0x10406c4017819e 0x2a9c21081d8819f) (w 0x1284008801302ca 0xecc18680548023 0x2b94038819b00ca 0x2cc16a84a10d9a))))) (q (q (q (q (w 0x2cc24580cf0022 0x25443b40118942 0x4e0088859002e 0x142c44a84671305) (w 0x4c4514071878e 0x122c261809700e2 0x21642508883090e 0xc2408940138022)) (q (w 0x1c616d81670266 0x25605884ef0911 0xd5c42c82711641 0x3d600b801110ee) (w 0xc84451862d0245 0xa9a086c69f012e 0x254009806d09da 0x44e25080f5112a))) (q (q (w 0x18140d782dd108d 0x1ccc089863f01b6 0x21dc07a8895021a 0x12840088859002e) (w 0x36c4c28a2e81b7 0x5c07a88950e66 0x21c38440138026 0x1ed41e3860908a2)) (q (w 0x220c06984c91032 0xc44a888d1146 0x130c12240178026 0x24d43bd8c6d11ba) (w 0xddc5e587090c9a 0x5c44684611106 0x36e0098003112a 0x18b443b808f1135)))) (q (q (q (w 0x223444180db0c5e 0x5c0098003112a 0x5e3d58c328027 0x1f5c41382c11075) (w 0x26dc0628828811f 0x132406040db892a 0x436009883281eb 0x44e44a810f10f9)) (q (w 0x20fa08cc28510e1 0x20d208fc8410992 0x496415882d0052 0x192048c09100c9) (w 0x2a403240fb81f6 0x19605680648153 0x742056c90700d9 0x2443441298b72))) (q (q (w 0x24d404380228257 0x21e09386bc8047 0xafa097c0d10005 0x4ce25080ad0822) (w 0x13b4285857118f5 0x92c19041378942 0x4dc425886b10ba 0xc09784a10266)) (q (w 0x16941528cd4825f 0x4de015813390d2 0x13242d2812b10d5 0x218c42f8707166a) (w 0x217a095c8610006 0x2504433856f13ca 0x1df453081330c5e 0x21a42d2812b0c3e))))))))) (q (q (q (q (q (q (q (q (w 0x185a099cbef10d6 0x1274243861b063a 0x7ba09cc62d09ee 0x305c0064137826e) (w 0x4cc4328139026e 0x21ac43485a50256 0xc04412413397de 0x2b442e81ef025e)) (q (w 0x21ac09988630b4a 0x1d72056c86917de 0x20e446989d71322 0x2b2454d806f1162) (w 0x1c8c3bd8a1f089a 0x4ac3cc87fd0f9a 0x167c1e283c70a2e 0x244358a350b6a))) (q (q (w 0xf1c1e28135015a 0x4be42f87990ffa 0x1a7c2c084e318e1 0x1cf4347837710c6) (w 0x127442f83c713ae 0x4bc43288390256 0xb4c06a884a8267 0xac302885d104a)) (q (w 0x18dc09985530822 0x4ac0978865093a 0x10403840ad815a 0xdda095c49d0822) (w 0x4ce263812f91d6 0x20c2041c4a10105 0x15cc44041358ae6 0x4ee2b9888a826f)))) (q (q (q (w 0x4fe05683231301 0xa4a0a6c5731131 0x8a0a8c5730b12 0x28403741558992) (w 0x132438341618006 0x4ec00182e502c7 0x229209dc1370c0e 0xb9404184a10126)) (q (w 0x26dc1ce8467026a 0x290c303813b0ada 0x20c2a980ce82cb 0x153c0d7834a82d3) (w 0x5be52183c70aa6 0x4040a68a1f02a1 0x181424e8a9b130e 0x193447d877b02de))) (q (q (w 0x18e42c381650e1a 0x4dc521813b059e 0x18c06f86b682a3 0xf1c0704063835e) (w 0xd2c09b81510406 0x37e09d8a430822 0x2b541a581a50649 0x5441018a430f6e)) (q (w 0xf1c250802d026a 0x37e09b813b01be 0x37c6438a311371 0x30c4c74135878e) (w 0x275c1a580a1029a 0x7b4311877b1446 0x181c1e3813505ca 0x24c2c040c381be))))) (q (q (q (q (w 0x96012860e81bf 0x1812061c0c3026d 0xea209ac637093a 0x4de3b6877b1536) (w 0x208a09dca4f0c3d 0x222a0a6c2b90582 0x106c243415183e6 0x59602a8b850a62)) (q (w 0x5be0d781ad018d 0x6052800101f9 0x2a07ec0f911ed 0xa2425d84bf0876) (w 0x119c00d40fd81fa 0x21c4263887882e3 0x220c0b8889482e7 0x5de1a7823282e3))) (q (q (w 0x62e086889510b2 0x5de08681771129 0x1c120c6c0050159 0x15fc1b082590846) (w 0x6820cbc4f70c5a 0x18b409c857f032a 0x48c001419589ee 0x4ee09d85ca8247)) (q (w 0x6864eb81c90e6d 0x69606283c70889 0x21da0d4c32f0ad1 0x22520d9c8330262) (w 0x3d6086888d01ea 0x25aa0c8c191112d 0x6b60d685b506b2 0x6de0c385130971)))) (q (q (q (w 0x154c068802d038d 0x70e1cc86d88383 0x11c426480031019 0x1b620e3c9511206) (w 0xaec3f841c98952 0x72a0e7c12b0397 0x73c02c84110942 0x20644a8809c80b3)) (q (w 0x9a425082ec8397 0x73e208855305b2 0x16448f818319de 0x71c40486ab0396) (w 0xd442d7837a80b3 0x200403c80770616 0x22ec086405980b2 0x7520e3c28b058a))) (q (q (w 0x247c0ba857d0fd2 0x21423880a5058a 0x7433186770cbe 0xc2c3558c7f038e) (w 0x42c139820100b2 0x103c361835117ca 0x764a888b91362 0x22ec44687770219)) (q (w 0x9cc355830b003a 0xac092401d92a2 0xc2c30380671122 0xa400186ab12a2) (w 0x9cc238831b0eee 0xdbc35589510616 0x25c15b828a8053 0x16dc1d0848d00cf)))))) (q (q (q (q (q (w 0x1aac18585650ad2 0x77400e80c30986 0x15b4361835118fe 0x9cc4a889b11172) (w 0x12844c782ea810b 0x2940338488814b 0x288c3c085110caa 0x1b1436a859f065a)) (q (w 0xc2c13982830aca 0x77400e86ab06de 0x26c4261856d18fe 0x30c04282730442) (w 0xd4436189511172 0xc0e4888680cf 0x2f9400e802900ce 0x254413983511362))) (q (q (w 0x9cc117401d8d86 0x15c07940298006 0x247c04c805791ae 0x2a8c1ae82bb18fe) (w 0x199c32586a10d12 0x4343da892f09ae 0x27412989d31136 0xc2c365860f081e)) (q (w 0x16436186ab12a2 0x31fc046805680cf 0x1a240ef835d1652 0x624333864b0d42) (w 0x1643618273003e 0x155c2078ad3125e 0x1b2c185860f04a6 0x7d40ad401f92a2)))) (q (q (q (w 0x2dfc0c3844300e6 0x307c0288053036e 0x24c1da85710252 0x7c1478097091a) (w 0x1aac13982e10112 0x130c2b680670052 0x1b2c061830b0c1e 0xaec000401f92a2)) (q (w 0xc2c1398a7f051e 0x623886c30d56 0x60c0c781cf1081 0x192c35086790002) (w 0x7c3d488710cce 0xa400e805904a6 0x103c569892f00ce 0x30c2ab830b0c1e))) (q (q (w 0x210a000c9510d96 0x7e0c1818f039e 0x210c2a98083016d 0x21cc00f8a7f0572) (w 0x1aac18580670002 0x2d7a000c029003a 0x1842028c283029a 0x5d407684cd0b0e)) (q (w 0xd745a18c7f03fe 0x25443e288411546 0x247c49580590d86 0x1aac185827300a2) (w 0xa2c04b869f0f76 0x9cc208812b00a2 0xa424e86ab0616 0x1a7c43840578002))))) (q (q (q (q (w 0xd41458467012e 0x16624e82830056 0x16441d82b90f75 0x1aac18582730db2) (w 0x4014801d00ae 0x254404e887680af 0xcda00ec057003a 0x15a42b2857f01be)) (q (w 0x1b2c60484c30ada 0x31fc08681dd1316 0xad4302835d0576 0x127436189510616) (w 0x7431d802900ae 0x7740d4401d8002 0x184463f856d0186 0x122424584c306ba))) (q (q (w 0x25c34f86c312a2 0xc2c139801d0516 0x4014849d0d56 0x7608380fc8003) (w 0x7a202bc0bd1399 0xd143cf805504ca 0x2406880950152 0xc3418340598822)) (q (w 0x2b9455380d10916 0x2f4a033c2dd0166 0x1504306818305fa 0x30e2039c7290ece) (w 0x245c36f40858672 0x6bc40283b9078e 0x23611288188113 0x1e403d85a50275)))) (q (q (q (w 0x1b340cd8ba680f3 0x13d433d40938166 0x12602488108133 0x2404ec0791031) (w 0x2a61808800814b 0xadc1bf86c90a41 0x2de052881d062a 0xd5c05b81850049)) (q (w 0x207418a8077056e 0x40c04e4025814a 0x2de25080890fea 0x19c012c0250ff1) (w 0x206420886371002 0x1fd405280b700f2 0x2012033c4a10112 0x20742648077025e))) (q (q (w 0xc4068809014a 0x232033c7f100ce 0x1fc403388110056 0x29440e80890fea) (w 0xd5c03f880080cf 0x31406081170ff2 0x154c04e407f80ce 0x9204ec0890fea)) (q (w 0x104409a880105a6 0x202403c8819004b 0x27404487f500fe 0x22401287f480f3) (w 0x1e42648809011a 0x9604e80a5103a 0x127440481631009 0x124052881d004a))))))) (q (q (q (q (q (q (w 0x19c03b807b08ce 0x206403780a8804b 0x24c430f859f0b4a 0x2243fa86910e3e) (w 0x94406800300ce 0x1a0406280d68093 0x1ec1e383d50dd2 0x25c033807500ee)) (q (w 0x1242c083a5060a 0x2014012880d0006 0x12637783e4804b 0x1de435c8001002d) (w 0x605688bd0ef6 0xbc01981410a9d 0x18b409140178062 0x8d2017c003093a))) (q (q (w 0x6fa018c3930432 0xce00b8101143e 0x14e2033c3230d81 0x81c07385d10292) (w 0x57431b84a305aa 0x288c4c78c9080eb 0xb9c314877b0d72 0x5240a280e302f2)) (q (w 0x104038815d0296 0x29cc41d40778946 0xf44364079909a 0xf64278885107a) (w 0x130c01e859f1469 0x1ee00486370a6a 0x1ea03fc4e30005 0x167c0ae807500ee)))) (q (q (q (w 0x128c02080710012 0x11c5c2857e80eb 0x1d4196407787c2 0x5600a868480eb) (w 0x46a03dc5710919 0x104416c82690b72 0x164c057408980de 0x142c2b88a4d097e)) (q (w 0x1b427680570be6 0x317202bc0030012 0xc24380ef0ae2 0xe74086406d80ae) (w 0x1dfc3268a571402 0x32b4636408d8ef6 0x13ac046899b015a 0x3172046c0030986))) (q (q (w 0xda40058cff07e6 0x242005ccaf06ce 0x108c486848d116a 0x29340db89a5087e) (w 0x14c1f78b7f173a 0x1d12005c0030016 0x2c15f835d078e 0x6418080c5188a)) (q (w 0xc046806d0942 0x2ec02b81050492 0x1f40d1400b80ae 0x1cb45118951059e) (w 0x29dc3bd8779029e 0x1b6061899b00b6 0xbf454784a10039 0x18340c1848d090e))))) (q (q (q (q (w 0x28744a88541074a 0xc3bd87790e5a 0x2adc0d1408d8186 0x2112052ca23013b) (w 0x15042a3818f026e 0x2a601280170186 0x2a439489190139 0xbd459b8a8f16e2)) (q (w 0x2943b6860d05fa 0x234311861f069a 0x1f4083408d8186 0x123424385fb0942) (w 0xbf40d183a501fa 0x1cb45118a1d12a2 0xd5c3bd8779028e 0xc046814f15c2))) (q (q (w 0x24c4052407d8186 0x130c305876d0ece 0x30c03680ad00fa 0x46c016899c80db) (w 0x58416c82690106 0x316203ec5530822 0x123424384a1003a 0x182c30684c305fa)) (q (w 0x28744a88073074a 0x2b843bd87791262 0x2c001806d00fa 0xc04414401d8186) (w 0xaa40d5406d90da 0x22845dd838913be 0x15c00e888517ba 0x32741678872803b)))) (q (q (q (w 0x6ac066873706ae 0x2d4444c83c7131e 0x11c400e889d10fe 0x1ea00ec0570006) (w 0x3dc25f80fd024e 0x75c02387b31766 0x83420240738006 0x163c3af8565086a)) (q (w 0x2fc613814680fb 0x16c2f080890ada 0x1c4c05885f30bee 0x10d42b8807b0f9e) (w 0x1cc056835d00ae 0x1f45d9800315be 0xe5a041c01d0016 0x12e42b18115002a))) (q (q (w 0x1f456f8083036e 0x74005800300e6 0x266c39d884e802b 0x2c45dc80ad0002) (w 0x158403d80550e26 0x2b7c0c383ef0ae2 0xcb42cf80570006 0x6005801d002a)) (q (w 0x85410b829700b5 0x17dc2fd85eb04ca 0xb4c0e040738be6 0x1940cc81810372) (w 0x319405f407b8006 0x1ec02d808900b2 0x1cc243848b0986 0xd7445e877912a2)))))) (q (q (q (q (q (w 0x167c02b8003015a 0x14c22d858f0b72 0xfd400585b70002 0x7400a85610ae2) (w 0x94451a888480b3 0x52c17e84bb0986 0x3e417d82f9069a 0x167c02b856100b2)) (q (w 0x2c00e8015065a 0x17ac2fa81d280af 0x1d8403240598aa6 0x16c06c829d07ee) (w 0x84410680590082 0x30fc05681a702fe 0x15c0db87510ad2 0x4029858f08b6))) (q (q (w 0x7400a85b7079e 0x2302000c0030016 0x15c405a8187065a 0x160403f849d0ed6) (w 0x1d41f0400b8006 0x12742c0800b012a 0xb4c3b5400b8006 0x2c0158553026a)) (q (w 0x1602005c003093a 0x2c017800301de 0x328c63d40158002 0x542df855d0486) (w 0xbc211859d043e 0x316c001849d0b02 0x98c000800b00fe 0x42c0807f0016)))) (q (q (q (w 0x30c50e400b8006 0x28457082950ef6 0xc1401780df01ba 0x2c5d783a5093a) (w 0xc000858100fe 0x2f7c1b3811c802b 0x10c0f380fb17e2 0xbd42c083a50142)) (q (w 0x2bc10f821d0426 0x2ebc35780150ada 0xc142c0849d0016 0x6001800100fe) (w 0x112001c0250cbd 0x94325400b804a 0x9400b866a802b 0xbe00b8640803b))) (q (q (w 0x202a021c01702ad 0x9431e4045804a 0x941e04017802e 0x15e012819280a7) (w 0x31a02cc02504d5 0x94011405b804a 0x196012816e8047 0x1e2012c02502a9)) (q (w 0xb041584073878e 0x4e405c4075818a 0x5c4151822880f3 0x43423380c5022e) (w 0x403c85a5112a 0x1e609c8249078e 0x185c30d80870329 0x195c316819709ee))))) (q (q (q (q (w 0x3fc02a407b893a 0x2ef46364055970a 0x1e424383a500fb 0x31d203fc49d0ada) (w 0x20e6228bd314fa 0x70c086832900a5 0x1f4138804b0042 0x1fc261808304ee)) (q (w 0xa7c02a821d043e 0x31141ab849d0ada 0x1dec51186b90ef2 0x1ec636877d14c2) (w 0x2c8444b404b80f2 0x9dc13889b100fb 0x233c0a1407f86ae 0x31d453e80c303d6))) (q (q (w 0x4c405681590656 0x2e1403f80b30032 0x12742bf848b0986 0x25443bd86b9188a) (w 0x1ec0008c6d0ef2 0x1d42041c04b00f2 0x1a9406180390742 0xe60008cfb14fa)) (q (w 0x31d2043c093019d 0x4c4056803902b2 0x2e1424280870032 0x1dec35c8c450986) (w 0x1ec636877912a2 0xe6041804b00f2 0xe464582f10031 0x1dec32686b9188a)))) (q (q (q (w 0xe603c807b18da 0x122404b806100f9 0x1fc13882b70986 0x1de44a8803904ee) (w 0x1ec6228c6d06ae 0xe624e800100f2 0x225c42d84671971 0x2c840158bea8097)) (q (w 0x12c19088531046 0x24311877b1446 0x5aa025c0c506ae 0x216c2338271140e) (w 0xf1c4274061912e 0x214c32684670936 0x12c31180e50ef6 0x18c420404b86ae))) (q (q (w 0x4ac20880510fa6 0x1274000887110a6 0xbdc05640638072 0xab449282fd069a) (w 0x9c435986bf0516 0x1ee13880798bde 0x314410818f1319 0x119c028827100f6)) (q (w 0x1cfc5f585ee80f7 0xd8c0228a9880fb 0x11613d827d06ca 0x1f435f82af0562) (w 0x20dc06282c1035e 0x1ec03ec7951046 0x12c03184670822 0x41c0008039012e)))))))) (q (q (q (q (q (w 0x1e203dc49d0912 0xd44138271018a 0x119c083807b109a 0x122404b804b00c6) (w 0x1e60008039093a 0xac095807310d9 0x122404b804b00f2 0x12e0008039093a)) (q (w 0x1861ab8a7100c1 0x9c40308b210fa5 0xc44411406186ae 0x241ab806110a6) (w 0x1c5c51f89e280c3 0x2be4338834d05ce 0x2134413846704e2 0xe4000806100c6))) (q (q (w 0xd40258b850986 0xe740d7883c806b 0x1b6435f8709055e 0x18613880c50bde) (w 0x2084039c3c714c5 0x9c402880611052 0x18c233807d00a3 0x127401a836f0822)) (q (w 0x8ac42040358072 0xf1c00080e11076 0x6b40d7805a80c3 0x29c4268837033a) (w 0xf403088530f2a 0x130c01a802b0256 0xe4004849d0096 0x6b402d40358002)))) (q (q (q (w 0x209c416803d86ae 0x1cac347897f138e 0xf1c4eb87370e7a 0x12e0d7808f0116) (w 0x21b443e87a10079 0x1a404780010096 0x6bc01c8637006a 0x12e1ab8310807b)) (q (w 0xf441d88411042 0x18dc01a80690002 0xb4c09a403d8072 0x1dc422405b8aa6) (w 0x31545e4859f015a 0x20f404583c714be 0x18dc03480b50002 0xe401a849d00b6))) (q (q (w 0x4045801a80c3 0x10dc28a4063835e 0x59402a815f070e 0x45cf83350132) (w 0x127405a80390c6e 0x18dc034806280ab 0xe401a805b00c2 0x2b4321807480ef)) (q (w 0x1a5c34a8c531192 0x26b417c80ac80f3 0xe4c1a6813d061e 0x1e40e282470716) (w 0x1dc414808b0582 0xe7c14b8183166e 0xb3c03081af00aa 0x18dc0348001007a))))) (q (q (q (q (w 0xd601c803500b6 0x2ac44281b5111d 0x21b413880728073 0xf61ab80a71076) (w 0x15613882ab163d 0x15602a81b510a1 0x15443682b3109d 0x401a82ab007a)) (q (w 0x20f40da883e807b 0x3a02dcc7300ab 0x20ec43681af078e 0xd5c02d400f8556) (w 0x3e00985a5001e 0x1dec5118a2b00a9 0x25fc032405b8c42 0x188c3bd872d1446))) (q (q (w 0x136400e800280c3 0x2a640d080c909b6 0x21f444388ad078e 0x6bc15580610f52) (w 0xaf402d85b30b6a 0x21ba00ec00100aa 0xe400e886d036a 0x464383401d8012)) (q (w 0x741ab886d10de 0xb5400780090002 0x3e01a8001007a 0x401a82ab14d5) (w 0x76007802b0026 0xacc629818d109d 0x21b430f87790492 0x401a82ab003a)))) (q (q (q (w 0x3c01580130b4a 0x4e0da8828801f 0x132c00ec20900ad 0x14fc2a181b10222) (w 0x24d437287071306 0xf1c1d6801b0e56 0x21b443787090e1a 0xaac003879d10e2)) (q (w 0x245400e853e800f 0x225c1fd8acb075a 0x10c4395893512a2 0x2b438481b1000a) (w 0x260453489c71532 0x21f442983c705a6 0x4155804b0f52 0xaac5fc80c5037a))) (q (w 0xd5c0098001006a 0x221c55f81168027 0x6f400383570026 0x1e0078001006a) (w 0x20fc41581a510f5 0x6940e688268027 0xaac00780070026 0xdc0350002)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,219),(1,1747438439814627332),(2,16980074677),(3,15101067433),(4,2072817),(5,1842014031989407748),(6,7382720534),(7,15101067417),(8,14295670937),(9,954855490180513874),(10,1805985234970443780),(11,15496976576699790270549),(12,138554572472344),(13,123707943624745),(15,72846045732499259600052261),(17,126035128795224718052622340),(18,15385147557460670873604),(19,25635856415),(20,229262401953845),(21,132506252026009),(22,1245321),(23,1751936541212688388),(24,633897844407917567531686363296),(25,8519557926113799857593408918110232),(26,1843413),(27,5503524917),(29,139102986444987),(31,3320792278522405650501),(32,1376393),(33,23576414872910430543773720),(34,3025549782904987631620),(35,1085498367852109997),(36,15053020588593549762626),(38,871587166030662049543693803612),(39,70730203912477368071716929),(40,92369177952309),(41,11437332642759103127556),(42,116559507341352),(44,7707625162205517257178473199525892),(46,12544470567849095110709),(47,23019012146),(49,92369177878569),(51,9445602263284059644079),(53,1080983771564671060),(54,12886147144),(55,8892402623398916137129),(56,1013428676367425672),(58,1396149972097089561),(64,1085491218207899817),(66,139101174407332),(68,8892389112600034025641),(69,119858042962003),(72,106663500800149),(77,6107504693),(81,10182836931263069331474),(85,138551351017535),(86,1523770),(96,414381199201837081),(101,1153060605781328059),(103,117110136438937),(106,4362510361),(109,22952476754),(112,972894622198439977),(116,8043465022660057382936),(122,8855419056655973613621),(130,138554573062240),(134,16107044888),(135,925769),(137,16107913306),(143,8043735271625733152808),(153,563003285842763808),(159,58337460013423250096332858),(168,1612420623699181652),(169,96717644530288698296041501),(177,68725584339017),(180,1085484621138141337),(181,1396151622773940246),(182,6107439126),(185,9298140903428007370816),(187,1080983764853047349),(194,118761550749717),(197,1080983769416859710),(200,138554573013082),(207,138554572243055),(210,45084876021785),(217,11438062295173808652347),(221,11678310562),(240,792374714829109685930913316909),(241,210021754814560),(242,12819161250),(248,188031522472032),(261,66801121486520940615868564),(274,1024113),(278,671823),(281,22951976985),(284,119852942180437),(292,16913399880),(302,102266661879890),(303,77380587480732194064212121),(304,1135030266031145053),(307,210022828867680),(311,1039985092499605355591759298612),(315,138554572701748),(324,103366643802266),(328,188421),(341,14631469139),(345,5503459381),(356,119859653066815),(358,210022493020323),(363,77379554359467530467483801),(377,131951596904472),(384,532505),(385,138551351246972),(399,7708172375834577044038550976946258),(400,68723839246356),(402,1085473624411127944),(406,132507192090782),(419,16108044399),(443,22951977033),(462,22951829529),(463,106115490029716),(486,9445872508402115551413),(515,208915598417965),(520,132505648242857),(537,15827801855187573358662),(572,102766516501106982958301189),(583,139103993340097),(603,954862084297556020),(701,9445602264933326889115),(733,112161730027669),(806,3449175),(810,3547457),(816,3416427),(820,28454830130),(822,3449141),(824,28253503538),(825,28723265586),(827,3252501),(831,12544632748019657965653),(833,3186971),(858,170428664815654),(860,3449143),(863,3547447),(875,3416411),(876,27985068082),(880,5503524926),(895,3449173),(899,6174711881),(918,3449189),(919,3129409),(922,954869236425367636),(932,9445818464106941358256),(973,115465181766875633651769426),(979,139103322218668),(1119,869299194237984922),(1120,1085498367852232860),(1138,15033172039),(1139,5503410201),(1140,27716632626),(1149,3481959),(1178,3416405),(1183,3514709),(1192,3416445),(1198,22817710085),(1203,869297544769216676),(1204,27649409060),(1216,6936804533557734817865),(1217,5503500341),(1220,1153060607593291957),(1223,24025874505),(1229,3129403),(1240,1711436584052072501),(1242,208915598762076),(1243,22951903305),(1244,22951977030),(1259,24025546793),(1282,22951903257),(1287,2810167),(1295,230905831235613),(1297,3449191),(1306,901193),(1321,1711436585461702748),(1323,3514721),(1335,68725651284027),(1342,68726725247041),(1345,5503500338),(1352,1630365194897940554),(1362,60478642962482),(1371,3129451),(1374,563009333559517249),(1401,117110606307481),(1402,22951804953),(1408,22951976982),(1412,3407931),(1422,188030716117074),(1424,6107414578),(1428,671803),(1448,128657893744736),(1450,131953475838004),(1476,945890769034245209017639723090),(1482,139103993241793),(1565,188033400799314),(1573,25637552314),(1578,5503500347),(1590,25637552320),(1605,120960574726297),(1625,2932815),(1635,72846082585455016682102953),(1651,15704383560)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1473399 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x7641d835700a9 0xd5c03a8a0f01b5 0x6bc00d886d1052 0xd41558007003a) (w 0x1c2003c00f0002 0x104009800f8946 0xd400380010556 0x1cd462a80ac8037)) (q (w 0xaac43d83c70036 0x6e01a80070002 0x6ec66382410e91 0xc940ed817b03ca) (w 0x76167863b04d2 0x260419188e70159 0xb400e82490032 0x415585f70946))) (q (q (w 0x6c01a8007059e 0xf1c62a813e8033 0xaac00c84110492 0xd400382cf0002) (w 0x266c02c40198036 0x1db43bd84ad0956 0x3c003401d8e2e 0x1d402282ae801f)) (q (w 0xb60d780c50582 0x1afc01680631051 0x1c2449a895d0e22 0x6c00082ab01b6) (w 0xd400c8041001e 0x212408f8706805b 0x6c000802d107a 0xda00cc0350032)))) (q (q (q (w 0x6e00080350556 0x304414802b0491 0x6c442883d0992 0x216c0b1884e8037) (w 0x3d200dc0190036 0x21044298081044a 0x401a801b112e 0x2c2200dc019000e)) (q (w 0x20fc39a80ad0052 0x1c01a801b10a2 0xaac028401b8032 0x6f4020800f006a) (w 0x208a014c0010036 0x3c014884f034a 0x6400d81bd0082 0x3e00080350556))) (q (q (w 0xaac01d898904b9 0xd1c31d8001006a 0x1c007848f0012 0x59c16b80308033) (w 0x11fa00dc63b05b6 0x6c074805d013e 0x19a449f88fb02a2 0x21425b82710ce6)) (q (w 0x18642b6821d0432 0x6426187a70676 0x18ec00080350556 0x1c007848f0012) (w 0xd7406580ac800f 0x2b2007c62f069a 0x16940bb40199652 0x2a9400c800516aa))))) (q (q (q (q (w 0x6600780090002 0x18bc5ca80090799 0xa623388528037 0x14fc5488cb3007d) (w 0x119c449810f0ade 0x19840c5834708be 0x1dec3bc872d1446 0x2e5400d83470c52)) (q (w 0x400780190556 0xc4c0a9400f8012 0x146c20084328033 0x64225802f0006) (w 0x16940d8849103c2 0x1ad40b582b700a6 0x1ea443882c9112a 0x119c23584691122))) (q (q (w 0x1dec35c866d0052 0x1e0432a877f14ae 0x31b43bd867118da 0x240078001000e) (w 0x2bcc309825e8033 0x6e25082d51916 0x288c2d2898f00d9 0x14056801b0366)) (q (w 0x643bd80090d72 0x66004800f18da 0x19c200dc9b710f9 0x31b43bd80190556) (w 0x3e0048001001e 0x1dec32689b7109d 0x2b40028b550c3e 0x3c2f6827104f2)))) (q (q (q (w 0x2613b80058012 0x215c2cf83271181 0x2adc30f879b07ba 0x1b5c3bd80ad0956) (w 0x1b84384864d06ba 0x131c004884f136e 0x14003885b10aa 0xf74460400988ce)) (q (w 0x12bc0be820f03ee 0xc8c075857b05ea 0x2b445f806712ce 0x1c241a6835d0dae) (w 0xb3c23389b70dc2 0x1b5c18f400f8c72 0x13200cc4c712a2 0x188c056834d0646))) (q (q (w 0x6439087791336 0x3c4428ce7098e 0xb3c23380050b3e 0x9443d400f8c72) (w 0x22143d0882902d2 0x1de432689b70466 0x14007861f0ef6 0x224067400f88ce)) (q (w 0x21fc1ce81f1105e 0x2441f688c08033 0xbdc1c681210b76 0x11c166834d073e) (w 0x1dec0f186230646 0x167c5a880190c9a 0x6631c82cf000e 0xe740f88169105d)))))) (q (q (q (q (q (w 0x6430f877b0c9a 0x3e003800f10fe 0x12200cca0505e5 0x4241cd842d0016) (w 0x12b425585850b06 0x984529860b0c1e 0x322a005c6d712a2 0x2bcc05984a10416)) (q (w 0xa4408680190016 0x119c0068a051372 0x187c3bd864d0ef2 0x40028007001e) (w 0x187c3bd864d1876 0x432005c00508ce 0xc8c5c4400d8b4a 0x1b5c3bd8c4b04ce))) (q (q (w 0x6600387090c9a 0x67c00c82330019 0x119c004800f0016 0x40c84009800a) (w 0x254400b400b800a 0x6c384864d126a 0x1c44882ab110e 0x140008009112e)) (q (w 0x1bc4eb8840801b 0x28d4386859f11f6 0x5a41e3882d15ea 0x214c005800d10fa) (w 0x2600080070012 0x22c42084a101c1 0x260c51a859f00de 0xf1c00381130012)))) (q (q (q (w 0x221a005c00110fa 0x1c00582610472 0xca005c001000a 0x1c2439087790466) (w 0x2c8436c867106ca 0x1044035400d88ce 0x34c06084a50026 0x9c4006400f88ce)) (q (w 0x7c401187088027 0x10a00bc0130f5a 0x1dec50f802706c6 0x21ec32681330dc2) (w 0x8b400b8889163a 0x9841b7800f08ce 0x2c0008005000e 0x131c006400f8012))) (q (q (w 0x17c24a401784e2 0x2c13880c508ce 0x7c4b440198012 0x121c1d2810511d2) (w 0x1400384c3098e 0x24005846704e2 0x34472401b801e 0x1c1b7801b1506)) (q (w 0x2c233800904e2 0x128400b882e801b 0x1c0078019001a 0x36005800906de) (w 0x2c004809b1109 0x21c2004c005001a 0x5b4439400b8602 0x1dec137400d818a))))) (q (q (q (q (w 0x341808b010c9a 0x2400080c50016 0x3c2006c283000e 0xc1968683025a) (w 0x161c13e83190ac6 0x29bc307804f0ada 0x101c4da8abd1642 0x12b425582f307ba)) (q (w 0x131c3bc89510dae 0x1e3423383570e5e 0x44168827105e 0x1c00480050606) (w 0x131c009884c8007 0x354439400f8602 0x2c006800f10aa 0x1418180010006))) (q (q (w 0x1b62001c0070012 0x4155877904fa 0x28c01084788017 0x1a1c3448677002a) (w 0xdac096800b01e2 0x3ac20182f70512 0xc06984ad0956 0xaac36b877b0dfe)) (q (w 0x98430782fd015a 0x24000877912a2 0x19fa005c007000a 0x2c429888705aa) (w 0x26c417e83170632 0x9845378a7d0c1e 0xc00380050002 0x1de44a8877b0dfe)))) (q (q (q (w 0x44001400b8e5e 0x26c40c28320801b 0xc250800110a6 0xddc4274003801a) (w 0x3400184c71362 0x1de432689510016 0x21b2001c72f0ef6 0x4c00e864d06ee)) (q (w 0x1e74438817308ce 0x1400480010006 0x1dec32681f08007 0x2400188730e5e) (w 0xacc42a400b800e 0x21cc233800b001a 0x1c00080031122 0x1b8444240038012))) (q (w 0xc44b80ab08ce 0x80050012 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h27 h43 h44 h47 h50 h51 h52 h58 h59 h61 h63 h64 h100 h114 h123 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
  have u107 := (R u43 Z2170 43)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have u124 := (R (R u123 (R (R (R Z3050 u91 91) u107 107) u115 115) 123) u127 127)
  have good : Claims4 f s1473399 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3989,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1067 6),(R u6 Z1914 6),(R u124 Z3097 124)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4108 u100 100),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 Z1235 57),(R (R Z2143 u44 44) u58 58),Z3439⟩,⟨(R Z630 u69 69),Z1483,Z2374,Z3712⟩,⟨(R (R Z840 u89 89) u113 113),Z1618,(R u50 Z2766 50),Z3886⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4015,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1105,(R u70 Z1949 70),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z440,Z4160,Z440,Z440⟩,(R u27 Z1330 27),(R u124 Z2265 124),Z3524⟩,⟨(R u70 Z670 70),Z1505,Z2462,Z3759⟩,⟨(R Z896 u114 114),(R u65 Z1673 65),(R u51 Z2807 51),(R Z3915 u100 100)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4039,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u71 Z1155 71),(R u71 Z2003 71),Z3317⟩,⟨(R u27 Z480 27),(R u27 Z1383 27),(R (R Z2328 u105 105) u125 125),Z3589⟩,⟨(R u71 Z723 71),Z1526,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3803⟩,⟨Z953,(R u51 Z1749 51),(R (R Z2858 u115 115) u127 127),Z3942⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4079,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1198,(R u57 Z2070 57),Z3373⟩,⟨Z574,Z1428,Z2354,Z3653⟩,⟨Z777,(R u63 Z1550 63),Z2742,Z3861⟩,⟨(R Z1028 u5 5),Z1864,Z2906,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3993,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u6 Z1076 6),(R u6 Z1921 6),Z3178⟩,⟨⟨(R u1 Z377 1),Z4115,(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1291 u58 58),(R (R Z2166 u105 105) u122 122),Z3446⟩,⟨(R u6 Z641 6),Z1487,Z2379,Z3718⟩,⟨(R u50 Z854 50),Z1634,(R u50 Z2771 50),Z3901⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4020 u100 100),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1124 7),(R u7 Z1965 7),(R u63 (R (R (R Z3237 u47 47) u59 59) u61 61) 63)⟩,⟨Z451,(R u27 Z1339 27),Z2283,Z3563⟩,⟨(R u70 Z677 70),Z1511,Z2471,Z3775⟩,⟨(R u51 Z902 51),Z1704,(R u63 Z2814 63),Z3921⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4046,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1168,Z2016,Z3321⟩,⟨(R u43 (R u27 Z493 27) 43),Z1392,Z2335,Z3598⟩,⟨(R u71 Z730 71),Z1531,(R u51 Z2613 51),Z3826⟩,⟨(R Z976 u52 52),(R u51 (R u43 Z1760 43) 51),(R (R Z2881 u52 52) u64 64),Z3947⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4086,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1207,(R u57 (R u43 Z2078 43) 57),Z3380⟩,⟨Z579,(R Z1453 u61 61),Z2359,Z3660⟩,⟨Z786,Z1563,(R (R Z2751 u113 113) u125 125),Z3874⟩,⟨Z1037,Z1880,Z2910,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3999,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1091 70),Z1926,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u65 Z399 65),Z4132,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1295 u58 58),(R u43 Z2185 43),Z3491⟩,⟨(R u6 Z648 6),Z1492,Z2412,Z3724⟩,⟨(R u50 Z863 50),Z1638,Z2787,Z3905⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4027,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1139 71),(R u7 Z1977 7),Z3304⟩,⟨Z460,(R (R u27 Z1347 27) u59 59),Z2304,Z3569⟩,⟨(R u7 Z691 7),Z1516,Z2482,Z3782⟩,⟨(R u51 (R u27 Z913 27) 51),Z1715,(R u63 Z2821 63),Z3929⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4052,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1181,Z2028,Z3335⟩,⟨(R (R Z526 u91 91) u107 107),Z1415,Z2341,Z3615⟩,⟨Z749,(R u63 Z1538 63),(R (R (R u51 Z2619 51) u52 52) u59 59),Z3830⟩,⟨Z996,Z1803,Z2891,Z3953⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4093,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u57 (R u27 Z1220 27) 57),Z2117,Z3386⟩,⟨(R Z601 u5 5),Z1462,Z2363,Z3672⟩,⟨Z792,Z1589,Z2755,Z3878⟩,⟨Z1045,Z1889,(R u124 (R u123 Z3083 123) 124),Z3979⟩⟩⟩,⟨⟨⟨⟨Z35,Z4007,Z35,Z35⟩,(R u70 Z1099 70),(R u70 Z1941 70),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z424,Z4142,Z424,Z424⟩,(R (R Z1318 u89 89) u122 122),(R (R (R (R u43 Z2195 43) u44 44) u47 47) u59 59),Z3510⟩,⟨(R u70 Z661 70),Z1497,Z2450,Z3746⟩,⟨Z876,(R u1 Z1649 1),(R Z2802 u114 114),Z3911⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4034,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1148 71),(R u71 Z1994 71),(R u124 Z3308 124)⟩,⟨Z469,(R u27 Z1377 27),(R (R Z2323 u105 105) u125 125),Z3575⟩,⟨(R u71 Z714 71),Z1520,Z2486,Z3787⟩,⟨(R (R Z949 u91 91) u115 115),(R Z1744 u114 114),Z2836,Z3935⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4059,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1191,Z2051,Z3352⟩,⟨(R Z550 u44 44),(R u124 Z1419 124),Z2346,Z3623⟩,⟨Z769,(R u63 Z1543 63),(R (R Z2721 u49 49) u61 61),Z3839⟩,⟨Z1002,(R (R Z1824 u44 44) u52 52),Z2898,Z3957⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4100,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u57 (R u27 Z1229 27) 57),(R Z2139 u44 44),Z3417⟩,⟨Z622,(R (R Z1479 u89 89) u125 125),Z2368,Z3696⟩,⟨(R Z814 u49 49),(R Z1610 u64 64),Z2761,Z3882⟩,⟨(R Z1054 u69 69),(R Z1901 u69 69),(R u124 (R u123 Z3087 123) 124),Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3990,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1069 6),(R u6 Z1915 6),(R u124 Z3098 124)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4109 u100 100),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1269,Z2154,Z3441⟩,⟨Z633,Z1484,Z2376,Z3713⟩,⟨Z845,Z1621,Z2767,Z3896⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4016,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1113 7),(R u70 Z1950 70),(R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z442,Z4163,Z442,Z442⟩,(R u27 Z1333 27),(R u124 Z2268 124),Z3545⟩,⟨(R u70 Z673 70),Z1508,Z2465,Z3760⟩,⟨(R Z897 u114 114),(R (R Z1687 u105 105) u113 113),(R u63 Z2808 63),(R Z3916 u100 100)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4040,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u71 Z1156 71),(R u71 Z2004 71),Z3318⟩,⟨(R u43 Z481 43),Z1386,Z2329,Z3591⟩,⟨(R u71 Z726 71),Z1528,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3805⟩,⟨Z962,(R u43 Z1751 43),Z2859,Z3944⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4081,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1200,(R u57 Z2072 57),Z3375⟩,⟨Z575,Z1440,Z2356,Z3654⟩,⟨Z778,(R u63 (R u27 Z1552 27) 63),(R (R Z2747 u113 113) u125 125),Z3866⟩,⟨Z1032,(R Z1874 u5 5),Z2907,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3994,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1077 6),(R u6 Z1923 6),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z379 1),Z4118,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1292 u58 58),(R (R Z2167 u105 105) u122 122),Z3470⟩,⟨(R u6 Z642 6),Z1488,Z2380,Z3719⟩,⟨Z856,Z1635,Z2781,Z3902⟩⟩,⟨⟨⟨Z88,Z4021,Z88,Z88⟩,(R u7 Z1127 7),(R u7 Z1968 7),(R u124 Z3301 124)⟩,⟨Z453,(R (R u27 Z1344 27) u59 59),(R (R Z2297 u47 47) u61 61),Z3564⟩,⟨(R u70 Z679 70),Z1512,Z2472,Z3776⟩,⟨(R u27 Z903 27),(R u50 Z1705 50),(R u63 Z2815 63),Z3922⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4049,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1170,Z2019,Z3323⟩,⟨Z501,Z1412,Z2336,Z3602⟩,⟨(R u71 Z732 71),Z1533,(R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59),Z3827⟩,⟨(R Z977 u52 52),(R u51 (R u43 Z1763 43) 51),(R (R Z2884 u52 52) u64 64),Z3948⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4088,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1210,(R u57 (R u43 Z2080 43) 57),Z3382⟩,⟨Z580,(R Z1454 u61 61),Z2360,Z3661⟩,⟨Z787,(R (R Z1585 u91 91) u127 127),(R (R Z2752 u113 113) u125 125),Z3875⟩,⟨Z1039,Z1883,Z2911,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4000,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1093 70),(R u70 Z1935 70),Z3200⟩,⟨⟨(R u65 Z405 65),Z4135,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1307,(R (R (R (R u43 Z2191 43) u44 44) u47 47) u59 59),Z3495⟩,⟨(R u6 Z650 6),Z1493,(R (R Z2433 u107 107) u127 127),Z3733⟩,⟨Z866,Z1639,Z2788,Z3906⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4028,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1142 71),(R Z1979 u47 47),Z3305⟩,⟨Z463,(R (R u27 Z1348 27) u59 59),Z2306,Z3570⟩,⟨(R u7 Z694 7),Z1517,Z2483,Z3783⟩,⟨(R u51 (R u27 Z916 27) 51),Z1724,(R u63 (R u51 Z2823 51) 63),Z3930⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4054,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1184,Z2034,Z3337⟩,⟨Z527,(R u124 Z1416 124),Z2342,Z3616⟩,⟨Z755,(R u27 Z1539 27),(R u124 Z2691 124),Z3833⟩,⟨Z999,(R (R Z1820 u44 44) u52 52),Z2892,Z3954⟩⟩,⟨⟨⟨Z315,Z4094,Z315,Z315⟩,(R u57 Z1223 57),Z2126,Z3388⟩,⟨(R Z602 u5 5),Z1468,Z2365,Z3686⟩,⟨(R u1 Z795 1),Z1590,(R u50 Z2758 50),Z3879⟩,⟨Z1048,Z1892,(R u124 (R u123 Z3084 123) 124),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4008,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1100 70),(R u70 Z1944 70),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z431,Z4143,Z431,Z431⟩,(R (R Z1319 u89 89) u122 122),(R (R (R u43 Z2196 43) u47 47) u59 59),Z3512⟩,⟨(R u70 Z664 70),Z1499,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3749⟩,⟨Z882,(R u1 Z1653 1),(R Z2804 u114 114),Z3912⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4035,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1150 71),(R u71 Z1999 71),(R u124 Z3309 124)⟩,⟨Z472,(R u27 Z1378 27),(R (R Z2325 u105 105) u125 125),Z3577⟩,⟨(R u71 Z717 71),Z1522,Z2487,Z3789⟩,⟨(R (R Z950 u91 91) u115 115),(R (R Z1745 u100 100) u114 114),(R (R Z2853 u115 115) u127 127),Z3936⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4061,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1193,(R Z2059 u100 100),Z3353⟩,⟨(R Z551 u44 44),(R u124 Z1420 124),Z2348,Z3632⟩,⟨Z771,(R u63 Z1544 63),(R (R Z2722 u49 49) u61 61),Z3840⟩,⟨Z1003,(R (R Z1825 u44 44) u52 52),Z2902,Z3958⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4102 u100 100),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 (R u27 Z1231 27) 57),(R (R Z2140 u44 44) u58 58),Z3432⟩,⟨Z625,(R (R Z1480 u89 89) u125 125),Z2369,Z3707⟩,⟨(R u65 Z821 65),(R Z1611 u64 64),Z2762,Z3883⟩,⟨(R Z1056 u69 69),Z1905,(R u124 (R u123 Z3088 123) 124),Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3991 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u6 Z1071 6),(R u6 Z1918 6),(R u124 (R Z3104 u122 122) 124)⟩,⟨⟨(R u1 Z373 1),(R Z4111 u100 100),(R u1 Z373 1),(R u1 Z373 1)⟩,Z1274,Z2161,Z3443⟩,⟨(R u6 Z635 6),Z1485,Z2377,Z3715⟩,⟨Z847,Z1624,Z2768,Z3897⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4018,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1116 7),(R u70 Z1951 70),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩,⟨Z443,(R u27 Z1334 27),(R (R Z2271 u100 100) u107 107),Z3546⟩,⟨(R u70 Z674 70),Z1509,Z2466,Z3762⟩,⟨Z898,Z1693,(R u63 (R u51 Z2811 51) 63),Z3917⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4043,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1158,Z2005,Z3319⟩,⟨(R u43 (R u27 Z484 27) 43),Z1387,Z2330,Z3593⟩,⟨(R u71 Z727 71),Z1529,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3806⟩,⟨(R Z973 u52 52),(R u51 Z1752 51),Z2875,Z3945⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4082,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1202,(R u57 Z2074 57),Z3376⟩,⟨Z577,(R Z1450 u61 61),Z2357,Z3656⟩,⟨Z781,(R u63 (R u27 Z1553 27) 63),(R (R Z2748 u113 113) u125 125),Z3868⟩,⟨Z1034,(R Z1875 u5 5),Z2908,Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3997,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1086 70),(R u6 Z1924 6),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z386 1),Z4119,(R u1 Z386 1),(R u1 Z386 1)⟩,(R Z1293 u58 58),(R (R Z2168 u105 105) u122 122),Z3472⟩,⟨(R u6 Z644 6),Z1490,Z2381,Z3721⟩,⟨(R u50 Z858 50),Z1636,Z2782,Z3903⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4023,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1129 7),(R u7 Z1971 7),(R u124 Z3302 124)⟩,⟨Z457,(R (R u27 Z1345 27) u59 59),(R (R Z2299 u47 47) u61 61),Z3566⟩,⟨Z686,Z1513,Z2476,Z3778⟩,⟨(R u51 Z905 51),(R u50 Z1707 50),(R u63 (R u51 Z2817 51) 63),Z3923⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4050,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1174,Z2022,Z3331⟩,⟨(R (R Z524 u91 91) u107 107),Z1413,Z2337,Z3613⟩,⟨Z735,Z1534,(R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59),Z3828⟩,⟨Z987,(R (R (R Z1796 u100 100) u107 107) u115 115),(R (R Z2885 u52 52) u64 64),Z3951⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4090 u100 100),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1212,(R u57 Z2081 57),Z3384⟩,⟨Z590,Z1456,Z2361,Z3665⟩,⟨Z789,(R (R Z1586 u91 91) u127 127),Z2753,Z3876⟩,⟨Z1041,Z1884,(R u57 Z2928 57),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4005,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1095 70),(R u70 Z1938 70),Z3204⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4136,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1312,(R (R (R (R u43 Z2193 43) u44 44) u47 47) u59 59),Z3508⟩,⟨(R u6 Z651 6),Z1494,(R (R Z2434 u107 107) u127 127),Z3735⟩,⟨Z872,Z1640,Z2793,Z3907⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4030,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1144 71),(R u71 Z1988 71),Z3306⟩,⟨Z466,Z1375,Z2311,Z3572⟩,⟨(R u7 Z697 7),Z1518,Z2484,Z3784⟩,⟨Z925,(R (R Z1742 u100 100) u114 114),(R u63 (R u51 Z2824 51) 63),Z3931⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4055,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1186,Z2035,Z3339⟩,⟨Z528,(R u124 Z1417 124),Z2343,Z3619⟩,⟨Z758,(R u27 Z1540 27),(R (R (R Z2696 u100 100) u114 114) u115 115),Z3835⟩,⟨Z1000,(R Z1821 u44 44),Z2896,(R Z3955 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4097,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u57 Z1225 57),Z2135,Z3412⟩,⟨Z610,(R (R Z1476 u89 89) u125 125),Z2366,Z3689⟩,⟨(R u1 Z798 1),Z1595,(R u50 Z2759 50),Z3880⟩,⟨(R Z1051 u69 69),Z1895,(R u124 (R u123 Z3085 123) 124),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4011,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1102 70),(R u70 Z1946 70),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z433,Z4145,Z433,Z433⟩,(R (R Z1320 u89 89) u122 122),(R u124 Z2261 124),Z3515⟩,⟨(R u70 Z667 70),Z1500,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3756⟩,⟨(R Z894 u114 114),(R Z1661 u49 49),(R Z2805 u114 114),Z3913⟩⟩,⟨⟨⟨Z161,(R Z4036 u100 100),Z161,Z161⟩,(R u71 Z1152 71),(R u71 Z2000 71),Z3310⟩,⟨Z474,(R u27 Z1380 27),(R Z2326 u125 125),Z3578⟩,⟨(R u71 Z720 71),Z1523,(R u50 Z2560 50),Z3791⟩,⟨Z951,Z1746,(R (R Z2854 u115 115) u127 127),Z3940⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4077,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1194,(R Z2060 u100 100),Z3359⟩,⟨(R Z552 u44 44),(R u124 Z1421 124),Z2351,Z3635⟩,⟨Z772,(R u63 (R u27 Z1547 27) 63),Z2729,Z3841⟩,⟨Z1004,Z1852,Z2903,Z3961⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4104 u100 100),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 (R u27 Z1232 27) 57),(R (R Z2141 u44 44) u58 58),Z3434⟩,⟨(R Z627 u69 69),Z1481,Z2371,Z3708⟩,⟨(R u65 Z824 65),(R Z1612 u64 64),(R u50 Z2764 50),Z3884⟩,⟨Z1057,(R u6 Z1909 6),(R u124 Z3095 124),Z3987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z3992 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u6 Z1074 6),(R u6 Z1920 6),Z3158⟩,⟨⟨(R u1 Z376 1),Z4114,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1275,(R (R Z2164 u105 105) u122 122),Z3445⟩,⟨(R u6 Z638 6),Z1486,Z2378,Z3716⟩,⟨(R u50 Z849 50),Z1627,(R u50 Z2770 50),Z3900⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4019,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1120 7),Z1952,(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64)⟩,⟨Z450,(R u27 Z1336 27),Z2276,Z3548⟩,⟨(R u70 Z676 70),Z1510,Z2470,Z3763⟩,⟨(R u27 Z900 27),(R u50 Z1701 50),(R u51 Z2812 51),Z3918⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4044,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1163,Z2011,Z3320⟩,⟨(R u43 (R u27 Z490 27) 43),Z1389,Z2332,Z3596⟩,⟨(R u71 Z729 71),Z1530,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3823⟩,⟨(R Z975 u52 52),(R u51 (R u43 Z1754 43) 51),(R (R Z2880 u52 52) u64 64),Z3946⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4085,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1204,(R u57 (R u43 Z2076 43) 57),Z3378⟩,⟨Z578,(R Z1451 u61 61),Z2358,Z3658⟩,⟨Z784,Z1562,(R Z2750 u125 125),Z3873⟩,⟨Z1035,(R Z1876 u5 5),Z2909,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3998,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1089 70),(R u6 Z1925 6),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z396 65),Z4121,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1294 u58 58),(R Z2169 u122 122),Z3486⟩,⟨(R u6 Z647 6),Z1491,Z2410,Z3722⟩,⟨(R u50 Z860 50),Z1637,Z2783,Z3904⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4024,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1130 7),(R u7 Z1974 7),(R u124 Z3303 124)⟩,⟨Z459,(R (R u27 Z1346 27) u59 59),(R (R Z2302 u47 47) u61 61),Z3568⟩,⟨(R u7 Z688 7),Z1514,Z2479,Z3780⟩,⟨(R u51 (R u27 Z907 27) 51),(R u50 Z1710 50),(R u63 Z2820 63),Z3924⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4051 u100 100),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1178,Z2025,Z3333⟩,⟨(R (R Z525 u91 91) u107 107),(R u124 Z1414 124),Z2340,Z3614⟩,⟨Z739,(R u27 Z1535 27),(R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59),Z3829⟩,⟨Z989,(R (R (R Z1797 u100 100) u107 107) u115 115),Z2886,Z3952⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4091,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1213,(R u57 Z2083 57),Z3385⟩,⟨Z599,Z1457,Z2362,Z3670⟩,⟨Z791,Z1587,(R u50 Z2754 50),Z3877⟩,⟨Z1043,Z1886,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61),Z3976⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4006,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1097 70),(R u70 Z1940 70),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z421,Z4138,Z421,Z421⟩,(R (R Z1317 u89 89) u122 122),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3509⟩,⟨(R u6 Z653 6),Z1496,Z2435,Z3737⟩,⟨Z873,(R u1 Z1647 1),Z2794,Z3908⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4032,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1146 71),(R u71 Z1993 71),(R u124 Z3307 124)⟩,⟨Z468,(R u27 Z1376 27),Z2317,Z3574⟩,⟨(R u7 Z703 7),Z1519,Z2485,Z3786⟩,⟨(R (R Z948 u91 91) u115 115),(R (R Z1743 u100 100) u114 114),Z2835,Z3932⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4058,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1187,Z2045,Z3341⟩,⟨(R Z549 u44 44),Z1418,Z2345,Z3620⟩,⟨Z760,(R u63 (R u27 Z1541 27) 63),Z2700,Z3837⟩,⟨Z1001,(R (R Z1823 u44 44) u52 52),Z2897,(R Z3956 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4098,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u57 Z1226 57),(R (R Z2138 u44 44) u58 58),Z3415⟩,⟨Z616,(R (R Z1477 u89 89) u125 125),Z2367,Z3690⟩,⟨(R u1 Z804 1),(R Z1609 u64 64),(R u50 Z2760 50),Z3881⟩,⟨(R Z1053 u69 69),(R Z1900 u69 69),(R u124 (R u123 Z3086 123) 124),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4012,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1103 70),(R u70 Z1947 70),(R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z437,Z4158,Z437,Z437⟩,(R Z1321 u122 122),Z2262,Z3517⟩,⟨(R u70 Z668 70),Z1502,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3758⟩,⟨(R Z895 u114 114),(R u65 Z1670 65),Z2806,Z3914⟩⟩,⟨⟨⟨Z163,Z4037,Z163,Z163⟩,(R u71 Z1153 71),(R u71 Z2002 71),(R Z3314 u127 127)⟩,⟨(R u27 Z477 27),(R u27 Z1381 27),(R (R Z2327 u105 105) u125 125),Z3579⟩,⟨(R u71 Z721 71),Z1525,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3792⟩,⟨Z952,(R u43 Z1748 43),(R (R Z2857 u115 115) u127 127),Z3941⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4078 u100 100),(R u71 Z301 71),(R u71 Z301 71)⟩,Z1196,(R u57 (R u43 Z2067 43) 57),Z3372⟩,⟨Z566,(R Z1422 u91 91),Z2353,Z3652⟩,⟨Z775,(R u63 Z1549 63),Z2736,Z3854⟩,⟨(R Z1027 u5 5),Z1853,Z2904,Z3962⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4105 u100 100),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 Z1234 57),(R Z2142 u58 58),Z3437⟩,⟨(R Z628 u69 69),Z1482,Z2372,Z3710⟩,⟨(R u65 Z830 65),(R Z1613 u64 64),(R u50 Z2765 50),Z3885⟩,⟨(R u6 Z1063 6),(R u6 Z1912 6),(R u124 Z3096 124),Z3988⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
