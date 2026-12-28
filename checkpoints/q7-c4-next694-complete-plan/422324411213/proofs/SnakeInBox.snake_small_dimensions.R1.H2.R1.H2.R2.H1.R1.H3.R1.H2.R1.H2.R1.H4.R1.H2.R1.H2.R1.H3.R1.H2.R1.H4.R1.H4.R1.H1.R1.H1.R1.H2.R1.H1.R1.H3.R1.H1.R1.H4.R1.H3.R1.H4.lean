import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s2475392 : Store4 := (node (node (node (node (node (lf 548871) (lf 16174817457) (lf 1744981) (lf 3227943)) (node (lf 46732801187861) (lf 136902151184567) (lf 778321) (lf 17046741118)) (node (lf 2214846493) (lf 140200686117051) (lf 7315742797) (lf 128655075131446)) (node (lf 128104984289445) (lf 114912455614601) (lf 17249018089) (lf 128104984289445))) (node (node (lf 1351813) (lf 33538661834789) (lf 696345) (lf 3162439)) (node (lf 100065759912082) (lf 34638576115739) (lf 1892455) (lf 13422362641)) (node (lf 2886000675) (lf 141300197744825) (lf 62129856897103) (lf 126456722931776)) (node (lf 12550774955) (lf 12175328513094859710530) (lf 140754602934462) (lf 12550774955))) (node (node (lf 1679493) (lf 104465954168998) (lf 122610379350171) (lf 3277145)) (node (lf 10404368998033204142098) (lf 33539064504349) (lf 136904835915977) (lf 131951596797976)) (node (lf 95119098552483) (lf 13356277955) (lf 17114718443) (lf 136353669906516)) (node (lf 4094009381) (lf 14832738507) (lf 3260675) (lf 4094009381))) (node (node (lf 3422724115) (lf 35737953542169) (lf 761885) (lf 12483338298)) (node (lf 14832345243) (lf 864795044384964764) (lf 495455339820105770) (lf 102266661453876)) (node (lf 100616656707747) (lf 117111747322053) (lf 141303419314353) (lf 139654620758136)) (node (lf 1564839) (lf 7449862223) (lf 3326223) (lf 1564839)))) (node (node (node (lf 1335429) (lf 1080969475564863656) (lf 414377900465750036) (lf 3260715)) (node (lf 99516339658901) (lf 106115288703145) (lf 843875) (lf 12214255623)) (node (lf 4362346525) (lf 12819325111) (lf 893005) (lf 105565599039546)) (node (lf 8560118009301034123428) (lf 1044949476249747652) (lf 140754200363192) (lf 8560118009301034123428))) (node (node (lf 319495) (lf 270246767524872212) (lf 991305) (lf 3162443)) (node (lf 720660063086346376) (lf 270248416591036442) (lf 60480052314150) (lf 16643981329)) (node (lf 11476967587) (lf 141300197630113) (lf 69826438324303) (lf 139650862661696)) (node (lf 129205167038635) (lf 129207314768067) (lf 141304358969537) (lf 129205167038635))) (node (node (lf 112161730035844) (lf 104465886920854) (lf 122060556427418) (lf 3309935)) (node (lf 102265051635858) (lf 35738221977629) (lf 136905372803241) (lf 100066832859176)) (node (lf 774711505958748292) (lf 1613893) (lf 62129856716849) (lf 131956025983066)) (node (lf 12685025453) (lf 15906513101) (lf 3211529) (lf 12685025453))) (node (node (lf 3025491222364862709779) (lf 66524279119897) (lf 121510666338460) (lf 13422862408)) (node (lf 12684861589) (lf 69823350956091) (lf 130857723322570) (lf 119858847760436)) (node (lf 127005875314855) (lf 954875284611965060) (lf 9445818464106941382832) (lf 127005875314855)) (node (lf 1450033) (lf 7583965257) (lf 3277077) (lf 1450033)))) (node (node (node (lf 1597603) (lf 3557187603) (lf 120960574849172) (lf 3244337)) (node (lf 7822230220957683957892) (lf 136901614280857) (lf 7181492323) (lf 16107044871)) (node (lf 10805805208) (lf 1581121) (lf 131957302051020) (lf 126456320278586)) (node (lf 8560118009301034107016) (lf 1044949476249747592) (lf 8523726910) (lf 8560118009301034107016))) (node (node (lf 92369178402948) (lf 1499191) (lf 1549304248150851608) (lf 3178833)) (node (lf 828750302635262088) (lf 104466222637210) (lf 130857454854342) (lf 100065759117336)) (node (lf 29139809902627) (lf 9445602264933327044768) (lf 132507192090855) (lf 128656283091016)) (node (lf 129205167022243) (lf 128657491845314) (lf 141304291852480) (lf 129205167022243))) (node (node (lf 1216014782356914182) (lf 31339772813337) (lf 6241869909) (lf 10200743941)) (node (lf 1946378261) (lf 106115557187765) (lf 1117024664621465768) (lf 116559507521576)) (node (lf 1368103) (lf 5704818755) (lf 62129789599792) (lf 131956831289446)) (node (lf 8707709976289488486564) (lf 8707854109071898132676) (lf 3244301) (lf 8707709976289488486564))) (node (node (lf 84672462880915) (lf 66524279021593) (lf 6376087631) (lf 15435874309)) (node (lf 2214846487) (lf 34638576148511) (lf 130857655943338) (lf 136351522422836)) (node (lf 15503646887) (lf 15503794375) (lf 679987) (lf 15503646887)) (node (lf 62126769446953) (lf 16107839692) (lf 3244315) (lf 62126769446953)))) (node (node (node (lf 303109) (lf 3959840803) (lf 1622166) (lf 3277119)) (node (lf 10256524826167014998022) (lf 136901614182553) (lf 7248560164) (lf 11274616849)) (node (lf 2617548835) (lf 292768064666468384) (lf 62129856929895) (lf 139650460008506)) (node (lf 58827831861283) (lf 58829979623499) (lf 141304358887615) (lf 58827831861283))) (node (node (lf 630829) (lf 252231819058266134) (lf 423388948615217178) (lf 3277139)) (node (lf 50031738724379) (lf 1548349) (lf 130857387475110) (lf 116558433779736)) (node (lf 3020234789) (lf 5570601027) (lf 16175194343) (lf 119860995244116)) (node (lf 3020251173) (lf 7315497029) (lf 3187075) (lf 3020251173))) (node (node (lf 663569) (lf 66524816023607) (lf 51133398294605) (lf 12080021509)) (node (lf 3394471143134332141588) (lf 103916399665309) (lf 61030076801099) (lf 131952670539816)) (node (lf 10846928731713944436742) (lf 97926090784102505085681668) (lf 141303419363505) (lf 136355146301546)) (node (lf 1958065) (lf 7449747535) (lf 3211535) (lf 1958065))) (node (node (lf 46731190509587) (lf 101717107974297) (lf 8523603999) (lf 16107217008)) (node (lf 6375596059) (lf 11732417495893935570974) (lf 62129722712109) (lf 109963377180726)) (node (lf 252227970163589156) (lf 4899528773) (lf 1745077) (lf 252227970163589156)) (node (lf 12953460909) (lf 5704933395) (lf 3293473) (lf 12953460909))))) (node (node (node (node (lf 548899) (lf 106114751766697) (lf 5704933397) (lf 3162411)) (node (lf 83418980732527781374738436) (lf 101717107875993) (lf 778273) (lf 10200743943)) (node (lf 4362346527) (lf 12953575607) (lf 925805) (lf 131953610063926)) (node (lf 101716168319113) (lf 128106595147913) (lf 17249018041) (lf 101716168319113))) (node (node (lf 1613957) (lf 270246767524986916) (lf 8120868937) (lf 3211591)) (node (lf 1253401) (lf 279256166205636650) (lf 60480052543558) (lf 14227767313)) (node (lf 6644129827) (lf 141300197744801) (lf 69826572574799) (lf 128655746220096)) (node (lf 15772000427) (lf 120410282221763) (lf 1153061708313116862) (lf 15772000427))) (node (node (lf 1417373) (lf 104465954168982) (lf 121510733373595) (lf 3318163)) (node (lf 120407060603027) (lf 4094124085) (lf 136904835915945) (lf 136349643374616)) (node (lf 99517145063587) (lf 13624713411) (lf 17114718439) (lf 139652204838996)) (node (lf 11611234469) (lf 15906480331) (lf 3293443) (lf 11611234469))) (node (node (lf 5570207763) (lf 66524816023605) (lf 121510733455565) (lf 12885426181)) (node (lf 10805813397) (lf 1564735) (lf 486447590205374506) (lf 105565196386356)) (node (lf 127004935774371) (lf 918844288368394372) (lf 9445818464107210014896) (lf 127004935774371)) (node (lf 1958055) (lf 1712209) (lf 3178773) (lf 1958055)))) (node (node (node (lf 1597573) (lf 3691421747) (lf 14832804037) (lf 3309867)) (node (lf 117108525703317) (lf 106115288703129) (lf 876643) (lf 13422362631)) (node (lf 4362346521) (lf 140200551866551) (lf 892973) (lf 109963645616186)) (node (lf 8560081976655523119240) (lf 936859236700815496) (lf 2089087) (lf 8560081976655523119240))) (node (node (lf 581639) (lf 12685090997) (lf 598041) (lf 3195211)) (node (lf 828750302635278484) (lf 103916399583387) (lf 495452590436827174) (lf 17046683665)) (node (lf 11476983971) (lf 7121298999747529801888) (lf 69826438291535) (lf 116561655005256)) (node (lf 12550758563) (lf 119860459299010) (lf 141304358904001) (lf 12550758563))) (node (node (lf 647185) (lf 1515577) (lf 999920078253801626) (lf 3252619)) (node (lf 119857237680274) (lf 4362575925) (lf 132506789159081) (lf 102265856147496)) (node (lf 810740302977712260) (lf 42336097181763) (lf 62129789829200) (lf 136354072559706)) (node (lf 12684992677) (lf 14832738501) (lf 3227913) (lf 12684992677))) (node (node (lf 10134659219) (lf 35737953443865) (lf 121510666272924) (lf 14227767301)) (node (lf 14832345237) (lf 35738356211743) (lf 130857723322538) (lf 126455917625396)) (node (lf 12282290339) (lf 1630279) (lf 9445818463007429755056) (lf 12282290339)) (node (lf 35737416605737) (lf 101553901283135817486237712) (lf 3211543) (lf 35737416605737)))) (node (node (node (lf 106663500726404) (lf 3959873587) (lf 14966907031) (lf 3309873)) (node (lf 7822230220957885309060) (lf 106115288604825) (lf 7181459523) (lf 16643981319)) (node (lf 12886220956) (lf 35738356162593) (lf 131957302050988) (lf 128655343566906)) (node (lf 1400875) (lf 1044949476249731208) (lf 8523595838) (lf 1400875))) (node (node (lf 109961364447364) (lf 34638441930791) (lf 1794139) (lf 3211601)) (node (lf 1269787) (lf 855787295844155546) (lf 130857454854310) (lf 102264782405656)) (node (lf 2751766563) (lf 9445602263833815416992) (lf 140203907735787) (lf 131954818023496)) (node (lf 1053944578930204834) (lf 5436448843) (lf 141304291786944) (lf 1053944578930204834))) (node (node (lf 139273) (lf 66524279136309) (lf 6241869901) (lf 10201636888)) (node (lf 6241361947) (lf 106115557187757) (lf 1117020816129196200) (lf 119858042454056)) (node (lf 56627600613411) (lf 5167980613) (lf 62129655382064) (lf 136354877866086)) (node (lf 1450155) (lf 5436465227) (lf 3293453) (lf 1450155))) (node (node (lf 1220629) (lf 94300641436780481776779288) (lf 8523604059) (lf 15436128358)) (node (lf 4228128799) (lf 69823216705591) (lf 1941613) (lf 139650057355316)) (node (lf 1384489) (lf 15503777987) (lf 6577340466) (lf 1384489)) (node (lf 11215908654132547092496) (lf 16107839688) (lf 3277083) (lf 11215908654132547092496)))) (node (node (node (lf 565253) (lf 3959840787) (lf 14899789974) (lf 3350935)) (node (lf 10268893331) (lf 9150449853405433594024) (lf 6577225764) (lf 12080021521)) (node (lf 2885984291) (lf 292768064398032928) (lf 69826572574827) (lf 109964048269376)) (node (lf 1342104577746755618) (lf 58829979639883) (lf 141304358756543) (lf 1342104577746755618))) (node (node (lf 9887797121271134814212) (lf 279253966913847318) (lf 414381199000682522) (lf 3342675)) (node (lf 50031738740763) (lf 35738222026805) (lf 136905372803303) (lf 119856968712216)) (node (lf 3557105701) (lf 5033746499) (lf 17114734831) (lf 126458065109076)) (node (lf 3288703013) (lf 3984911095072614334532) (lf 3195139) (lf 3288703013))) (node (node (lf 1204243) (lf 66524279136297) (lf 6241869909) (lf 12080685108)) (node (lf 10805813403) (lf 106115557138605) (lf 61030076801067) (lf 136350717116456)) (node (lf 10847144904496058220550) (lf 112713432342723) (lf 141303419347177) (lf 139653681234026)) (node (lf 1400999) (lf 6375989323) (lf 3244303) (lf 1400999))) (node (node (lf 46732801122323) (lf 136901614297269) (lf 69825364451359) (lf 16643981317)) (node (lf 6375596055) (lf 11732696719620923932702) (lf 893035) (lf 116560447045686)) (node (lf 216195324652584968) (lf 5436416069) (lf 16644735156) (lf 216195324652584968)) (node (lf 16174686381) (lf 6107586627) (lf 3178789) (lf 16174686381))))) (node (node (node (node (lf 9518817198302440767492) (lf 132504104607917) (lf 46734814781461) (lf 3195179)) (node (lf 99516071190675) (lf 136901614297257) (lf 6376005665) (lf 11274616839)) (node (lf 35736342732825) (lf 140200686117047) (lf 7584194637) (lf 136351656640566)) (node (lf 128105521160357) (lf 128107132035269) (lf 16712016057) (lf 128105521160357))) (node (node (lf 73735) (lf 270246767524986900) (lf 5704851481) (lf 3227975)) (node (lf 88520954929301) (lf 279256166205636634) (lf 60480052543526) (lf 14630469649)) (node (lf 3615787041520735256611) (lf 141300197728441) (lf 69826438324327) (lf 131954281152576)) (node (lf 102815948431523) (lf 129206375243971) (lf 140203706269886) (lf 102815948431523))) (node (node (lf 1679517) (lf 101167352037526) (lf 122610245001371) (lf 3162479)) (node (lf 120409073885339) (lf 4094124061) (lf 128108608430249) (lf 139648178307096)) (node (lf 99517413531813) (lf 13624729795) (lf 1144046262788374758) (lf 126458467762266)) (node (lf 12684992683) (lf 14027432133) (lf 3326211) (lf 12684992683))) (node (node (lf 5570224147) (lf 31339638497305) (lf 121510733455517) (lf 12885991488)) (node (lf 12684894365) (lf 35738356244535) (lf 131407546245323) (lf 109963242962996)) (node (lf 12282306727) (lf 954873085387358340) (lf 8892402629997261095088) (lf 12282306727)) (node (lf 1958079) (lf 7583965263) (lf 3195157) (lf 1958079)))) (node (node (node (lf 1335443) (lf 3959857203) (lf 121510330671253) (lf 3178801)) (node (lf 117110136316053) (lf 136902151184565) (lf 811075) (lf 14227767303)) (node (lf 87045020344130017658339344) (lf 17114325179) (lf 132507057873101) (lf 116560715481146)) (node (lf 8560118005452542083208) (lf 8560226109437932765320) (lf 69826438225983) (lf 8560118005452542083208))) (node (node (lf 79791760533807327459983364) (lf 12685058213) (lf 991257) (lf 3293515)) (node (lf 828746454143238280) (lf 105015911211163) (lf 131407277777095) (lf 92369177608216)) (node (lf 93469629776035) (lf 9445602264933595545776) (lf 13503521126143666995278) (lf 119860189937736)) (node (lf 15771984035) (lf 128656552321218) (lf 141303956250817) (lf 15771984035))) (node (node (lf 647175) (lf 35737953558581) (lf 120960977551514) (lf 3187075)) (node (lf 1286173) (lf 4094074925) (lf 136904835670185) (lf 105564391079976)) (node (lf 810742502000967812) (lf 4899512387) (lf 62129789829168) (lf 139652607492186)) (node (lf 15906218149) (lf 15906480325) (lf 3178765) (lf 15906218149))) (node (node (lf 10403094675) (lf 66524816023593) (lf 121510263619740) (lf 14228168788)) (node (lf 14832607389) (lf 69823350956087) (lf 1071986469458493610) (lf 128654940913716)) (node (lf 15503515811) (lf 12027628456416746422278) (lf 811091) (lf 15503515811)) (node (lf 62125695672361) (lf 132505178579145) (lf 3227927) (lf 62125695672361)))) (node (node (node (lf 73733) (lf 3691405347) (lf 1818822) (lf 3178809)) (node (lf 1237015) (lf 136902151184553) (lf 6644342821) (lf 17046683655)) (node (lf 12886220952) (lf 292768064666533936) (lf 131957301805228) (lf 131953878499386)) (node (lf 32438613270563) (lf 1663051) (lf 69826371108926) (lf 32438613270563))) (node (node (lf 109962438189188) (lf 279253966913945638) (lf 423388948615282762) (lf 3342673)) (node (lf 32437673631771) (lf 103366643761306) (lf 127558852591782) (lf 105563317338136)) (node (lf 3557072931) (lf 4765294659) (lf 16175194347) (lf 136352864600136)) (node (lf 1417261) (lf 5167996997) (lf 141303889133760) (lf 1417261))) (node (node (lf 270353) (lf 35737953558569) (lf 761947) (lf 11274616837)) (node (lf 2214830101) (lf 106115557187741) (lf 1117024664621220008) (lf 126455112319016)) (node (lf 56628540153895) (lf 5704851525) (lf 141303419363561) (lf 139653412798566)) (node (lf 1450151) (lf 5436465223) (lf 3326221) (lf 1450151))) (node (node (lf 29138736029715) (lf 106115288719541) (lf 6376087583) (lf 15704563818)) (node (lf 6375612447) (lf 69823216705567) (lf 7584194667) (lf 102266795671606)) (node (lf 26940786663461) (lf 126457260597442) (lf 2040021) (lf 26940786663461)) (node (lf 11216124826914660876304) (lf 6107603027) (lf 3211553) (lf 11216124826914660876304)))) (node (node (node (lf 1122437) (lf 1482805) (lf 696393) (lf 3178821)) (node (lf 12282175639) (lf 9150449853405299277976) (lf 59380205125668) (lf 12214255633)) (node (lf 3422855203) (lf 292766964886405152) (lf 62129856929871) (lf 116561118134336)) (node (lf 1342130966025822242) (lf 58829979607107) (lf 140754603065566) (lf 1342130966025822242))) (node (node (lf 1286277) (lf 279253416822489110) (lf 423388398255423514) (lf 3178841)) (node (lf 50031738707987) (lf 4362575931) (lf 132506789404873) (lf 126454038577176)) (node (lf 3557138469) (lf 5570617411) (lf 140203773485287) (lf 128657088397396)) (node (lf 4094042157) (lf 14027432139) (lf 3219847) (lf 4094042157))) (node (node (lf 1543675923) (lf 66524279136281) (lf 761941) (lf 12214255621)) (node (lf 10537361557) (lf 106115557138589) (lf 61030076604459) (lf 139649252048936)) (node (lf 10847144912192639614982) (lf 117111478853827) (lf 132507057856689) (lf 136355548954736)) (node (lf 1564843) (lf 7449731147) (lf 3260687) (lf 1564843))) (node (node (lf 29139004497941) (lf 106115288719529) (lf 17114587355) (lf 16644087928)) (node (lf 6375858207) (lf 106115691405495) (lf 7315742797) (lf 119858981978166)) (node (lf 252227970163572744) (lf 128106595147973) (lf 2039929) (lf 252227970163572744)) (node (lf 12953460905) (lf 6107586579) (lf 3326245) (lf 12953460905))))) (node (node (node (node (lf 1204357) (lf 132504104607913) (lf 5704818709) (lf 3244331)) (node (lf 117108257235091) (lf 136901614297241) (lf 51683221176352) (lf 12080021511)) (node (lf 2214830105) (lf 17114341567) (lf 7584194605) (lf 139650191573046)) (node (lf 6789194545579406164104) (lf 128106595131529) (lf 141303956185273) (lf 6789194545579406164104))) (node (node (lf 188423) (lf 270245118056103956) (lf 8120868889) (lf 3342663)) (node (lf 101715094462613) (lf 279256166205571098) (lf 56631426072614) (lf 16107044881)) (node (lf 11208532131) (lf 141300197728417) (lf 61030076833871) (lf 136352327729216)) (node (lf 129204227498147) (lf 129207314784459) (lf 141304358969585) (lf 129204227498147))) (node (node (lf 1679533) (lf 855785096552431766) (lf 122060556427466) (lf 3285391)) (node (lf 120409073868947) (lf 35738221977645) (lf 136905372803273) (lf 98967321215016)) (node (lf 6641602578041397330052) (lf 111063963566275) (lf 1974385) (lf 128657491050586)) (node (lf 15906218155) (lf 14832771277) (lf 3350935) (lf 15906218155))) (node (node (lf 5570256915) (lf 66524279119913) (lf 121510666338508) (lf 13422362629)) (node (lf 14832378013) (lf 35738356244511) (lf 130307900137643) (lf 116560312827956)) (node (lf 15503532199) (lf 954875284410613892) (lf 9445818464107209818288) (lf 15503532199)) (node (lf 1071961176731369638) (lf 7583965261) (lf 3227925) (lf 1071961176731369638)))) (node (node (node (lf 1597587) (lf 3557187619) (lf 14295802005) (lf 3211569)) (node (lf 6641530511650192507012) (lf 136901614280873) (lf 811043) (lf 15435874311)) (node (lf 106113677893785) (lf 17114325175) (lf 132507057873069) (lf 119859250413626)) (node (lf 8560118009301034123400) (lf 1044945627757707400) (lf 8523726942) (lf 8560118009301034123400))) (node (node (lf 110512261243017) (lf 846777897163456660) (lf 8120770585) (lf 3342667)) (node (lf 828750302635278472) (lf 104466222637226) (lf 128108608413863) (lf 98966247473176)) (node (lf 1351717) (lf 9445602264933595545760) (lf 13503584176538450182222) (lf 126457259802696)) (node (lf 15772115115) (lf 128657491853515) (lf 141304291852528) (lf 15772115115))) (node (node (lf 647199) (lf 31339772813353) (lf 122060489179290) (lf 3219847)) (node (lf 2214830107) (lf 4094074909) (lf 1117024664621465800) (lf 109962437656616)) (node (lf 810742502202318980) (lf 5167947843) (lf 508967238280806448) (lf 128658296356966)) (node (lf 15906349229) (lf 15906611405) (lf 3195149) (lf 15906349229))) (node (node (lf 10403111059) (lf 66524816023577) (lf 1826911) (lf 14630821978)) (node (lf 2214846491) (lf 69823350956063) (lf 129758144315562) (lf 131953475846196)) (node (lf 127005875298467) (lf 13490512067) (lf 811059) (lf 127005875298467)) (node (lf 62126769446957) (lf 14027423944) (lf 3195163) (lf 62126769446957)))) (node (node (node (lf 172037) (lf 3691405331) (lf 1818774) (lf 3162431)) (node (lf 30238650327059) (lf 136902151184537) (lf 7248560196) (lf 10200743953)) (node (lf 1335331) (lf 292768064666533920) (lf 1957999) (lf 136351925076026)) (node (lf 58827831877675) (lf 58829040083011) (lf 141304358887647) (lf 58827831877675))) (node (node (lf 368669) (lf 279253966913945622) (lf 423388948615282714) (lf 3227987)) (node (lf 50029859676187) (lf 104466155389082) (lf 1071984270166769830) (lf 109961363914776)) (node (lf 29140078370853) (lf 5033730115) (lf 140203907735783) (lf 139651399532616)) (node (lf 3288703019) (lf 5436448837) (lf 3162371) (lf 3288703019))) (node (node (lf 401425) (lf 35737953558553) (lf 6241869853) (lf 11275378728)) (node (lf 4093911069) (lf 103916399665325) (lf 1925227) (lf 128654135607336)) (node (lf 56628540137507) (lf 5704884293) (lf 132507192074417) (lf 131957099724906)) (node (lf 1564849) (lf 6376005711) (lf 3162383) (lf 1564849))) (node (node (lf 29139004465171) (lf 101717107974313) (lf 8523604047) (lf 16107044869)) (node (lf 4228112411) (lf 69823216672799) (lf 7584194667) (lf 105565330604086)) (node (lf 31339370061863) (lf 1646665) (lf 2039989) (lf 31339370061863)) (node (lf 11216124835161333661712) (lf 5704933443) (lf 3277089) (lf 11216124835161333661712)))) (node (node (node (lf 1220741) (lf 31339638579237) (lf 991317) (lf 3342661)) (node (lf 12282159251) (lf 1531963) (lf 7248314404) (lf 12885426193)) (node (lf 6644080675) (lf 141300197744829) (lf 69826572574823) (lf 119859653066816)) (node (lf 1342130966965354539) (lf 12175256455500821782594) (lf 140754603065534) (lf 1342130966965354539))) (node (node (lf 1417349) (lf 105015777091735) (lf 122610379350219) (lf 3211609)) (node (lf 10404224882845128286226) (lf 33539064504365) (lf 132506789404841) (lf 128653061865496)) (node (lf 88253503491431971867082756) (lf 6644392003) (lf 16040943847) (lf 131955623329876)) (node (lf 7315267629) (lf 13758980293) (lf 3227907) (lf 7315267629))) (node (node (lf 1812111379) (lf 35737953542185) (lf 761933) (lf 12214902838)) (node (lf 12684861595) (lf 851282596235411612) (lf 495455339820105802) (lf 100067638165556)) (node (lf 11342766243) (lf 117111747289283) (lf 141303419347153) (lf 139654083887216)) (node (lf 1958059) (lf 6375989319) (lf 3293455) (lf 1958059))) (node (node (lf 46732801155093) (lf 106115288719513) (lf 17047478490) (lf 17046683653)) (node (lf 1318945) (lf 12953575611) (lf 7315742765) (lf 126456051843126)) (node (lf 97318121824421) (lf 110514274869385) (lf 991288) (lf 97318121824421)) (node (lf 16174686377) (lf 12470404363979179180050) (lf 3162407) (lf 16174686377))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d8e12982590dc5 0x1d8c37b82630dbd 0x1d9e13686c88ecb 0x98c37b47698dee) (w 0x1db604e84188ed7 0x17623b7c5d900a1 0x1402885bb0c9e 0x10523b9c1570ee3)) (q (w 0xbcc2c8477586e2 0x1de616882b08eef 0xec2db864d0b99 0x13ba3bec0050ef7) (w 0x16dc002477f8752 0x1e0628c84a48b6f 0xec2e7c5bd0b9d 0x4b23c2c5d90f07))) (q (q (w 0x7840964787825e 0x73c1e180488f13 0x1dea3c5c4eb09e2 0x123bdc005027a) (w 0x31c224478d8b76 0x1e461e1844c8f1f 0x137a3c9c5a70b39 0x13c23cac48b09f6)) (q (w 0x130c25a47978a62 0x13d4270479982c6 0x18723cec48b0f37 0x12314c6290c9a) (w 0x1e7e2de85bb091a 0x126a3d0c4890931 0xb0c11147a386aa 0x191c30447a5841a)))) (q (q (q (w 0x19aa3d3c5f30c13 0x192c31247a987ea 0x1eae1b884b48c4b 0x18023d6c3710831) (w 0x122424d46018c96 0x106e23e841a8f5f 0x90a3d8c5030ced 0xc043bc47b384ea)) (q (w 0x1ede28187a08f6b 0x17642f7c64f0bdd 0x16422ecc0510182 0x12aa3dcc59307c2) (w 0xf642c747bb8a4a 0x1efe1b884b08f7b 0x90a3e0c1690965 0x147c25247c385fa))) (q (q (w 0x140c24f47c58912 0x1f2624484a68f8f 0x147c3e5c4890945 0x1f3e18287b28f9b) (w 0x1ebe00d80190f5d 0xaba3e8c52b0b1d 0x31c15b47d383be 0x1f5e1a083748fab)) (q (w 0x19c23ecc20b0cb1 0xb0c15247af8f5e 0x1442e385e08fb7 0x17861eb87bc8b8f) (w 0xbe42ee86470c31 0x12ec3d742f980a2 0x1ebe17685928c33 0x186630c87b1093d))))) (q (q (q (q (w 0x18623d8c5330f25 0x12ca30cc01b0032 0x58412247bd82a2 0x1f7e0af818c8fbb) (w 0x16823f0c4bd0965 0xf2c1b347e3860a 0x1f9e29c84b08fcb 0x12ca3f4c27d0481)) (q (w 0xd9a3f5c53902da 0x1df23f6c343077e 0x2e405e839d0732 0x65c0cc8437086a) (w 0x177c3218648832f 0x125a296c0510a5a 0x1fc112464986aa 0x16de2dc85b68fdf))) (q (q (w 0x8922dcc5cd0075 0x6ec18e45cd80fa 0x1e1402841c18382 0x16f41a8878c8f0b) (w 0x16ee32785ba8b7b 0x1e3624584f5092d 0x122c27e8357092d 0x1fc6172823689fb)) (q (w 0xcca3f9c353092d 0x149425247f584ea 0x1fe61f485528fef 0x128a3fdc3e90a95) (w 0xeb422747fd8a4a 0x20061d684468fff 0x12d2401c48b0931 0x5bc25c480582de)))) (q (q (q (w 0x201e28d858e82df 0xe2a404c1f10a99 0x55c252480b86d6 0x274057480d8912) (w 0x204609d87a0901f 0x128a409c20b0445 0x88a40ac5190922 0xa1c05748178276)) (q (w 0x98c2bf4819813a 0x2076129857e9037 0x164a40fc095046d 0x176c028482185e6) (w 0x208e27a88028bb7 0x13a2412c2e90b21 0xdac20a48278a2e 0x20ae17185909053))) (q (q (w 0x1922416c51709d5 0x20c6244882f8a06 0x1ffa419c5030a95 0x8da41ac00f00de) (w 0x154a41bc20b049a 0x834111483983e2 0x191632686449077 0x16942ce83010b69)) (q (w 0x20fe1a183ac907b 0x1d3a2ebc64d0bad 0x1bd2420c4890916 0x1c2a421c20d0416) (w 0x167a422c70d083a 0x212629d8847861a 0x152a425c3c907dd 0x21361f4851909ee)))))) (q (q (q (q (q (w 0x213e192831f0481 0x60e0c281830725 0x1644428c2e90ded 0x5a43f448538eee) (w 0x215e0b4824090ab 0x144a310c64d0c41 0x1f4a288c511008e 0x13cc2754513861a)) (q (w 0x1b9c168832a8fa7 0x1e2a42cc24b04a6 0x216e15b82af01be 0x1ae242ec4890949) (w 0x13342c4485f885a 0x218e0b2824090c3 0x140c2a6486584fa 0x21a606d811090cf))) (q (q (w 0x11bc20a836b0f99 0x1d0c435c51f0b1e 0x16b42d4886d8e7e 0x15fa437c4cd0b12) (w 0x219437d81fd10b2 0x21c623e85a490b3 0x11f442c810f0195 0x144e28985a490b3)) (q (w 0x1b9c168877910b2 0x1bec04d857f04a6 0x9742bf487390ca 0x1d0443988758d72) (w 0x21ce43286fb10de 0x105243bc5470b5d 0x21bc43b487986de 0x8cc3e2487790e6)))) (q (q (q (w 0x1f1628f85910afe 0xdbc1c783490935 0x63c09781270026 0x1cfc10384cb0322) (w 0x19b4017809b10ee 0x11bc20a48778912 0x21f61b5858f10f7 0x21bc3a0887710bd)) (q (w 0x21943e286fa90ef 0xb4c093814c8f8b 0xcb40c8818f05a2 0x1f1439f82070996) (w 0x21bc3a0866d005e 0x1f1643b88730e86 0x21d2439c2d50221 0x1bec43787410f8a))) (q (q (w 0x1b415847c590ca 0x105a437c5770122 0x1b9c3bc808510b2 0x219437d857f04a6) (w 0x21bc3a085af015a 0x2b405780e3064e 0xaba42cc66d005e 0x2164265818f03b6)) (q (w 0xbc0578329064e 0x1b9c168832c8653 0x1bec2bf825303fa 0xca4430874110ca) (w 0x11bc2c743298f8a 0x1cfc28f841710b3 0x21be2d485ad0e86 0xaba43ac36f0831))))) (q (q (q (q (w 0x14942c748778362 0x21bc42f874090ff 0xcc23e2c3290f8a 0x1f140fe832d10e6) (w 0x59c25a43298652 0x21be26283710f8b 0x2ba194c3290e76 0x4ac1574873805e)) (q (w 0x220e094814c9103 0x221603680dd0121 0xaba443c4f50e79 0xa4c42f4889835e) (w 0xca619482950e82 0x7cc01d85cf0c1d 0x16ee2dd80048b9f 0x130c307c1670965))) (q (q (w 0x1cfc28f873b1117 0x145c2d485ad0e86 0x1cec2618588911b 0x167c3a182950a3e) (w 0xf24024488f8a2e 0xcb42b482d505a6 0x1cfc26482070ac6 0x19b428b888d111e)) (q (w 0xfa4419488d852a 0x1cac2d6873f111f 0x223a448c88d0652 0x2236194872b111a) (w 0x1cfc447c4c90b11 0x223614a8891111a 0x22462b183c90ad1 0x1caa449c4550e71)))) (q (q (q (w 0x1d0419488958852 0x190c2e94329911a 0xb3c11245d38076 0x11e42c9488d80fa) (w 0x14244cc2f7112f 0x143c02445d78bae 0x36c197489b8a1a 0x227e01780b0913b)) (q (w 0xb82194c2ff0651 0x3b423688a1808e 0x42c13083169147 0x1fb601187ec914b) (w 0x221241fc3bf107d 0x840a34885803e 0x52e010814a828f 0x5320a4c0210291))) (q (q (w 0x8c1b4414d8042 0xd8e011836286d3 0x53a1b3c02306cd 0x7c049414f8042) (w 0x229e0db819a8127 0x23a048c01f0121 0x8c1b2408f803e 0x1f9601187e486cb)) (q (w 0xfaa441c1c31105 0x5401643eb80b2 0xb600d8358802b 0x5721acc02b06d9) (w 0xa40ac415d8052 0x56e014815a82b3 0x7ca09fc019027d 0x5c04141f380ae))))))) (q (q (q (q (q (q (w 0x43602a810c8107 0x7da0fac05703e9 0x9c04c41f780ae 0xdb614c88728133) (w 0x1eea439c29910c1 0xa43b947bb8922 0x22a628184988ee7 0x122dfc5bf0009)) (q (w 0x170c00245c18b82 0x162e280048b87 0xea2e2c5d10075 0x1774028403b8baa) (w 0x1462ef80508ba3 0xffa2eac63707fd 0x18e41ff45dd8c76 0x177e32685fe87ff))) (q (q (w 0x185a2ffc64d0c05 0x193c2f246038c9a 0x181632786048bcb 0x172a30bc64f0c55) (w 0x192c2f345cb8c96 0x17b632585ec8bcf 0x17522dfc64b0b7d 0x191c2e045d58c96)) (q (w 0x174632385d08b83 0x18b22fcc6430bf1 0x190c2e1462b8c86 0x14632180508b87) (w 0x122fec61b0bf9 0x186c01d40058c36 0x14c01280148077 0x9600e8032802b)))) (q (q (q (w 0xd2018c01d0061 0x844414033803a 0x186e00e8012806b 0x4a316c66f0025) (w 0x195c00946378cc2 0x18ee33980128c73 0x4a321c6530025 0x19a400946478cb6)) (q (w 0x193633a80128c97 0x4a327c67d0025 0x19e400946698cda 0x19e609c87a08cdf) (w 0xb9412a81550469 0x70c0a348838426 0x42c135831c828f 0x13a40e384f08387))) (q (q (w 0x22ae1d48346838f 0x22b617282550629 0x22be106825f102d 0x1b7a458c13b0f49) (w 0x51a459c6af050e 0x71c28a41478252 0x27c12148b589d2 0x1b0c2158734916f)) (q (w 0x10a421686b69173 0x13ec3ab48b99172 0x122c24b48bb8a06 0x1c243d786f4917b) (w 0x210427d8496917f 0x230e45e875a9183 0x1c02462c51909bd 0x231e4108703100e))))) (q (q (q (q (w 0x230c464c4fb0eb5 0x164c41088509187 0xba417986f690a3 0x22fe42888be9197) (w 0x1d1a466c0a10831 0x12443fb48cf88aa 0x234608584868fef 0x13aa469c89b09d1)) (q (w 0x12e246ac1b11136 0x78c09648d782da 0x13ec38048d983be 0x97412d86ac91b7) (w 0x1b2413886b091bb 0xf943c248dd91ba 0x6c442d48df87ce 0xb9415e831491c3))) (q (q (w 0x239622a874a91c7 0x22ba473c2130469 0x94c36448af8576 0x99c36f48e98d8e) (w 0x15fc474c8e904b6 0x1b3413386e291d7 0x9b413186c691db 0x123c3b848ed91da)) (q (w 0x23c62f7876e91df 0x176a477c48d11dd 0x23c405f45ed8bda 0x23ce0cb84e091e3) (w 0x17a247ac0bd0ef9 0x1e122e0c0830b82 0x12442b945e985ea 0x23e6179823691ef)))) (q (q (q (w 0xff41fd80bb0ee1 0x23ee0aa87f68177 0x18720e1c1f10385 0x4dc11146218c42) (w 0x27412148fd857e 0x105a480c27f11ff 0x2743d64903813a 0x241e476857e920b)) (q (w 0x105a484c3fd0b7d 0x1b3a485c46f012a 0x1084356490d883a 0x244620f86da921f) (w 0x121c1d983d30741 0x142fa862f021a 0x22bc245848f0b76 0x101424d4913867e))) (q (q (w 0x83447e49158ada 0x245e20f873891fb 0x1dda48cc41f0ec1 0x14c4258491b8a36) (w 0x247e1b884bd123b 0x20ea490c13b093d 0xf9c2a549238276 0x17c06045058a0a)) (q (w 0x17bc302819d0552 0x89406882a4924b 0x24a648188b8924f 0x83416080810449) (w 0x69e0d384ea9257 0x1ac2496c3e7090d 0x127a497c2970502 0x240c382493186aa)))))) (q (q (q (q (q (w 0x8dc2f680989267 0x24d624587588bdb 0x14e029805702f9 0x5f639482e50e0d) (w 0x90a49bc2bb1149 0xa5c49cc09d0606 0x8dc48585929277 0xfdc1fc85ba9217)) (q (w 0x1e7e247879e927b 0x15cc24d82190b79 0xdc425c42198f3e 0x24fe25e87be8b7b) (w 0x1aba10cc9150431 0x240439349158842 0x1fc20f87050d86 0xb8c10682c3044a))) (q (q (w 0x1b0a4a0c2e905e6 0x99c132870511fe 0xbcc17189410496 0x8643b749419222) (w 0x250e49d86890d3a 0x123428585090ef9 0x127c025804d091e 0x100c20389430ae6)) (q (w 0x89c30c808100f6 0x834161813b0b12 0x101c3e386c08097 0x4ec2c48227098e) (w 0xb0c20e804b0d6e 0x92c17982f5041a 0x1c82026c8b104ca 0x162438d84890982)))) (q (q (q (w 0x89c201841d0ae6 0x22c4125804d0276 0x136174820d0586 0x1b34210893b0d59) (w 0xba4179804d0d92 0x1ec060404d9282 0x1f1e106892b044a 0x17bc3e3824f1265)) (q (w 0x1a4c35486c30ede 0x10cc161841f0842 0x11dc23c846f1222 0x24ce04082269223) (w 0x136c0ce49418276 0x100c2f985730c12 0x23f411287c70262 0x1bda4a1c20d1076))) (q (q (w 0x862025c04b1206 0x1dbc09d822700f6 0x12c34b86830ca2 0x250c125824f04be) (w 0x12e219820d0586 0x162428f84c70db1 0x1f1c1b8824b0daa 0x1b3c2e885f3082a)) (q (w 0x108402586990d0a 0x11e423b8911083a 0xa8c2c8859308de 0x10cc10682c3054a) (w 0x86613389228097 0x304328c07b044d 0x136c0ce8037026e 0x15cc15282a30246))))) (q (q (q (q (w 0x1340254911841a 0x1ca449d86c48097 0x97c13287070ec2 0x1b74458824f04ce) (w 0x2b2025c04b009b 0x15d43464923813a 0x1bec48186b89287 0x251e25d8588928b)) (q (w 0xe5c280849309bd 0x1dbc2df8783124a 0xb0c23b858d0bb6 0x240a1cbc2f5041a) (w 0x4dc113449388de 0x1b0c17188fe8a03 0x252617989258e0a 0x89a4a5c5250ea5))) (q (q (w 0x23fc382494d8276 0x99c1258948929f 0x1ae24a4c8b104ca 0x254637d871d1276) (w 0x22c413282e905e6 0x252602589490aea 0x10b436689010d59 0x1b2417482e312a7)) (q (w 0x15d436d495585e6 0x2524368895512af 0x8643a049498096 0x11bc2c949558586) (w 0x17624acc231128a 0xb0c11282a500ea 0x256e23b8479041a 0x8342c98959111a)))) (q (q (q (w 0x256634686a30866 0x1bec4aec20d1215 0x9944a8495992b2 0x25544ac824f04be) (w 0x256c21686a892a3 0x136c2b985d50002 0x179c3048083033a 0x11e406085f10be6)) (q (w 0x16442c9813100be 0x23f411282a50546 0x10cc10682c31076 0x83416189268003) (w 0x136c2ba800089b7 0x124c361400192a2 0x164c2ba85d58e0a 0x4127826704ca))) (q (q (w 0x17c2ec400192a2 0x11e423b8225054a 0x1a1434c820d0586 0x1ab226dc59309b6) (w 0x23b447482691272 0x136c4ab85d98496 0x10cc4a480010da2 0x15d43a140018096)) (q (w 0x17c62ba876089b7 0x4493c8b10db9 0x252413385f09293 0x12c00086dd0e86) (w 0xf7419f87708003 0x17c623985928097 0x15cc21a811f0095 0x1b42025c3f500f6)))))))) (q (q (q (q (q (q (q (w 0x1b6c02589498aea 0x20ec112858f12a6 0xbd417982e90d92 0x115423985f105c6) (w 0x1a6432a86850da6 0x410682c31162 0x4341d984868097 0x174431785f70742)) (q (w 0x136419f80b90b8e 0x10d421b858f07ba 0x1aa41fa84730ae6 0x1d043a588e50d26) (w 0x224a41dc2f5041a 0x23fc35d489388ba 0x130434549518dfa 0x186424489130d1e))) (q (q (w 0x2e405e841d0b12 0xfd42b98435086e 0x186623982f5041a 0x244e37d88ff0d71) (w 0x20ec44989510c32 0x994492461985c6 0x12c125824f04ce 0x92c00086190aea)) (q (w 0x99412f8267049e 0x124c2c946198096 0x17c437e86bb0927 0x412782650c32) (w 0x185413946198096 0x10d41ee841f0bae 0x11cc2c783f50842 0x9a447f86ac84e7)))) (q (q (q (w 0x9cc36889570496 0xbd417982e90d92 0x1b4c22a85f105c6 0x12c30c86990d0a) (w 0x1aba000c04d0002 0x1b8c17986df1276 0x242a025c42105d2 0x13648186df0426)) (q (w 0x9ce15e810b062d 0x164c237804d1229 0x185620f86f10096 0x124a30cc3bd07dd) (w 0x12e35786f10096 0x130441dc41d0dc9 0x25411e81550dd6 0x164c23784170b12))) (q (q (w 0xbcc10986f10496 0x1b1c20f804b0dbe 0x15ca025c4210c2a 0x2f415083dd11de) (w 0x1b8a150c437086a 0x1b7c17182e91202 0x23aa30ac8210b26 0x185423788ef9206)) (q (w 0x1bcc21686f10d5e 0x249600086158de2 0x9ca4a8c42d0d5d 0x84c47c495385d2) (w 0x2556285867891f3 0x12c37385751249 0x1dba000c0010de6 0x15d4373404b85ea))))) (q (q (q (q (w 0x255e48186c2924b 0x107c3684959883e 0x83416085cc92bf 0x173620f86fa8583) (w 0x23e06e806d011d 0x1af24b0c16b0481 0x5c425c49639206 0x4342e885f692cb)) (q (w 0x259e05c84368bef 0x259a4b4c2e9126d 0x99c2ec496788ae 0x1b6a4b5c57f0bb3) (w 0xb8c4a7496d9162 0x1754361824b0b26 0x1b6c4b6824f04ca 0xdf41b1494f92d6))) (q (q (w 0x15d44a7496b8682 0x83415f850092db 0x1406064844c857f 0x15ca4b7c2e90b25) (w 0x108438e49718912 0x188e311835892e7 0x44a4bac4c10f7d 0x4c40ce497781c6)) (q (w 0x35406782270552 0x237a067c037041a 0x15424340d580b2 0xfa421848df80b2) (w 0x33c2fb4979890e 0x12c320860512f2 0x4c41cb40cf8ba2 0x64113464180ea)))) (q (q (q (w 0x141c2a64979802e 0x994458497b83da 0x17a4291873e92fb 0x237a22fc45f08ba) (w 0x117a46fc6a308ba 0xb8c489445f88c2 0xf64243497f85e6 0x1e7c2fa804b021a)) (q (w 0x89c03d84030ae6 0x25e417482f50276 0x25042c7820d0586 0xb0c4bc845f12fe) (w 0xf6646f858f041a 0xbcc171845d1225 0x1ccc482875088bf 0x148c29587030d82))) (q (q (w 0x6540ae817a8beb 0xfac154851f03da 0x180424380c1002a 0x17dc2f786350b96) (w 0x17d402585c70bb6 0x117c4bf807b083a 0xdc01c8137057e 0xbd4161820d07b2)) (q (w 0x237c2c782e905e6 0x89c20389208073 0x1a3434885030276 0xe610682c30072) (w 0x1cfc4038523019d 0x33e2c782e905ea 0x15f406783f50541 0x163c106897905ea)))))) (q (q (q (q (q (w 0x1a3c4ba868a819f 0x1a3434887cd083a 0xe422a80cf0056 0x24bc2c7851711be) (w 0xe617982c312fa 0x1e9411288fd0c81 0x223423982c312f2 0x1a8a067c20d04ca)) (q (w 0x1fbc34641378842 0x8341328137019e 0x240c36040cf8586 0x100c2b9415d8e06) (w 0xaa44bc83970246 0x17bc239807b0182 0xbd404084770096 0x153a091c20d0586))) (q (q (w 0x48c28381ed0902 0x834161858d129a 0x48e179846f02ba 0x57634b89030d39) (w 0x1a0c0cac9030d11 0x33c4a2815d0246 0xbcc2d6803908de 0x33e13287ee8073)) (q (w 0x33c35a828711fd 0xba401c871d1196 0xe6161820d05c6 0x22342f8868d12b5) (w 0x33c1328137041a 0x33e161820d0b26 0x11bc4a2824f12b9 0x24ca091c0cf0b26)))) (q (q (q (w 0xfe449e80c10262 0x1dbc30585f31222 0xa944bc80510ba2 0x8f40ca4131841a) (w 0x9e01380290d06 0x4c40ae824f1215 0x11dc0918591004e 0x33c2c9846f08f2)) (q (w 0xe42f882c3041a 0x9e4a7800112da 0x147c36789750da9 0xe62c7841d0a2e) (w 0xe42378903121d 0x1b2436685ad0db2 0x243201cc2f305d2 0x1b4428f86d512ea))) (q (q (w 0x240c36440cf8a2e 0x1b3449b824d0d5a 0x1f1c06786d90b5a 0x3e4237876f0bde) (w 0xa942c987b90b22 0x25b436880390be2 0xb0c01386990d0a 0x9e4a7820d0002)) (q (w 0xe609d86510f3d 0x152a067c4290e6d 0x1d0a091c3e70772 0x42c0414131883e) (w 0x656161821882bb 0x7b428b87bd02f5 0x130400a85c512f6 0x1ec39b85c90b7e))))) (q (q (q (q (w 0xd541ab80390102 0x123424785750e86 0x248424c82270eaa 0x1d7c09d85031022) (w 0x97c13287290b5a 0xb0c0ca8761124e 0x19fc34a86ab0dba 0x56000820d004e)) (q (w 0xe61a183bf06c5 0x18520bdc4290dc9 0x5c42594195802a 0x145c28f86eb0982) (w 0x164c17986df0b1e 0x107449241ed8dca 0x65437986ef03da 0x258432341ed802a))) (q (q (w 0xbcc36f8281013e 0x1bac28f859105c6 0x105420b837106de 0xfa42c688328433) (w 0x6b43e985528543 0x26c11e864702ee 0x105c1098373012a 0x124c02686df082a)) (q (w 0x1bb4375842b0d5e 0x164428b851b0a3e 0x86437283e90542 0x16cc37781ed08de) (w 0x5437986c70002 0x9ac4a94177832a 0x16b44b786e283db 0x13412a86de8433)))) (q (q (q (w 0x11bc0f686af1206 0x16b437182e90432 0x1bcc363819502ee 0x1c9a000c001002a) (w 0x15ca00ac26704be 0x4ec029404d8916 0x5de1aa878c80a7 0x163c403851f0e9d)) (q (w 0x86609d8822832b 0x67211ec2610fdd 0x10da150c11b0372 0x14c425942bf87ea) (w 0xee62488780872f 0x1df21ecc02f071d 0x126c284850b069a 0x1d42b7820f0932))) (q (q (w 0x984114822300fa 0x84411244038596 0xcd41ac440780ea 0x120609a877a88bf) (w 0x113c07683c10091 0xed401644938892 0x153e18582ae8a0f 0x12642b7c56f0445)) (q (w 0xb2c12f813b0b93 0x486090819a8b97 0x71615881c5056d 0x200a2fac0c50899) (w 0x108433645f7827a 0xd5c1a8877c8c2b 0xfc41c946358102 0x1906011801d0082))))))) (q (q (q (q (q (q (w 0x19ca328c1130161 0x7c445646738982 0x7c00e89228d13 0x7c00e86508ef7) (w 0x10b43274651807a 0x109e21386428f03 0x13aa3dec2ed0469 0xc0c12347c7835e)) (q (w 0x7f40f347cd82ca 0x200e23e862c8fa7 0x35e18d80d70629 0x195a17ac2f5112d) (w 0xb441574657830e 0x82c31b865b1047 0x2c00480070426 0x20cc18086369067))) (q (q (w 0x2c00480070426 0x92c12d86569067 0x16a432786578afe 0x2400380210b42) (w 0x15fa446c01d0016 0x92c2bf489784b6 0x740108656915b 0x1c1fa88028caf)) (q (w 0x193a401c00b0012 0x200c33485750cae 0x2c0038009111a 0x2447b863a8caf) (w 0x195c419800b000e 0x7640f185410cea 0x197c0ef83070a86 0x195e20f866c8c77)))) (q (q (q (w 0x195a33ac41f0c9d 0x20ce32d88038af2 0x167418f8321045d 0xc7e00f80210b4a) (w 0x16742d4881d0c9d 0x1c005831f0c8e 0xc7e31d865f0012 0x191a190c2530c9d)) (q (w 0x1c3bc888d903a 0xb7a46fc00b0012 0x200e01f803d1006 0x7c01088ad045d) (w 0x32c46f8803111a 0x1c004800b007a 0x223619b839e9007 0x16a4327847d1005))) (q (q (w 0xc7c31d865f0b3e 0xc1c00380090016 0x15e432b864e863f 0x2c00480070aee) (w 0x15d4190890a8c77 0x11bc059844908da 0x1040038821054a 0x84c01e800b0012)) (q (w 0x17c431682c305e6 0x1c005800905e6 0x24003863b0c8e 0x1a04330865f0016) (w 0x2cc1584321863e 0x11cc2c9843705c6 0x18ee40e865e8c5b 0xbdc11b80fb0b25))))) (q (q (q (q (w 0xa2c213866c81f7 0x196c168822f0af2 0x2400380210c76 0x86190801f0016) (w 0xa2e2d684c70b11 0x19bc320886b0ce5 0x2c00480070516 0x108432142f7852e)) (q (w 0x2420e864b05ee 0xc7c340800b000e 0x19a217bc0210cfa 0x8433e82f70aea) (w 0x8600480070016 0x1fba17bc5750c29 0xbdc3c0431f8596 0xbde0058009000e))) (q (q (w 0x5d4190c2cb0629 0x6bc18682b6884f 0x18ee0d784f08c2b 0x13aa320c60102b5) (w 0x144c31b464383b6 0x2400382e305ca 0x84332865f0016 0x7440f80a88a27)) (q (w 0x18de105824d003e 0x199417b86530cbe 0xfc17085130042 0x8401e8113043a) (w 0x144e1ef84a2807f 0x1042325c1af056d 0x8c00f804108d6 0x205c31c4023807a)))) (q (q (q (w 0x19f432882990596 0x934011866d083e 0x11f432f820b0cca 0xfc003800b0012) (w 0x8e17b86530042 0x194a01fc4bf0965 0xf408982f70c6e 0x197c011868105da)) (q (w 0x20da010c0210cca 0x44c0544023812a 0xf400f801d0083 0x7e03d8068803b) (w 0x20ca01ec3e90aa1 0x15dc33e42f78042 0x86010865b05ee 0x16ac17bc3050b3d))) (q (q (w 0x9fc04e87c28c6f 0x16942aa85a08ca3 0x3cc07a85928caf 0x196e3bd802081eb) (w 0x1f2232fc30b0b3d 0x123424d466182a2 0x14942c84665869a 0xcac2b085ae8cdb)) (q (w 0x78c321432f865e 0x7ac09c81788ac3 0x7ae25f87c08273 0x1f1a339c53d0b3d) (w 0x9fc00e467d8a7e 0x10b4329865b013a 0x2400385750c9e 0x1c33480210016)))))) (q (q (q (q (q (w 0x196a00ec00b0012 0x842108653050e 0x1c00e8675003a 0x223a003c00b0012) (w 0x1c0094009850a 0x19e4099877c8017 0xd4424040138f42 0x107c334401d86ae)) (q (w 0x4ce06f80c88043 0x120607680e10565 0x122329c0070f15 0x1c44d4049800e) (w 0x19a6003885a8cb7 0x238233ac00711a5 0x1c46a4679800e 0x1e00384928d03))) (q (q (w 0x1b82249c1ef0f09 0x1bac36f86e31106 0x1464376477b8d8e 0x82c12682348f03) (w 0x6c00c849e8f17 0x1fbe183859e8f83 0x183a3f9c5090fe5 0x15bc24d4803897e)) (q (w 0x3dc06988f08adf 0x2422069c43d086a 0x3b4024481787f6 0x15042d2481f879e) (w 0x1e243344833861a 0x1223c4c4e5039a 0x13ba16bc2d705b2 0x784121485b8362)))) (q (q (q (w 0x13d426f489b848a 0x2356103856291a7 0x36c0a4817f0655 0x90415782b10256) (w 0x10c17e8275045e 0x4ac06e87788257 0x31c226412b85fa 0x2386281849691bf)) (q (w 0xad2478c4fb0931 0xea422348fd818e 0xf5c1f0854a9213 0x243626287be87af) (w 0x1eba487c34506e9 0x49c0a6491188e6 0x15fa489c191031e 0xbbc2c9492584da))) (q (q (w 0x7d2497c479124f 0x14dc3f041bd837a 0x24ce18287e88fc3 0x46624781190931) (w 0x167a11cc20b0471 0x7d418e49418602 0x253e2818810929b 0x13aa0b0c1610481)) (q (w 0x1224324495b8362 0x25b623b87d092bb 0x892344c2bd0d11 0x8924bcc07f04a2) (w 0x9e4122497b8586 0xc2c120497d813a 0x204e126881292ff 0xbcc47349818596))))) (q (q (q (q (w 0x1b44457870c9307 0x1bc05049858aea 0x141e19b8506930f 0x12e23e6c27d0f99) (w 0x14e440149898a7a 0x1ff624887fc9007 0x234a18fc261063d 0x99c2bf48d38916)) (q (w 0x256621089589317 0x72013c58b004d 0x11423440198032 0x13fc2fb401d88ce) (w 0x11a626b88c088cf 0x1b4a013c21d004d 0xbc0c744ff9022 0x230601781908bef))) (q (q (w 0xe3c1c883c506cd 0x263e2a0859e931b 0x3a41704991861e 0x19a24cac1a91327) (w 0xbc0564997835e 0x456089811501c6 0x111c07083cb08d9 0xfc24ccc7ed089e)) (q (w 0xf1c236499b877a 0x266c227844701c2 0x267e0d582ae933b 0x1cc230dc61b061a) (w 0x209e40a84a3104e 0x4bc0a881e90311 0x1edc25386d10ff2 0x20c4373871d0b96)))) (q (q (q (w 0x209e2818489104e 0x1cec4d0c41d0e5d 0x20cc45d4827904e 0x26964ae87329347) (w 0x209e41387510e7e 0x16a41b585750aee 0x186a4d3c5830b02 0x268c4d3839306de)) (q (w 0x228c23680c9079e 0x113c223806f01c2 0x15d42bb8999133a 0x186e20b85810b52) (w 0x1f5e1f987d707a1 0xf424d1c30f12c1 0x2c21c0c37f0702 0x2824d3c09b0122))) (q (q (w 0x1d424d4c00b1346 0x26ae42084a30a96 0x26b62d285170a82 0x15cc1fa84ff0e89) (w 0x1e0437544ff9086 0x261438e47818dde 0x26ac3c084ff130b 0x78427481871082)) (q (w 0x26b42cc830d03ae 0x15d42c185a90aee 0x1cfc24488e09357 0x108436049ad8e76) (w 0x26c621086bc935f 0x26c44d9c489092d 0xf8c1e88349135a 0x3404f814d1356))))))))) (q (q (q (q (q (q (q (q (w 0x160c08989a71352 0x11c2ba801d082e 0x269e02285770b52 0x269a4d5c9b10e75) (w 0xdac3eb836f0702 0x762ba861b003a 0x1bb439188370e01 0x169427482e3061e)) (q (w 0x122425188150a2e 0x16a42bb89af1362 0xc3427f87808faf 0x1f2c28b85a509d2) (w 0x4ec40944ff8912 0x1bfc36a89a78596 0x13fc4d6c6eb0e42 0x2543eb8903005e))) (q (q (w 0x16042c18827082e 0x13fe2bb85750b52 0x205428b84e90e79 0x1cec39f84890946) (w 0xfc41b3839309fe 0x16041b5882706de 0x16a430d85750b06 0x13c200ec01d0aee)) (q (w 0x13fe2a085a503ba 0x14423ebc9730d69 0x22ea00ec01d09fe 0x77427544ff89fe) (w 0x9ca4b9c5a5104f 0x1b844dac25705ca 0x26de37186df0d5e 0xeac1e1854112e5)))) (q (q (q (w 0xec620a83450762 0x10541d884ff0039 0xec60f2859c803b 0x1bc06444ff8b42) (w 0xb8422482af1373 0xeb402280470782 0x1c524ddc54103be 0x16644dd49bd8a06)) (q (w 0x186c1a285a90aee 0x105420b84ff003a 0x26ee021846c8b33 0x624224814d0782) (w 0x26a40188987001a 0x160c2c085750aee 0x10541a2841709fe 0x7344b983ac9353))) (q (q (w 0x2c096814f008e 0x75c4d4809b005e 0x16940f0830f03ba 0x243c1a283930b32) (w 0x744cc899d0c36 0x105420b84ff0b02 0x32200ec5750aee 0x113c223859981c2)) (q (w 0x25ce2ba89848c37 0x1c424c2c13b0d95 0x26a638a86cb129e 0x723f8c24d0fe1) (w 0xfd437489bf88fa 0x27062ba85770dce 0xeb200ec7750039 0x84c36f49c38782))))) (q (q (q (q (w 0x84c2b949c58dc2 0x4b24e4c6e1138f 0xf7429649cb82da 0x194a296c58f086a) (w 0x754196833101ca 0x1b8c140824103b6 0x1b84410896f0dbe 0x2a329c577132e)) (q (w 0x31406380490f12 0xaba3c4c3a9074e 0x79446c89cd8396 0x191c0d6878909d6) (w 0x3141d383a90092 0x1f4c0a749cf818e 0x1fdc37549d1824e 0x274409689cb02a2))) (q (q (w 0x169415786f305c2 0x12ca4e9c1ab0aee 0x20bc37249d583c2 0x122c2ba86e70982) (w 0x20bc37349d78aee 0x27662bb848b0aea 0x15dc4ec89750dc9 0x17ec02d85b693b7)) (q (w 0x4b41a3813f0c8e 0xdac0ba83950326 0x4bc08e81b902a2 0x128c2a687950f3a) (w 0xd241a887b710ba 0x1a1c4e088e10ae6 0x122c32c85750dce 0x135c2a3878109f6)))) (q (q (q (w 0x15dc375886b0de6 0x3620bac9db00b7 0x1e44b382c5090a 0x16ec453839f017a) (w 0x1dbc3028617127a 0x46c0dc83e501aa 0x12642a5854d06a2 0x13ec24588e109fa)) (q (w 0x6e622e879d0f2a 0x16e0ba854300b5 0x276425a83710dc9 0x16c2a289d703c6) (w 0x135c2bb854702ea 0x5d628b858e80b7 0x24fc41d448588de 0x16c37785750dce))) (q (q (w 0x216429286eb090a 0x12162bb86f30aee 0x1bac20a836b0ff9 0x121402d86ef0a72) (w 0x274a27ec5770de6 0x11b430d800b008e 0x111c22780e100de 0x105420b86e906de)) (q (w 0x163c171839508e6 0x1214292866d0f2a 0x15dc37984fd0aea 0x16c377893f0dd6) (w 0x1b92242c4fd0aee 0x15d437384850c92 0x12162bb84fb0916 0x121427ec53b0f25)))))) (q (q (q (q (q (w 0x17ee2bb805b0dde 0x1b8418789c70dbd 0xfd429d88490b3e 0x15d4373847d0dd2) (w 0x16c37785a70916 0x16e2bb84850bf6 0x352242c19309c1 0x59436340d58206)) (q (w 0x259c36f80130482 0x84c10d835706a2 0x265c2b988e10dc2 0x2704244847d0dd2) (w 0x167c2c189750dd6 0x19642ba86e70d0e 0x11bc02d86ed0d36 0x4e2bb86ef0a06))) (q (q (w 0xc3c36f830d1391 0x1bac244821b8aee 0x17ee2bb80131382 0x4c2fd84c113a9) (w 0x15dc2ba86e71076 0x17ee25d89d48027 0x86c1fa847d0dd1 0x12242bb85750dce)) (q (w 0x169c2cf85fb0dd6 0x2142009c5770026 0x1b842c185ad11fe 0x16c37689970ca6) (w 0x1bbc2bb859305c6 0x1b944ba86eb0a3e 0x1b9c210841d0d5e 0x1bcc237858f0aea)))) (q (q (q (w 0x1bba009c5770026 0x86e37586f310d6 0x17ee29f85410a6a 0x4a324c0010dc1) (w 0x15dc02d86ed0bf6 0x2c0d689ca8027 0x1054357809b06e6 0x24c4212812f082e)) (q (w 0x140c009805b0dda 0x1b942bb85750dce 0x194e2bb80130eea 0x1bcc00e895d0dc9) (w 0x140c32986eb10d6 0x15dc2ba86e70a8e 0x257437346538026 0x15dc37586e50aea))) (q (q (w 0x243c2fd84e88d0f 0x16c3768013082a 0xfd437447938aee 0x1a1c27987929077) (w 0x16c2fd86ec8d0f 0x62400045fb8aee 0x113c41d85728f27 0x4c24485750dce)) (q (w 0x160c3c9483b8aee 0x84c41d84e70ac6 0x191c04f806f0dbe 0x6b40ed81d30dc2) (w 0x1ec401a85fb035e 0x16c37686530dde 0x17ee00984170aee 0x43c9c299113d))))) (q (q (q (q (w 0x24c607380eb1077 0x112444280db1075 0x20ee2ba85771262 0x24520dbc1b703e9) (w 0x1ec42ba86e71076 0x13ac28683ab0cb6 0xdbc2fd853509e2 0x1bbc2638013082a)) (q (w 0x15dc02d86ed0ca6 0x273c00382b49077 0x14341d5883b0dc2 0x14d427584f10a1e) (w 0xdbc2fd805b0dda 0x1bbc2638013082a 0x1bac34385770ca6 0x5b400545fb8aee))) (q (q (w 0x109420b86af0136 0x12cc00985750dce 0x1b9425d891d06e6 0x1bb42fd8531127e) (w 0x15dc32986ef00b6 0x16e3b1857e8027 0x1b7c00986f1060e 0x16c36f45fb861e)) (q (w 0x194e12e86de80b7 0x97437183030dbd 0x1baa343c6af04de 0x2456259883b90d6) (w 0x2476009817b0de1 0x245448e84c51075 0x132c2fb483b8dde 0x23a441d817b0bef)))) (q (q (q (w 0x4c37885fb0de6 0x17ee0eb81e50496 0x7842fd809d0489 0x4c37886870496) (w 0x17ee00986f10afe 0x1692343c0c50569 0x27c124483b8a86 0x1eae26287aa922b)) (q (w 0xeaa498c4c30965 0x16b4447493d868a 0x17942f5488f852a 0x13bc0ef84e88bd7) (w 0x271e231844c9383 0x12ca070c0e11371 0x9642bf49c983ca 0x1d7c17687249397))) (q (q (w 0x167c0f18248939f 0x275e27d895c93a7 0x23fa203c261080d 0x72c0a649d98506) (w 0x23c624588f093b7 0x277623284630091 0x122407c283101d 0xac40d489df818a)) (q (w 0xfe43b949e1855e 0xbf412043f787ee 0x122c27d84e093c7 0xb54169804893cb) (w 0x27a62a1859e93cf 0x976137825d0ded 0x97435a82590d61 0xa1c142803084bb))))))) (q (q (q (q (q (q (w 0x3141d3804893d7 0x1224f6c449088e 0x10ea16dc2dd05b6 0x5a412249ef88b6) (w 0x27ce18585a493e3 0x12da4fac5b50b39 0x9dc43144b7898a 0x121624282ae93ef)) (q (w 0xac24fcc3a91381 0xdcc25c49fb85fa 0x27fe165831693fb 0x150c500c9fd0015) (w 0xdcc0054a03922a 0x281e1d484e8940b 0x61a01fc537007d 0x5941234a0983fa))) (q (q (w 0x59412442478506 0x2836187883a9417 0x150c507c30f0b3d 0x24560b889149423) (w 0x924501841311ad 0x28442cd859702e2 0x12da506ca0d1407 0x2e447a44b786e2)) (q (w 0x35606a831a91eb 0x1692508c145045d 0xef41a34a138a7a 0x285e41f844c942b) (w 0x2866022804705bd 0x143432d82d70d0d 0xf3c2744a1b89d6 0x31407482b4943b)))) (q (q (q (w 0x16e02d86f0943f 0x288639e878d0e7d 0x1d54511c94f0de5 0x262c3794a258dba) (w 0x1d62513c7610dba 0x19b43a9494b9296 0x4ec36b4a298eb2 0x28ae24d84690dda)) (q (w 0xdf420a4a2d9082 0x28c618289f4945f 0x1c9437789370d81 0x12442524a338e2a) (w 0x2bc0718090946b 0x438b40e3815a 0x37606e80c8946f 0x1c4451cc86b0e29))) (q (q (w 0x1b2a51dc0010e32 0x140251ec0271316 0x210424d4a3f801a 0x28a651487608937) (w 0xd9c3f68045147d 0x7944134a3f8022 0x44758716904f 0x216c3c3849a9483)) (q (w 0x1e1e12e857e8937 0x126e0d581e10935 0x11bc521c5931185 0x79446b849a948b) (w 0xd243f6836506fa 0x4b224dca3f0022 0x11f42234a3f8356 0x209c524c83f148f))))) (q (q (q (q (w 0x1140648a169497 0x2936008800d06c6 0x794526837d11ad 0x294621686c4949f) (w 0x1c1a529ca290b26 0x11bc5294a55903a 0x15e40a78185113e 0x32406e80db0086)) (q (w 0x293c52582e3142e 0x4b4006883f0c36 0x126c0f081dd149a 0x126e413849b0aea) (w 0xc3417183491485 0x126c41f844708de 0x1d5446488108937 0x126a525c6f30dba))) (q (q (w 0xd041b2449b904e 0xf142b34a4d86fa 0xe141e28368949f 0x1cc4211873c94a7) (w 0x295e435875c8847 0x1cdc3aa88c912b9 0x10843594a598e86 0x2976000870d14b7)) (q (w 0x1bc4c380dd0161 0x29862bb8a3a94bf 0x1bca06ec06d01b9 0x290a52ac76114aa) (w 0x11bc171834908fa 0x1d7a531c7ed088e 0x1d0c3ad873702ee 0x299e000870c94cb)))) (q (q (q (w 0x1d0a522c3491489 0x1d8c3b549199232 0x1c1412687268ed7 0x5541dc476b8ed6) (w 0x29a6063800a8773 0x52c0e84a6b889a 0x29be41f844694db 0xe161c283c507dd)) (q (w 0x1dac3ed857f0e2d 0x2cc2bc805b1086 0xb8c18783070aea 0x1b82538ca63142e) (w 0x438b86cb1316 0x29d604f800a94e7 0x29de1be835d0832 0x29c41718a4514dd))) (q (q (w 0x29c62bc8a72948b 0x29ce38382530de5 0x1b8253cc5790001 0x29f60008a7b930a) (w 0x29fe39b84290ec1 0x15d42d88567099d 0xd041ae84b9070a 0x7940f081d70016)) (q (w 0x126c50b80c7061a 0x291417f8a63148a 0x291610687da8937 0x1cdc3af884d0ea9) (w 0x7942744a638eb6 0x1d8452b87529503 0x126e413849a94af 0x2a0e3c789090015)))))) (q (q (q (q (q (w 0x113a512ca250ebd 0x2a16007859908fa 0x3c2ccc599089d 0x1fb424d8a878fca) (w 0x11bc1718a429513 0xd245428a891487 0x2a1624d87e50fda 0x12e2544c8e10eb9)) (q (w 0x102c5424a8b82d2 0x1fb45434a858936 0xb0c15e86e2950f 0x1d4c2448a88951b) (w 0x126c2058a86951f 0x2a1c21f8a80950f 0x2a540ca850936 0x79425c4a85825a))) (q (q (w 0x10843624a8783c2 0x438c4a918e86 0x2a5621586b89527 0x166600783a90b31) (w 0x202254bca8d0545 0x105254cc4f70a32 0x11f41d84a9b88fa 0x2a7626583628763)) (q (w 0xc341a488271485 0x126a521c9991502 0x2a2224dca430816 0x742521c7590916) (w 0xd9a540c1dd03ae 0x1d5a544c3cb0816 0x1d3a54fc7510a4a 0x2a7e54f851f0a36)))) (q (q (q (w 0xe41b183cb148d 0x2a8620f873c948f 0xdf454d4aa38eb2 0x159a523ca47154b) (w 0xbcc5144aa78402 0x28a2554c7170e0a 0x28a638b872705d2 0xe41b183cb088d)) (q (w 0x1c2a556ca2f1557 0x438b8aaf8852 0x1d8c3b586de9563 0x1b0c21087408ec7) (w 0x2aa446e857e9567 0x2374528876091bb 0x4c62bc813091bb 0x2ac255ac761144e))) (q (q (w 0xdd420c4ab18af2 0x26e455884bf156f 0xd8c1b28045138e 0x26e420c49c78072) (w 0x1fb4558c44d008a 0x2aee3f28ab986ce 0x2a55ec579144d 0x2b0645b8abf92c2)) (q (w 0x1c5c51482750001 0x2aec55e8ac1115a 0x1b412580ac9587 0x2aa406489b90afe) (w 0x1fb455a8045089a 0x1b646e87e506ce 0x2b0c03685791481 0xe1c1be84bd0996))))) (q (q (q (q (w 0x1b6523849b138e 0x1c5c46ec8210e09 0x92c11788ec938f 0x4ec364422f8afe) (w 0x271642189c49483 0x13aa55ac0dd0899 0xb0c1544ac3835a 0x1fb454e8a70958b)) (q (w 0x291c03684e9074e 0x1bd2036c06d0a6a 0x2a6a523c70905da 0x7f41984a71949a) (w 0x2b1e125811104ba 0x1c0a02dc76b00b5 0x15fc5144ac990d6 0x53c46c88d69597))) (q (q (w 0x26e403780430016 0x2ae450b85790f5a 0x1b426a837d09a2 0x150c0b384b891af) (w 0x2b365448a489573 0xd9c3f68a4d1561 0x7f402d4a4d9512 0x12b44e381e70afe)) (q (w 0x11bc20c8915095e 0x26e4064800d0366 0x133c53f8045008e 0x2b2c46141b386c6) (w 0x12b656087e90496 0x295455488ad14bd 0x36c005815f095a 0x131420c89b900de)))) (q (q (q (w 0x285c0d9838706fa 0x2ab45448a4d0af2 0x2a2446b8349159a 0x27020d9c06d0936) (w 0x26f424f43878fda 0x2622256c00114f6 0x12be33985970c86 0x284a256c5790959)) (q (w 0xdf41c384ad095e 0x126c1a484d509a2 0x13a21c3c1b300da 0x12b626280390a7e) (w 0x1b4257caa5099d 0x165e0d98387095a 0x190e2a081a309d5 0x2a405682930225))) (q (q (w 0x5060a0812c8153 0x15fa3f4ca2f099d 0x227c08788d78ec6 0x23640c28ac10142) (w 0x103c24d800b1586 0x295c20c8abb0af2 0x12b4267837d0b2e 0x61603681b3070e)) (q (w 0x103e38888210dfd 0x147c38188210e29 0x3941984915881e 0x1e1c12581fd065a) (w 0x61404f809b0afe 0x16bc52b84190936 0x12b4267837d0b2e 0x61603681b3070e)))))))) (q (q (q (q (q (q (q (w 0x2c53b809b158d 0x13ac0f181410afe 0x10640c280490346 0xd8452b85af0936) (w 0x133c1be85971576 0x1b40d98387095a 0x94c13486b080db 0x68e0ed84b8830b)) (q (w 0x2a0d9c2e50e39 0x84c382406b80d6 0x6ce0d986fa86fb 0x1221c3c0c30015) (w 0xe1e1c384ad8c86 0x22722cbc16b0491 0xb2c384464381be 0xaa60ce82a88f0f))) (q (q (w 0x1ae436881c30e39 0x15440df854a8387 0x13ac0f18a84837f 0x1bcc1318728913b) (w 0x7e60fc81d0937b 0x163a517c8070e29 0xba43904a4d922a 0x5f438c4a5f8e22)) (q (w 0x29de037800a82fb 0x2a1638a80270ddd 0x231e4638a2f0e25 0x1cea517c4f70a99) (w 0xba438d4a89883e 0x29c1244aa98e16 0x1e1c37040a78482 0x22bc3754787951a)))) (q (q (q (w 0x1b82556c6d50e42 0x15d453849a99352 0x15d41b24a7180da 0x1c1a55dc4c11563) (w 0x2b1e36e87291106 0x2ad2566c7190eaa 0x15dc0364acf907e 0x131c26684c11476)) (q (w 0x29c6538806d06ca 0x902511ca230db9 0x15d40364ad182e2 0x23ec37d406d94e2) (w 0x29c639d86d10e7a 0x28fa010c0210c9d 0x11a45514ad382d6 0x237c1a4802110b6))) (q (q (w 0xaba551c06d0fda 0x5b40d58a3f045a 0x1fb446f8aa30042 0x1f942bb806d0936) (w 0x8b627d87228043 0xada010c5790041 0xbb437f4aa38362 0x273c3814ad58e42)) (q (w 0x2b5e46c859e939f 0x4b256cca9f0b1d 0x1e343264adb834a 0x5b451f464d8cde) (w 0x237c0a7864d0cdf 0xd943f68047098a 0x1b4010834906ce 0x19361a4864c8f1b))))) (q (q (q (q (w 0xabc0e5816d15b5 0x13541b08049034a 0x79a56dca17018a 0x6ac0c08add82ea) (w 0x58c2628a7f0cde 0x2b6c2628aab08de 0x285c0638a490c9a 0x606036849b0f1a)) (q (w 0x193c323898b0c71 0x11c0a7866e8c73 0x12fc46f863906c6 0x60425e80390042) (w 0x606036867d00da 0xd8e38082ed0e45 0x111c22483bf13bd 0x191e41f8a6a8c73))) (q (q (w 0x11a43ac464d80da 0x12be0c084ae8f1b 0x277e0c08aa509a5 0x6ac0af81ff03cd) (w 0x126c25789df0a76 0x230a257c64d00da 0x11bc1a489df95b2 0x60425787e9142f)) (q (w 0x1d4c29287948fd3 0xb4c51389070eb2 0x132c1ca81a5055e 0x126c55584470c72) (w 0x12bc036864d0042 0x15ea0d2c7e90302 0x314169804906c2 0x1e3231cc83f089a)))) (q (q (q (w 0xd2431c8a27920e 0x22040a38a3e8c73 0x126c2698639055e 0x8403681810c9a) (w 0x18e6234875a828f 0x81c31c815f15b9 0x126c1a482ab05c2 0x31423781810c9a)) (q (w 0x1b40d2883f089a 0x2a7402384af0042 0x126c4cf87e9028e 0x79a0a3c06d0c9a) (w 0x72c44e418182be 0x6a415781a90f1e 0x51c036849b13da 0x113415584ee834b))) (q (q (w 0xaac222864a8557 0xefe1df89e0895f 0x51c036849b1382 0x216c2228aa28c9b) (w 0x51c25781a48fd3 0x51e326849b00da 0x21dc53584450561 0x111a0d2c49b00da)) (q (w 0x1b424d81a5077e 0x51c2638ab0834b 0x12be2ba87ec877f 0x69403682ab028e) (w 0x126c4cf8646834b 0x277a155c1a500da 0x2aec2378349077e 0x21221dfc147034a)))))) (q (q (q (q (q (w 0x13340a7464d8b4e 0x2b5c2ba81cb06ca 0x126c32383bf0b02 0xaac0d281470042) (w 0x12bc223402180da 0x122010c1470042 0x51e0d081df149e 0x69639187af0e01)) (q (w 0xaba155c9e7144d 0xd7c2bd43bf8342 0x108a323c049095f 0x159a211c35f08d2) (w 0xe140ff87ed82ea 0x220623784d314fe 0x52c0d081fb03a1 0x132c02482ab0022))) (q (q (w 0x3141a4888106b6 0x841a1844d1382 0xb5c211878c8557 0x134c0ff8147055e) (w 0xefa440c49b0692 0x22041ad804905ae 0x2704062849b0556 0xaae0108343089a)) (q (w 0x7460fd814703a1 0x7ee2b381d50971 0x74432348818a72 0x159a0a5c0110296) (w 0x14e402481c9070a 0x113406284bf0296 0x74615580210686 0x11c1e28aa705c1)))) (q (q (q (w 0x3140a5853903a2 0x12fc0108343089a 0x74c0a3414b8556 0x1b320e8c2af028f) (w 0x1da4323c25904b6 0xb5c1e288808ed3 0x126c155814b03a2 0xd0c22680c50682)) (q (w 0x684024414b8042 0x16c420f832883a3 0x7441ad835f09a6 0x126c1a4878d055e) (w 0xaae0b281e683a3 0x12be2d884af13cd 0x12bc16b835b0845 0x3141a481d10f1a))) (q (q (w 0x1c14176872683a3 0x126c0d182ae8847 0x68e0e885550682 0x68c25782d10b61) (w 0xd0c4e0844d0296 0x270450b414b8042 0x68e0a580210686 0x273a0e8c1a103f1)) (q (w 0x7e62c981a5100e 0xefa257c8bd0eb1 0x3141af80490936 0x7e428b8a8a9103) (w 0x22044f388c30b1e 0xd7c1a4846f0682 0x12ba1afc35d09aa 0x22ec1af8a21083e))))) (q (q (q (q (w 0x11341a4814b0346 0x11f401083431382 0x1cd420e87408297 0x1b9c09d86d08347) (w 0x76c0ef84b886bf 0x1d6427d88bc895f 0x1d8a197c32f115a 0x2b2c125857910c6)) (q (w 0xd2426986391452 0x14e41c281fa9103 0xd041b488810b62 0x32406d832f008a) (w 0x2704226800f0266 0x126c010814b0686 0x8bc51441fb8692 0x132c31c8149045f))) (q (q (w 0xd2419781fb097a 0x10c0998ab50022 0x113400780c901b6 0x840a583431382) (w 0x5d425c41338936 0x133c26a88c302ce 0x52e1a4846f0682 0x5d6510841f1485)) (q (w 0xd24099814b06ba 0x11f401083431382 0x52e20f88948267 0x841a18133088d) (w 0x163c29281a48267 0x7ee17082ae834b 0x1fb21a0c5750265 0x294c23785ad0402)))) (q (q (q (w 0x27041a0864d14b2 0x12ec26380210686 0x51c0fd43858266 0x126c1c285810aee) (w 0x841a1844d018a 0x131c1a08369008e 0x11428041478266 0x131c007834106d2)) (q (w 0x841a181470266 0x279c0e88048828f 0xabc0e9832c83a3 0x22f449086d683f7) (w 0xe1445e86ec870b 0x1ccc20e873e870b 0x15dc45d838489ab 0x65426a45018692))) (q (q (w 0x140426684c314c6 0x11bc4e081330682 0x11f40108343028e 0x51e2ba83688267) (w 0x841a18133088d 0x11040e289dc8043 0x126c03683cb06ce 0x10fc4e0406d8042)) (q (w 0x102c01041338042 0xac4197822e832b 0x230c25e84cb0292 0x126c1a4847d06d2) (w 0x4cc03680110882 0x3b407380eb0086 0x841e5819508da 0x654099834902ea))))))) (q (q (q (q (q (q (w 0xf2c263814680db 0x1b2099c06d0042 0xf2c1b441478aea 0xac20a4c1470042) (w 0x1304530846d01da 0x11f40a38149099a 0x11041e5849b0266 0x1bea036c06d0042)) (q (w 0x1caa099c6d102aa 0x232c0be414787d2 0x1c9c16586f08293 0x1b44b5841482eb) (w 0x1d62010c0210796 0xb82036c7530ffa 0x16fc30341958396 0xac40ee82b4845f))) (q (q (w 0xd0602389ba865f 0x7de2eb860d03ed 0x209c1a1c535132d 0xf2e413888886cf) (w 0x1e0e280070561 0x277407683c108d9 0x1e3c0e282b1089e 0xe8c024443f818e)) (q (w 0xe8e2248447018a 0x13aa24dc36f068d 0x14060d8812d03c6 0x1d823f6c9dd0891) (w 0x147c56a44238846 0x22062c9858f139e 0x1aba025c6170095 0xa8a44ac26704e2)))) (q (q (q (w 0x20b244ec2c3041a 0x94c37d482d8326 0x94c37c48c38dce 0x26ee214896b8dca) (w 0x1ab24efc0050bb9 0x2a50bc26d04de 0x289e04f8a2186de 0x23c2514c0730821)) (q (w 0x21f43fe4a4f8276 0x262c375487d8a4a 0x1b5a530c87d0daa 0x262e53086ed1316) (w 0xd62530c2750481 0x223219ec3df067a 0x258c37f4a6b87b6 0x11bc2bf825b04e2))) (q (q (w 0x1bfc47f86bc92c7 0x92c12d827105c6 0x1b544b1857f0b26 0x142424b487d90fa) (w 0xd642534a7f86ae 0x2a82001c00302a6 0x54e4c5887d0af2 0x278243ec829094d)) (q (w 0x2b0c005498b85ae 0x105420b836f013e 0xdbc1818ac09517 0x240c35a4a9d84ea) (w 0x13b2550c46f0dee 0xfaa0e9c56703a6 0x24e435c46318c62 0x92c12d82710df6))))) (q (q (q (q (w 0x249420f871d0afe 0x110c15a4aa392be 0xf561ea84a2954b 0x27740d48aa509d9) (w 0x2a9e21686b4954b 0x29b2552c9e71549 0x27b410281a9034e 0x279c2378579154a)) (q (w 0x1644171832c840b 0x81428b85550aae 0x15e4324420593ce 0x99c1388aa1040a) (w 0x24942bf824b04b6 0x23ba102c1531546 0x81421686ad0af2 0x29f2102caa308de))) (q (q (w 0x27744f687a10af2 0x11bc10284f30a1e 0xf42102c1531546 0xe9c1f6836108c6) (w 0x258c36a43618a1a 0x54c5518361040a 0x15e4483420589a6 0x19264f389e08aaf)) (q (w 0x194437048ef86c2 0x23ac1338895124b 0x155c2bc80010afe 0xb8c47749639546) (w 0x436588ef8b26 0x8142ab89630af2 0x54e26981531546 0x126a102c42d0d79)))) (q (q (q (w 0x27744f645578752 0x69c3c7864e92c7 0x1e0c066804908da 0x1a4c33d85170ede) (w 0x69e4c5882b0d52 0x220c0f689570e09 0x155c53f81a70e2e 0x84244847708f2)) (q (w 0x69e23789550e82 0x7b642d80c70c9d 0x145c2768193054d 0x1c5c17482bd104a) (w 0x155c22780b303da 0x8423781a7074e 0xfac0818486834f 0xb8c2c941ed8ede))) (q (q (w 0x14d42d881d29057 0x20ac4c583a707da 0x74c4b7871683a7 0x69e36d8727034e) (w 0x74e16882ff1111 0x2cc001819d054d 0x334162846d0892 0x189430284d70f06)) (q (w 0xe244876f0bb6 0x9d442e81510481 0xb8c2c682f30e0a 0x113c4dc8416833b) (w 0x6740018045074e 0xddc237847708f2 0x29fc35486930cf6 0x69c4aa81d30e2e)))))) (q (q (q (q (q (w 0x1b6c3a084d30912 0x1c120cec1530ea6 0x9d445b42a792b2 0x164c41082e30e0a) (w 0x155c29a8ac30c9e 0x69c0e98717033a 0x54c010875309a6 0x204c382419d8af2)) (q (w 0xe9c4f341a78e4e 0x121a0e9c85b10ee 0x3d63b783eb01ea 0x193c162c0c70c95) (w 0x6742bd43ed8aae 0x20ae29a8a8a8c97 0x69e3788175034d 0x279c17f887707d9))) (q (q (w 0x438b882b034e 0x69e1b0802108de 0xfb633c8a070c9d 0x1c9c45783670e2d) (w 0x54c0ce86db0de2 0x192c0d388ee9057 0x67436d86f10276 0x28dc41584d302a6)) (q (w 0x1b20cec153033a 0x69e237841506d6 0x192e3a9887f0eb1 0x54c0ce81a7834e) (w 0x7b631981ec833b 0x11e453f89550f09 0x11bc3f6874108ee 0x122435486930cf6)))) (q (q (q (w 0x3d23c2c0c5019a 0x25543c186330fa2 0xddc3a0845d14fe 0x122435486930cf6) (w 0x1d4c36d8785019a 0x204437840f589a6 0x143c32d80f50af2 0x13cc36d87530a8e)) (q (w 0x54c0d38153033a 0x25542f4800281eb 0x1d0423b847914fe 0x1aa4349867b06ee) (w 0x29e423787170912 0xe06687170db6 0x1c5c16e87f511b9 0x121c3e883ea85bb))) (q (q (w 0x29fc4aa87830c66 0x1d021f5c48908ba 0x3fc1f585e98af2 0x25bc393800105ba) (w 0x196c28680cd0006 0x19ec26983770a8e 0x156c36d87530d52 0x3d438b819d0aba)) (q (w 0xe0a981a702a6 0x52a07ac2e3056d 0x71a0a9c0030996 0x24a44dd419d8752) (w 0x14d456141a78afe 0x52c2bc81a6838f 0xb7623780030996 0xfae00184cb0346))))) (q (q (q (w 0x143c1b344d38af2 0x22722aec46f12c6 0x17541798777105a 0x132c28787350856) (w 0x18ce38b86f10006 0x6b40c082e30fb5 0x30c327853503fe 0x111c05983a70092)) (q (w 0x18cc4ee87ed1212 0x1bc42ae8717041a 0x11bc00183eb09a6 0x275c3ac40c385ba) (w 0x4844f241ad8ea6 0xf7c07e80510c16 0xa7c03687f70b22 0x1d4c29286a90d26))) (q (w 0xe7a07ec75908ce 0x137c2c883df0096 0x1e341a9834d00da 0x15e437880fd0e2e) (w 0x13ec29281ad0e82 0x1cd424480c30eb2 0xb7434986a90ea6 0x12e00184cb0866))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,139650057699387),(1,628948502250169395357303505023),(2,15089733908562725355524),(3,999919526551707802),(4,1153058409979240617),(5,13020446866),(9,2039860),(10,1116998264529788969),(12,210470662604424519479910858758),(14,1148554810285080777),(15,25692699171557228115312659),(16,129758010237125),(17,680079282022047797),(18,13423018121),(19,92367500042293),(22,11953868503918762827842),(24,11275534473),(25,13423149193),(26,12080996517),(28,13624737989),(29,15089778950057228369924),(30,62129789542448),(31,1148550411634155686),(32,7084252369969044684936),(36,13691617436),(37,628948502250169395357303169119),(38,7181320242),(40,1824000732051931142),(41,30789882683409),(45,1116998272919437369),(53,106663500767381),(65,10182981046451145187346),(71,98966449619093),(72,954862087519248530),(73,954862087519273109),(76,1252017190694215698),(83,855784545655660693),(84,6235702142578405310600),(93,1845904795555053733128031566872580),(103,139651399532665),(105,15620274852792437035315044083107495942),(106,18776988476590778013625610171626602500),(107,292768064398032925),(110,12483518613),(112,121508518387863),(113,64079857652126527008161928),(122,102815746965567),(125,571987942693027871),(134,10625612834976808796184),(138,7416455909926107357334),(140,7248076835),(145,62129789575237),(149,7121289991998452179101),(152,139650124464249),(153,7822239234750920949799),(155,14227283985),(156,292764765124894758),(159,10773132750418941878306),(160,779216205366214819),(163,954873079749312593),(164,9371810782839703068731),(165,14228717689),(166,98967590576290),(167,98967590600869),(169,5152346130433387686767033265938553),(172,1324087979945549858),(173,1324114368224616482),(174,83418980899165915859558418),(176,855785096552456355),(183,1071983718196240547),(186,1116998272784728125),(187,62129588314185),(189,109963243364404),(190,9371810782839703584831),(192,8781505959783380099235),(193,7674750865952830988453),(194,819738703185780789),(202,864795044384907420),(203,17780331217934466373546237974989029380),(206,1071985918628880557),(209,136353670561912),(210,8633941017688607088734),(211,1117014766801813625),(217,7822284278442500808763),(219,1369155862660472872),(220,279807698286521398665425240068),(222,1369155863465828392),(223,62129789599789),(224,292764765124861984),(225,64080152745987958593191996),(226,104466155413658),(227,132506990764195),(232,8707782043230314725532),(233,71335294313372198815359139),(245,1085498367583641769),(246,65134443656097022316911044855085531142),(249,1369129474381414440),(250,1369155862660481064),(251,277322145214811608854143565830),(252,76775645036632211314434142),(253,9445602264933595570360),(258,126454038732902),(268,62129588052009),(269,1144046262183952436),(278,128655746244672),(279,11031450212346624000004),(284,252231819259592726),(286,3136239259495308869657),(291,855784545856987286),(302,864791194214801465),(313,292768064599425049),(325,1121528811856863416),(336,163834346430501),(339,1117014761432326198),(340,737844302162181460226912567322),(341,8781505963632073457833),(351,423388948615307290),(352,265743167897444377),(354,1058466321707524243),(363,112162871140533),(365,112163139592373),(378,8523309087),(379,1153061708312879287),(380,193137991266184148705677017094),(399,382841706011574297),(400,292768064398073904),(404,954869236425367636),(407,12617998490),(414,1468225710895726663),(416,14832795821),(417,132506923286715),(428,1468216364308684866),(431,954862088324022309),(432,8892389109851255054537),(433,8633941017688607113279),(434,116561655931074),(435,132506990764219),(436,116561924391109),(438,9187383865151929393302),(446,1116992771199557683),(448,71334740848004541286244489),(450,1053941280126369860),(451,631420755329857318444950896795),(459,1085496718383702182),(465,8191345281054673428652),(472,140754602909887),(476,508965588677615657),(479,104466222637229),(485,129758144200891),(490,495452590436917327),(491,62129655504975),(492,8560194582591139291289),(502,5030626912499608419520319648317560),(507,2089298664070889265111775794298884),(511,14757800629119163580434),(513,180758892735751273004128059396),(515,292766964684890131),(519,8486340043501166444638),(525,140202431004822),(529,9372062987717371166783),(531,19647332217233583016042533),(543,999919526551707795),(559,1468216364308684869),(563,7181082669),(564,15435915332),(576,995399983804268701),(578,57430913249700211296395362),(585,18776927656597554358921924727409786884),(589,111064164892867),(598,1148547663123808412),(599,15503769771),(603,1071983718397452454),(618,131955624050800),(621,139654687866964),(638,140204444623070),(639,17181958366),(640,1062978717226401955),(642,7584202829),(643,1459212463790161989),(648,16108069098),(649,495452590437032015),(662,172882053737965714429857608114666477846534),(679,1148521271623344298),(683,1058466322445795523),(688,15839617191),(695,306277763768557604),(715,104465886896278),(716,8670969635271498817722),(731,14351864145614343290884),(732,14315015698961427202052),(733,14499438098204019703812),(734,130857387499686),(735,14647012050793696116740),(736,1703885825068828578298268649308164),(737,14942159955973048942596),(738,14610163604140780027908),(739,1842015130561413126),(740,486421748863377444),(741,59377990410281),(742,116560447348790),(743,188186230592470735450714275844),(744,1805986333542449158),(745,14942204997467551956996),(746,1116958684661334040),(747,1751943138014003206),(748,810740300024062005),(749,1783468335405596678),(750,15052948534298516406290),(751,3186983),(752,8523489359),(754,3219733),(755,3252501),(756,136351589531732),(757,2285845),(758,12961230606964265139170224062291116038),(759,3219739),(760,8523571262),(762,990912328102273181),(763,72845197051658138817970329),(764,3318049),(765,12819267636),(766,3350821),(767,3186987),(768,3252519),(769,3187007),(770,3219755),(772,3285291),(775,130857454854313),(778,140203504656538),(779,3219787),(780,14027415752),(781,999919527357005970),(784,2679109),(785,1765453939715137602),(786,3252551),(788,2711877),(789,3318091),(790,6936818014670272815186),(792,14315177848892333588552),(794,14124447072712326717601454937149063172),(795,1148550412104114359),(796,1144042963648626756),(797,130857655943355),(800,1787985129843777570),(801,9445602264933326889115),(802,3187055),(803,864783495552507959),(804,8670956115125022998715),(805,9150639029325103300702),(806,140204444623035),(807,1116999371088609400),(808,106115422937241),(809,6715425557287482589209),(811,1148550411768807614),(813,132507057873052),(815,1153061708312830135),(816,11208024134),(818,4899495972),(820,1071985916682657962),(822,69826169856062),(823,127006143709347),(825,1153061708111863998),(826,1085498367852232860),(828,1071985916682657955),(830,129758144553147),(832,8892402629444485013660),(835,986391685037899933),(836,508942495980642345),(945,9150449851756031451193),(946,864791196093849657),(947,6715371514092491055158),(948,864791195288543289),(949,9150449851756030926901),(950,13289054361),(951,1765453936896114694),(952,193138594659056679163395096580),(953,2089281327771555914135819929124868),(954,15503966409),(955,69826370822199),(956,869299194237984922),(957,69520319015335080343437364),(958,1541626551262151142884897198227460),(959,1062978719374139562),(960,8855491124149307170868),(961,14499483139698522718212),(963,105565599989821),(964,71637525768281353465708699),(965,292768064330965030),(966,1117021365884354628),(967,999920078253678739),(968,1067474072664383642),(969,9187383865151929393300),(970,7382851658),(971,1085496718316355754),(972,1121523314097201315),(973,508967238213845034),(974,62129789820970),(975,1769969080590188548),(976,7248601124),(977,53881774612516),(978,32439351549988),(979,2449691),(980,116554340130821),(981,127007083274406),(982,15503794326),(983,69825297129527),(984,1148554810352296158),(985,869299193969549462),(986,1148524020402397338),(987,7584145444),(988,8523472958),(989,572015983460925478),(990,4685765759488022167590),(991,130857454854345),(992,884741),(993,869297544769233046),(994,127558852591785),(995,130857723322555),(996,6912786470),(997,7382818886),(998,106115154387094),(999,1148524020133961878),(1000,69825901346895),(1001,8781519478278843605158),(1002,986392784549527699),(1003,116561118691392),(1004,98959737905157),(1005,279255616047169562),(1006,828762948092846230),(1007,8560118005452407857288),(1008,1148550411634417830),(1009,1153061707239137463),(1010,121510263562434),(1011,132506722296006),(1012,71335294331400890976002211),(1013,132506722295971),(1015,140754603065537),(1016,2398342472200383512598),(1017,6577299529),(1019,69826169856038),(1020,62129655324720),(1021,62129789829193),(1022,69826169856070),(1023,8634076146023561445530),(1024,8634076146574323974338),(1025,16175128745),(1026,1044962120432017571),(1027,69826572542046),(1028,508967238280683561),(1029,936859236566106183),(1030,60480052191267),(1031,824251651280019592),(1032,59380540547113),(1033,292766964819337252),(1034,62129588461638),(1035,14647124667723489001476),(1036,1121496923267866760),(1037,8120705077),(1038,8120623157),(1039,130306960498860),(1040,69825297080375),(1041,869299194237984938),(1042,69826370871355),(1043,15839617215),(1044,1818695),(1047,62128984334409),(1048,62129319878729),(1049,140203504943291),(1050,8634076146023561093267),(1051,292768064330965014),(1052,508966136890007593),(1053,140203236507838),(1054,9408956502256828268731),(1055,15705137349),(1056,15705358435),(1057,102266795630643),(1058,116561655840826),(1059,140754603065531),(1060,140754603090107),(1061,15906513096),(1062,62129588461641),(1063,1157531219791372454),(1064,864791192536858683),(1065,864791192536989755),(1066,1040437629546848425),(1067,1040435979876753577),(1068,14966317166),(1069,1062978718233223331),(1071,116558434082900),(1072,1153058407294894249),(1073,104465954169001),(1074,106115624263849),(1075,7584202800),(1076,10805797016),(1077,8523751527),(1078,1144046260975362132),(1079,15503794345),(1080,140203706245310),(1081,1153058407294771353),(1082,13490479254),(1084,14899814595),(1085,1622111),(1086,122052703698982),(1087,69826169856094),(1088,76775645018617812804952158),(1089,463906499706937385),(1090,116560313409685),(1091,1053958868621434964),(1092,129205368488123),(1093,136905171460265),(1094,12175256455500821782597),(1095,136905372475561),(1096,9445818464106941358256),(1097,14631469149),(1098,810731503931039785),(1099,8120623145),(1100,8523276319),(1101,12349530262),(1102,34088820318250),(1103,7416419872882147139732),(1104,923343489412268188),(1105,995412078767874228),(1106,292768064666509337),(1107,1342104578082299938),(1108,7584104484),(1109,1058466322244468931),(1110,1515641),(1111,35738087759913),(1112,32439351549993),(1113,9187311813598091051032),(1114,1080994768224878794),(1115,104465954168979),(1116,16644636824),(1117,16108044397),(1118,7248633924),(1119,864793395251372126),(1120,70125113957525223174865049),(1121,7822239241349198676025),(1122,4169450608248899780682),(1123,8855491099960185708638),(1124,139653681234029),(1125,864791192536604731),(1126,108863866208402),(1127,128657491050589),(1128,423388947876945945),(1129,62129789821002),(1130,77380144857966264442167465),(1131,1116998272919437433),(1132,16040362147),(1133,128655075156022),(1135,990912328102273171),(1136,7584104516),(1137,292766415130648624),(1138,136354072559709),(1139,279255616248537126),(1140,819754099503210553),(1141,100067639099513),(1142,864790095776915513),(1144,876580),(1145,1226688005682106470725624383795413841875091460),(1146,15121510078609214046209153087049875460),(1147,58830784970802),(1148,571989592027619350),(1149,572015983460802601),(1150,986391685037899923),(1151,104465954168985),(1152,106115624263833),(1153,14899667097),(1154,127007083389081),(1155,105565197238393),(1156,1058467972988494019),(1157,571991241295061042),(1158,130857387499689),(1159,126457461932231),(1160,69825095802935),(1161,70124486750212318741995656),(1162,72544035516921251648888926),(1163,119860995498074),(1164,139654621462654),(1165,572019282264154167),(1166,13423247412),(1167,132506923622601),(1168,59378191736873),(1169,828762947018981512),(1170,7121267470150010355764),(1171,69825297129503),(1173,382838407678042141),(1174,508958441114017824),(1175,8523358239),(1176,1121527164602491046),(1177,1148524020133863590),(1178,136355146301539),(1179,292768064599400473),(1180,106115221610649),(1181,136902151168153),(1182,119860459299015),(1183,132507124949193),(1184,1153061708312879291),(1185,16710795271),(1186,999915671146381336),(1187,1153058409979633848),(1188,136900472635432),(1189,9150639029325103300719),(1190,752701396206807393104721936416),(1191,62129319616553),(1192,98966248038452),(1193,571992890763837465),(1194,6912581673),(1197,1071986469458370723),(1198,59380540809289),(1199,116559507824680),(1200,104465954168995),(1201,8670969634171584471212),(1202,130857387475127),(1203,423388398255300637),(1204,571992890763812889),(1205,7379517383580169338937),(1206,8523669583),(1207,69825297129531),(1208,6912884786),(1209,9187343342101668200501),(1210,136905171460297),(1211,12886220949),(1212,3136216738748392947737),(1213,265743167897616404),(1214,100617462005913),(1215,1148520721666203814),(1216,35737819324452),(1217,571989592027619366),(1218,837761893560393765),(1219,100065961246871),(1220,1148547113099509926),(1222,8560244123836442230920),(1223,140754603040958),(1224,140754603040951),(1225,864795044384964757),(1226,71031476303366914473025685),(1227,130857655845051),(1228,122060489261253),(1229,16107839691),(1230,1080985971058180305),(1231,104466222637219),(1232,126457259802709),(1233,140200082071715),(1234,8855337936885958631509),(1235,35737819324457),(1236,8855473085561542344762),(1237,126458065518694),(1238,8486367065102487978086),(1239,131951596798037),(1240,126454038577237),(1241,7248601156),(1242,35738087776281),(1243,7084387493902797701172),(1244,102265051635863),(1245,900819993112813625),(1246,9371810779537410564153),(1247,1148554810285146331),(1248,15839617226),(1249,128657693171906),(1250,102266796671027),(1251,9150422830154710450270),(1252,127558852534438),(1253,8120705079),(1254,855786745148817573),(1255,9372026958920352137279),(1256,589317796381210907221628854435),(1257,1153061705091571862),(1258,130857454854335),(1259,58830784995401),(1260,104465886945433),(1261,103915929772194),(1262,121510733455532),(1263,222854597576037129198608891908),(1264,8670956115124821655739),(1265,869297544769233062),(1266,7382851626),(1267,112163139592379),(1268,140754603008190),(1269,136901614297225),(1270,8670969634721742938284),(1271,409874300838428698),(1272,1040432681274646678),(1273,1148548761762881719),(1274,9408956502256828268736),(1275,104465887043753),(1276,129758144454851),(1277,869298094726373530),(1278,130857387450534),(1279,292768064398073888),(1280,1071983716048584850),(1281,140203236516023),(1282,127006948999314),(1284,7121271967703197057160),(1285,104465886945430),(1286,17114652855),(1287,140754603065527),(1288,6936804533563641110676),(1289,1148547113099706558),(1290,941365035351441603),(1291,756688308402659385),(1292,112712626946228),(1293,72846562340426815028764842),(1294,1071985918763180234),(1295,986391134141128853),(1296,110514274582674),(1297,9371756729744812286055),(1298,9372026979810939306110),(1299,905332938790682775),(1300,120960574849045),(1301,8634112153377686962244),(1302,1053968768722862148),(1303,62129789820976),(1304,77078171666487937177477303),(1305,72542633564370551889068094),(1306,60480321019942),(1307,9372062984418702459000),(1308,1080966173673971770),(1309,9372026979811342057640),(1310,837761898191462453),(1311,102815478612131),(1312,819747494782476325),(1313,1117024664687673412),(1314,34088820318234),(1315,7084387493899240202298),(1316,1148546562605670597),(1317,9371999958213175083134),(1318,8855473085561676226654),(1319,7181082665),(1320,139648178307193),(1321,128107333427397),(1322,1144050657009238142),(1323,1144050660901961848),(1324,9371999958215322828926),(1325,102264782626874),(1326,9371900854832117121176),(1327,8486367067297953923135),(1328,869299193969549478),(1329,9372026982013318267006),(1330,9372026982012110307454),(1331,9371900854832117121108),(1332,986394983572717723),(1333,12175278980096028401733),(1335,1053964373361123525),(1336,70730646904592900950057044),(1337,9371765743541136859193),(1338,106664910143639),(1339,106663500800151),(1341,837768498012176421),(1344,1062954528037773476),(1345,8670969634721742938274),(1346,8855274923878597517424),(1347,15503769791),(1348,126458065264742),(1350,105565196361787),(1351,1117024664419237956),(1352,139652205052030),(1353,1144016572014461054),(1354,116558433779785),(1355,7084360406326214803498),(1356,508965588677697577),(1357,17114554566),(1358,905332939461943477),(1359,1080992568865448047),(1363,105563317805120),(1364,7379562422875380580415),(1366,8486367064002170503227),(1367,109963646017594),(1369,136353670168696),(1371,126457260556438),(1372,140203236311209),(1374,1144050659089514622),(1375,873802793664045202),(1377,130857723322531),(1378,265741518428782618),(1379,76773873915000756676386875),(1380,1080963974650716214),(1382,76775275912596254239293566),(1383,8634067138823836876949),(1384,127006345199799),(1385,102816619462819),(1386,8486367065098930667583),(1388,1080992568865448030)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475392,get4 s2475392 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475392 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x68a036c1350551 0x30e00184cb02a6 0x278433489e71329 0x23fc45c40fd8822) (w 0x1f0c38d412184fa 0x92c131896b013a 0x15e4372857f1172 0x54e00184cb0186)) (q (w 0xb8c55481210df1 0x54c38585931042 0x54e02580030996 0x8401c85f50cb5) (w 0x54e2148152835b 0x196c1d489dd0be9 0x19e41f6864f0a1e 0x15e41d380fc85bb))) (q (q (w 0x7144ee81ad11be 0x145c17182dd018e 0xc265858f0b26 0x30e0a980c30096) (w 0xb8c39381210e09 0x132c2c9896f1042 0x4862bc86f081fb 0x1c5c001804b01f9)) (q (w 0x192a001c1530186 0xe025800302a6 0x12e0b088b70015 0x21fc39840c384fa) (w 0x5140c340fd8e5e 0x8342b941538512 0x3140ee82b082c3 0xc48c41ad8d0e)))) (q (q (q (w 0x33e26580ce84fb 0x9f60018abd04f9 0x9f2144c0630105 0xe0018761019e) (w 0xf2a067c86b0e7d 0x107c067427d8396 0xc52b82dd9512 0x2340178922873f)) (q (w 0x15e440d86ee811b 0x1baa1e5c86b0e4a 0x98c37f86bd011a 0x15fc4e5842d0496) (w 0x13441cf83cb0e42 0x2360018a57099e 0x30a1cfc15f1411 0xb72061c41506de))) (q (q (w 0x10b436042dd8af2 0x81643582048797 0x1c0c1f5c09d0f99 0x1bbc1e5857f04a6) (w 0x94c1f586fe8797 0xf2c43586eb0afe 0x134452b808d05ba 0xb741e582050006)) (q (w 0xc0468a5709a2 0x4c60988a56811b 0x1bca102c08d0006 0x295c39482051036) (w 0x2952102c08d0006 0x1344102813107d6 0x234528808d0006 0x23fa001c00314ae))))) (q (q (q (q (w 0x217a046c97d03c2 0x18ac3094131883e 0x1ec00c4205911a 0xb7604d800a8033) (w 0x26da1e5c47d0b39 0x11f441943ed8f4a 0x157618385a289a7 0x69a2d1c6790015)) (q (w 0x69e2bc89070996 0x107c48186470df5 0x15fc0a581310996 0x69e001847d034e) (w 0x17d623e83b10cad 0x1b42319c47d09fd 0x243c20a4647915e 0x15e40a5464b888e))) (q (q (w 0x69c2d585f48c9f 0x14ec3f741a78006 0x1c1404a87f08cd3 0x8343618903082e) (w 0x1c9c38b8121126e 0x69c001859b05c6 0x1a1e001855510e2 0x167a3c2c8830e09)) (q (w 0x1a1c2fa47ed8a76 0x220c15345f58006 0x107439a84cb0db6 0x1d0438b87270b36) (w 0x17d4319855510e2 0x69e0d387530006 0x16ac3f68003060e 0xc1868003034e)))) (q (q (q (w 0xc23e80030cae 0x1b1c0aa86ea834f 0x4cc47386fa854f 0x14ec2ae41338e1a) (w 0x15763c287528aab 0x202a2fac0dd0821 0x15044384633805e 0x80c1954657860e)) (q (w 0x69c32b85b48d0f 0xc1c2d246578006 0x1fbe2fa84488f0b 0x1fd62da87850005) (w 0xdbc3ff480b834e 0x118c20b8a9b1372 0x133c00187ef08ca 0x69c32b85110042))) (q (q (w 0x1fbe1d38a1c8caf 0x1ffe00185411015 0x267425186330261 0x13443fa8a890a2e) (w 0x844208657099e 0x133e0d387ff0a22 0x18ce2bf85790ec5 0x133e00184cf09fd)) (q (w 0x231232bca310b49 0x2b0c1c347638922 0x113c1e08448870f 0x1baa3fac06f106a) (w 0x108435847ff8912 0x302415c6fb1017 0xc3c2d247a78f4e 0xf4c10281f2905b)))))) (q (q (q (q (q (w 0xce4033822e840b 0xa8c2b9811b0542 0x1c1410982e5054a 0xa92033c6930cf6) (w 0x8be10982bd05ca 0x1c9a033c2bd00cd 0x195c3db8067060e 0x135c3a98489151e)) (q (w 0xc2d2875d0e2e 0x1f6a033c4cf034e 0x4fc17380b50422 0x17f401d85c7000a) (w 0xcdc1e9888d0c5e 0x1edc2a58763076e 0x1e343cd81ef0332 0x1aa4349867b10ce))) (q (q (w 0x13d43a985190912 0x19c05ac7270eb2 0x10cc3ae84d102e6 0x4fe0d384cf0e2e) (w 0x81200cc0810031 0xedc3db87630376 0x13d42a6854b1486 0x10cc3ae87590a32)) (q (w 0x1d4c102c31102e6 0x69c2688067027e 0x15040014067899e 0x5cc05a406780ce) (w 0x10cc3ae871709a2 0x2d626781a700ce 0x134405a80670409 0x19e2678753034e)))) (q (q (q (w 0x2d622380e1089d 0x1d0a070c24f0de1 0x2d209fc73d0a4a 0x28b2102c415121e) (w 0x15dc00042e786aa 0x8161028416899f 0x8122fec0011089 0x1cda32bc067098e)) (q (w 0x10743a14833883a 0x16a43f148358e6e 0x21162bb80668fc7 0x1cda42eca390e31) (w 0x217e43587431062 0x298c43589a5019d 0x2a7c28c875a90cf 0x211432b8a3a90ef))) (q (q (w 0x23761e78514918b 0x219a46fc4cd0409 0x2a143af48679176 0x239c4358a2291cf) (w 0x23be20e873291cf 0x231603388df1189 0x1c9248cc3550e65 0x1b643778923915e)) (q (w 0x161c4d149298e2a 0x10541b784ff0016 0x19c1028417013e 0x1fc43664587918a) (w 0x24a428188110d92 0x16a43bd89c51352 0x133420b809509fe 0x19c4628587040a))))) (q (q (q (q (w 0x277a2c3c8450cae 0x13344d04657826a 0x211439d80670002 0x1bfa3bdc5870e22) (w 0x2ab445887e3049e 0x19c46f86eb0daa 0x161c422877b0e22 0x2022033c0670aea)) (q (w 0x1fec39b458789ea 0x1f8e00087108ef7 0x226a3f8c9cf1465 0x20243714845813e) (w 0x108435a48c58d8e 0x19c146858891bf 0x15ae1e3856a9253 0xcce07680e70665))) (q (q (w 0x15aa4abc0670b11 0xccc236456b879e 0x6cc09943338ad6 0x1c744b486e68267) (w 0x1e9a2b5c7430d72 0x26dc1f682a11256 0x19b417a82a3054a 0x2714546857307f2)) (q (w 0x9cc35e43ed9196 0x1c443aa872114be 0xa5414b8a5c8f4f 0x15dc03385891257) (w 0x299c14c856a92b3 0x5f441b497d8e1a 0x12241f687290e0e 0x92c0008299050a)))) (q (q (q (w 0x261411143ed92fa 0x1acc4818299138a 0xfb438482cb0842 0xfb6125843312fa) (w 0x19c2c48417012a 0x1f8c14c87a692fb 0x19c2c4824b12fa 0x25664ac80130aee)) (q (w 0xc7a4bec31f0d89 0x10141134985841a 0x8345468573093a 0x624279812f080b) (w 0x2afc0f081c703fe 0x262e20b809f0016 0x182427982a10809 0x30428b85f309d6))) (q (q (w 0xfe417a88530fb6 0x10cc54b81930ae6 0x232c244820d09ae 0x1ca2060c4891316) (w 0x227c2b580c112fa 0x204a060c001041a 0x240c44f86f514f6 0x1c2416584210d66)) (q (w 0x3ac07380c10e1a 0xf041d6846d019a 0x105420b836f016a 0x15dc2c18013040a) (w 0x39e4ac85ad00ce 0x240c04a88370dfd 0x297c00989b1082e 0x39c39d87550e42))))))) (q (q (q (q (q (q (w 0x24a2073c9590b5a 0x16b44ab40eb8b5a 0x1c8a075c0eb1256 0x1f6a202c71b13ae) (w 0x83417484490166 0x15ae386871d0dce 0x1084365802f0d65 0x13cc2af88110726)) (q (w 0x36c1d681c70182 0xd140058045019a 0x814442806f1372 0x4c2248999088e) (w 0x15ac2c48417082a 0x15dc07580e700ce 0x5f4011841680df 0xc7c36289030e0e))) (q (q (w 0x1d0c39486f3041a 0x15dc075806f0e32 0x1ca44be86f28047 0x242a060c74300df) (w 0x240c37f80db849a 0x1bac106831f0d7a 0x1cec3aa872114be 0x3ac2bb80230e22)) (q (w 0x17ce1aa84688047 0x254c35888830d59 0x105a304cac711be 0x9ec1488449130e) (w 0x15ae2b587428fb7 0x1b844a988f91165 0x105c04a83ed0dc6 0xa6436243ed8496)))) (q (q (q (w 0x15ac1f68a930842 0x8c07580e70fb6 0x271448586fe81cf 0x297c3d389030522) (w 0x39c1f6c24b0eaa 0xe4a011c0eb0046 0x39e0178999133a 0x1352061c3030185)) (q (w 0x8c51d80c310be 0x19c073820481d7 0x1b0416189788ad7 0x21ac4e286ef0e06) (w 0x8c42e80cf01d6 0x30c1288706819f 0x1fc42f820d12f6 0x1b143a1875f0de6))) (q (q (w 0x28ec42e856b019e 0x26c2061c0230aee 0x1cec2bb87e30ad6 0x28ea061c0c30046) (w 0x1622067c28d052a 0x8c06180eb8b66 0x182409940c380ce 0x92c13d828f0522)) (q (w 0x1fc443580c08267 0x239c1428299138a 0xfb4067885d0266 0x8e01180c3019e) (w 0xce432b40c189fa 0x1bac4c286bc8187 0x4ce388873b0e42 0x304011801d0409))))) (q (q (q (q (w 0x3062d485888047 0x9ee37388b10da1 0xa3e12682510d69 0x1ac21f6c2970b11) (w 0x162227ec6b505ca 0x2614362456b8532 0x1d0c39486f30e32 0x1b7c49b86b08c13)) (q (w 0x1e9e27a87fa8caf 0x1b1437989370e51 0x1f8e1748a328fb7 0x1fc639187a70e35) (w 0x214e20b8a270829 0x1cba441c9af0e7d 0x1e9e3a8874f0f4e 0xc72459c5210edd))) (q (q (w 0x2302465c05500ae 0x73c40f48c18526 0x22361da888c903f 0x29aa3b5c21d0ed5) (w 0x16ac2aa48f9876a 0x52614f81488aab 0x2b122ccc5991211 0x128443b4929841a)) (q (w 0x54e101815290ef 0x7a046c2790119 0x8344bd401f87f2 0xfe62068ace8407) (w 0x1e22206c9730025 0xbfc0fd44e789ce 0x7de02b81f683f7 0x2a5a3c4c03513a1)))) (q (q (q (w 0x162c0fc492b841a 0x209c1e1893c83f3 0x78425c81dd09e2 0xf2e29e83cb0ce6) (w 0x21da095c2d90255 0x84400f42d98a8e 0x21de1fa89ee803f 0x24aa3c4c7890299)) (q (w 0xbc054492b843a 0x8f445786ac8153 0x1cf211ec2bb041a 0x4d42e049538a32) (w 0x17061268813044a 0xc1c3f6c5a70fd9 0x256614b828a92af 0x158a4b9c307131d))) (q (q (w 0x15aa2b1c5691096 0xa5443045698992 0x1fb618787ec8ad7 0x212e0c881d50319) (w 0xd9a334c5ab0cd1 0x1b74525881109e6 0x3940d6497b8eaa 0x228c0d6497d8226)) (q (w 0xd9c287865b13da 0x262e1058572930b 0x163c17185170cf1 0x15044cb46798b26) (w 0xd0446e498f861a 0x152c28c86d6932b 0x31415b499d9072 0x1c1c1dc86dc9343)))))) (q (q (q (q (q (w 0x6221dcc75f0eb6 0x23743c849a383b6 0x1fbc02447918a2a 0x21b6436873a8fdf) (w 0x269629a81af1435 0x16fa1dcc3b90ea9 0x39408849a9842e 0x2ada072c331065a)) (q (w 0x78412249af8136 0x274143889a939f 0x2c18482c493a3 0x140413e814e93bf) (w 0x14064fc89df04fb 0x2a4efc30911fd 0xf341b449af935e 0x25f405584131156))) (q (q (w 0x2654484844d110a 0x1f721b4c3a913f2 0x1fa420a47dd813a 0x216c275890f03ca) (w 0x257439b485b8362 0x192c23788810eaa 0x1f7442d84f3132a 0xda614c8369135e)) (q (w 0x23f442dc1cf0f21 0xb1406381af104e 0xb8247ec00b1157 0x13c40f282af039e) (w 0x265422680c5035e 0x12a4d7c3a913f2 0x2332025c2850612 0x23f4006804b06ea)))) (q (q (q (w 0x105a025c369135e 0x209c3f443698142 0xf241e68182919b 0x50409688cd0a2a) (w 0x2c0d8836902be 0x218414289af1156 0x12e2d9804b10e6 0x2b4c096c1cd029d)) (q (w 0x112427384468283 0x5042804183932a 0xf260e5814e8283 0x220213ec18304f9) (w 0x504512827d08de 0x12c45589af0016 0x24a025c57710da 0xc2403882b101d2))) (q (q (w 0x27e06389d1013e 0x8ea0a0c7f10e49 0x105c04a8837054e 0x864364423b85da) (w 0x9f636f87010e06 0x1c8436688fb0e45 0x8ee13e823b054f 0x1d7c36e82190eb5)) (q (w 0x95436344e78de6 0x8ec13e82a7049a 0x9f620e87308477 0x822153c30910c5) (w 0x2a7c3d341c98392 0x2182104ca6510ce 0x7240f34501850a 0xc240d5816b055e))))) (q (q (q (q (w 0x2b64273416b90a6 0x14040b5846f0393 0x16cc2a285770412 0x1fd41b4416b8096) (w 0x82c03741e7882e 0x11bc440870700df 0x21cc2bb801303ce 0x824436816b0b66)) (q (w 0x8ec52543698096 0x270c224423b8aee 0x22041dc44e7889e 0x5ac1b4823b08de) (w 0x10ac359404b8096 0x1cf20b5c0010e16 0x2114071423b84fa 0x38e046809d050e))) (q (q (w 0x61c0e684450f21 0x75c0f2882709e2 0x274012824103ba 0x14041048165048a) (w 0x16cc0258023050a 0x15dc071816a83af 0x5ae0eb80330096 0x38c20c83830b11)) (q (w 0x4ca071c09d050e 0x5ac2bb80e311ce 0x38e02585b303ae 0x1b9a099c41d0df1) (w 0x1bea0b5c71d106e 0x75e38e86b904ae 0xda63aa885f0ebd 0x8c23780e31101)))) (q (q (q (w 0xda61b483838096 0x16521dcc5b310e5 0x165648a8851148e 0x165438c817d0fb5) (w 0x11bc1b485770772 0xda6071804b0046 0x38c02583831599 0xf141f8404b86d2)) (q (w 0x2a52071c391071e 0x108435b4369883a 0xda61b483838e56 0xfc60d28ad50b25) (w 0x277a037c06f0de5 0xa141534595850a 0x16562ca83688f23 0x1e9e2c982e30685))) (q (q (w 0x1fc64c287db88de 0x20de37c88db12b9 0x36e10582ed01b5 0x1bfa202c837080a) (w 0x1016202872101b6 0x101438e80db0df5 0x165402587f10026 0xd9c52c45958aee)) (q (w 0x1d5439b895d09e6 0xd9e02585950e86 0x165600580a110e9 0x1cde02585770fe1) (w 0x202a3f8c4fb0dd9 0x21fc39148458f5e 0x1cea422c8450e42 0x17da0d2c845034a)))))))) (q (q (q (q (q (q (q (w 0x26c00581ff02be 0x105420b829906de 0x287c048484583ce 0xdb405881db0136) (w 0xbc0ff897d0bee 0x694048c5770532 0x1cdc3c8884508de 0x1ba058c04b06ce)) (q (w 0x1d0c3c887070122 0x12c1b385770162 0x2c04d841880df 0x2c618483428123) (w 0xda20d2c4fb1021 0x1e9c4bd436793a2 0x29c21b6c98508de 0xd9c1b68a59080a))) (q (q (w 0x1bc02580130aee 0x105c2ab82dc86db 0x14d431d44059332 0x27340a7463b8752) (w 0x214c1848ad3006a 0x104c2cb47378aee 0x1afa3d3c98d0016 0x26ac43f873d0842)) (q (w 0xdbc1c783490c72 0x11bc184809f0f4e 0x274401880b10e6e 0x12c1b684c700de) (w 0x694380409f8aee 0x2c606d86ff0d92 0x1b3439181550f75 0x292c05887210dee)))) (q (q (q (w 0x12c4c2841506d6 0x27c2bb801300de 0x25ec3ed83f08163 0x15dc04f80b108de) (w 0x1be025806f0026 0x23fa04fc8bf0c11 0x63a058c09d139e 0x18220d2c1ff02ca)) (q (w 0x90417180b10b26 0x8c237828502ca 0x2972058c57700de 0x15dc03780b113a2) (w 0x1e2c0a885f68163 0x1ca4383883503fe 0xa6404f88bf02fa 0x2c404f80130096))) (q (q (w 0x1bc011846f0aee 0x1c2406d86f48097 0x2c402580011526 0x12e03780130aee) (w 0x1be0258281054d 0x11c4f683cf0ac1 0x2584429409f8c92 0x1cec173872e8163)) (q (w 0x27c420815110fa 0xbf414080b10482 0x822037c06f0096 0xd1c198835b0b5a) (w 0xadc4f3844510d2 0x7540ed8997055e 0x1bc20981e3157e 0x1f0c45b824111fe))))) (q (q (q (q (w 0x15dc02582fd0502 0x27e17f82c480df 0x192c4ca89f90016 0x132419940b18096) (w 0x824173c5ad040e 0x163c3bd875e8663 0xdb62c787548667 0xcce27985170665)) (q (w 0x2c1d4877f09e2 0xb1617f81af058a 0x132603882d50125 0x2c40c182ff03a5) (w 0x192c17380b18096 0x1a0c1c04b052a 0x105c073898705fe 0xa5403784cd0516))) (q (q (w 0x60c19840e78096 0x12c14a80e70c96 0x265c19987e881cf 0x60e23782c505fe) (w 0x74e073804b111e 0xdb42c787b70ebd 0x145c0f18189025e 0xa2c17f81fd132e)) (q (w 0x12c14a81d3099a 0xaba073c0e708de 0x223c10441d393b6 0xd409381d2858b) (w 0x74e01788c1031e 0x71415b814d1345 0x602173c595018e 0x7f40e982e70356)))) (q (q (q (w 0x1334145854505fe 0xa5403780e7058a 0x2c2073c5770096 0xd0a058c04b0306) (w 0x2c602580b105fe 0x2a0c0c14f11b1 0x13bc51f83cd0aae 0x78c02383a7029e)) (q (w 0xbfc0d789970c92 0x39c025809f0aee 0x2c6104809f8162 0x129c3fe81550dad) (w 0x60e4208a59106e 0x60c3a785f30e5d 0x60c251873a8307 0xf1c10085670a2e))) (q (q (w 0x1054236836b079e 0x16b43258007018a 0x39c037804b0162 0x12c17f809f1082) (w 0x60e2c78a588163 0xd5409fc13f0e75 0x29640c18a2b01fa 0x2c423785771082)) (q (w 0x1d3a058c09f01ce 0x12ac3a886d50432 0x28fc0a88a25153e 0xb44169814f0026) (w 0x2c17f81ab055e 0xdac1b787f51082 0x79c20a841712b2 0x27c073806f0096)))))) (q (q (q (q (q (w 0x104c26440fd8162 0x3c063898d065e 0xb4c0c088908307 0xbfc10082af13ce) (w 0xc40c185950356 0x7242d68959098e 0x2c407e846f0aee 0x12c03780e7013e)) (q (w 0x114021851480df 0x1cbc42f8732813f 0x17f2058c86d083a 0x1bc02580b1111e) (w 0x160407240b18aee 0x5940ea803101c6 0xc0c12182410826 0x230436240e593a2))) (q (q (w 0xb0c3db8979025e 0x210c38c875f0e0e 0x1d52073ca3b149a 0x13340fe80e7081e) (w 0x33c43680e51476 0x33e2bb801308de 0x33c4ac888f14b9 0x1bc01185770162)) (q (w 0xec42d040238096 0x11f44df85a70097 0x202436440238046 0x892037c6f70e06) (w 0x1bfa058c20b049a 0x1b02067c7071592 0x25e2072c6bd10d6 0xe8c00540e78416)))) (q (q (q (w 0x3f63c781ab0342 0x5320c0c3bf0091 0x13ec1b14183839a 0x7264d081948343) (w 0x16420e9c49109c1 0x78c25842018a2e 0x146c39e4209896a 0xb1626187c48517)) (q (w 0x19bc173ca050829 0x31407e82af032a 0x3f63c784490aee 0xf0423684af0901) (w 0x6560058a05068e 0x6542bb88a3133d 0x8c21f899901fa 0x59c0fe818881fb))) (q (q (w 0x13942d14195852a 0x19f44ca84471212 0xb9a198c43f0046 0x176a173c023087e) (w 0x16fc44c858f08ee 0xd4434586a10df2 0x122c24e801b06aa 0x105c04a801f04fa)) (q (w 0x21543d5851714ca 0xb4c0a787890652 0x6ac0b6812f055e 0x4c00380b30cde) (w 0xcc445d82e7022e 0x1e01180fd0aee 0x6e01184bb0fcd 0x111c10483450015))))) (q (q (q (q (w 0xf3c1e38564803f 0x314259846d03aa 0x6c1a2844f0a72 0x8c25d800b003e) (w 0x8c25d87eb087e 0x78425c4007800e 0x7e0f089c88037 0x209a07ec0070046)) (q (w 0x45e0038449132a 0x2c48489950efd 0x1c08b80c7055a 0xeb41a2801a822f) (w 0x79422784490782 0x6e0118007022e 0x6c06381e11401 0x6e011800703ca))) (q (q (w 0x15dc337812d0cf9 0x3f4261801b0046 0xd0440041178046 0x15dc337814f008e) (w 0x6c08b80110046 0x6e01180fd0986 0x1c01184bb003d 0x11445040078036)) (q (w 0x1ccc28d87308037 0x12cc0f282ae808f 0x13aa07ec1270252 0x1cfa08bc1a90a1e) (w 0x77c25941298516 0x7e4532412d83b6 0x7640ea84b2829f 0x7c3ea8a048353)))) (q (q (q (w 0x7560118209025a 0xcba0fcca050411 0x6bc278844510b6 0xada13ec67d0a7e) (w 0x1f540058347088a 0x8c00384af150e 0x3a405780928517 0x1c42c2897d065e)) (q (w 0xa2c5028413018e 0x130c0198577000e 0x144401080230982 0x8c003827d03aa) (w 0x6ac0e480fc8043 0x53a038c01f0cde 0x9f41e482af0612 0x130c237866f0356))) (q (q (w 0x15dc01080710982 0x7e2010c023000e 0x1f52038c4bb001e 0x7c038800b025a) (w 0x8c01080718976 0x8c01084bb0fd6 0xd941f983d08043 0xf2414a818f0702)) (q (w 0x110422289e70a22 0x19bc0b682b7055e 0x842bb81d50022 0x7c09681a90412) (w 0x4a2010c023000e 0x8ec2c788071232 0x1c2378a65070a 0x8445d84c10986))))))) (q (q (q (q (q (q (w 0x8a010c0230aee 0x1e010800704fa 0x12ec3f5802300e2 0x20ea003c023000e) (w 0x1c0118021861a 0x1b82038c00708fa 0x1c5436587130432 0xa144e488568127)) (q (w 0x14fc30740c782d2 0x26dc165822281d3 0xb2c05840fd938a 0x5b60848316829f) (w 0xeb427380451371 0x13f435941a9816a 0x75627d87588393 0x7e62ce83070b69))) (q (q (w 0x169211dc5431076 0x11f411d427d803e 0x11f4010423b8aea 0xdcc0d484168517) (w 0x12e2173c415055b 0x21c40f0847d055a 0xab6145823b0a6e 0x7c1d3855b070d)) (q (w 0x166429e84470892 0x196c41343319426 0x284c145833108ca 0xab41e5823b08fa) (w 0x91e18782468477 0x192a145c2c30dd5 0x153a156c23b08fa 0x14ec4f94331909e)))) (q (q (q (w 0x15d42da804a8667 0xccc3b2857e8097 0x8ec102847d0096 0xb4c1df434388fa) (w 0xd0c15689dd0602 0x15e423e823b040a 0x11a403180c2855b 0x82c05882230ae6)) (q (w 0x19ec37881750ed6 0x1c9c3a984910d26 0x12c19985790e0a 0x1d6423e84010866) (w 0x8142ba82ad0476 0x1d72025c47d0476 0x1d4c0258669109a 0x15d415687350eb2))) (q (q (w 0x7e4438404b8476 0x11f402585410aea 0x11f411d82048187 0x14cc08b896283f3) (w 0x30c0fc804b08fa 0x30e3c289f48097 0x6020fcc8af0db5 0xc41c64181835a)) (q (w 0x18a444641ad89a2 0xa2c38842058a0e 0x1bb440e87008517 0x21040f280a709be) (w 0x22ec1ca84110042 0x111c0f1883f0a2e 0x29e23e8575107a 0x20fc053808f0821))))) (q (q (q (q (w 0x23e23e84470892 0x1d9424c812f03a1 0x210445d85110afe 0x84047846508c6) (w 0x279c0c040a788fa 0x29c18585a10b6a 0x11f42ba808f08c6 0x23841028794811f)) (q (w 0x14642a583e50916 0x1d7427a80210ea6 0x1004219808f0eb2 0x11f402583770aea) (w 0x11242fa808f8af2 0x2d420b40a788fa 0x139a05ac08f08fa 0x110c1c48181868a))) (q (q (w 0x8ec03380b51336 0x29c047847d0096 0x23c2058a49011f 0x61432986ae811f) (w 0x2d61878a0a814f 0x15d40c2c5410185 0xaaa047c47d011e 0x14c34c41d183fe)) (q (w 0xa6c05540538d36 0xbc0d240ab8152 0xc3c2cb41a58506 0x1d4c40886da840b) (w 0x12f40d3423b8de2 0x8ee0ea823a834f 0x11242d2830d0be9 0xa6e23e808f0a76)))) (q (q (q (w 0x14ec155c30d0b49 0x8ea156c08f08fa 0x28420d423b920e 0x20b42aa823b07b2) (w 0x119406481810962 0xa6c23e82ad0c36 0x12c04781a70a76 0x44c05540a18aea)) (q (w 0x139c06e81e70157 0x20b4050800f0fea 0x155414d8465055a 0x23c23e804b0a76) (w 0x11f40f340a18aea 0x11f453780a08193 0xc3c0d480aa81bb 0xd7423e85750b4a))) (q (q (w 0x119415683f90096 0x322050c0a101ba 0x14ec23e80a1105a 0x11f40478555011e) (w 0x196c25640a18af2 0x32600f8a128157 0x1c9c38282e51489 0x134c2ba86f10e2e)) (q (w 0x23c299882d0aaa 0x11f422480b30142 0x291411b86f481bb 0x105c17185fb012a) (w 0x271406e876510e2 0x23c299882d0aaa 0x134c23e84490166 0x2aa06ec5790142)))))) (q (q (q (q (q (w 0x2841b080dd08ca 0x1cfa025c04b011e 0x130c074408f828e 0x2ae12c87668143) (w 0x1b4206ec8290945 0x107c37d8329112e 0xc3402585a10b6a 0x77c2da833108fa)) (q (w 0x11f443885a103c6 0x14ec4384113861a 0x6a2089c30d0226 0x52c54d841706de) (w 0x44e089847d0096 0x209a0a3c47d030a 0x1bea064c0c90ab6 0x61620f871d1396))) (q (q (w 0x150441681470aaa 0x44e23e804b0226 0x16842d2853b0b69 0x113c0c08414828f) (w 0xe4c2af81c68303 0x107439a802f080a 0x1f94033855d0db6 0x11240c085990192)) (q (w 0xa944da80b30d86 0x167417187050426 0x1c5c15e81e50186 0x1d0423e8147061a) (w 0xc3c08987270096 0x372033c47d028e 0x20ec3a984910a2e 0xc1c2d285410eb2)))) (q (q (q (w 0x19e23e811300ce 0x150c2ce858104f9 0x12c033802308fa 0x19e1aa87348097) (w 0x30e38982e50e01 0x3260f784f90a99 0x1bba06ac0d701a9 0x1bea06bc70304a6)) (q (w 0x9ec38640dd82d6 0x1b3413886b48227 0x5ae0c981d2828f 0x8d20c0c2570d85) (w 0x19c3a041a9851e 0x3cc078823680cf 0x1c5c10186f081e3 0x88c21387bc81e7))) (q (q (w 0xc520e3c2cb05da 0x79e16581e583e2 0x16ca0f7c2991521 0xdc453242039006) (w 0x80c44782090142 0x7be0f785890046 0x122101c3f50e99 0xf14109c2db1422)) (q (w 0x227c1c8838f021e 0xcaa11dc293005e 0x95e0fe818f03c2 0x9660b381fd031d) (w 0x9ee16d86870091 0xa4c01784c504b1 0xd6c16d825684b3 0x50c3ef425780d6))))) (q (q (q (q (w 0x95c1b7838e851f 0xbc052828f00d6 0x26c51042578526 0x8ec0fe88c10286) (w 0x12c001423b84ae 0x95e0a1839e8007 0x22413d835b00d6 0x1ae149802f113e)) (q (w 0xd6c147c2570015 0x1ac052810f0426 0x1ae04d8293005e 0xa4c04480a504f5) (w 0x227c0878212814b 0xe2c50a8293014a 0xbc035828f06de 0xeba035c09b0526))) (q (q (w 0x2965298347077a 0x224109c10f113d 0x51454040898526 0xe2c1ad82db0092) (w 0xc017836f014a 0x15e412c823b099a 0xbc288828f0112 0x8ec04d84cb0526)) (q (w 0xe9424d400380d6 0x50c024800b06b6 0x7f40f0818702a6 0x26c0448293005e) (w 0x1064001c06b0006 0x2b404282571442 0xe001802f0526 0x892035c4c3018d)))) (q (q (q (w 0x140c2e440858596 0x5a43d540898276 0x206419188fe814b 0x1bdc4b486f48287) (w 0xac20a2c6df0d62 0x24ca0a9c1c51326 0x13ec3a3423b82ca 0x5f40a48a4684af)) (q (w 0x5f6239896e8293 0x9ee1cd852709bd 0x822147c539127d 0x82214dc3710982) (w 0x1fac00542a58826 0x11bc410409b8136 0x416082894c855b 0x12a2169c7b30001))) (q (q (w 0xb6e3e8852b07be 0x1c7218ac5a912e5 0xcc638d86b5084a 0xd7a199c9530e7d) (w 0x87415d8223047a 0xd0e2cf8760847b 0xbc04e8115101d 0xd6e0ed84f0822b)) (q (w 0x1c6a1b0c3f50ae5 0xe7406943638852 0x34e10a82170b7e 0x2a4a13cc27911fd) (w 0xdc455c4365947a 0x5a425f839686db 0x15941de867482d3 0x11629880450a1a))))))))) (q (q (q (q (q (q (q (q (w 0xcaa1c0c4e50961 0x81c0c441118222 0x146c3ae4189897e 0xf0c49e8380870b) (w 0x14f41ad89888703 0x4c60988ab286b7 0xe1e362851b0d7d 0x1d8439388250e2d)) (q (w 0xe3622a84348713 0xac20a9c88502a5 0x11cc2c7439193ce 0xe8e18689e88727) (w 0x1cb21d2c4210d75 0xf0c1d543ad883a 0x1e0a1d7c4eb09e2 0x152a1d8c5bb069e))) (q (q (w 0x1b2a1dec52107aa 0xc1417e86dd004e 0x9a435686c711fe 0x92c47488ed0d8e) (w 0xf0627d86d6877f 0x18ac028847b11f1 0xf0e1ed819b0c16 0x8221e2c5a91281)) (q (w 0x80c3a143c986e2 0x1bdc32b86f48407 0x1aec2128738879b 0xfd439d43cf8e5a) (w 0x11cc39c43d18e8a 0x3f607e814087ab 0x17c20a0c0e50d89 0x140c49043db85e6)))) (q (q (q (w 0x97c165808887bf 0x82c12f81c687e7 0xd561aa83de838f 0x1c521efc3730961) (w 0xfe6392875f0fc6 0x8c261804b03dd 0xa5409780fc880b 0x63c0c580c70496)) (q (w 0x145c2bb8007004a 0x130c0b184b303b2 0x1e641b8804b0046 0xb12063c0230016) (w 0x8c0638011140a 0x10c00f81108023 0x8c26189db029a 0x65414a800d0aee))) (q (q (w 0x4401184c303fa 0x4a421083868023 0xa6c1c183e90a96 0x12c00383f90c12) (w 0x442bb88bb0046 0x24c42ac85888023 0x4401184c302fe 0x5140d489b68087)) (q (w 0x634063c1510c12 0x5244e284c30086 0x1c011857700d6 0x271406340438096) (w 0x8c2bb806b0292 0xf32063c04b000e 0x5244e286091216 0x63c125804b000e))))) (q (q (q (q (w 0x15dc011806b0986 0xcc207ec025018e 0x10c12589b70642 0x52401280fd03d2) (w 0x1c011857700d6 0x14e425b40438096 0x4401180c70086 0xb9a008c011111e)) (q (w 0x223c03588c708de 0x130c025800703de 0x12c07540078046 0x4414c80230986) (w 0x222c0118539000e 0x462ba80078046 0x10e37182ed0de5 0x229c23a83fd12cd))) (q (q (w 0x17fc2eb85b70076 0x23fa063c61d0c3e 0x24c36480eb8616 0x1ab423a8197029e) (w 0x10840dc83f50032 0x1e6c1ce80c7005a 0x1d8c28c83e70a9a 0x1a1434c827b133a)) (q (w 0x1b4c36686d70daa 0x1f0409d8135027a 0x22ec42084970932 0x24c3c088c48127) (w 0x108439f40939176 0x446050801081fb 0x276c42541458046 0x1d5c38a86790c5a)))) (q (q (q (w 0x1d4410588f71042 0xbc0a1829b0e06 0x135426683b910c2 0x1d24239845107ea) (w 0x1cfc3af8299028a 0x13520a1c883043a 0x52614d81458aea 0x1c520a6c5750e7d)) (q (w 0x58e00986d91246 0x10d406883370ef9 0x3ac3af417f886e 0x8a4284817f08e6) (w 0x8442e5856f12aa 0x11541118571041e 0xb2c35386910cee 0x8a075c13b04be))) (q (q (w 0x3ac0bfc7490aea 0x1b6439281490ea2 0x15dc377828702c6 0x58e31a822881d7) (w 0x1c0c39289a70025 0x16ca075c0eb0db2 0x63607588730096 0x3fc0c7c6111299)) (q (w 0x4d42b98793102e 0x2c41118073027a 0x19dc165820b049a 0x3ac0b987250d22) (w 0x1d44244818d0e92 0x1c0a058c0130292 0x3ac14c80b1022a 0x15d42d481428163)))))) (q (q (q (q (q (w 0x28ea075c0b110e6 0x2c414b809d0f86 0x3ae0a480eb043a 0xc1412081e30b3d) (w 0x65614b85a9031b 0x2c40ca80eb0025 0x1cfc24483608163 0x7da075c20b0aea)) (q (w 0x5540bc80fb05b6 0x1c0c075801282ab 0x5fc0a487510162 0x25411c40b18292) (w 0x1cfc05888ee812b 0x9cc38e40b18aea 0x1c6a075c70d0d72 0x1b7a0a4c7fb1012))) (q (q (w 0x107435b40438086 0x5fe05886c082f3 0x656369845b0da1 0x32a006c00d0195) (w 0x21c005400f801e 0x21e29e84e88017 0x19d2065c21d0025 0x124413d41978a62)) (q (w 0x76612f81e68353 0x1cea0f3c4890779 0xec20f7c72f105e 0x1e7c24c8497026a) (w 0x9ee141811483ef 0xdac18786610491 0x274482876d0e22 0x6941b242c5955e)))) (q (q (q (w 0x1b842be847f034e 0x2abc482871110ba 0x1acc16285791206 0x107c38686f5085a) (w 0x1bd44e88a5a834f 0x69c38b85750e1a 0x90c2c189d2834f 0xb6e1b880e2858b)) (q (w 0x1c5c20e85750e19 0x69a173c70b0852 0x1c4424480131316 0x1c34011870f07ea) (w 0xa6c17341a78aea 0x11ec49341a7834e 0x81c30c856485cf 0x14ac2894331897e))) (q (q (w 0x18c0ae43658fa2 0x340078a7680c7 0xbf43e18779001b 0x1afa095c12b04ea) (w 0x4c0ea415d89f6 0xf0413282710707 0x97c1c1427182ba 0xf0427d872304da)) (q (w 0xe0e181827884db 0x1cf21c3c4fb0e61 0x24ec46d43b189f6 0x1fc413381d5049e) (w 0xee6138826d0782 0xe0c13843bd8aee 0x75412d88db04da 0x9b61dc83c1077a))))) (q (q (q (q (w 0x29d204dc3730135 0x29d2138c3730fd6 0x69a1b9c53907be 0x15dc03880070002) (w 0x10841d840078096 0x25642ba815d0707 0x36c46443b99176 0x21cc4e885a711b6)) (q (w 0x15d41d8807f02ba 0x8341dc822d044a 0x232203fc8bb0586 0x15a446d85a707b6) (w 0x5721dcc8bb13a2 0x1fc1c383b90856 0x1fc130815c80ff 0x223c45d407f8772))) (q (q (w 0x1fc00882568773 0xf02008c3b9045a 0x46008826d1162 0x1eb203fc429070d) (w 0x12f41b8880506e6 0x22ea1b9c3871176 0x10bc0ea43b98a72 0x5741ef84bb077b)) (q (w 0x22ec20c809d14ea 0x5be1dc816f06e6 0x15dc0d380110fe1 0xdcc21481d50023) (w 0xef40ae43b98612 0x924138809d0976 0x5bc1b988bb02e2 0x24fc1c3416f8772)))) (q (q (q (w 0x22ec29c88bb0852 0x754326801084e3 0x1fc2008c8bb04e2 0xa6c0ea43738aee) (w 0x10ac1c343b984e2 0x1e2a1c3c15d0772 0x162414b822d0342 0x15dc3f884b302a2)) (q (w 0x9c40ea84bb070e 0x236c00888c91176 0x244412b41a182de 0x236c00888c9000e) (w 0x6842d6822d02de 0x15d413881d51176 0x22ec29c827103aa 0x4607f8486800f))) (q (q (w 0x1fc412981a511b5 0xec4265815d0af2 0x15fc20f826d085a 0xd741ec416f9176) (w 0x2c05641a186de 0x1fe0b7807e834b 0x2be05789770159 0x5be18e81e90acd)) (q (w 0xe0c03f857503a9 0x5744e888da845b 0x57603f81d5045a 0xfd40ae898b06e5) (w 0x21041d8802304ae 0x15d4003807f03aa 0x1fe03f800783aa 0x1b3c38d85cb0dc9))))))) (q (q (q (q (q (q (w 0xb0c15781a682bb 0xfcc36e41d58572 0x1b52116c7290ebe 0x8b4379425787e6) (w 0x9b61f986d6845b 0x108404982870d59 0x1b7400c814f00de 0x1edc41888bd0db6)) (q (w 0x1b440ca881b10d6 0x2a6428c86990d0a 0x8742a3826d09ee 0x5fa037c4a10622) (w 0x1c40d340938842 0x254437841958002 0x293c009426d8026 0x130426685190daa))) (q (q (w 0x1b5c408801284e3 0x130426682710e9e 0x15dc37742719176 0x9c436c87511022) (w 0x9c626084cd1176 0x14643984145828a 0x15d40f742878e5e 0x15d419941ef9082)) (q (w 0x210414381ef105e 0x1d520a2c271028a 0xfa441c41ef85b2 0x7c43fc815c850f) (w 0xb6410c86e285b3 0x122c417894885b3 0xe0e16c83738d9e 0x1b9a1c3c5750e71)))) (q (q (q (w 0x22a409d85750aee 0xec6215817f083a 0x1ccc10c85770dc9 0xec624582710762) (w 0x9c41d883730db1 0x1cf20a2c1450986 0x5143988575083a 0xccc39d414584e2)) (q (w 0x1c8c28c872084e3 0x107402343338e4a 0x4a454f851712ea 0x16a417b40478aea) (w 0x5fc2ba80fc8253 0x5fe237848681fb 0xc7417185490b4a 0x145c165810b13fe))) (q (q (w 0x1cac3df827085ef 0x10ac2ba81450a2e 0x98417b43738842 0x1afa17bc6ed0e46) (w 0x22ec01980ad0706 0x15d42c1816702a6 0x51428b80fd0966 0xdc4010830d0826)) (q (w 0x12c428b8373108e 0x9c2010c517028a 0x14643a24153883a 0x5821b9c8cf08aa) (w 0xfcc19943b19082 0x1bfa1dcc6d501fa 0x15cc388820b0f22 0x15d41e8884102c2))))) (q (q (q (q (w 0x7bc02580130772 0x1c021dcc0fd008e 0x21042b9820b022a 0xfd414c81530e62) (w 0x1afc3a3827100de 0x15dc3c0851905ee 0xf14199804b06e6 0x145c02380fd03de)) (q (w 0xec4009406f8aea 0x15d413883f5034e 0x12c28c874700de 0x1be02380fd03de) (w 0x5141dc85a907d9 0x1bc07e804703de 0x39c2ba873a822b 0xa2c37f81150d7a))) (q (q (w 0xf142bb81290f02 0x7bc28b806f0772 0xbda037c0fd008e 0x15dc35f804b119e) (w 0x39e07e80470eb6 0x1bb401080c303b1 0x274414c82910dae 0x11c3ad872301ce)) (q (w 0x1be2061c06f01fa 0x69c17286c9050e 0xa44010806e81cf 0x1dc41a583ba8043) (w 0x3bc05e80b90926 0xc5c47184dd0332 0x11541f4892b148a 0x1b4c36786c90d8e)))) (q (q (q (w 0x79432a86990d0a 0x840d3878701ce 0x25d44e8851d0496 0xa4414c851700de) (w 0x30c07e84f70096 0x1b3427b82d88043 0xa4406180fd0042 0x145c03789750532)) (q (w 0xa4414c8047045a 0xc416d83828043 0x30c03780fd028a 0x2f601080cb1176) (w 0x145c05e890d06d1 0x862ba802100de 0x59c01980af06d1 0x12cc2ba827d054a))) (q (q (w 0x514037851712ea 0x145c4ba88350042 0x860378575008e 0x8402380c114c9) (w 0x145c3df81450aea 0xda2019c06f028a 0x8401982970536 0x167a010c57500de)) (q (w 0xfcc009403393aa 0x27444c58706808f 0x2be18482ae80df 0xa6c05ec83309b5) (w 0x83c0b1856e8183 0x172c111850b0422 0x30e09d825f0596 0x1edc3af89591521)))))) (q (q (q (q (q (w 0x19fc34a80c30e52 0x1d0c3aa813b0d56 0x15dc37980c1017a 0x1e7a05ec5750dba) (w 0x306470840900be 0x3041da83510741 0x148c07b876f0c2e 0x30621b858f0b26)) (q (w 0xb2065c4210281 0x26f42bf40e78c42 0x1d8420f87430af2 0x2743e686dc81fb) (w 0x15e43798a5504ce 0x107c21687430d8a 0x3f607e87610afe 0xaa208ac4bf11a9))) (q (q (w 0x19ec3b841298c0e 0xa6c41941418d26 0x1bc00941458e86 0x2a4424484050406) (w 0x15d40a28755017a 0x107c2bc86a280df 0x516133869b017b 0x320a9c5030aa5)) (q (w 0x97c46541638c86 0x14a0ccc0130596 0x1a844ac869704ca 0x15dc2ba86a3083a) (w 0x5cc0cc869f0026 0x15c02c815280a7 0x1aa2029c0530d4e 0x1aa40a280530afe)))) (q (q (q (w 0x1154243405380a6 0x15e02a805908e6 0x1db4017836f0349 0x1a84351809d0fba) (w 0x1a5c34e8429083e 0x2f434d826904a6 0x15fc12580530d32 0x81c14985f6817b)) (q (w 0x54e20e86a2828b 0x1a82019c5370065 0x1a8c1e48199883a 0x14c34c84c30aea) (w 0x54a0d2c0bd0d52 0x1a6443086a10aea 0x54e05e86a900a6 0x1aac2d3817f0039))) (q (q (w 0x54c02a805900ae 0x69401186a508a2 0x66435180bd0d52 0x2f435485750d46) (w 0x1a5c2ba813680ab 0x14c34c80550532 0x13aa029c0bd0d52 0x4a01ac0350306)) (q (w 0x235202ac5750286 0x8544d440578996 0xa401587c880b3 0xae16881fa8053) (w 0xa6c345841d1285 0x1a4a05ec0290d1e 0x1a4a09bc0bd0852 0x50e34680bd083e))))) (q (q (q (q (w 0x1a3c214886f0d15 0x54e05e86930052 0x1a4a09bc1370d15 0x23a20bfc0bd0afe) (w 0x1a0c2bc8153120a 0x1a4c014868f085a 0x50c0bf8137017a 0xc2bc895e8053)) (q (w 0x10d440380c08007 0x14c014845b07ea 0xc12d85cc817b 0x3a2001c57f0af2) (w 0x271c3b040c1898a 0x4de1be871681d3 0x1dca0a1c0ab0afd 0x14c2dc415380a6))) (q (q (w 0x666029878282ff 0xea0d2c0530b89 0x14c2e9403b80a6 0xa4029805083b3) (w 0xa402985d080a3 0xa402985c683df 0x14c01485d68407 0xa402985da845b)) (q (w 0xa4029876e84b7 0x9c601485b684bf 0x2ea13ec0290b7d 0x16ea05dc02900a6) (w 0xa400242878052 0xa2e01485c2800b 0xa4601480530bd9 0xa5e01480530805)))) (q (q (q (w 0x23ca152c029102d 0x14b2154c02900a6 0xfda16cc02900a6 0xa40dc42db80a6) (w 0x14c47a41b980a6 0x14c0f642f78052 0xa400c41ed8052 0x14c249401980a6)) (q (w 0x14c2e743338052 0xdce01485c08697 0x34a06ac02901a9 0xf0a069c0530052) (w 0xbe21bec02900a6 0x55217cc02900a6 0xa40fb41558052 0x14c3b841f780a6))) (q (q (w 0x14c06343838052 0x14c45940c78052 0xa406143b18052 0x14c0a040c380a6) (w 0xa6014805880a7 0x5fa02cc22d02fd 0xb240b6414184e2 0x1b6c070870482db)) (q (w 0x115c0d240e191d2 0xb2621e8439054a 0x91a1dcc1370ae5 0x82c5204247813a) (w 0xe161c287588777 0x1d6437682530e01 0xe160108384877b 0xf4c215819903d9)))))))) (q (q (q (q (q (q (q (w 0x226a1d9c8d10766 0x189412d43c194ea 0x96c30081588787 0xf26183867282b3) (w 0x1bf21e6c86f0759 0x26cc00c814f04f6 0x16a438f80130f6e 0x21ac4ae806f0e5a)) (q (w 0x1aec28183cd0e8a 0x36c37e40198842 0x1aec009871f04f6 0x169c03785ad0842) (w 0x661d680190e92 0x1aec00c88730759 0xe9200cc3870842 0xa6c3a243a593a2))) (q (q (w 0x1d241aa894f0e5a 0xd5600c86d30026 0xa6c25d83ed079d 0x5543a243ad8b5a) (w 0xb341aa8547075a 0x93c0e382230e3e 0x1b4c009820b0276 0x100403786fd0032)) (q (w 0x71e1c38155874a 0x1f0c17e816313f5 0x255c0e341638502 0x22bc42481a686ab) (w 0xd5438f81c70b4e 0x6436985770dd2 0x6410c86d286ab 0xe1e1aa87470e92)))) (q (q (q (w 0xae14685a90055 0x1d22146c3870025 0x1b4c38f8355008e 0x71c14683150032) (w 0x153406385068033 0x14643b181d30a0a 0x31e1e18358808f 0x71e04582930425)) (q (w 0x2b600582dd0159 0x5260a487fb0d9d 0x50603d80810281 0xca109c0df0019) (w 0x11a146c5a70976 0xcd440681e70192 0xd562448815092e 0x79c1acc2870c45))) (q (q (w 0x10da1c3c7cb101a 0x8b431843a580be 0x1ac01143ad8bc2 0xf36173825e8787) (w 0xf1414081e313c5 0xf3e488880a878b 0xf46037829b1499 0x1bc1e8888f117d)) (q (w 0x55414d802287a3 0x1bc20083d108e6 0x2b6444783f087a3 0xf3e1e788de87b3) (w 0xa6401780351095 0x874266888f079e 0x11cc1ec858f0a2e 0xbc4d543cf80de))))) (q (q (q (q (w 0x15401a851f1096 0x19e41e78881052a 0x13342c7851707b2 0x642398013043a) (w 0x1bc20083d100e2 0x19c405e40358536 0x11cc06580b110d6 0x1bc20080230032)) (q (w 0x1b2406186f680ab 0x164c02185730416 0x10e244847307ea 0x198c32e814f0cb1) (w 0x15dc4d68043002e 0x1004011801912b2 0x262a00bc05500de 0xfd4009882b0912))) (q (q (w 0xa6c20080230032 0x26c401a829b002e 0x5e01a829b002e 0x8c08884010329) (w 0x163a01ac5770802 0x199c05e40438042 0x1bc23988ef083a 0x15cc3ec80d280ab)) (q (w 0xb641ee84d904b6 0x226441083930b26 0x1542a384350266 0x5c22e84a10aee) (w 0xd400c847307ea 0x82c009405580de 0x107439784890ae6 0x6402a813307ea)))) (q (q (q (w 0x2fa00bc017006a 0x5e201ac05f01a2 0x18b400c40558842 0x6a02fc06f00e2) (w 0x148c45a82f90622 0x164c2c780f70a2e 0x10dc1ca805f0086 0x24c1fa8473086a)) (q (w 0x117414f80710032 0x1bc20085770462 0x27440724043802e 0x1bc2bb800100d6) (w 0x5c2108043034e 0x41e181548087 0x17e2bb840107ea 0x135c239848905b1))) (q (q (w 0x1ac1e188410032 0x1bc00082f50ae6 0x17c009820d0aee 0x151c00b845d0802) (w 0xf7417c40438086 0x164c21a843701ee 0xfd411883110b1e 0x10040d380710032)) (q (w 0x10dc07b82f880bf 0x2f6239859312da 0x30e20089d10fad 0xed4108804d0741) (w 0x33420480bf066e 0x17bc30b8049006a 0x2cc00d825f038a 0x10dc31682e307ba)))))) (q (q (q (q (q (w 0x163c2c982e7086a 0x13623983f508ba 0x64239805f0186 0x4c02181a700e2) (w 0x1bc200845d0aee 0xc3c1624017802e 0x17e07183688087 0x8fc2d084130fda)) (q (w 0x10042c1858513d6 0x17a061c0170086 0x78c0188a0f0b02 0xc3c3f6824102ca) (w 0x5c02184010826 0x741b440438186 0x100402184ff0b4e 0x1c82021c9d1002e))) (q (q (w 0x15ca02fc7250f6e 0x1c8402f84890442 0x1fc0a4405f8596 0xebc05884c30042) (w 0x77400f828d13fa 0xa6c2a1830703c2 0x57200fc0170096 0xf7c1d7841d00fe)) (q (w 0x16042a1888b025a 0x5c02589e90b52 0x7e14d8577003e 0x7e00f829b00a9) (w 0x146423a83a10719 0x79c1c3862f04be 0xd441ab8005050e 0x15cc470811d042e)))) (q (q (q (w 0xfd420e85030f6e 0x12c1b0801880ab 0xe5421a40b1802e 0x11bc2cf81dd09e2) (w 0x6442087b10a66 0x210a061c5a70096 0x117406180b10c9a 0x5c025801907ea)) (q (w 0x30e009801f0086 0xc5443982570e41 0x1cbc2b988411362 0x1bfc3a8820b083a) (w 0x5c025801907ea 0x4c061801f0086 0x1edc1dd85728197 0x641fa80930912))) (q (q (w 0x24e02180170096 0x77c15b80b3057d 0x5840d38847061a 0x117400e846f0912) (w 0x5c025801907ea 0x34e06580130186 0xfd42b9820b0265 0x32c06980e38912)) (q (w 0x10c00b804b0032 0x11d412f40cb8026 0xbc42540d388e2 0x1edc097882b0532) (w 0x1334058820b0e06 0x1004244809301c6 0x6402180130186 0x24b2049c0170096))))) (q (q (q (q (w 0x7dc0a080ff01a6 0x123c246813d0f26 0x1cc040807b0d7a 0x2c439782230daa) (w 0xfcc126814f063e 0x82c20e850300be 0x1bfc33887510e42 0x16a41fa845d0126)) (q (w 0x7c00980c30196 0x5c02580190086 0xf4c1ee854a802f 0x10e2448054803f) (w 0xb5400681db056d 0xbf40b182430482 0x17411b400d8502 0x1834082817e80ab))) (q (q (w 0xd3409e813504e2 0x122424b82970fe6 0xb2c20382611022 0x17e176878a80bb) (w 0x2fa039c2ef0cd9 0x10dc01a82250422 0xf3412d85ef054a 0x1ee2c982ef0596)) (q (w 0x2061cc84590869 0xa92049c0510c25 0x285c0a340b18f52 0x6a41ce8046817f) (w 0xf7403d40478ec6 0x10dc21a858f01a2 0x1e941148571041e 0x1bea03dc2cb0446)))) (q (q (q (w 0x1592061c575002e 0xa42b940cb8a62 0xd2a071c351092a 0x56a07fc54d0246) (w 0x85411a41058232 0x190412d41118232 0x1bf41f5871e8233 0x94c13486d30d76)) (q (w 0x1d2c374826304ce 0x1d2c48b85790032 0x15fc3a5411d8032 0x14240cc40198032) (w 0x6608e80188247 0x2be0578213056d 0x284a08ec30310a9 0x84413e412d8602))) (q (q (w 0x50600285dc8267 0x1520a3c30f04f1 0x1bc3b0405580c2 0x5260d3871680c3) (w 0x93418e82c700b1 0xbbc18b41558666 0x5c436415b8206 0x21b42d6800c82bb)) (q (w 0x3600b8071078a 0x193403783d500f5 0xd7c33586b904ca 0x1b441f9873f0aee) (w 0x6400988930f22 0x5c006871d00e2 0xa5c395400d93a2 0x4c4e886b90536))))))) (q (q (q (q (w 0x1e4400b835f0cd6 0x2b4203dc00d0aee 0x1c74006828105fa 0xb82006c01700f6) (w 0x15d4006407b81da 0x1bc1ea87ae801b 0x1c74038800d0186 0x58e00b857501db)) (q (w 0xc5a0b2c0a106bd 0x2620bcc0f105d6 0x15445280830bd6 0x1b9c12680dd02da) (w 0xc4c01e40998e3a 0xec41f28431090e 0x178c2f2822d0c7e 0xfec0a984a4807b))) (q (q (w 0x10dc1f285490ada 0x4240688487063a 0xf601e808281bb 0x42c1f383e502a9) (w 0x93406e803d11a2 0xf41fe83a4807b 0x82c1fe8970807b 0x47c19f827c8107)) (q (w 0x2c206ec5730876 0xd404180dd101a 0x96c12f85170bde 0xf423784710b4a) (w 0x1cec0bc809905c6 0x9340a7822302ca 0x15f4373820b0596 0x224c00680c3053e)))) (q (q (w 0x1c7433580710032 0x5c0b1864d0e7e 0xbfc01ac5770aea 0xf40d781d4807b) (w 0x1b44127835f0446 0x15dc373820b0652 0x30c2ba8017006a 0x293c39e4035801a)) (q (w 0x1b442bb86e7006a 0x1caa01ec0ed0652 0x1cfc27b87fb0536 0x1cf401e828d0042) (w 0xf62ba8017006a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139650057699387),(1,7416460412427028340857),(2,1842008533760098308),(3,15704457325),(4,1153058409979240617),(5,959373384130699413),(6,16711639223),(7,119859854934171),(8,88516995022928),(9,2039860),(10,1116998264529788969),(11,2039893),(12,1785946),(13,112712828297396),(14,1148554810285080777),(15,62129655373899),(16,136905305702511),(17,136904634491092),(18,13423018121),(19,92367500042293),(20,1787965339641208836),(21,1148554807130677429),(22,11953868503918762827842),(24,11275534473),(25,1153061708514525415),(26,16712032443),(28,13624737989),(29,1842014031989407748),(30,16711999675),(31,1148550411634155686),(32,7084252369969044684936),(33,4169428081453461594116),(34,8892389116999288594608),(35,153825576596680152594712821187764327563268),(36,13691617436),(37,2089179),(38,3894685687882161219148019304710197),(40,27179728926),(41,74957828386001756224733202),(42,279253966913708051),(43,77380144857966262361792681),(44,2878034373261639516164),(45,1116998272919437369),(46,277331213597412854259771449348),(47,571992890495377446),(48,17046683768),(49,83418980980248301673873429),(51,1117009269243183173),(53,136904701305001),(54,6044420523312590535692965839675418),(55,17047691390),(56,136903896236219),(57,572015983460884511),(61,995401083450196140),(63,1917037),(64,3948026620172300861517),(66,292764765661839380),(67,1148547663124029642),(68,508939747000229929),(70,12282405017),(71,1080980472223924305),(72,108864671596697),(73,20468842526),(74,680074333749944358),(76,35228436561608750813765623894960750613),(77,8892375605648502759575),(79,16108069021),(80,136904970133673),(82,127007083389097),(83,819754098429468729),(84,7416352311740441215124),(85,819747499278868537),(86,7859186774893921509512),(87,8043636202883184410775),(90,140200014848150),(93,27506124907062258319974404),(94,314467903212952448738546630710),(95,864783497633407033),(96,129208120058025),(97,16711598134),(99,351320358118768670),(100,508967238213574701),(101,72846488553457669969150128),(103,1144046262183968822),(105,26307453019),(106,279798932024699121916675719172),(107,8855256909476933795897),(109,69823350890549),(112,1116992775226982457),(113,119989023912577582500192260),(114,1080990364607701016),(115,12064548968361020137538),(116,9372062984418836283486),(117,64080152827052749939523640),(120,252231819058225183),(121,9150422829054728536084),(122,102815746965567),(125,571987942693027871),(126,17047683198),(127,2292184664664824610098244929945604),(130,1324117670920257575),(134,10625612834976808796184),(136,486422848375021603),(137,7822257255750862274616),(138,77380144857966264375058601),(139,1085498367852109997),(140,3763487093800533508126),(142,127006546518185),(144,136353737015348),(145,1769974579893338116),(148,980480549862115994107140915226),(149,981890834189705397),(150,9408897950512796147899),(152,16644735128),(153,14647012061241271402500),(155,1116994974384062515),(156,292764765124894758),(159,9371999958215322099796),(160,27203930368168594872877060),(161,100066833408065),(162,8892235973167320187033),(163,140200014946457),(164,12483231802),(165,14228717689),(166,136905304703060),(169,255039224581488759049782706180),(172,2877935291871418138654),(173,571992890830946335),(174,1144051210657775828),(176,53881573171253),(180,1085496718316200105),(181,770176016668516455),(183,5192893617573557248880685158432800),(186,1116998272784728125),(187,62129588314185),(188,2398346976349900914719),(189,109963243364404),(190,69825095802939),(191,1747438439814627332),(192,9150269673678358126647),(193,130304208838818),(194,116561118937209),(196,72846303896839356083912868),(198,1153061705292906679),(199,980482363435317363686160793632),(203,1085496718316355740),(204,1769956437951479812),(206,1071985918628880557),(208,8560248627435868070041),(209,136353670561912),(210,1783467236833591300),(211,16711630906),(212,486447590541058127),(214,5030631862445380626379100524970136),(217,7822284278442500808763),(219,1369155862660472872),(220,4169459615446946004996),(222,1369155863465828392),(223,62129789599789),(224,292764765124861984),(225,64080152745987958593191996),(226,104466155413658),(227,7859218305039585222809),(228,7084387493900917923864),(232,8892402604705205010601),(233,495455339820146730),(235,7822284278447064383545),(236,1823999633479925764),(242,4169256928723025199145),(243,62129655570511),(245,1085498367583641769),(246,970578844191089605046973300801),(247,26911293470),(249,1369129474381414440),(250,1369155862660481064),(251,118780946512572209063673860),(252,9150341731272396070965),(253,1153027620096925880),(256,16040058942),(257,27448164382),(258,140200014798998),(260,15571148998),(268,62129588052009),(269,1144046262183952436),(278,26105987102),(279,35738087776282),(284,252231819259592726),(285,140200686051497),(286,524937357149528015805400653874),(291,140200014848153),(300,1040442027794571417),(301,26575749150),(302,864791194214801465),(303,26307313694),(310,12080840756),(312,1751936541212688388),(313,292768064599425049),(316,104465887043737),(317,905329090500042905),(318,1787965338231652356),(323,1769950939722170372),(324,10182981076687983411221),(325,1823994135250616324),(326,140204444623079),(327,16175128777),(328,193137386545006411361250639890),(333,16711999689),(336,163834346430501),(338,1787979085415464964),(339,102816686727337),(340,18279075707228578190887337681582776324),(341,140203706269883),(342,122604069806135),(352,265743167897444377),(356,232760233252286114262574907396),(361,76773910844525950270619707),(363,112162871140533),(364,2576143350272859847990536810676254),(365,255041340828965974745089818628),(366,106663500783767),(378,8523309087),(379,225328059175747842285173432324),(380,2877980340513350795294),(394,140204444573889),(400,292768064398073904),(404,954869236425367636),(407,12617998490),(408,596759038729724008855957414057),(414,1468225710895726663),(416,14832795821),(417,9445849989301513732216),(421,22971951976619962823573508),(426,153825908923971415574682767911441505116164),(428,23576710133423742791073796),(429,1148547113099542726),(432,53882177364018),(433,109964048670784),(434,69825901379663),(435,136903426375863),(438,140203236335785),(441,114345842734905742946403747463221167144964),(446,314465484734024828586788479010),(448,8744815164409612288203),(449,2877989331767807590404),(450,1080992561953177711),(452,9372062987717639602286),(454,51683154083914),(456,918840439607877786),(457,8523726939),(459,1085496718383702182),(463,7121271967703062831240),(465,140754603008187),(470,4685977442415813394462),(473,2271862636144433894479467544518660),(476,9150422830154240507986),(478,9150639002940380889145),(479,810740300024061992),(480,106664977424546),(484,1153061708111864001),(485,140754603040999),(491,62129655504975),(493,69825095753783),(495,130857454854339),(501,106115154387097),(505,62126769479721),(511,14757800629119163580434),(515,292766964684890131),(518,1121501872815145044),(529,9372062987717371166783),(559,1468216364308684869),(563,7181082669),(564,15435915332),(578,57430913249700211296395362),(615,139654688211003),(640,1153058407294886057),(648,16108069098),(686,74961887138102022467182633),(689,9445818464106941317296),(692,1153058409979125913),(693,1153058407294967977),(707,508967238213574697),(734,130857387499686),(740,486421748863377444),(741,59377990410281),(746,1116958684661334040),(748,810740300024062005),(751,3186983),(755,3252501),(756,136351589531732),(760,8523571262),(764,3318049),(768,3252519),(769,3187007),(770,3219755),(778,140203504656538),(779,3219787),(790,6936818014670272815186),(793,1117009818462634105),(795,1148550412104114359),(797,1085496717510992059),(802,3187055),(803,7822176138174099054645),(806,140204444623035),(807,13423255673),(808,106115422937241),(813,132507057873052),(815,1153061708312830135),(818,4899495972),(820,17114734785),(822,69826169856062),(828,1058448727709048926),(830,129758144553147),(832,8892402629444485013660),(836,508942495980642345),(948,864791195288543289),(950,13289054361),(954,15503966409),(955,69826370822199),(963,105565599989821),(966,1117021365884354628),(970,7382851658),(971,1085496718316355754),(974,62129789820970),(976,7248601124),(977,53881774612516),(982,15503794326),(983,69825297129527),(986,1148524020402397338),(987,7584145444),(988,8523472958),(992,884741),(995,130857723322555),(996,6912786470),(997,7382818886),(998,106115154387094),(999,1148524020133961878),(1001,8781519478278843605158),(1008,1148550411634417830),(1013,132506722295971),(1015,8781708646508911755420),(1017,6577299529),(1019,69826169856038),(1020,62129655324720),(1021,62129789829193),(1022,69826169856070),(1023,126455917600820),(1025,16175128745),(1027,69826572542046),(1028,508967238280683561),(1030,60480052191267),(1032,59380540547113),(1033,292766964819337252),(1037,8120705077),(1039,15906611389),(1040,69825297080375),(1041,869299194237984938),(1042,69826370871355),(1043,15839617215),(1052,508966136890007593),(1056,15705358435),(1059,140754603065531),(1062,62129588461641),(1066,1040437629546848425),(1068,14966317166),(1073,104465954169001),(1074,106115624263849),(1077,8523751527),(1078,1144046262184214612),(1079,15503794345),(1083,50033483923482),(1084,14899814595),(1085,1622111),(1087,69826169856094),(1091,1053958868621434964),(1092,129205368488123),(1094,1486237360290619461),(1095,136905372475561),(1098,810731503931039785),(1100,8523276319),(1102,34088820318250),(1108,7584104484),(1110,1515641),(1111,35738087759913),(1112,32439351549993),(1116,16644636824),(1118,7248633924),(1120,70125113998057619821199513),(1121,7822239241349198676025),(1129,62129789821002),(1130,77380144857966264442167465),(1131,1116998272919437433),(1134,131957301944492),(1136,7584104516),(1138,136354072559709),(1141,100067639099513),(1142,864790095776915513),(1144,876580),(1151,104465954168985),(1152,106115624263833),(1153,14899667097),(1154,127007083389081),(1155,105565197238393),(1159,126457461932231),(1160,69825095802935),(1161,70124486750212318741995656),(1165,572019282264154167),(1166,13423247412),(1167,132506923622601),(1170,7121267470150010355764),(1172,32439150133274),(1174,508958441114017824),(1175,8523358239),(1177,1148524020133863590),(1178,136355146301539),(1179,292768064599400473),(1180,106115221610649),(1182,119860459299015),(1186,999915671146381336),(1187,1153058409979633848),(1189,9150639029325103300719),(1190,752701396206807393104721936416),(1191,62129319616553),(1192,98966248038452),(1194,6912581673),(1197,1071986469458370723),(1198,59380540809289),(1200,104465954168995),(1202,130857387475127),(1204,571992890763812889),(1205,7379517383580169338937),(1206,8523669583),(1207,69825297129531),(1208,6912884786),(1215,1148520721666203814),(1216,35737819324452),(1217,571989592027619366),(1223,17114685627),(1224,140754603040951),(1227,130857655845051),(1229,16107839691),(1234,1085496717510926517),(1235,35737819324457),(1241,7248601156),(1242,35738087776281),(1245,900819993112813625),(1248,15839617226),(1250,102266796671027),(1255,105015709982870),(1256,16711606425),(1257,1153061705091571862),(1259,58830784995401),(1260,104465886945433),(1261,103915929772194),(1266,7382851626),(1267,112163139592379),(1270,8670969634721742938284),(1272,1040432681274646678),(1273,1148548761762881719),(1275,104465887043753),(1281,140203236516023),(1286,17114652855),(1289,1148547113099706558),(1291,756688308402659385),(1292,112712626946228),(1300,120960574849045),(1303,62129789820976),(1306,60480321019942),(1307,9372062984418702459000),(1314,34088820318234),(1319,7181082665),(1323,1144050660901961848),(1328,869299193969549478),(1331,9371900854832117121108),(1332,986394983572717723),(1337,9371765743541136859193),(1338,106664910143639),(1345,8670969634721742938274),(1358,905332939461943477),(1363,105563317805120),(1369,136353670168696),(1372,140203236311209)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475392 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x30c326891100dd 0x1fec3954083801a 0xd439f88870042 0x2c41bb83548163) (w 0x20c010873f110e 0x1c400c800d0186 0x1cec01a873d0cd6 0x5c194871d007a)) (q (w 0x253c373400d8aea 0x21b439d86d10056 0xf400b85750e7e 0x221c404402b801a) (w 0x5c39f86d10e3a 0xac01a8021001a 0xe4c39c400d8aea 0x19340378071027e))) (q (q (w 0xd40068017007a 0x6cc075400d8aea 0xae00b800d034e 0xd616484530871) (w 0xae015801703ad 0x191a01ec04b0031 0x5c00681a70ad2 0x2411e40718b4e)) (q (w 0x1c401586b904c2 0x640be80610b4e 0x1b9c011871d041a 0x15dc00681a70afa) (w 0x2512004c575002e 0x25a44b7846f01b6 0x15dc2ba86e70e3a 0x1bc00b800d034e)))) (q (q (q (w 0x218a004c009051a 0x7414285010b36 0x15d4395886d081a 0x762508009001a) (w 0x15d400e837706cd 0x26004814c803b 0xaec4e8806b0385 0x15d4373871d0e76)) (q (w 0x340d3801d0012 0x262004c0170aee 0x1c74126822502f2 0x1e1c2ba81b30dce) (w 0x244e280c3002e 0x2600681a70aee 0x340d385a90001 0xa54013401d8012))) (q (q (w 0x9e14d815c8047 0x69c013888f099d 0x9e2ba8009001a 0x92c015c0170225) (w 0x342bb85890ad6 0xaa035c0090b52 0x93c368402b801a 0x15dc009802b002e)) (q (w 0x15d4013806b099a 0x30c140818c80d7 0x2401385a900d6 0x15d400b872a804f) (w 0x20443684027804e 0x1fc426873f111e 0x1ae01380090e7a 0xc54436888f0001))))) (q (q (q (q (w 0x1cec00681a700d6 0x15d400480170dce 0x3401181a680d7 0x1b9c03789470012) (w 0x5c03580090b5a 0x16b425d80330aea 0x30a011c06b0012 0x93c533801d031a)) (q (w 0x284368802b0496 0x23c281854b0042 0x3400980170e7e 0x1ac01383770012) (w 0x262bb80230aea 0x1c9c36189370de1 0xc240e8400d8012 0x6743f74013835e))) (q (q (w 0x1b6c52786f0802f 0x1e3200ec0090eb2 0x77c05740218012 0xc2c025865f13a6) (w 0x11ac1bf84108047 0x12c3b683750082 0x6c2bd800f0016 0xc9411580df053a)) (q (w 0x2d40ed82af056e 0x9240258023040a 0x3e004830b0486 0x12c00e812b0b69) (w 0x5c4007401b8012 0x27ca007c30b0492 0xd1a013c5371406 0x1741ca873506ba)))) (q (q (q (w 0x1bc439386c309c6 0x15fc33d87590ea6 0x29d404e84130496 0x64c0ed81ab12fe) (w 0x14ec05785ab13e6 0x151c185804b0046 0x2403f80271082 0x9e004800f0af6)) (q (w 0x25fc04e88ad1565 0x9c2bc80af03b6 0x24007830b0096 0x24cc2bf801a804f) (w 0x92c01180270b6a 0xc2c05781db12fe 0x3e004804b001e 0x27cc171800d0e2d))) (q (q (w 0x3600486370b4a 0x4d40fa827d0c21 0xecc21a83fb1162 0x11bc111831d0382) (w 0x98408584070582 0x151c00c86c3001a 0x12c47287270cf6 0x834299863702ea)) (q (w 0x22c2006c0090de2 0x9e447f86f10496 0x18dc13d86db061e 0x204200dc0090a66) (w 0x1b6c4e086f109e6 0x91c3a9890f04f2 0x10644818a030b36 0x2400d8991013a)))))) (q (q (q (q (q (w 0x1c140c087268037 0x16a011c00904ba 0x1c7400482310af2 0xf02013c41f0afe) (w 0x2743b6836f040a 0xd8c12586f7154e 0x9e33480270afe 0x2401386690e4d)) (q (w 0xae2bc81a2804f 0x63a019c59b1111 0x4d409e810b054a 0x16c4d3898106e6) (w 0x19ec18881750de2 0xfec1fe83f50ae2 0x265a020c0090e0a 0x4c202ec533061a))) (q (q (w 0x9cc361406b8012 0x8c2bf80090e2e 0x26d438240238622 0x8c0e4842d0e2e) (w 0x17a2011c0090622 0x1be361800d0842 0x4c4131857912a1 0x1c5a038c0090afe)) (q (w 0x8c038806f80de 0x8e004802700ba 0x1c600483110c65 0x1c403fc3110309) (w 0x76c187824880e3 0x27420c893d09e2 0x1c5a038c04b00e2 0x20e004805d0036)))) (q (q (q (w 0xee41fa85e90081 0x1c43a984890106 0x12c00c85470046 0x33428680270a66) (w 0x8e004805d0cb6 0xe041cb81db0f2d 0x12c01183cb0ab6 0xc4432789068047)) (q (w 0x22bc090874080bb 0x1c5c39a86db083a 0x9c3f0803f00ba 0x14cc27581db0012) (w 0xfe011867d0046 0x1b6a02ec023104d 0x50c00487170aba 0x241c0fc871680e3))) (q (q (w 0x1bc2041c0090622 0x241888083120e 0x1bc50b857e8107 0xfc038808304f2) (w 0x265c004805d004e 0x10e202ec53300ba 0x185427680b3072a 0x1be0258019035e)) (q (w 0x14cc011804b11ca 0x11bc15540238012 0x4c2011c5330046 0x1d041fa83b904f6) (w 0x243a984890622 0x64011802b0af2 0x12c02e803f004e 0x14cc00940238012))))) (q (q (q (q (w 0x4240c7401380ba 0x4d409e8041054a 0x16c10588130ae6 0x1d4c244867b0e0a) (w 0x2418881750de2 0x1c5c00d800c8057 0x151c011802b0026 0xfc013804b0032)) (q (w 0x36004805d02e6 0x206c357827b0dc9 0x4e21683110852 0x24098827b0295) (w 0x4c2bc83110037 0x4c2bc807e8027 0x8e013805d001a 0x8c004831111ad))) (q (q (w 0x3402e80270026 0x1694237806e801b 0x8e497822c8027 0x5e062801714d1) (w 0x5c1a0807b065d 0x207c4f640179506 0x6c408b80c5056a 0x269400b895b0d02)) (q (w 0x6bc53480f4802f 0x11bc31d86790b26 0x5c2118200804f 0x3403080271206) (w 0x13437840178012 0x164c38282e304f2 0x11cc14f83111222 0xc4400b80090032)))) (q (q (q (w 0x1d04006813100c2 0x6dc15140178012 0x183409b855d0632 0x120c23c822d1206) (w 0xba415e83e108de 0x5c38b838912de 0x4c420e8735123e 0x342a3874100c2)) (q (w 0xb4a00bc0090622 0x92013c7cd0606 0x1342012c18b0526 0x243a9402b8012) (w 0x10600486c2807f 0x1d02025c0090de1 0x2439a404d8012 0x1be00485b480bb))) (q (q (w 0x16c2038c0090af5 0x242d7407b8012 0x20e004875c80ff 0x1d62047c0090e09) (w 0x2439340998012 0x2be004867a8143 0x22e2058c0090db5 0x242ea40b58012)) (q (w 0x5600480148187 0x295a06dc009146d 0x240ba40dd8012 0x3ae004842281bf) (w 0x19a076c0090359 0x241a140678012 0x3ce00480f281eb 0x3a2089c0091269))))))) (q (q (q (q (q (q (w 0x2402940e98012 0x47e004813680a7 0xee207ec00901f9 0x2407041218012) (w 0x16e004805a81c3 0x252a095c0090779 0xa0c12240098012 0x9ec0bd4131813a)) (q (w 0x9bc35788ed00b6 0x9ec02d41378dc6 0x98c13486b511da 0x112c00c413f826e) (w 0x27640f081308287 0x98c09f83628263 0x2744f8413f826e 0x53e29c81ea829b))) (q (q (w 0x1820aac3bf0161 0x230c026415d94e6 0x5964b5805c82c7 0x21920a6c2830299) (w 0xfd4040416d8606 0x5c63e081f68103 0x620bac3a70031 0x31400c41798752)) (q (w 0x5ee2328018818b 0x620bec4630031 0x112400c418194d2 0x63e22380188317) (w 0xeaa00cc44d0031 0x10cc23f41958866 0x23c12a80b0833b 0x92c47f40ab8156)))) (q (q (q (w 0xc14025857f04da 0xc1c0e5832c8347 0xbc26588c11226 0x92c05380e1040e) (w 0x24742d581a30096 0x23aa0d3c04b0afe 0x266c1a341ab90de 0x1f241b5838b0122)) (q (w 0xd241cf818702a2 0x1ffc3db88e1025e 0xbc375857f0496 0x68c0d588eb03fa) (w 0x1bbc21486e504da 0x12a048c04b034e 0x12c2bf8091026e 0x26427b8082826f))) (q (q (w 0x42408180588347 0x40e20e805c80b3 0x1720d3c2650081 0x23a0d5c41d051e) (w 0x6b61058149001e 0x9610380250311 0x17620d8c2510081 0x107c0b141b3843a)) (q (w 0x7061ac87c8836f 0x79c0a883fb07fa 0x4d410f81870ae6 0x140c3db8489025e) (w 0x35c43786ff03fa 0x1b7c32e805b0496 0x29c070802f06ee 0x235206bc03d011e))))) (q (q (q (q (w 0x6440f181270306 0x81c26581450b56 0xbc02d824b01ae 0x35e04780a701c2) (w 0x107c37d81a10159 0x512056c02f011e 0x49c056418383c6 0x51401782070322)) (q (w 0x23c053824b0996 0x33a056c05b01c2 0x2b406b80e110de 0x58a056c08f1376) (w 0x24c0f940cf883a 0x11dc2c68551037e 0x28a4113409388f2 0xcac4f3814881af))) (q (q (w 0x86a0b1c2e305e6 0x4dc0dfc9bb10de 0x70e05680e104a6 0xdf20e4c86f01b9) (w 0x72407041cb826a 0x18f20e8c1c30393 0xce421883fd04e2 0x26cc0218573026a)) (q (w 0x21bc01f84890f6e 0xf41bb80af0146 0x20c279804b0416 0x70c07081d1015a) (w 0x73c4c782de8147 0x4204fc511013e 0x462d2832b08de 0x1fe40f4809f060e)))) (q (q (q (w 0xfa422a87fb0a2e 0x92c01e808309e6 0x28c0e1805d00b6 0x35e46e80d6813f) (w 0x183424f813d03e5 0x1fec2a98523045a 0x16c18883e91132 0x13cc05680e102e6)) (q (w 0x70c02e80830096 0x73e04f815d0146 0x6d4166813d01ad 0x148c116860d03e6) (w 0xc443fd85531132 0x82c04184f302e6 0xd24033837b0096 0x70c02e80ad039e))) (q (q (w 0x384051809f02ba 0x6c4025409f80b6 0xfa051c0ad014e 0x3840ae87fd1006) (w 0x19a4051809f0256 0x27c02d805d06f2 0x7340c840d78146 0x64601784cb1226)) (q (w 0x58c20885f102f5 0x196c0ae810f0116 0x2b406b800d0a1a 0x16c103819100ce) (w 0x27c1a4824b01c2 0x26c20b40678146 0x22f4095409b8412 0x6c603384f301af)))))) (q (q (q (q (q (w 0x5ec0c780390821 0x58c2c9846f08e6 0x143432d810f0116 0x81c0c880ad0362) (w 0x28c04f815d0496 0x174067805b01c2 0x27c12582070322 0xe602d80e10146)) (q (w 0x19c01c800d01ad 0xe6051809f09e6 0x92c10381911375 0x38402d80a3013e) (w 0x2c05440398072 0x684460812705ba 0x5942658145038e 0x16c10380a30852))) (q (q (w 0x4dc0df81b701c2 0x2e07080ad04a6 0x13a408b81750091 0x28d4119859080cf) (w 0x27e23084868117 0x26428f867d007d 0xbcc403858f0292 0x522054c0830b26)) (q (w 0x13ac0c9889d0f8e 0x33e28b83850b1a 0xfa40b980930b21 0x2a4067808300ba) (w 0x57407080ad0622 0x16c01c800b0096 0x2ae41a281948127 0x7a417180111432)))) (q (q (q (w 0xfa422a87f9113a 0xf404384eb0326 0x524041850300ba 0xff41c140118096) (w 0xbdc52282f102c2 0x14743f98135069a 0x44c47888bd08ce 0x92c28b80110256)) (q (w 0xe405680e100b6 0x174049803d015e 0x12c0a480830a06 0x140c02e87fb0016) (w 0x2912008c00b0106 0xff405d805305e2 0x26cc0908135069a 0xfc0f384890f42))) (q (q (w 0x2bc05685030022 0x24c01e805d0106 0x46005804b0292 0xa9404f80ef086d) (w 0x18441a5846f045a 0x7cc1a985a50c1a 0x238409a85170a3a 0x115445487fb0ff2)) (q (w 0x4ac089846707d2 0x2bc07081730622 0xc0401e805d0096 0x140c049801100b6) (w 0x4a043c00b0106 0x20c22a87fb0a2e 0x140c043803d00ba 0xe402d80110602))))) (q (q (q (q (w 0x46049800b0106 0x4e005858b0392 0x61c1fe81510381 0x4bc09a85730672) (w 0x1edc24489b303ce 0x140c437803f03fa 0x82c057805b0496 0xddc04180ad0096)) (q (w 0x28c0708011005e 0x2c0098061007a 0xb7415684168023 0xabc0a483db02f2) (w 0x216443c401389da 0x1ddc0a482b30302 0x276c00980090726 0x57c0f085ab02ba))) (q (q (w 0x51402b88c103b6 0x2b412c84cb0306 0x81c00580390146 0x4e070805b0022) (w 0xfc095808b0159 0xbe0ae800b0012 0xcc40a183c707dd 0x145c059846f0aca)) (q (w 0x1ddc52283db0b26 0xbcc25f82070096 0x57400980ad0292 0xe4008802f0016) (w 0x26a02bc05b01c2 0x6041584087897e 0xc8c04387eb033a 0x14e408a83df064e)))) (q (q (q (w 0x59c0c44087897e 0xbfc3f5832b13b6 0x15c04384bf040e 0x28c01c8011005e) (w 0xbe125805b01c2 0x12fc02283ef0195 0x55c0924045840e 0x182c152819f026a)) (q (w 0x15cc1ed81d9034a 0x126202bc20b0912 0x15c043c50b027a 0x67a02bc4890fe6) (w 0x54c09a81250c0a 0xfec44c805304be 0x15c01b857307fa 0x25b410580af07b6))) (q (q (w 0xbcc44e40378912 0x135c15080670292 0x1dc1ff40578c0a 0x15c33282270f46) (w 0x3344b6825f03de 0x82c2448573059e 0x5e427440579132 0x97c043819880cf)) (q (w 0x1fcc01b80571132 0x2b429a848912da 0x57402e804b015e 0xbc022803f09ae) (w 0x38401c80110026 0x44334800b00b6 0x1a040c0400b80b6 0x31a008c0c500ce)))))))) (q (q (q (q (q (q (q (w 0xd9426f84790676 0x2443f84910ffa 0x1c04c8061007e 0x2ac3b480a08027) (w 0x4629a8010805f 0x18a00cc1750032 0x7fc2b140398212 0x15e1078132808b)) (q (w 0x18e18d81bd062d 0x18a033c0eb0b21 0x11e402880590c26 0x38c12d406388ee) (w 0x21e0a8809480ef 0x18b2045c89502a9 0x2d2049c3f508a2 0xfa40164095814a))) (q (q (w 0x26e081804c805b 0x27413f89cf1201 0xc0a540a380d6 0x269c050400380d6) (w 0x196c00840a5811e 0x8340d64011818a 0x2ae32880408153 0x1722056c1ab0099)) (q (w 0x15ca062c2cd027a 0x102063c1130152 0x91c02040cb920a 0x35e279867c819f) (w 0x462070c17909e1 0xbcc4c187b90222 0x12fc29c804481c7 0x5440328238808b)))) (q (q (q (w 0x14fc17f899680cb 0x1eb404385bc81df 0x40e008832e810f 0x62084c4550179) (w 0xe4400cc17d0a1a 0xe8421c410f8022 0x48a088c3fb08aa 0x4f40b841158a16)) (q (w 0x45407985c900ea 0x52416180af0582 0x34403640758096 0x142c08a82250446) (w 0xa22036c2c3041a 0xa842b9892901a2 0x1d403680f30b92 0x14412f85e70c16))) (q (q (w 0xb0c1b282f504b6 0x12c0578149041a 0xbfc087406d8912 0x3dc08880bc80eb) (w 0x454317825f1132 0x142428584550076 0x2aa01dc4730b26 0x226406c808f00fa)) (q (w 0xb3c22a8101016e 0x121c083843080fb 0xdc2398455075a 0x1f411682f90c7a) (w 0xd942c9803b006f 0x151c18880af0a12 0x11cc14f84d70912 0x2264084403b80c2))))) (q (q (q (q (w 0x6940cc82a504be 0x3dc029407d815e 0xd3c1c6803507fa 0x1f201ac0af076a) (w 0x125c09a8035006e 0x14ac2c980c50932 0x1d4239803b0726 0x100426b806d053e)) (q (w 0x12242a383110096 0x4d40ac403580c2 0x17241b287f705ea 0x122416187771022) (w 0x74c0e5858e806f 0xdc23484990f2a 0x1c04c800908ce 0x12c2508489006a))) (q (q (w 0x5444c1403580c2 0x12fc0a78397011e 0xfc03081490002 0xee2bf8071006a) (w 0xd3415280570ae5 0x126424b81a5026a 0x3dc21b40578fe6 0x196c198407d85b2)) (q (w 0x4ec06680b1032e 0x1f42b6849900ae 0x135c2a380af0b26 0x31402e803f0a62) (w 0x1d422a847301ae 0x184025891f0076 0x15fc0388035007e 0x50403280248077)))) (q (q (q (w 0x9625f8401051e 0xe4c1fe852900a5 0x3ec2b98339004a 0x4d40a7808f0416) (w 0x23c445e80b1025e 0x12c0578071149e 0x1c04c81130afe 0x1c401a803f0076)) (q (w 0x38a012c57f00c2 0x21ac281808f05ea 0x22c4058811d00c2 0x6bc3e940358106) (w 0xee0b3853f05fe 0x1dd402bc7fb00b9 0x2641c2880708de 0x20c28180610076))) (q (q (w 0xee06e80350292 0xd601a80ef0291 0x2c401a82190131 0x20c06e804b0076) (w 0xda012c57f004a 0x52403684fb0a4a 0xf8c0b740358096 0x16428b817f013e)) (q (w 0x13cc4b6858f0046 0x18a011c5090a16 0x7141718309014a 0x440c5817b0092) (w 0x8c23784730032 0x184057850b0a12 0x102011c5470142 0x42c17180eb13b2)))))) (q (q (q (q (q (w 0x18340fa894d0642 0x1724058813d045a 0x25b449780230b96 0x12c2a380a100c2) (w 0xdf443f402381be 0x119c3ca89e5026a 0x26400480210b92 0xd414f8023000e)) (q (w 0x12c0388401007e 0x862bf80df00c2 0x21406180550521 0xba44b783e1126e) (w 0x8e497820d104a 0xe5c047815100bd 0x172c05884bf02d2 0xd6050867d09e6))) (q (q (w 0x163c047851703d5 0x1dd402240378f5e 0x172c058803708de 0x8c0a48035000e) (w 0x8405080610096 0x862bf802500f6 0x17c047814d0169 0x148c12d8601020a)) (q (w 0x21ac437805d0ff6 0x140c0ad83f30162 0x37c025808300c2 0x9401080dd0142) (w 0xe44a640218afe 0x19a405080df044a 0xa9413886110bc6 0x31424c8a4f026a)))) (q (q (q (w 0x2642a380af0802 0x2a42b983fb07fa 0xf400680070096 0x84038800d0226) (w 0x2ec09440238afe 0x961068573054a 0x2bc012898f0291 0x24b201ac4d7007a)) (q (w 0x14c0d2846f01e2 0xfec15285a5011e 0x15cc28b816d07fa 0xd4167822101fe) (w 0x4d406280af060e 0x26cc40881e70162 0x140c18884890f6e 0x11a01ac03d08aa))) (q (q (w 0x4d401a8099109a 0x2bc20087b71366 0xd6281803d018a 0x10e424380b90219) (w 0xf5c00f82fb0856 0x4142978235009e 0x177c30186450bf2 0x11540f9860d0c26)) (q (w 0x140c3fc87fb07d2 0xae4019812c803f 0x7c45880890292 0x23c105808700ba) (w 0xf4062858b141a 0x135c18880830a06 0xd401f83c90a7a 0x12c01080230106))))) (q (q (q (q (w 0x1fe200fc57f00e2 0x18341b6805d03e6 0xff41fd813504e2 0x31c00e821911e2) (w 0xd401f801f0132 0x31405780710622 0x20c2818021007a 0x762bf804b0046)) (q (w 0x940a48541108d 0x140c057848903ce 0xfa00fc4d7007a 0x1bc041801f0796) (w 0x121c1f3802c803f 0x178c30e80d30072 0xff41fd8271050e 0x2a406388bd044a))) (q (q (w 0x172409a801f0132 0x31400e80a101be 0x12c05780710802 0x8c041850308aa) (w 0x762bf8021007a 0x24e200fc0f90869 0x7409f800b0496 0x8e0b6800a8043)) (q (w 0x7409f801d0116 0x9c0a440218042 0x2c2012c09d0ca2 0x9601280150262) (w 0x28413280230161 0x12c00e804104c2 0x12c00e800b004a 0x92c0c640238042)))) (q (q (q (w 0x7400580230b56 0x2c413080ce804b 0x4fc00a80a1004f 0x4dc00e800b004a) (w 0x53402040238046 0x22540d3804a804b 0xce22d8436805b 0xfac01ac00b0afd)) (q (w 0x15fc0d98924806f 0x15fa01cc0370002 0xdc01c80910366 0x39201bc03711d6) (w 0x3f401b857f04d2 0x22c2bf40398046 0x8c01c821a8077 0xe601b803b0476))) (q (q (w 0xdc01c80a70afd 0x2c0a68094806f 0x22a01cc0370afe 0x15fc00581b3124a) (w 0x6ca000c0390002 0x244182857f10aa 0x601a80370002 0x2a01ac02301ba)) (q (w 0x4ec058801d0476 0x8c041803f0f6e 0xd601a80010096 0x40a6865101b5) (w 0xde01a801d0016 0xdc016811d0161 0x401a801d0016 0x74506800a8003))))))) (q (q (q (q (q (q (w 0x372000c0350002 0x9a011c0230042 0x8c09b801d002a 0x8e00080210142) (w 0x13dc0e9880d0335 0x16c00e40278a32 0x92011c0230002 0x2c400580a104c2)) (q (w 0x84025801d002a 0x15e4000c0010046 0x2001c0030017 0x2c0354015828e) (w 0x86482806a803b 0x28a00ec0150039 0x2011c0010af2 0x6a001c0230006))) (q (q (w 0x2fa00dc0030016 0x6c000857f011a 0x2c0c2401b8006 0x27da001c0030036) (w 0x40a00dc001061e 0x2012c00105a2 0xb44000402d84ee 0xde13a8000806b)) (q (w 0x201cc7cf0001 0x2a74000403b85ae 0x11e3da8000808b 0x2024c8230001) (w 0x6bc024400194c2 0xec197404985fe 0x2ba008c0190022 0x3841e040198006)))) (q (q (q (w 0x14d4000896103b6 0x4a000c0370606 0x134000809913ae 0x6001803f0016) (w 0x15cc16d833d0f91 0x25b42c982030c4e 0x6424482f305ea 0xee001809a8027)) (q (w 0x13401d83770025 0x4047811f0016 0xc01f80610292 0xb8c0b582ae8003) (w 0x26400380090cda 0xd40128003007e 0x600180610002 0xc03080090b1d))) (q (q (w 0x2c05180e88027 0xc000806108e6 0x2c049804c804b 0x40308025006a) (w 0x2441240018006 0x5a012c00300c2 0x524012804b8016 0x9600180010142)) (q (w 0x12e239804b0025 0x5a016c02d054d 0x185c44640118022 0x11dc12f846909be) (w 0x26401f84890026 0xc0308009000e 0xfc030809900e6 0x28401280110006))))) (q (q (q (q (w 0x182004c0030002 0x405080090096 0xb8c24240018006 0x19a400040098b22) (w 0x4e00e80008023 0x2041ce828703d9 0xfd422a81a9071a 0x12441b08217042a)) (q (w 0x1dc23440178032 0x151c00b847511e2 0xfd404c81a90142 0x2c026895d007a) (w 0x34003803f0022 0x64009808f0002 0x2c05640018006 0x132000c0030002))) (q (q (w 0xc0414007883a 0xc06e400d8002 0x4e11d80118002 0x104c215838f00b9) (w 0x10401885410b4a 0x4c0158003013a 0xfc24488e10692 0xc00883050072)) (q (w 0x132009c00d0002 0x23c01e80430016 0x4400c800d0006 0x4e001803f0026) (w 0xf9c22f833501cd 0x152c3e588e107ca 0x23c00c800d0086 0xf41bb801b002f)))) (q (q (q (w 0x146424881a30022 0xc01f80130132 0x68c02b800d0002 0xfc00980990a32) (w 0x9600680030002 0x23841f1834901d9 0x146424881a30a96 0x401f80130132)) (q (w 0x540228003001a 0xddc00b80250022 0x12440d18011007a 0xfc00980990a32) (w 0x15c000800d0006 0x4c04c85190346 0x340008003007e 0xc00d80dc8023))) (q (q (w 0xaf418c40138002 0x197c02c82e30292 0x145c29083e701ea 0x1bc4aa88091072) (w 0x37401f886b0a06 0xc00880a103e2 0x2c4000800d0032 0x2ea009c0030026)) (q (w 0x1e840f382a30236 0xaf4172822f12e2 0x28401f8149023e 0x140c009808f0022) (w 0x3400c80dd007a 0x21da00ac0010006 0x5e22d83f5003e 0xe8428c80c9004d)))))) (q (q (q (q (q (w 0x18bc0f38053002e 0xd5c14580050c16 0x238410b821506a2 0xa7c005804d06c2) (w 0x140c244803d002a 0x44050803f01ba 0xc0068013011e 0x32002c0010032)) (q (w 0x30400240118a06 0x17400580068027 0x4e0018013000f 0x208200ac00b0075) (w 0xdc4011808f10f6 0x52403080050006 0x9ac06540178006 0xba415e81e5005e))) (q (q (w 0x18400980b10142 0x3400280030292 0x124005803b002e 0x141b88964802f) (w 0xbc09c80d48037 0x16f40a8801b01d6 0x140c40488390a2e 0x2c400b80a103e2)) (q (w 0xc00c800d0026 0x1e0018007000a 0xe3423783071425 0xfd41b8835b072a) (w 0x1a24050800b009a 0x4c058801d011e 0xc003803d0292 0x263c00a800d000a)))) (q (q (q (w 0xc04c4007800e 0x20940504013800e 0x52403083850046 0x5600380010006) (w 0x5401a807f03f5 0x161a00bc001006e 0x4c0018061070a 0x6e0008007001a)) (q (w 0x28400d802d0161 0x560018015002e 0x54047891b00c1 0x5e00680030026) (w 0x1841c281130011 0x4c00b8149006a 0x1c00080030022 0x54030838500ce))) (q (q (w 0x2600180070002 0x8408f4015807a 0xca00bc003000a 0xc0405985a508de) (w 0x2400a83f5008e 0x145c00b83a300de 0x44c1b0817700ba 0xc006800b009a)) (q (w 0x1c0008009000a 0x6e2000c0150026 0x64006801508ea 0xfd40a482a90026) (w 0x13422d80010226 0x4c00c80030016 0x1600380150022 0x25c05b807900d1))))) (q (q (w 0xa402881d90516 0x66c047860b0c0e 0x46c1cd829f001e 0x1e7446981bb000a) (w 0xedc1a888f1145e 0x1341fa854b11c2 0x5400081130016 0x1c00480030032)) (w 0x8800d0026 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h48 h50 h52 h58 h59 h61 h62 h64 h87 h107 h112 h114 h122 h123 h125 h190
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u190 := posOk (f:=f) (i:=190) ((endpointIff z 61 (by decide)).mpr h190)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u72 := (R u87 (R u71 Z302 71) 87)
  have u67 := (R u87 (R u71 Z309 71) 87)
  have u79 := (R u87 (R u71 Z311 71) 87)
  have u103 := (R u87 (R u71 Z313 71) 87)
  have u23 := (R u87 Z1110 87)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u62 Z3158 62)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3456 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3509 u208 208)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s2475392 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R u87 Z1198 87),Z2117,Z3501⟩,⟨Z440,Z1408,(R u48 (R u44 Z2440 44) 48),Z3938⟩,⟨(R u48 Z743 48),Z1564,(R u62 Z2761 62),Z4072⟩,⟨Z990,Z1832,(R u122 Z3089 122),Z990⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),Z1274,(R u48 (R u44 Z2236 44) 48),Z3642⟩,⟨(R (R Z521 u67 67) u79 79),Z1440,Z2594,Z3991⟩,⟨(R u1 Z804 1),Z1620,Z2812,Z4096⟩,⟨(R u87 Z1032 87),(R Z1875 u5 5),(R (R Z3260 u123 123) u125 125),(R u87 Z1032 87)⟩⟩,⟨⟨(R u70 Z276 70),(R (R Z1370 u89 89) u123 123),Z2306,Z3729⟩,⟨(R Z602 u5 5),Z1487,Z2681,Z4028⟩,⟨Z872,(R u65 Z1670 65),(R u87 Z2847 87),Z4120⟩,⟨(R u6 Z1074 6),(R u70 Z1940 70),Z3323,(R u6 Z1074 6)⟩⟩,⟨⟨(R u1 Z376 1),Z1387,(R u62 (R u48 Z2345 48) 62),Z3912⟩,⟨(R u70 Z668 70),(R Z1533 u126 126),(R (R Z2722 u61 61) u181 181),Z4049⟩,⟨Z926,Z1730,Z2903,Z4166⟩,⟨(R u87 (R u71 Z1153 71) 87),(R u7 Z1978 7),Z3390,(R u87 (R u71 Z1153 71) 87)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1215 u72 72),(R (R Z2142 u58 58) u170 170),Z3522⟩,⟨Z459,Z1412,(R u57 (R u50 Z2490 50) 57),Z3949⟩,⟨(R u48 Z755 48),(R u87 Z1571 87),(R u62 (R u50 Z2770 50) 62),Z4077⟩,⟨Z999,(R Z1846 u108 108),(R (R Z3103 u108 108) u123 123),Z999⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1295 u58 58) u154 154),(R u48 (R u44 Z2240 44) 48),Z3661⟩,⟨(R Z575 u108 108),(R (R Z1453 u61 61) u157 157),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4009⟩,⟨(R u65 Z824 65),Z1633,Z2820,Z4101⟩,⟨Z1039,Z1895,Z3297,Z1039⟩⟩,⟨⟨(R (R u70 (R Z280 u69 69) 70) u72 72),(R (R Z1374 u89 89) u123 123),(R (R Z2325 u105 105) u125 125),Z3824⟩,⟨(R (R Z627 u69 69) u79 79),Z1493,Z2691,Z4033⟩,⟨(R Z894 u114 114),Z1693,Z2869,Z4136⟩,⟨(R u70 Z1097 70),(R u70 Z1947 70),Z3352,(R u70 Z1097 70)⟩⟩,⟨⟨(R Z391 u137 137),Z1391,(R (R Z2378 u112 112) u126 126),Z3916⟩,⟨(R u70 Z676 70),Z1538,(R (R Z2747 u113 113) u125 125),Z4054⟩,⟨Z933,(R Z1745 u114 114),Z2910,Z933⟩,⟨Z1163,(R u48 Z2028 48),Z3417,Z1163⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 Z1226 57),(R (R Z2165 u105 105) u108 108),Z3547⟩,⟨Z472,Z1417,(R u57 Z2499 57),Z3971⟩,⟨(R (R (R Z787 u72 72) u79 79) u112 112),Z1587,(R (R Z2800 u114 114) u126 126),Z4084⟩,⟨Z1003,(R Z1850 u108 108),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z1003⟩⟩,⟨⟨(R (R Z188 u67 67) u72 72),Z1322,(R u44 (R Z2247 u43 43) 44),Z3689⟩,⟨(R Z579 u108 108),(R (R Z1477 u89 89) u125 125),(R (R Z2641 u113 113) u123 123),Z4017⟩,⟨Z847,Z1638,Z2833,Z4108⟩,⟨Z1048,(R (R Z1904 u69 69) u103 103),(R (R Z3313 u112 112) u126 126),Z1048⟩⟩,⟨⟨(R (R u7 (R Z298 u5 5) 7) u23 23),Z1378,(R u48 Z2330 48),Z3903⟩,⟨(R u6 Z638 6),Z1508,(R Z2695 u114 114),Z4037⟩,⟨Z898,(R u50 Z1701 50),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4154⟩,⟨Z1105,Z1952,Z3375,Z1105⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1395,(R u48 Z2384 48),Z3927⟩,⟨(R u7 Z691 7),Z1546,(R (R Z2752 u113 113) u125 125),Z4060⟩,⟨(R u87 Z942 87),(R u107 Z1780 107),(R u57 Z2928 57),(R u87 Z942 87)⟩,⟨Z1181,(R (R (R Z2061 u72 72) u103 103) u112 112),Z3445,Z1181⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z1234 57),(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z3610⟩,⟨(R Z496 u43 43),Z1421,(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3981⟩,⟨(R u1 Z795 1),(R (R Z1611 u64 64) u160 160),Z2807,Z4089⟩,⟨Z1022,Z1860,Z3246,Z1022⟩⟩,⟨⟨(R u6 Z263 6),(R (R Z1346 u59 59) u155 155),(R (R Z2300 u61 61) u173 173),Z3703⟩,⟨Z590,Z1481,(R (R Z2646 u113 113) u123 123),Z4021⟩,⟨(R u50 Z858 50),(R u1 Z1649 1),(R u87 Z2839 87),Z4114⟩,⟨(R u6 Z1063 6),(R u6 Z1924 6),Z3318,(R u6 Z1063 6)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1382,Z2334,Z3907⟩,⟨(R Z656 u142 142),Z1513,Z2712,Z4044⟩,⟨(R Z919 u23 23),Z1715,Z2894,Z4159⟩,⟨(R u87 (R u71 Z1146 71) 87),(R u7 Z1968 7),Z3384,(R u87 (R u71 Z1146 71) 87)⟩⟩,⟨⟨Z428,Z1404,(R u48 Z2392 48),Z3932⟩,⟨(R u7 Z701 7),(R Z1555 u23 23),Z2757,Z4065⟩,⟨(R (R Z973 u52 52) u148 148),(R u44 Z1801 44),(R u122 (R u121 Z2982 121) 122),(R (R Z973 u52 52) u148 148)⟩,⟨(R u87 Z1191 87),(R u57 Z2074 57),Z3473,(R u87 Z1191 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1200,(R u44 Z2121 44),Z3517⟩,⟨Z443,Z1409,(R u48 (R u44 Z2442 44) 48),Z3943⟩,⟨(R u48 Z749 48),(R u87 Z1565 87),(R u62 (R u50 Z2764 50) 62),Z4073⟩,⟨Z991,Z1835,(R u122 Z3091 122),Z991⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z1291 u58 58) u154 154),(R u44 Z2237 44),Z3644⟩,⟨Z527,(R (R Z1450 u61 61) u157 157),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3993⟩,⟨(R u1 Z811 1),Z1623,Z2814,Z4097⟩,⟨(R u87 Z1034 87),Z1883,(R Z3262 u123 123),(R u87 Z1034 87)⟩⟩,⟨⟨(R u70 Z277 70),(R (R Z1371 u89 89) u123 123),Z2311,Z3756⟩,⟨Z613,(R u62 Z1488 62),Z2682,Z4029⟩,⟨Z873,(R u65 Z1673 65),(R u87 Z2850 87),Z4122⟩,⟨(R u70 Z1089 70),(R u70 Z1941 70),Z3325,(R u70 Z1089 70)⟩⟩,⟨⟨(R u1 Z377 1),Z1388,Z2360,Z3913⟩,⟨(R u70 Z670 70),Z1534,(R (R Z2725 u61 61) u181 181),Z4050⟩,⟨Z928,(R Z1742 u114 114),Z2907,Z928⟩,⟨(R u87 (R u71 Z1155 71) 87),Z2011,Z3412,(R u87 (R u71 Z1155 71) 87)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u57 Z1220 57),(R u122 Z2160 122),Z3524⟩,⟨Z460,Z1413,(R u57 (R u50 Z2493 50) 57),Z3955⟩,⟨(R u48 Z758 48),Z1573,(R u62 (R u50 Z2771 50) 62),Z4078⟩,⟨Z1000,(R Z1847 u108 108),Z3211,Z1000⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u122 Z1308 122),(R u48 (R u44 Z2241 44) 48),Z3663⟩,⟨(R Z576 u108 108),Z1462,(R (R Z2620 u59 59) u179 179),Z4013⟩,⟨(R u65 Z830 65),Z1634,Z2823,Z4102⟩,⟨(R u87 Z1041 87),(R (R Z1900 u69 69) u103 103),Z3299,(R u87 Z1041 87)⟩⟩,⟨⟨(R u7 Z287 7),Z1375,(R Z2326 u125 125),Z3854⟩,⟨(R (R Z628 u69 69) u79 79),(R u62 Z1494 62),Z2692,Z4034⟩,⟨(R Z895 u114 114),Z1694,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4137⟩,⟨(R u70 Z1100 70),(R u70 Z1949 70),Z3353,(R u70 Z1100 70)⟩⟩,⟨⟨(R u65 Z396 65),Z1392,(R (R Z2379 u112 112) u126 126),Z3917⟩,⟨(R u70 Z677 70),Z1540,(R (R Z2748 u113 113) u125 125),Z4057⟩,⟨(R u87 Z935 87),Z1746,Z2911,(R u87 Z935 87)⟩,⟨Z1174,Z2034,Z3424,Z1174⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R u57 Z1229 57),(R u107 Z2214 107),Z3550⟩,⟨Z473,Z1418,(R u57 Z2505 57),Z3973⟩,⟨(R (R (R Z789 u72 72) u79 79) u112 112),Z1595,(R (R Z2801 u114 114) u126 126),Z4085⟩,⟨Z1004,(R Z1851 u108 108),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z1004⟩⟩,⟨⟨(R (R Z189 u67 67) u72 72),Z1327,Z2276,Z3690⟩,⟨Z580,(R Z1478 u125 125),(R (R Z2642 u113 113) u123 123),Z4018⟩,⟨(R u50 Z849 50),Z1639,Z2834,Z4109⟩,⟨(R Z1055 u69 69),(R u6 Z1909 6),(R (R Z3314 u112 112) u126 126),(R Z1055 u69 69)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1379,(R u48 Z2331 48),Z3904⟩,⟨(R u6 Z642 6),Z1509,(R Z2697 u114 114),Z4039⟩,⟨Z902,(R u50 Z1705 50),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4155⟩,⟨(R u87 (R u71 Z1139 71) 87),(R u7 Z1962 7),Z3378,(R u87 (R u71 Z1139 71) 87)⟩⟩,⟨⟨Z421,Z1400,(R u48 Z2385 48),Z3928⟩,⟨(R u7 Z694 7),Z1547,Z2753,Z4062⟩,⟨Z951,(R u107 Z1786 107),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z951⟩,⟨(R Z1184 u23 23),(R (R (R Z2062 u72 72) u103 103) u112 112),Z3446,(R Z1184 u23 23)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z1235 57),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3613⟩,⟨(R u107 Z504 107),Z1423,(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3983⟩,⟨(R u1 Z798 1),(R (R Z1612 u64 64) u160 160),Z2808,Z4090⟩,⟨(R (R Z1025 u5 5) u23 23),Z1866,Z3247,(R (R Z1025 u5 5) u23 23)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z1347 u59 59) u155 155),(R (R Z2301 u61 61) u173 173),Z3706⟩,⟨Z596,Z1482,Z2678,Z4023⟩,⟨(R u50 Z860 50),(R u1 Z1653 1),(R u87 Z2841 87),Z4117⟩,⟨(R u6 Z1069 6),(R Z1926 u166 166),Z3319,(R u6 Z1069 6)⟩⟩,⟨⟨Z368,Z1384,(R u62 Z2335 62),Z3908⟩,⟨(R u70 Z661 70),Z1518,Z2713,Z4045⟩,⟨(R Z921 u23 23),Z1720,Z2896,Z4161⟩,⟨(R u87 (R u71 Z1148 71) 87),(R u7 Z1973 7),Z3385,(R u87 (R u71 Z1148 71) 87)⟩⟩,⟨⟨Z431,Z1405,Z2398,Z3933⟩,⟨(R u7 Z704 7),(R Z1558 u23 23),(R u62 (R u50 Z2758 50) 62),Z4066⟩,⟨(R (R Z974 u52 52) u148 148),(R u44 Z1810 44),(R (R u122 (R Z2998 u114 114) 122) u126 126),(R (R Z974 u52 52) u148 148)⟩,⟨(R u87 Z1193 87),(R u57 Z2081 57),Z3488,(R u87 Z1193 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1204,Z2126,Z3519⟩,⟨Z450,Z1410,(R u48 Z2444 48),Z3945⟩,⟨Z751,Z1567,(R u50 Z2765 50),Z4074⟩,⟨Z992,Z1837,(R u122 Z3093 122),Z992⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1292 u58 58) u154 154),(R u44 Z2238 44),Z3645⟩,⟨Z554,(R (R Z1451 u61 61) u157 157),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3997⟩,⟨(R Z814 u145 145),Z1626,Z2817,Z4098⟩,⟨Z1035,Z1884,(R (R Z3263 u123 123) u125 125),Z1035⟩⟩,⟨⟨(R u70 Z278 70),(R (R Z1372 u89 89) u123 123),Z2317,Z3818⟩,⟨Z616,(R u62 Z1491 62),Z2683,Z4031⟩,⟨Z882,(R u65 Z1679 65),(R Z2853 u103 103),Z4134⟩,⟨(R u70 Z1091 70),(R u70 Z1944 70),Z3327,(R u70 Z1091 70)⟩⟩,⟨⟨(R u1 Z383 1),Z1389,Z2362,Z3914⟩,⟨(R u70 Z673 70),Z1535,Z2729,Z4051⟩,⟨(R u87 Z929 87),(R Z1743 u114 114),Z2908,(R u87 Z929 87)⟩,⟨(R u87 (R u71 Z1156 71) 87),(R u48 Z2019 48),Z3413,(R u87 (R u71 Z1156 71) 87)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z1223 57),Z2161,Z3545⟩,⟨Z463,Z1414,(R u57 (R u50 Z2496 50) 57),Z3957⟩,⟨Z760,(R u87 Z1575 87),Z2782,Z4079⟩,⟨Z1001,Z1848,Z3231,Z1001⟩⟩,⟨⟨Z163,(R u122 Z1313 122),(R u48 (R u44 Z2242 44) 48),Z3668⟩,⟨(R Z577 u108 108),Z1468,Z2626,Z4015⟩,⟨(R (R Z840 u89 89) u113 113),Z1635,(R Z2829 u23 23),Z4104⟩,⟨(R u87 Z1043 87),(R (R Z1901 u69 69) u103 103),Z3308,(R u87 Z1043 87)⟩⟩,⟨⟨(R u7 Z294 7),Z1376,(R (R Z2327 u105 105) u125 125),Z3866⟩,⟨Z633,(R u62 Z1499 62),Z2693,Z4035⟩,⟨(R Z896 u114 114),(R u50 Z1696 50),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4139⟩,⟨(R u70 Z1102 70),(R u70 Z1950 70),Z3372,(R u70 Z1102 70)⟩⟩,⟨⟨(R u65 Z399 65),Z1393,(R (R Z2381 u112 112) u126 126),Z3918⟩,⟨(R u70 Z679 70),Z1541,(R Z2750 u125 125),Z4058⟩,⟨(R u87 Z937 87),(R Z1768 u43 43),(R u57 Z2926 57),(R u87 Z937 87)⟩,⟨Z1176,Z2049,Z3425,Z1176⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z1231 57),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),Z3581⟩,⟨Z474,Z1419,(R u50 Z2551 50),Z3977⟩,⟨(R (R (R Z790 u72 72) u79 79) u112 112),(R (R Z1609 u64 64) u160 160),(R (R Z2805 u114 114) u126 126),Z4086⟩,⟨Z1009,Z1852,(R (R (R Z3236 u59 59) u64 64) u191 191),Z1009⟩⟩,⟨⟨(R (R Z190 u67 67) u72 72),(R (R Z1344 u59 59) u155 155),(R (R Z2297 u61 61) u173 173),Z3696⟩,⟨Z583,(R (R Z1479 u89 89) u125 125),(R (R Z2644 u113 113) u123 123),Z4019⟩,⟨(R u50 Z854 50),(R u1 Z1644 1),(R u87 Z2836 87),Z4110⟩,⟨Z1057,(R u6 Z1912 6),(R (R Z3316 u112 112) u126 126),Z1057⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1380,(R u62 (R u48 Z2332 48) 62),Z3905⟩,⟨(R u6 Z644 6),Z1510,(R Z2699 u114 114),Z4042⟩,⟨Z907,(R u50 Z1707 50),Z2890,Z4157⟩,⟨(R u87 (R u71 Z1142 71) 87),(R u7 Z1965 7),Z3380,(R u87 (R u71 Z1142 71) 87)⟩⟩,⟨⟨Z424,Z1402,(R u48 Z2386 48),Z3930⟩,⟨(R u7 Z695 7),Z1550,(R u50 Z2754 50),Z4063⟩,⟨Z952,(R (R Z1795 u67 67) u103 103),(R u122 (R u121 Z2975 121) 122),Z952⟩,⟨(R Z1186 u23 23),(R u57 Z2070 57),Z3470,(R Z1186 u23 23)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1269,(R u48 (R u44 Z2234 44) 48),Z3632⟩,⟨(R u107 Z510 107),Z1427,(R (R (R u50 Z2566 50) u58 58) u178 178),Z3985⟩,⟨(R u1 Z800 1),(R (R Z1613 u64 64) u160 160),Z2809,Z4091⟩,⟨(R (R Z1027 u5 5) u23 23),Z1869,(R (R Z3258 u123 123) u125 125),(R (R Z1027 u5 5) u23 23)⟩⟩,⟨⟨(R u70 Z274 70),(R (R Z1348 u59 59) u155 155),(R (R Z2302 u61 61) u173 173),Z3725⟩,⟨Z599,(R u62 Z1485 62),Z2679,Z4026⟩,⟨(R u50 Z863 50),(R u1 Z1655 1),Z2843,Z4118⟩,⟨(R u6 Z1071 6),(R u70 Z1935 70),Z3320,(R u6 Z1071 6)⟩⟩,⟨⟨(R u1 Z370 1),Z1385,(R u62 (R u48 Z2341 48) 62),Z3909⟩,⟨(R u70 Z664 70),Z1519,Z2716,Z4047⟩,⟨(R Z924 u23 23),Z1721,Z2898,Z4162⟩,⟨(R u87 (R u71 Z1150 71) 87),(R u7 Z1974 7),Z3386,(R u87 (R u71 Z1150 71) 87)⟩⟩,⟨⟨Z433,Z1406,(R u107 Z2420 107),Z3934⟩,⟨(R u7 Z706 7),Z1561,(R u50 Z2759 50),Z4068⟩,⟨(R (R Z977 u52 52) u148 148),Z1828,Z3052,(R (R Z977 u52 52) u148 148)⟩,⟨(R u87 Z1194 87),(R u57 Z2083 57),Z3496,(R u87 Z1194 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1207,(R u44 Z2132 44),Z3521⟩,⟨Z451,Z1411,(R (R (R u48 Z2459 48) u64 64) u176 176),Z3947⟩,⟨(R u48 Z752 48),(R u87 Z1569 87),(R u62 Z2768 62),Z4076⟩,⟨Z998,Z1841,Z3096,Z998⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1294 u58 58) u154 154),(R u44 Z2239 44),Z3651⟩,⟨Z556,(R (R Z1452 u61 61) u157 157),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4007⟩,⟨(R u65 Z821 65),Z1629,Z2818,Z4099⟩,⟨Z1037,Z1886,Z3295,Z1037⟩⟩,⟨⟨(R u70 Z279 70),(R Z1373 u123 123),(R (R Z2323 u105 105) u125 125),Z3823⟩,⟨Z625,Z1492,Z2690,Z4032⟩,⟨Z892,(R (R Z1687 u105 105) u113 113),Z2859,Z4135⟩,⟨(R u70 Z1093 70),(R u70 Z1946 70),Z3328,(R u70 Z1093 70)⟩⟩,⟨⟨(R u1 Z386 1),Z1390,(R (R Z2376 u112 112) u126 126),Z3915⟩,⟨(R u70 Z674 70),Z1537,Z2736,Z4052⟩,⟨(R u87 Z931 87),(R Z1744 u114 114),Z2909,(R u87 Z931 87)⟩,⟨(R u87 Z1158 87),(R u48 Z2025 48),Z3415,(R u87 Z1158 87)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z1225 57),(R u122 Z2163 122),Z3546⟩,⟨Z468,Z1416,(R u57 (R u50 Z2497 50) 57),Z3967⟩,⟨Z777,(R u87 Z1578 87),Z2783,Z4081⟩,⟨Z1002,(R Z1849 u108 108),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z1002⟩⟩,⟨⟨Z187,(R Z1316 u89 89),(R u44 Z2243 44),Z3670⟩,⟨(R Z578 u108 108),(R (R Z1476 u89 89) u125 125),Z2630,Z4016⟩,⟨Z845,Z1636,(R Z2832 u23 23),Z4107⟩,⟨(R u87 Z1045 87),(R (R Z1902 u69 69) u103 103),(R (R Z3311 u112 112) u126 126),(R u87 Z1045 87)⟩⟩,⟨⟨(R u7 Z296 7),Z1377,(R (R Z2328 u105 105) u125 125),Z3868⟩,⟨(R u6 Z635 6),(R u62 Z1500 62),(R Z2694 u114 114),Z4036⟩,⟨(R Z897 u114 114),(R u50 Z1699 50),(R (R Z2883 u64 64) u184 184),Z4153⟩,⟨(R u70 Z1103 70),(R u70 Z1951 70),Z3373,(R u70 Z1103 70)⟩⟩,⟨⟨(R u65 Z405 65),Z1394,Z2382,Z3922⟩,⟨(R u7 Z688 7),Z1544,(R (R Z2751 u113 113) u125 125),Z4059⟩,⟨Z939,(R u107 Z1774 107),(R u57 Z2927 57),Z939⟩,⟨Z1178,(R (R (R Z2059 u72 72) u103 103) u112 112),Z3443,Z1178⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z1232 57),(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),Z3606⟩,⟨Z486,Z1420,(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3979⟩,⟨Z792,(R (R Z1610 u64 64) u160 160),Z2806,Z4087⟩,⟨Z1013,Z1858,Z3245,Z1013⟩⟩,⟨⟨(R u6 Z261 6),(R (R Z1345 u59 59) u155 155),(R (R Z2299 u61 61) u173 173),Z3701⟩,⟨Z584,(R (R Z1480 u89 89) u125 125),(R Z2645 u123 123),Z4020⟩,⟨Z856,(R u1 Z1647 1),Z2837,Z4112⟩,⟨(R u6 Z1060 6),(R u6 Z1918 6),Z3317,(R u6 Z1060 6)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1381,(R u48 Z2333 48),Z3906⟩,⟨(R u6 Z647 6),Z1512,Z2700,Z4043⟩,⟨Z913,(R u50 Z1710 50),Z2892,Z4158⟩,⟨(R u87 (R u71 Z1144 71) 87),(R u7 Z1967 7),Z3382,(R u87 (R u71 Z1144 71) 87)⟩⟩,⟨⟨Z427,Z1403,(R u48 Z2390 48),Z3931⟩,⟨(R u7 Z700 7),Z1553,(R u62 Z2755 62),Z4064⟩,⟨Z956,Z1799,(R u122 (R u121 Z2976 121) 122),Z956⟩,⟨(R Z1187 u23 23),(R u57 Z2072 57),Z3472,(R Z1187 u23 23)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1271,(R u48 (R u44 Z2235 44) 48),Z3641⟩,⟨(R u107 Z516 107),Z1428,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3989⟩,⟨(R u1 Z802 1),Z1617,Z2811,Z4093⟩,⟨(R (R Z1028 u5 5) u23 23),(R Z1874 u5 5),(R (R Z3259 u123 123) u125 125),(R (R Z1028 u5 5) u23 23)⟩⟩,⟨⟨(R u70 Z275 70),Z1354,Z2304,Z3726⟩,⟨(R Z601 u5 5),Z1486,Z2680,Z4027⟩,⟨Z866,(R u1 Z1659 1),(R u87 Z2845 87),Z4119⟩,⟨(R u6 Z1073 6),(R u70 Z1938 70),Z3321,(R u6 Z1073 6)⟩⟩,⟨⟨(R u1 Z373 1),Z1386,(R u62 (R u48 Z2343 48) 62),Z3910⟩,⟨(R u70 Z667 70),(R Z1532 u126 126),(R (R Z2721 u61 61) u181 181),Z4048⟩,⟨(R u87 Z925 87),Z1724,Z2899,Z4164⟩,⟨(R u87 (R u71 Z1152 71) 87),(R u7 Z1976 7),Z3388,(R u87 (R u71 Z1152 71) 87)⟩⟩,⟨⟨Z437,Z1407,(R (R (R Z2432 u79 79) u103 103) u112 112),Z3937⟩,⟨Z739,(R u87 Z1562 87),(R u50 Z2760 50),Z4071⟩,⟨Z978,Z1829,(R (R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64) u188 188),Z978⟩,⟨(R u87 Z1196 87),(R Z2086 u43 43),Z3498,(R u87 Z1196 87)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
