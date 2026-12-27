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
private def s2472828 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 12885426181) (lf 286725) (lf 286725)) (lf 10994736874783114616866) (lf 1035937878814244998) (lf 7584210991)) (node (node (lf 663569) (lf 98967321215016) (lf 663569) (lf 663569)) (lf 132503030833321) (lf 14966989007) (lf 16980484285)) (node (node (lf 50031738724379) (lf 16913318012) (lf 50031738724379) (lf 50031738724379)) (lf 34638576115739) (lf 136903761928345) (lf 3457315)) (node (lf 8264866511433774596240) (lf 4228341791) (lf 131407143297191) (lf 3424599))) (node (node (node (lf 565253) (lf 11274616839) (lf 565253) (lf 565253)) (lf 7315365933) (lf 8560262142083443769540) (lf 62129856946257)) (node (node (lf 1220629) (lf 123157382692916) (lf 1220629) (lf 1220629)) (lf 33538661834789) (lf 101553310987325458780586000) (lf 141303956119745)) (node (lf 4093878299) (lf 35738222026805) (lf 14698586317) (lf 3309873)) (node (lf 1351717) (lf 141300197744817) (lf 1925227) (lf 3391845))) (node (node (node (lf 79791760533807327459983364) (lf 16912539772) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3154468903) (lf 120410416439491) (lf 141303419314385)) (node (node (lf 117110136348821) (lf 109964048269376) (lf 117110136348821) (lf 117110136348821)) (lf 846777897163456660) (lf 5704933443) (lf 3449251)) (node (lf 4228128799) (lf 95507501207548606221221916) (lf 1135026967093543068) (lf 3522875)) (node (lf 810742502202318980) (lf 5570601027) (lf 130857655943338) (lf 3482023))) (node (node (node (lf 385041) (lf 2031761) (lf 385041) (lf 385041)) (lf 1450033) (lf 1679563) (lf 17249018089)) (node (node (lf 10330428900450345598984) (lf 131955623329876) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 35737953443865) (lf 14295802005) (lf 3293455)) (node (lf 53328528793625) (lf 139100905971869) (lf 17248821457) (lf 3195211)) (node (lf 10920724719606218129416) (lf 97926090784102505085681668) (lf 8389500973) (lf 3506557)))) (node (node (node (node (lf 1335429) (lf 14630469637) (lf 1335429) (lf 1335429)) (lf 129204227498147) (lf 44535120453701) (lf 132507192090855)) (node (node (lf 1712273) (lf 119858042454056) (lf 1712273) (lf 1712273)) (lf 8855234388183685070992) (lf 14966972615) (lf 3129406)) (node (node (lf 10404368998033204142098) (lf 16644964464) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11584825526706189451290) (lf 50033349713947) (lf 3227943)) (node (lf 2885984291) (lf 106115691405471) (lf 132506789404873) (lf 3359067))) (node (node (node (lf 1613957) (lf 12885426183) (lf 1613957) (lf 1613957)) (lf 15906218155) (lf 8560262142083443769480) (lf 1657386792661942320)) (node (node (lf 46732801122323) (lf 16644472884) (lf 46732801122323) (lf 46732801122323)) (lf 33538930286613) (lf 123709085573321) (lf 1157563658807279808)) (node (lf 10805813403) (lf 33539064504365) (lf 16980336797) (lf 3473717)) (node (lf 29140078370853) (lf 141300197728433) (lf 13355938164705535475786) (lf 3539301))) (node (node (node (lf 7379382255801213173892) (lf 12080783412) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 91277957943850287122169894) (lf 981897982156300482) (lf 9445818464107210014928)) (node (node (lf 1237015) (lf 15436611648) (lf 1237015) (lf 1237015)) (lf 1396146674166186006) (lf 679955) (lf 3383707)) (node (lf 10805829787) (lf 139101174472891) (lf 123160269275294) (lf 3408193)) (node (lf 3154452519) (lf 6644392003) (lf 62129722712109) (lf 3473779))) (node (node (node (lf 647215) (lf 98966247473176) (lf 647215) (lf 647215)) (lf 62125695672361) (lf 15906513101) (lf 16712016057)) (node (node (lf 101715094462601) (lf 128657491050586) (lf 101715094462601) (lf 101715094462601)) (lf 101716973658265) (lf 22951903254) (lf 3277077)) (node (lf 53330676293657) (lf 9298023808194401632412) (lf 811075) (lf 3391821)) (node (lf 101716705222793) (lf 117111747322053) (lf 139104127639757) (lf 3408255)))) (node (node (node (node (lf 1597575) (lf 1884293) (lf 1597575) (lf 1597575)) (lf 129205167022243) (lf 128106595147973) (lf 132507192058031)) (node (node (lf 3422724115) (lf 131952670539816) (lf 3422724115) (lf 3422724115)) (lf 3557187619) (lf 1712209) (lf 141304224751857)) (node (lf 102815008776339) (lf 103916399583387) (lf 14967070923) (lf 3457321)) (node (lf 6644097059) (lf 105015844126878) (lf 128108608430249) (lf 3318163))) (node (node (node (lf 581639) (lf 14630469639) (lf 581639) (lf 581639)) (lf 12684992677) (lf 58829979623499) (lf 132507192107185)) (node (node (lf 83418980732527781374738436) (lf 116560715481146) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11363464594523139899412) (lf 132505178579145) (lf 3195139)) (node (lf 10805813397) (lf 68723570860061) (lf 16980385997) (lf 3408183)) (node (lf 88253503491431971867082756) (lf 9445602264933595545776) (lf 131407546245323) (lf 3211631))) (node (node (node (lf 630801) (lf 14228267092) (lf 630801) (lf 630801)) (lf 16040468655) (lf 5167996997) (lf 9445818464106941382832)) (node (node (lf 253975) (lf 138551351017536) (lf 253975) (lf 253975)) (lf 3825639465) (lf 46734814781461) (lf 3195149)) (node (lf 10671579287) (lf 139100906021037) (lf 23623114784) (lf 3342661)) (node (lf 127005338443943) (lf 1613893) (lf 68726792478797) (lf 3449251))) (node (node (node (lf 1695879) (lf 116558433779736) (lf 1695879) (lf 1695879)) (lf 91882494582086001678942224) (lf 5436465227) (lf 1153058409375531192)) (node (node (lf 6789122479188201341064) (lf 15436873824) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136902151184553) (lf 123709622493385) (lf 3162395)) (node (lf 106113677910169) (lf 4362592315) (lf 7315677221) (lf 3375445)) (node (lf 8560118005452542083208) (lf 954875284611965060) (lf 1135039063399416012) (lf 3539327)))) (node (node (node (node (lf 873787397950718084) (lf 16912449541) (lf 873787397950718084) (lf 873787397950718084)) (lf 1417261) (lf 114912455598217) (lf 1080995317913796782)) (node (node (lf 10134659219) (lf 105565196386356) (lf 10134659219) (lf 10134659219)) (lf 417811) (lf 53331750395977) (lf 141304224686273)) (node (lf 981871590655615122) (lf 855787295844155546) (lf 15101288661) (lf 3178801)) (node (lf 11208532131) (lf 11806208975238779568176) (lf 136904835670185) (lf 3473761))) (node (node (node (lf 1630343) (lf 16107044871) (lf 1630343) (lf 1630343)) (lf 1433647) (lf 12175328513094859710530) (lf 132507057856721)) (node (node (lf 117110136283283) (lf 128655343566906) (lf 117110136283283) (lf 117110136283283)) (lf 103366442524836) (lf 8855378520966094717072) (lf 3293443)) (node (lf 1548445) (lf 68723839311917) (lf 1135030266031145164) (lf 3522871)) (node (lf 99517413531813) (lf 9445602263833815416992) (lf 130857723322570) (lf 3375473))) (node (node (node (lf 1679517) (lf 15033573472) (lf 1679517) (lf 1679517)) (lf 12819226791) (lf 7315497029) (lf 679987)) (node (node (lf 86871553228934) (lf 119860995244116) (lf 86871553228934) (lf 86871553228934)) (lf 3825541145) (lf 1531270608053633044) (lf 3162383)) (node (lf 14966579351) (lf 139101174472885) (lf 123710025179345) (lf 3408201)) (node (lf 1384489) (lf 46734412161093) (lf 7584194605) (lf 3391869))) (node (node (node (lf 927837191354318982) (lf 128653061865496) (lf 927837191354318982) (lf 927837191354318982)) (lf 106114751783081) (lf 7449731147) (lf 25502392380)) (node (node (lf 7969822190145161576584) (lf 138553498501216) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1116998273120764072) (lf 136903762026649) (lf 3326235)) (node (lf 123705863938201) (lf 4362592303) (lf 1603340847549022244) (lf 3490133)) (node (lf 32438613270563) (lf 12027628456416746422278) (lf 1135039063399170220) (lf 11274616837))))) (node (node (node (node (node (lf 286739) (lf 12885991488) (lf 286739) (lf 286739)) (lf 102816082665643) (lf 1035941177416278150) (lf 7449960527)) (node (node (lf 1187977) (lf 102265856147496) (lf 1187977) (lf 1187977)) (lf 132504104607917) (lf 16040730831) (lf 140754468831420)) (node (node (lf 50031738740763) (lf 131957099724906) (lf 50031738740763) (lf 50031738740763)) (lf 11584834534455804051498) (lf 1117015867454554312) (lf 3227941)) (node (lf 8265006124671624773776) (lf 516143) (lf 15503777959) (lf 3473751))) (node (node (node (lf 1122437) (lf 12080021511) (lf 1122437) (lf 1122437)) (lf 11879686315) (lf 7969930299079227113608) (lf 62129722499121)) (node (node (lf 29138736029715) (lf 15436513332) (lf 29138736029715) (lf 29138736029715)) (lf 33538661834773) (lf 101553901283135817486237712) (lf 141303419248833)) (node (lf 2214830101) (lf 35738222026797) (lf 16980336853) (lf 3375413)) (node (lf 29139809902627) (lf 141300197744801) (lf 61030211084363) (lf 3424613))) (node (node (node (lf 79791760605864921497911300) (lf 10201735192) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4228243495) (lf 129206509461699) (lf 141303419314353)) (node (node (lf 7822122132367603810436) (lf 116561118134336) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4228325399) (lf 5704933395) (lf 3482023)) (node (lf 2080595991) (lf 106115557187765) (lf 1135030265628426396) (lf 3277117)) (node (lf 1368103) (lf 6644342851) (lf 1941613) (lf 3359091))) (node (node (node (lf 647185) (lf 16912449553) (lf 647185) (lf 647185)) (lf 35737416622121) (lf 15906480331) (lf 17249018073)) (node (node (lf 10330428900450345582600) (lf 16644735060) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 106115288703145) (lf 118761551593620) (lf 3326223)) (node (lf 53330676293663) (lf 7084401006900703232156) (lf 123709622460577) (lf 3244363)) (node (lf 97318121824421) (lf 112713432342723) (lf 139104396091627) (lf 3539325)))) (node (node (node (node (lf 1597573) (lf 14630821978) (lf 1597573) (lf 1597573)) (lf 129205167038635) (lf 12101424440460528091144) (lf 132507192090831)) (node (node (lf 1204243) (lf 123156577386536) (lf 1204243) (lf 1204243)) (lf 8855301943827497320592) (lf 16040714439) (lf 25636487230)) (node (node (lf 102815008792731) (lf 138554572243056) (lf 102815008792731) (lf 102815008792731)) (lf 11584834533905444192282) (lf 190221619183690) (lf 3309863)) (node (lf 6644080675) (lf 105565935583406) (lf 132506789404841) (lf 3391835))) (node (node (node (lf 73735) (lf 12886007872) (lf 73735) (lf 73735)) (lf 11879686309) (lf 8560262142083443753096) (lf 1657386792527724592)) (node (node (lf 46732801155093) (lf 138550545711156) (lf 46732801155093) (lf 46732801155093)) (lf 11363464596172608782372) (lf 132505178595529) (lf 1157561459784024256)) (node (lf 10537361557) (lf 33539064504349) (lf 15101239501) (lf 3506485)) (node (lf 3020234789) (lf 141300197728417) (lf 13355938164705535475754) (lf 3359083))) (node (node (node (lf 7379454313395251101828) (lf 12482723857) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11879702699) (lf 1053955576194228418) (lf 9445818464107210014896)) (node (node (lf 1677910035) (lf 128655746220096) (lf 1677910035) (lf 1677910035)) (lf 1396149972701069334) (lf 6107586627) (lf 3178761)) (node (lf 10805829783) (lf 103916399665325) (lf 122610177917086) (lf 3522881)) (node (lf 10846892702916925472774) (lf 13356277955) (lf 8389501035) (lf 3506547))) (node (node (node (lf 9961593105864873607174) (lf 102264782405656) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62126769446957) (lf 1679557) (lf 16711884985)) (node (node (lf 101715631349909) (lf 131956025983066) (lf 101715631349909) (lf 101715631349909)) (lf 136901614280873) (lf 188021991850006) (lf 3424537)) (node (lf 87045020344130017658339344) (lf 9298023808193998979228) (lf 811043) (lf 3178833)) (node (lf 6789194545579406164104) (lf 918844288368394372) (lf 139104127639725) (lf 3441023)))) (node (node (node (node (lf 1335443) (lf 16107044869) (lf 1335443) (lf 1335443)) (lf 837765199746654370) (lf 128106595147913) (lf 131407411994831)) (node (node (lf 5570207763) (lf 16644374568) (lf 5570207763) (lf 5570207763)) (lf 3557187603) (lf 53331750412361) (lf 141304224751841)) (node (lf 120409073901723) (lf 105015911211163) (lf 14967070875) (lf 3162411)) (node (lf 3422904355) (lf 1581121) (lf 136905372803273) (lf 3375457))) (node (node (node (lf 1122439) (lf 1884167) (lf 1122439) (lf 1122439)) (lf 15906218149) (lf 58829979639883) (lf 132507192074449)) (node (node (lf 99516071190675) (lf 119859250413626) (lf 99516071190675) (lf 99516071190675)) (lf 11363464596172608667668) (lf 132506252353741) (lf 3219847)) (node (lf 1319069) (lf 35738221977645) (lf 16980385949) (lf 3424567)) (node (lf 95119098552483) (lf 9445602264933595545760) (lf 131407546245291) (lf 3285391))) (node (node (node (lf 368669) (lf 14630469649) (lf 368669) (lf 368669)) (lf 11745452199) (lf 7315497035) (lf 9445818463007429755056)) (node (node (lf 87421443301523) (lf 116561655005256) (lf 87421443301523) (lf 87421443301523)) (lf 3825639449) (lf 186922681647172) (lf 3244301)) (node (lf 12819095707) (lf 139100906021021) (lf 193520556703776) (lf 3211591)) (node (lf 783718705347707014) (lf 4899512387) (lf 68726792478765) (lf 3187075))) (node (node (node (lf 1433759) (lf 119856968712216) (lf 1433759) (lf 1433759)) (lf 91882494649641645356941328) (lf 5436465223) (lf 2072701)) (node (node (lf 7969714099905612644488) (lf 128657893703776) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136902151184537) (lf 136904298930389) (lf 3195163)) (node (lf 123705863954585) (lf 4362592303) (lf 195720318304324) (lf 3391829)) (node (lf 8560118009301034123400) (lf 1630279) (lf 1135039063399415980) (lf 1089543)))) (node (node (node (node (lf 73733) (lf 16912523388) (lf 73733) (lf 73733)) (lf 3020251173) (lf 128107668906181) (lf 1080995317645164718)) (node (node (lf 10403094675) (lf 109963242962996) (lf 10403094675) (lf 10403094675)) (lf 3959840803) (lf 62127843418185) (lf 141304224555201)) (node (lf 1286173) (lf 103366643761306) (lf 15101288653) (lf 3211569)) (node (lf 11476967587) (lf 11806208975238779568160) (lf 1117024664621465768) (lf 3490145))) (node (node (node (lf 1122313) (lf 2031623) (lf 1122313) (lf 1122313)) (lf 3288719403) (lf 129206509478091) (lf 132507057856689)) (node (node (lf 99516339658901) (lf 131953878499386) (lf 99516339658901) (lf 99516339658901)) (lf 103366442524820) (lf 8855446076609906966672) (lf 3326211)) (node (lf 1302559) (lf 68723839311901) (lf 1008926177527169180) (lf 3359035)) (node (lf 774711505958748292) (lf 1597507) (lf 130857723322538) (lf 3408241))) (node (node (node (lf 1679533) (lf 1884177) (lf 1679533) (lf 1679533)) (lf 16040452263) (lf 12249124497688531386436) (lf 203416228479026)) (node (node (lf 1253401) (lf 123159530176596) (lf 1253401) (lf 1253401)) (lf 35737953542185) (lf 1531270608053633044) (lf 3211535)) (node (lf 14966841503) (lf 139101174472877) (lf 123710025113761) (lf 3424585)) (node (lf 26940786663461) (lf 5167980613) (lf 68727060930637) (lf 3416479))) (node (node (node (lf 139273) (lf 131951596797976) (lf 139273) (lf 139273)) (lf 132503030849705) (lf 7449731143) (lf 208915598770236)) (node (node (lf 7969822190145161560200) (lf 15705358442) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1116998273120665752) (lf 136904298930377) (lf 3178785)) (node (lf 123708011454621) (lf 4362592287) (lf 195720318058532) (lf 3539285)) (node (lf 58827831877675) (lf 113812943986883) (lf 1957999) (lf 12080021509))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14227767301) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129204361732267) (lf 1035941177349128326) (lf 7449960495)) (node (node (lf 1319057) (lf 105564391079976) (lf 1319057) (lf 1319057)) (lf 132504104607913) (lf 14966972619) (lf 3129454)) (node (node (lf 50031738707987) (lf 16644915306) (lf 50031738707987) (lf 50031738707987)) (lf 11584834534455804051482) (lf 1008925627771322520) (lf 3162407)) (node (lf 8265006124671490523280) (lf 516127) (lf 1071984270166769830) (lf 3490135))) (node (node (node (lf 1220741) (lf 12080701492) (lf 1220741) (lf 1220741)) (lf 11611234469) (lf 8560226109437932765320) (lf 1657386792662171728)) (node (node (lf 46730922074131) (lf 128654940913716) (lf 46730922074131) (lf 46730922074131)) (lf 29140480991253) (lf 101553901350691461298487312) (lf 1157563659344281824)) (node (lf 4093911069) (lf 35738222026781) (lf 14698586269) (lf 3391797)) (node (lf 2751766563) (lf 141300197728441) (lf 61030211084331) (lf 3457381))) (node (node (node (lf 110512261243017) (lf 11274616849) (lf 110512261243017) (lf 110512261243017)) (lf 7449468967) (lf 129207314800843) (lf 132506789224625)) (node (node (lf 7822230220957683957892) (lf 119859653066816) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1396149973103820838) (lf 745555) (lf 3514795)) (node (lf 4228112411) (lf 106115557187757) (lf 123710025195727) (lf 3350935)) (node (lf 25841275035683) (lf 5033746499) (lf 7584194667) (lf 3391859))) (node (node (node (lf 385055) (lf 16912621692) (lf 385055) (lf 385055)) (lf 62125695688745) (lf 14027432133) (lf 17249018041)) (node (node (lf 119307280507029) (lf 138552693194836) (lf 119307280507029) (lf 119307280507029)) (lf 106115288703129) (lf 5570617367) (lf 3178773)) (node (lf 53328528777241) (lf 9298023808194401697964) (lf 9445746397715736690848) (lf 3260747)) (node (lf 101716168335525) (lf 117111478853827) (lf 132507057873101) (lf 3359103)))) (node (node (node (node (lf 1204359) (lf 15033475168) (lf 1204359) (lf 1204359)) (lf 102816082649251) (lf 1477220814650114056) (lf 132507192090799)) (node (node (lf 1543675923) (lf 15436415016) (lf 1543675923) (lf 1543675923)) (lf 434227) (lf 16040845519) (lf 25636487230)) (node (node (lf 102814874558611) (lf 16913465468) (lf 102814874558611) (lf 102814874558611)) (lf 105016045559979) (lf 190221619183642) (lf 3408169)) (node (lf 2886000675) (lf 105565935583390) (lf 136904835915977) (lf 3440987))) (node (node (node (lf 188423) (lf 14227767303) (lf 188423) (lf 188423)) (lf 12685025453) (lf 1663051) (lf 132507192107241)) (node (node (lf 46732801187861) (lf 105565599039546) (lf 46732801187861) (lf 46732801187861)) (lf 11363464596172608782356) (lf 132506252353743) (lf 3162371)) (node (lf 12684861595) (lf 68723570860085) (lf 16980386005) (lf 3522869)) (node (lf 3557105701) (lf 141300197630113) (lf 13355929156955920744490) (lf 3391851))) (node (node (node (lf 237585) (lf 12885426193) (lf 237585) (lf 237585)) (lf 11879702695) (lf 1679437) (lf 8892402629997261095088)) (node (node (lf 204823) (lf 131954281152576) (lf 204823) (lf 204823)) (lf 1515577) (lf 6107586579) (lf 3211529)) (node (lf 12819112095) (lf 103916399665309) (lf 1843297) (lf 3547567)) (node (lf 96218610196643) (lf 13624713411) (lf 7315742797) (lf 3539315))) (node (node (node (lf 1302663) (lf 105563317338136) (lf 1302663) (lf 1302663)) (lf 62126769446953) (lf 15906480325) (lf 141303956185273)) (node (node (lf 101715094446217) (lf 16644784218) (lf 101715094446217) (lf 101715094446217)) (lf 136901614280857) (lf 22951804950) (lf 3490073)) (node (lf 87046200935750735069642768) (lf 1564735) (lf 7181459523) (lf 3211601)) (node (lf 8560118009301034123428) (lf 954873085387358340) (lf 139104396091597) (lf 3473791)))) (node (node (node (node (lf 1597587) (lf 2031621) (lf 1597587) (lf 1597587)) (lf 1053937981860438178) (lf 119311039013061) (lf 131407411994799)) (node (node (lf 1812127763) (lf 138549740404776) (lf 1812127763) (lf 1812127763)) (lf 483379) (lf 62127843434569) (lf 141304224751809)) (node (lf 120409073868947) (lf 104466222637226) (lf 14698504347) (lf 3260715)) (node (lf 6644129827) (lf 35738356260897) (lf 136905372803241) (lf 3408225))) (node (node (node (lf 1237127) (lf 1884295) (lf 1237127) (lf 1237127)) (lf 15906349229) (lf 58829979607107) (lf 132507192074417)) (node (node (lf 117108257235091) (lf 123157785346106) (lf 117108257235091) (lf 117108257235091)) (lf 103916265447573) (lf 132506252353737) (lf 3227907)) (node (lf 12684861589) (lf 35738221977629) (lf 16980287693) (lf 3473719)) (node (lf 99517145063587) (lf 9445602264933595480224) (lf 130307900137643) (lf 3309935))) (node (node (node (lf 9887797121271134814212) (lf 14630920282) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12819226795) (lf 5436448837) (lf 811091)) (node (node (lf 83573018345606) (lf 15436677192) (lf 83573018345606) (lf 83573018345606)) (lf 4362543145) (lf 1531270608053633044) (lf 3260685)) (node (lf 14966579355) (lf 106115557138605) (lf 193520556703776) (lf 3227975)) (node (lf 1035923583082487942) (lf 5167947843) (lf 8389533805) (lf 3219847))) (node (node (node (lf 1695903) (lf 123155503644696) (lf 1695903) (lf 1695903)) (lf 97318524526761) (lf 7449747535) (lf 25502392428)) (node (node (lf 7969822190145161576596) (lf 131956428636256) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614182553) (lf 136903762026697) (lf 3244315)) (node (lf 123708011454623) (lf 4362592287) (lf 195720318304292) (lf 3424597)) (node (lf 8560118009301034107016) (lf 4899528771) (lf 1080994218401956012) (lf 1187973)))) (node (node (node (node (lf 172037) (lf 1187975) (lf 172037) (lf 172037)) (lf 3288703013) (lf 128106595131529) (lf 1076488969238724782)) (node (node (lf 10403111059) (lf 116560312827956) (lf 10403111059) (lf 10403111059)) (lf 1482805) (lf 62128917192781) (lf 141303956250849)) (node (lf 2214830107) (lf 104466155389082) (lf 16980386011) (lf 3244337)) (node (lf 11476983971) (lf 11806208975238511067168) (lf 1080992019110232232) (lf 3514795))) (node (node (node (lf 40134926082057) (lf 2031751) (lf 40134926082057) (lf 40134926082057)) (lf 3288719399) (lf 129206375243971) (lf 141303419347121)) (node (node (lf 117108525703317) (lf 16644522042) (lf 117108525703317) (lf 117108525703317)) (lf 101167217803412) (lf 696403) (lf 3350935)) (node (lf 2214846491) (lf 68723570810925) (lf 1135030266031145116) (lf 3391803)) (node (lf 810740302977712260) (lf 4765294659) (lf 1071986469458493610) (lf 3441009))) (node (node (node (lf 918828892453732484) (lf 1884305) (lf 918828892453732484) (lf 918828892453732484)) (lf 16040583343) (lf 14027432139) (lf 2040039)) (node (node (lf 18143619768341) (lf 15436775508) (lf 18143619768341) (lf 18143619768341)) (lf 35737953542169) (lf 186922681532436) (lf 3244303)) (node (lf 8191210140627843104918) (lf 139101174472861) (lf 141302345490593) (lf 3457353)) (node (lf 89462576903014139050622984) (lf 5704851525) (lf 68727060930605) (lf 3441021))) (node (node (node (lf 270353) (lf 16644243480) (lf 270353) (lf 270353)) (lf 132504104607919) (lf 14027448523) (lf 17249050861)) (node (node (lf 1269787) (lf 16108011632) (lf 1269787) (lf 1269787)) (lf 1531963) (lf 123709622395033) (lf 3211553)) (node (lf 123708011454617) (lf 516155) (lf 16040927463) (lf 3359063)) (node (lf 58827831894059) (lf 127007083520195) (lf 7584211051) (lf 12080685108))))) (node (node (node (node (node (lf 1204357) (lf 14228168788) (lf 1204357) (lf 1204357)) (lf 102815948431523) (lf 1646665) (lf 13503521126143666798638)) (node (node (lf 1450129) (lf 116559507521576) (lf 1450129) (lf 1450129)) (lf 7084346957107568115856) (lf 16040714443) (lf 25636487230)) (node (node (lf 10404224882845128286226) (lf 138554169589866) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11584834534455803985946) (lf 1794139) (lf 3211559)) (node (lf 2617548835) (lf 106115691405487) (lf 136905372803303) (lf 3539287))) (node (node (node (lf 1351813) (lf 12482723847) (lf 1351813) (lf 1351813)) (lf 12684992683) (lf 8560262138234951729288) (lf 1657386792662171696)) (node (node (lf 29139004465171) (lf 131953475846196) (lf 29139004465171) (lf 29139004465171)) (lf 33538930286629) (lf 114912858317001) (lf 1157563659344150720)) (node (lf 4093878293) (lf 68723839311931) (lf 16980336845) (lf 3424565)) (node (lf 3557072931) (lf 106115557105825) (lf 59930564976683) (lf 3506533))) (node (node (node (lf 6198790635083801870468) (lf 12080021521) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7449600047) (lf 129207314768067) (lf 141303419117745)) (node (node (lf 7822230220957885309060) (lf 123158187999296) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1396149973103820822) (lf 680003) (lf 3547567)) (node (lf 4228112407) (lf 106115557187741) (lf 123710025195679) (lf 3375425)) (node (lf 2751782947) (lf 6644359235) (lf 68727060930667) (lf 3424627))) (node (node (node (lf 647199) (lf 92369177608216) (lf 647199) (lf 647199)) (lf 62126769446959) (lf 1712333) (lf 16712016089)) (node (node (lf 119307817394327) (lf 15436824666) (lf 119307817394327) (lf 119307817394327)) (lf 136902151184565) (lf 22951903302) (lf 3227925)) (node (lf 53330676293661) (lf 9298023808194401697948) (lf 876643) (lf 3342667)) (node (lf 101716168335497) (lf 117111747289283) (lf 132507057873069) (lf 3383707)))) (node (node (node (node (lf 1335431) (lf 1884165) (lf 1335431) (lf 1335431)) (lf 129205167055019) (lf 1477224663142137864) (lf 132507192058063)) (node (node (lf 1812111379) (lf 128654135607336) (lf 1812111379) (lf 1812111379)) (lf 3959857203) (lf 8781650092566125297862) (lf 25636487230)) (node (lf 120409073885339) (lf 105016045559963) (lf 190221619118106) (lf 3424553)) (node (lf 3422871587) (lf 105565935485086) (lf 136904835915945) (lf 3490139))) (node (node (node (lf 319495) (lf 14228185172) (lf 319495) (lf 319495)) (lf 15906250925) (lf 43435877294147) (lf 141303419363565)) (node (node (lf 83417800140907063963435012) (lf 109963645616186) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11363446580124630417428) (lf 123709085556937) (lf 3187075)) (node (lf 1286299) (lf 68723570860077) (lf 15101239453) (lf 3359031)) (node (lf 3557138469) (lf 7121298999747529801888) (lf 13355938164155175485482) (lf 3457387))) (node (node (node (lf 368657) (lf 14227767313) (lf 368657) (lf 368657)) (lf 12819243183) (lf 5436448843) (lf 9445818464107209818288)) (node (node (lf 188435) (lf 16644571200) (lf 188435) (lf 188435)) (lf 4362543157) (lf 1744981) (lf 3178765)) (node (lf 14966595743) (lf 139100906021045) (lf 23623114832) (lf 3195205)) (node (lf 127004935774371) (lf 111063963566275) (lf 7315742765) (lf 3252619))) (node (node (node (lf 1433735) (lf 109961363914776) (lf 1433735) (lf 1433735)) (lf 91880723694654925561987088) (lf 1941709) (lf 136904835801273)) (node (node (lf 101715631349897) (lf 138553095848026) (lf 101715631349897) (lf 101715631349897)) (lf 106115288604825) (lf 188021991850006) (lf 3522841)) (node (lf 123705863954589) (lf 4362592315) (lf 7315677253) (lf 3342673)) (node (lf 8560081976655523119240) (lf 954875284410613892) (lf 139104396091565) (lf 3506559)))) (node (node (node (node (lf 1597603) (lf 2031749) (lf 1597603) (lf 1597603)) (lf 1053944579064422562) (lf 128107132035269) (lf 1080995317913796814)) (node (node (lf 3422740499) (lf 102266661453876) (lf 3422740499) (lf 3422740499)) (lf 417827) (lf 62128917192783) (lf 141304224686305)) (node (lf 837756402579759250) (lf 104466222637210) (lf 122060489179290) (lf 3457327)) (node (lf 87650737709102135901454371) (lf 35738356162593) (lf 132506789159081) (lf 3440993))) (node (node (node (lf 1368199) (lf 15704342535) (lf 1368199) (lf 1368199)) (lf 8707709976289488486564) (lf 12175256455500821782594) (lf 141303419347177)) (node (node (lf 99516339626131) (lf 15436562490) (lf 99516339626131) (lf 99516339626131)) (lf 103915996881045) (lf 8265082710607389065360) (lf 3260675)) (node (lf 1286293) (lf 68723839311925) (lf 16980287645) (lf 3506487)) (node (lf 99517413499043) (lf 9445602264933327044768) (lf 131407411765419) (lf 3342703))) (node (node (node (lf 1417373) (lf 15033171985) (lf 1417373) (lf 1417373)) (lf 16040452267) (lf 7315529805) (lf 811059)) (node (node (lf 86871620378758) (lf 16644636744) (lf 86871620378758) (lf 86871620378758)) (lf 4362543129) (lf 186922681647124) (lf 3326221)) (node (lf 12819095703) (lf 106115557138589) (lf 193520556703776) (lf 3342663)) (node (lf 1035923583015338118) (lf 5704818755) (lf 7584194637) (lf 3375485))) (node (node (node (lf 1695919) (lf 15436283928) (lf 1695919) (lf 1695919)) (lf 106114751783085) (lf 5302214727) (lf 208915598770236)) (node (node (lf 7969822186296669536392) (lf 16644833376) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 864792845361676440) (lf 119311307448473) (lf 3277083)) (node (lf 106113677893785) (lf 532543) (lf 195719646969892) (lf 3473749)) (node (lf 1400875) (lf 5302198343) (lf 1135037413930401964) (lf 10201636888)))) (node (node (node (node (lf 303109) (lf 10201653272) (lf 303109) (lf 303109)) (lf 4094042157) (lf 119311039013001) (lf 1974385)) (node (node (lf 84672462880915) (lf 119858847760436) (lf 84672462880915) (lf 84672462880915)) (lf 31339638579221) (lf 62128917192777) (lf 141303956250817)) (node (lf 1946378261) (lf 1548349) (lf 15101288605) (lf 3260721)) (node (lf 93469629776035) (lf 141300197744825) (lf 1117020816129196200) (lf 3375461))) (node (node (node (lf 79790579942186610048679940) (lf 16912449543) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4228259887) (lf 129207314784459) (lf 132507057660081)) (node (node (lf 117110136316053) (lf 138550948364346) (lf 117110136316053) (lf 117110136316053)) (lf 103366241058964) (lf 6107603027) (lf 3416479)) (node (lf 2214846487) (lf 68723570810909) (lf 1135030266031079580) (lf 3440955)) (node (lf 810742502000967812) (lf 5033730115) (lf 129758144315562) (lf 3457393))) (node (node (node (lf 253969) (lf 2031633) (lf 253969) (lf 253969)) (lf 8781505959783715651750) (lf 13758980293) (lf 2031846)) (node (node (lf 10330428896601853558792) (lf 128657088397396) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 31339638497305) (lf 14564368581) (lf 3260687)) (node (lf 1318945) (lf 139100905971885) (lf 15101272273) (lf 3490121)) (node (lf 10920724719606218145828) (lf 5704884293) (lf 8389501005) (lf 3473789))) (node (node (node (lf 401425) (lf 138548666662936) (lf 401425) (lf 401425)) (lf 106114751766697) (lf 14027448519) (lf 17249050813)) (node (node (lf 32437673631771) (lf 2031846) (lf 32437673631771) (lf 32437673631771)) (lf 34638710399003) (lf 136904298930329) (lf 3277089)) (node (lf 7084274890716363292816) (lf 4228341807) (lf 16040911015) (lf 3408215)) (node (lf 58827831861283) (lf 127007486189767) (lf 7584211023) (lf 12482723845))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f72487c3cd0b71 0x244633a86c18d82 0x1b6a489c6db00d5 0x1403586b10faa) (w 0x245e19b8676922b 0xdf434349198baa 0x24761a183169237 0x247e2f585e900b9)) (q (w 0x15435687d30d9d 0x16fa491c0051243 0x1ab40024925888e 0x249e35780a90d5b) (w 0x24a602a86b30da1 0x9640cf492b8db6 0x8d4231805c925b 0x172497c5bb0b82))) (q (q (w 0x6bc49049318a4e 0x1b243b84921800a 0x24d635880049267 0xab249bc6b30152) (w 0xb1a49cc6bf0e4a 0x1b0c3d2493b819a 0x135a49fc573127b 0x8a402e49418142)) (q (w 0x1f9c3d5446388c6 0x159c2e285aa8f57 0x251606e82c69287 0x1acc35885690009) (w 0x252625f865a928f 0x15da4a5c35500b9 0x11ac02e494d87ba 0xa3c19682aa929f)))) (q (q (q (w 0x1c563d9871492a3 0xd6434149538dee 0x135626a880492ab 0x1d524abc4bf09b1) (w 0x1f443f547558f9e 0xaba4adc78112b3 0x1cea4aec01f003a 0x1c2239dc3030d92)) (q (w 0x1f9c3f247098f9e 0x1ca649e872892bf 0x1caa4b0c7db0ee5 0x25963bc89638f3a) (w 0x1f043bb4967855e 0x25ae26c89698f4a 0x1724b6c6c50ef1 0x1b1c396496f86b6))) (q (q (w 0x1b243f286868e5b 0x25ce14283b892e3 0x255e010801d12ad 0x1c424bac7db0fb1) (w 0xc9c33c47118d86 0x25e625e84d892ef 0x189a4bdc021003a 0x25f63f286c90f72)) (q (w 0xeda4bfc34f062d 0x1f943444981850a 0x17fc34249838d92 0x139c23d8684930b) (w 0x26264c18722930f 0x203a379c7d50de5 0x1f4c378498b8b0e 0x1cbc3f387468de3))))) (q (q (q (q (w 0x25664ac86868e5f 0x172376c79d0dd9 0x1f6c3d0498d8bde 0x1c963ed87248f43) (w 0x1d2223ac4750d09 0x24cc3f2498f8e4a 0x264612c80789267 0x1a144c9c95f0f25)) (q (w 0x265e4bd8804932b 0x1c9a4ccc6c10ee9 0x17b44c6499b8d82 0x26764cd8678931b) (w 0x1c3a4cfc95f0f3d 0x175433a470f8fa2 0x1dcc3ed87949343 0x1ac35e86e28ee7))) (q (q (w 0x1b8e1a182b88d7b 0x19da4b9c2e312e5 0x57c07c49a38baa 0x269e11882bc934b) (w 0x203a4d4c9330d09 0x1f9c3be49ab8cba 0x26be3e88780935b 0x1a224d8c95b09cd)) (q (w 0x26ac40a49b386ee 0x26d64af87d69357 0x1e942bb49b78cea 0x1a1a361c7770d86) (w 0xdf434447a586ee 0x1d763e0875c9373 0x26ee32982510c91 0x26324dec25b03e5)))) (q (q (q (w 0x19544a649bf8266 0x270e1ac82ba9383 0x3e24e2c4fd0ac9 0x24c24e3c2ef02fa) (w 0x1a0c1ad89318a52 0x27242f789309393 0x273623583ee9397 0x11bc02e85330bed)) (q (w 0x25be1ae896e939f 0x1f5c36487e51235 0x182448249d18cf2 0x26324e9c56711fe) (w 0x25ba4eac6830a6e 0x275e34c89d50a6a 0xd961b3805706c9 0xd9e1e6845f07dd))) (q (q (w 0x248a345c3710d15 0x40408284350862 0x7ec0ff850d0a16 0x1b843c887b483f7) (w 0x134a3dac06b0c0e 0x1e8a4ecc57312d2 0x19e24edc5731222 0x172c33a49dd866e)) (q (w 0x1ab635786ac93bf 0x12f4357c0ab09ad 0x278e0d6894c93c3 0x25e2367c6cf00a9) (w 0xa3416349798156 0x24ae495806a93cb 0xf5c49a49e782ce 0x1f5435846b38d66)))))) (q (q (q (q (q (w 0x159c2e285728d63 0xb144ac8732926b 0x27a614a865a92b3 0xb1a4f5c5cb0ced) (w 0x1ab24f6c0cd06de 0xf6c2b949ef898e 0x27ce05f82be93e3 0x18924fac49f0c55)) (q (w 0x1b043d149f7893e 0x27e62fe86848d83 0x15d24fdc6c113d5 0x1f9436489fd8f3e) (w 0x1b1e363874a93ff 0x145a3a5c3710d11 0x159c2ba4a018896 0x28164ff86849407))) (q (q (w 0x197442e4a078bfa 0x282625e84d690bb 0x282e2b385c5140d 0x153a506c9ad0e45) (w 0x12f42694a0f893e 0x284e06684e89423 0x134a50ac6c90efa 0x9b43134a1787ba)) (q (w 0x283650682ac9433 0x218250aca150ee1 0x5a42a84a1b90ba 0x1b243c98550943b) (w 0x3340b484e90efa 0x2ac50a8a088efb 0x282250fc4bd142b 0xabc39586c50ef2)))) (q (q (q (w 0x1dfc3ed87c48d8b 0x1b243e1865a9443 0x1f0e3ce87368d93 0xc841824a238f0a) (w 0x289e0918550944b 0x1fac399c7d10e65 0xddc4d982c51453 0x28b62e185b89457)) (q (w 0xbe617c80bf05f5 0xafa17dc3950aa1 0x3f428643958172 0x28c614682aa945f) (w 0x1e52519c1ad0555 0x154433c8a3592ea 0x28e64da8684946f 0x26d433c4a3b8cea))) (q (q (w 0x1f943f387b8947b 0x19d2520c625147f 0x1e4a35fc6bf0fb2 0xcb433c4a43935a) (w 0x26764ce82aa948b 0x280600a81151401 0x1e6a523c5c70ce9 0x28a41634a498f3a)) (q (w 0x292e1be82950d12 0x1aa4c9c9930aa1 0x288c16346dd8dba 0xb5c50983771447) (w 0x26c43424a4d819a 0x293e2e28a029363 0x1de63bc89630559 0x1efa4b1c4490b7d))))) (q (q (q (q (w 0x29044fc4a518f82 0xbbc1d74a538bfa 0x295e2fd85ba94ab 0x1ce252cc5d50c49) (w 0x1ccc16347398e9a 0x154252ec7dd14b7 0x1f443ad4a5f824a 0x1d7e3e1875e8eb7)) (q (w 0x1a12375c7d10dd5 0x1f0e3c2879d0fde 0x1eea3d1c7d10f45 0x1dd2530c6250d7e) (w 0x298e26989119222 0x1f443ba4a6587ba 0x29962ea8a648eeb 0x1f5c3f387e51365))) (q (q (w 0x26ca533c6750fcb 0x15443cd879d0fde 0x37606e8a088f37 0xaaa361c6c309a5) (w 0x28842734a69851e 0xf342254a6b8cb6 0x1ca639482aa8897 0x1b6249fc93f0f91)) (q (w 0x288450946d98fa6 0x159c47d49e993d2 0xf7449f89489443 0x6b41ee86c2927f) (w 0x285e25f8a169293 0x22be45888af1166 0x153a4c8c0371321 0x1f1432d4a6d8812)))) (q (q (q (w 0xf7425f89d88f8b 0x29be23484b693b3 0x29c645c83271195 0xaf415c81350185) (w 0x155423984e694e7 0x14c4299805c94eb 0x14dc29a805c94ef 0x9b41b8839894f3)) (q (w 0x29ee44588f5116a 0x1a2253eca411235 0x297c33c4a7f870a 0xe2a52fc7dd0f2e) (w 0x17d21c5c38d00e6 0xc121c6c05900ae 0xf82540c29506fa 0x2a0e2ba857b0ad2))) (q (q (w 0x17c62f8805b0be5 0xc7418a812d125d 0x17ce2f285b8825b 0x2a1635184b50ca1) (w 0x602543c4c511b1 0xeca544c1490252 0x84418a4a8b8686 0x2a3e1058318951b)) (q (w 0xc52548c1a103e9 0x26d433b4a93844a 0x2a5e0668870952b 0x2a66022850101f1) (w 0x237254dc19d0629 0x2a7e4718a9d8cba 0x6fa550c04501e1 0x1e042744aa38336))))))) (q (q (q (q (q (q (w 0x140433847818fa2 0xd243414aa58b32 0x1d3e3ea874e954f 0xc52554c6591425) (w 0x8f41624aab841e 0x1ac40024aad847e 0x1dfa557c6cd0d63 0x1f043cc4ab192ea)) (q (w 0x290434247998f7e 0x11a432847bf893e 0x158c32944698c96 0x1f6c3ec89a29567) (w 0x2ad626284e68fb3 0xb1255bc5d513e9 0x19e2122c247048a 0x8a410a4ab9867e))) (q (q (w 0x2af621d85b89577 0xc5236cc6d900d5 0x247c3414abf8416 0x17942f3805c9583) (w 0x26fe4df86829587 0x152562c155062d 0x1b4433a85d30ba2 0x180c03586db0faa)) (q (w 0x1f6c3d645d19572 0x1b463e887268ba7 0x11407d46db8556 0x1eb63e087ae8e4f) (w 0x16fa3d7c2d31275 0x120c3294ac78416 0x12043284ac98c96 0x5dc1dc4acb891a)))) (q (q (q (w 0x2b3e2f18682959b 0xee2568ca3f0d0d 0x3e24dfc349137e 0x1a644df4ad3808a) (w 0x5a416e839a937f 0x2b5e111828a95ab 0x195c14b81b10ae9 0xd9e01483668363)) (q (w 0x2a22225c45f0895 0x9c0de4a89810a 0x6ee01381ba837b 0xfc20dfc027037d) (w 0xa41f543f18052 0xfbe01483ee87d7 0x60a0ebc03703ad 0x9c0e04183810a))) (q (q (w 0xa2e043828a8383 0x362063c025018d 0xdc0e940d9806a 0x75601b81d483a7) (w 0x35a06ac03501a9 0x2140c040d7806a 0x12601980488303 0x11a0c2c0850309)) (q (w 0x2140bf40478066 0x5fe0438286810b 0x312143c0870511 0x9406140c5804a) (w 0x30e04484b8804b 0x12da144c0890975 0xcc02544b78112 0xfb601483ec8097))))) (q (q (q (q (w 0x1002201c0390805 0xe420244018072 0xa601489cc880b 0x2b5a044c08914dd) (w 0xb9c3714087810e 0x12ee34a8aa68973 0x2ba4e6c2251545 0x6c02140af803a)) (q (w 0x128e04084a28087 0xfa252c0810949 0x6c020403f8036 0x10604084a08037) (w 0xfe21f0c02107c1 0xbc0e543f98062 0x9be03f826e8397 0x5b2058c01d0161))) (q (q (w 0x1f40b5416d80fa 0x9ce03f827282d7 0x2a62138c07f04e1 0xbd455244a185ea) (w 0x272e34c89ca94df 0x1254cc567127d 0x1adc00246b58d6a 0x1ae635c80048d6f)) (q (w 0x152002c6bb0009 0x1b4c02a46bb8daa 0x15636b80548da7 0x1aa36ac6df00d5) (w 0x1c040cb406b8dc2 0x92638b8248832f 0x196a22dc76908b5 0x1f1c32d46d78f92)))) (q (q (q (w 0x1b863e5865a8dbf 0x65a32dc7cd0cb5 0x1f0412441978f82 0x1c063ce87848493) (w 0x1bba38bc79d0f1d 0x1d343a046ef8e9a 0x1d363f387888e83 0x1e2a39ec7db0e79)) (q (w 0x1f6c22d47698fb6 0x1e163ed87c488b7 0x1c1236fc7d10dbd 0x1f4c38947058fa6) (w 0x1d863ea87608e27 0x1c0a373c7cf0dcd 0x1f3c35a47038f9e 0x1c7e3d9871e8d6b))) (q (q (w 0x1ada3b2c7b30ec9 0x1ecc35d46b78f66 0x1b563d986d48d77 0x1aa35cc7910d71) (w 0x1d1437c406b8f22 0x163a280048df3 0x6202ac74500a9 0x1c400c4035806a)) (q (w 0xce019801880e3 0x6201bc0370031 0x1b400c40398072 0x1be037801880db) (w 0x623a2c81d0031 0x207c00c4789906a 0x1e3e41280188f17 0x623c8c83d0031)))))) (q (q (q (q (q (w 0x20ac00c479d9082 0x6641780188f67 0x1e2006c00d00f1 0x4403c400f801e) (w 0x10e01580428023 0x6a01fc02b007d 0x1ec021401b8056 0xfe03d803e8057)) (q (w 0x12200dc07b0035 0x8c02340438046 0x126011804a808f 0x2732025c24b010d) (w 0x8c0194027804e 0xce3fa87448047 0x1e2a03cc8110f11 0x1ff43c740878fee))) (q (q (w 0x1e2640b87908e8b 0x1eca3c5c81b0f39 0x201c00c478f9006 0x6c614681b08033) (w 0x1e462a987990c55 0x1e662dc82290b81 0xe623cec447079d 0x28ca3d9c36f05aa)) (q (w 0x6ea3e0c28f05b6 0x1f1615e82bb0462 0x6b44a847c78172 0x16e43cc85f88f93) (w 0x139627282c88f97 0x17543e4899b0ced 0x4c3e347cd865a 0x1f3e11185ba8f8f)))) (q (q (q (w 0x1223e8c1970e69 0x12220ec0fb083a 0x1b42a440498106 0x1cc2a4408380e2) (w 0x1f56246861b0fa7 0x1f6e2ea85cb1205 0x22b23f3c5670ae5 0x172c2b947f59366)) (q (w 0x1fd240dca210fef 0x56406b47f59372 0x17043cc821281af 0x16e2242c077090a) (w 0x2b0c2dd481d9586 0x26e445e481f8422 0x20ae06684ec904b 0x20be06083570575))) (q (q (w 0x20d620a841b0c99 0x20f624e84971255 0x15442a7816502c2 0x20ec42f890910fa) (w 0x4b20b0c81511ee 0x122421441658422 0xa5416248418902 0x1f0619087c09207)) (q (w 0x244a4a8c4c509d1 0x26243e049cd8de6 0x1dd43c64a3386e2 0x474091850d09ae) (w 0x11d436a86ff02d6 0x2a8e25f854f0aa2 0x1ab408186fb02d5 0x1544047811f0156))))) (q (q (q (q (w 0x2a962b4856b0a1a 0x1b1256bc3291245 0x2a9450446c58156 0x1dd436f87691492) (w 0x20943f587e90fde 0x22a425f828f1466 0x224c41d88ed117a 0x2a96471881511ee)) (q (w 0x10e456cc6b50ec5 0x2b761ef84d295b7 0x2a419486ad0d9e 0x29a42b4856b015a) (w 0x25843928785055e 0x1fa44dc4adf851e 0x20c44048adf15c3 0xb4425e81ad10a6))) (q (q (w 0x143ab48539112 0xc423b8ae387f2 0x10e43b286fe95cb 0x153c2a8847102d6) (w 0x2b9427389ad0f26 0x2b405580a90206 0x15ac2b383dd07be 0x1f04286850b0ad2)) (q (w 0x1e144ab84d31412 0xa3c4b087250ed2 0x1aec37f4765897e 0xca4574c16b15cf) (w 0x29a4080844f0156 0x14342858a090f82 0x196c3c6896d0e5a 0x12fc14786df0dc2)))) (q (q (q (w 0x2b8a575c081035a 0x134c50483dd0152 0x2b8e2b585690062 0x404082844f15ad) (w 0x1cb4286850b14d2 0x2b8c3b8877b0e9a 0x12fc57585690ad6 0x2042398031035a)) (q (w 0x15444d5813f05a2 0x1e5427384e90a9e 0x1d9625f87650efe 0x1d9456bc65d11e1) (w 0x2bae3c287e88ecb 0x19744464aed9372 0x1d96429876515df 0x10e41ed84530af5))) (q (q (w 0x244a429c47715ca 0x1a24342837f08f2 0x214c27387010fde 0x41435886b50ec6) (w 0x159c286850b0206 0x1da43c285690ad6 0x213c4028ae10f42 0x6b446c84c5105a)) (q (w 0x1d961478765110e 0x2b92402c56b15c9 0x20b640287850536 0x244c3c2856b0d61) (w 0x1a141bf830108f2 0x139c38087ef0d12 0xf5c0818105105a 0x134c286850b07ba)))))))) (q (q (q (q (q (q (q (w 0x12fc57089610ed2 0x1fec4118847113e 0xfe2180c765113a 0x22bc269840707ae) (w 0x1d9645888b3097e 0x4fc04a811d020d 0x1e343ba8764905b 0x1d5c37b882d0a1a)) (q (w 0x4fc12386bd0daa 0x1544344868508e6 0x1fa427384e90a9e 0x212c413877f0f2a) (w 0x22c445a88b3097e 0x213e35a86f48ecb 0x50c3c281070522 0x2b8627384e9100a))) (q (q (w 0x11e412389cd020d 0x1a2434285510282 0x1c044d687ef0f26 0xf5c05680a915c2) (w 0x2824286850b080e 0x25843b488af09a6 0x225c45984bf0eca 0x22c43ff88271096)) (q (w 0xc065528301116a 0x1a0a3b2c28f0f09 0x14d43ffc91f12de 0x159c57648278a6e) (w 0xa3c463882711e6 0x216444588a11466 0x1552425c8f9101a 0x29a2450c08100fa)))) (q (q (q (w 0x22be17f816b05be 0x22ba459c65d1201 0x1bfc28685510202 0xdfc342847b0daa) (w 0x22be0a388a10062 0x1a2245ac6e70da5 0x2b863c28aa58fd2 0x26ac0828ad910a5)) (q (w 0x139c286850b0062 0x1fa43d189af0ed2 0x15ac2b484c50fd6 0x1a243f586df0ace) (w 0xa3c26281ad06fa 0x414491485395de 0x59c10c844f15b3 0x29e4285854f0a1a))) (q (q (w 0x1fbc3b48a490aa2 0x22641b886890fd2 0x15ac2b388a5104e 0x1fec3fe84c50ad2) (w 0x1fee42388231092 0x1ff63f582950dbd 0x1fec411c37d0d12 0x212c26288531156)) (q (w 0x1adc37447fb898a 0x334195884b8162 0xb1c53482af038e 0x13241be82d1058a) (w 0x1b4439986df098e 0x23a42b389b90fd6 0x6b414788c5104e 0x215444f88ef1466))))) (q (q (q (q (w 0x2024418880b1112 0x1e123fdc4cf0ff6 0x22bc27448098ace 0x218441389049017) (w 0x233c2b38817902e 0x29aa418c8931466 0x1b2439187931016 0xdc437087170e02)) (q (w 0x13143c287e90d12 0x23b444981ad051e 0x243445488f71062 0xc0617e83010ff6) (w 0x1d5c3fdca0f07f1 0xdf4163480b800a 0x214e37386f49063 0x23c09e81090162))) (q (q (w 0xc1456a839b023a 0xbcc338411d855a 0x9b416d839890ab 0x2b5436387f090c3) (w 0x4e429d48af8d12 0x1e340fd830291df 0x6a41554aed8e7e 0x2422579c32915e3)) (q (w 0x153a57ac89310c2 0x132c3c244998932 0x20cc4954af78ada 0x127c5294af990b6) (w 0x133435a4a538b8a 0x130426186ac899b 0x113c238843895f7 0x1bf43b3816b0aa6)))) (q (q (q (w 0x159c2b586b1000a 0x41408183c91466 0x2bf6286850b0202 0x259c3574aff8d5e) (w 0xbfc15649678156 0x1dec3a6872d0a1a 0xb7c05586af0ee2 0x2bfa17fc4bf051e)) (q (w 0x1dd436f87691492 0x2bfe3f587e90fde 0x134632a84d10aed 0xa3c5794b01855e) (w 0x2c0e0d68ade95e7 0x246a582c7410fe1 0x11c456d4b078bfa 0x142c2a783df020a))) (q (q (w 0x15a42b585670a1a 0x1b7c3b48a4909a6 0x1fac3f487ef0eea 0x14a43ff4471897e) (w 0x282c46f87ff8a4e 0x28cc46189cb11c2 0x221c4038851035a 0xa3c4a248078a46)) (q (w 0x138c20e867090a3 0x214443f84f905e6 0xdf4050886502be 0x1ccc52482af0aa2) (w 0xa3c3f587ef0da2 0x239451988d1035a 0x225416889b9112a 0xdc4190811c883b)))))) (q (q (q (q (q (w 0x1cf43f586d1051e 0x4763f886c70fd2 0x107618088070839 0x238a403c1ad0af5) (w 0xf420748518a46 0x44006803690cb 0x25160a783b491bf 0xc0420e88511219)) (q (w 0x42411d89cc883b 0xc0c1568399011e 0xa3c1b88321060a 0x1fa439e87eb0da2) (w 0xab2428c7f10d8e 0xa3c19589cd815a 0x2b6e25e86de9417 0x10bc2eb849d08b5))) (q (q (w 0x1c7c35d83d704e2 0x42437a86f70d6a 0xab4034808f0312 0xe64182830314d2) (w 0xa3c1b8832110a2 0x1fc436387e90e7a 0x9c63f586d11416 0x10be19081630735)) (q (w 0x9c222dc4bd09d1 0x141c534842f035e 0xdc441087f9108a 0x1b1c3f586d10642) (w 0xdc434482cf0fe2 0x8242dd4271910a 0x13042b686de8e3f 0x1894132883c8adb)))) (q (q (q (w 0x2ba42a848518c4e 0x50c1634b099142 0x4244a982009617 0x2c361ee857a92a7) (w 0x2042587c65d1191 0x257c4dc4b118cba 0xc7c53487231627 0x247c41b4b158d06)) (q (w 0x159c4508adf0fe6 0x29244ae85750caa 0x1fa43f787a30da2 0x170c294828f0fd6) (w 0x6b442e8b151372 0x1fce57782d115de 0x1ad438a856d0401 0x153a38ac6f50dee))) (q (q (w 0xdc4467483788ea 0x2b7e1e1878490bb 0x1e8c3688b011605 0x205414787eb0fd2) (w 0x134a580c85f1076 0x1a224e0c3dd1382 0x2412580c1ad1602 0xdf45804b158ace)) (q (w 0x1ec03f81e09603 0x1fcc580889280f7 0x1fce3f9889305a2 0x28224fec6c913f9) (w 0x1fcc1804b018ef2 0x2c0c3f447f3883a 0x12f41be8b178d12 0x225440c8863107e))))) (q (q (q (q (w 0x84a40cc89505a2 0x130c358483f833a 0x2062431c6af0982 0x1b2220ec41d0fe6) (w 0x159c2ba879f097a 0x27243ff85c311e6 0x2164406828f035a 0x203651988c68fe7)) (q (w 0x236a3f9c88b0fe6 0x107447c87f30a46 0x15ac4a343018602 0x1fce32e88a2883b) (w 0xc0618088199152 0x29143ee86d10f91 0x11ee23d84e68f93 0x216626180a909ad))) (q (q (w 0x282c15680a90211 0x2b41584947851e 0x2c6e4c187d69633 0x1cec3914b1d948a) (w 0x2c7e37886ce8e77 0x2c72590c9751489 0xc061808b1d86fa 0x13a253ac16b14e9)) (q (w 0x37a591c4c9012a 0x194a376c72b0dda 0x20dc489472b8506 0x13242744b259252) (w 0x1b0433b4b27811a 0x22d645a80b09653 0x1f22595c00f0f11 0xfdc2054b2d85a2)))) (q (q (q (w 0x2540844b2f8926 0x4cc07d40958286 0x4400787448287 0xe6a3a2c849001a) (w 0x12da424c32702d2 0x178433b4b3188ba 0xcbc22b892a9667 0x19e433a854f106e)) (q (w 0x2cd6344837f0702 0x212259bc3011151 0xa54418484986e2 0x5ac22b8ae69063) (w 0x24ea59cc5510a9e 0x2545404b3b85b2 0xc043f98b36967b 0x2cde17e88248603))) (q (q (w 0x2cfe0b5883d0aa9 0x142c1e184510871 0x1dd436f876909a6 0x12fc55187970f2a) (w 0x10b42dc43c38ec2 0x1bfe36a86fe9547 0x4042864b4182d6 0x2d161be893a9687)) (q (w 0xb7c3f58733051e 0xab25a3cb371126 0x1b44147832b144e 0x289e3f78a490fd6) (w 0x472428cb3910a1 0x17fc37f4b3985b6 0x3445138851167e 0x1fbc52487ed14a2))))))) (q (q (q (q (q (q (w 0x1b441688af31672 0xb1c16281c90fd6 0x1a64484837d05a2 0x217c5a38b39119e) (w 0xc0444988151076 0x2cdc3f58733051e 0x1bfe4868507099e 0xdc4428c32115a9)) (q (w 0x1fbc524816095ab 0x7140ef416181b6 0x1a4132880b0346 0x139c06583c702c2) (w 0xa3c26284e90f0a 0x29244d7870f0fd2 0x2bcc41d88150fde 0x24243f586d105be))) (q (q (w 0x233c34c889311da 0x1fc4363830115aa 0x5ac24e8ae682c3 0x7162a8854f027e) (w 0x1fac4d7806714e9 0x7120efc7ef1492 0x29243688af3144e 0x26bc26284e90fde)) (q (w 0x217c40a82d10fd6 0x1aac484839311da 0x5860b088930602 0x58434c8a33119d) (w 0x1bfc48688930602 0x77c1fc4161966e 0x2c0a0efc6fd0ea6 0x20ec40a87e9097a)))) (q (q (q (w 0x584471889310be 0x26942aa4265966e 0x101c24f80490a06 0xac40fc89368a07) (w 0x71419481a90612 0x140c0ef86f3012a 0x116c3c283c70192 0x1b4414784bd09ce)) (q (w 0x1fa439e87eb135e 0x205444987ef1492 0x21f4471885f1076 0x6a40568a088353) (w 0x141c47187eb0eea 0x12fc57e87848353 0x1da414781a911da 0x224c3f78a490fd2))) (q (q (w 0x2424471883b102a 0xb6c16f88cf0d32 0x224c4868265059a 0x23dc59b830102c2) (w 0xb443e4889282c3 0xfaa0b0c1611126 0x1a220d4c3cb0822 0x2c3c28384cf1672)) (q (w 0xdf418081610d2a 0xa220e2c1611166 0x2b5458741df88fe 0x1a544dc87f10d8e) (w 0x8020fcc30102c2 0x1b9438986ad15ee 0x23c0d182018162 0xc0c579816704c6))))) (q (q (q (q (w 0xe641568a69060a 0xdc419082db0736 0x23ac41c8813119a 0x2c3a132c73d051e) (w 0xc8443043098d2a 0x994184841186e2 0x1fa43f886d10d8e 0x1a440fc89b90fd6)) (q (w 0x133c0b083010d2a 0x7160b081c51166 0x251a0fcc2fd0fe9 0x98c04781a30e2a) (w 0x29a4182830315e6 0xb6c2178399055a 0x204c46683710642 0x1b4414788e11072))) (q (q (w 0x9961e383f884c7 0x213440084bd162d 0x230c1be82d11052 0x1cf436382630822) (w 0x7e43f587e90fe2 0x28cc46641f98a0e 0x17fc1e1891284c7 0x27e41c0837f05fe)) (q (w 0x213414786890d0a 0x20a425f8aff1052 0xa3c46188c51002 0xe064c1874685ff) (w 0xc8416d826d0732 0x98c17f83c386e2 0x7e634a869103f2 0x22ca17fc4bd09cd)))) (q (q (q (w 0x58418081c503f2 0x141c167811c838b 0x86c100411d899e 0x29a41568241031a) (w 0x40418182cf1456 0xdc439e8305020a 0x474444828f0642 0x1fc436886c715aa)) (q (w 0x1fe434487eb0fd2 0x1a5444283711042 0x7141808161112a 0x11c4444411d899e) (w 0x1fe4147868904e2 0x1a5444283711042 0x71444a811d110e 0x47658e81610602))) (q (q (w 0x26820c6c0811079 0x7e63f481c592ea 0x8065228a350a9d 0xab210dc4c709cd) (w 0x1f643f442719336 0x1f5a208c689065a 0xe0453d442f9626 0x231c1b8832105b6)) (q (w 0x222c17e86950d22 0x11fe36882ac88e3 0x222c47a82d10f99 0xc040b0847111f2) (w 0x1a7c4064471823a 0x58408e888b08e2 0xfd410d411d8602 0x86e25f84d282c3)))))) (q (q (q (q (q (w 0xf34180c45f07d5 0x140e08e88a888e3 0x26bc3ba80dd08b5 0x1bfe2ee867681bb) (w 0x1fcc281432f865e 0xb84424411d823a 0x140e34d890c85c3 0x1c4e467832115e9)) (q (w 0x1c4a38ac7c1119d 0x217438a87250e92 0x140e08e85030e27 0x148c47684c51011) (w 0x1fa44fc4715902e 0x1c5640b87150e8f 0x1d4e1ef85d7100d 0xabc3e4c9270d9d))) (q (q (w 0x1f361478af31416 0x1f66147832b1631 0x15ac3a982d10f99 0x20ec40a81ad0ad2) (w 0x1e84392878510be 0xa3c38a88e3097a 0x243417e88250fd2 0x1a1a281c5031212)) (q (w 0xb427547158bfa 0xd6c53b47cd8062 0x140c38947f99582 0x1ee0d6807a8a07) (w 0xdfc389c6010d0d 0x20403f862886ff 0x20649e86d680ff 0x200649a899f13f1)))) (q (q (q (w 0x224a3fcc5330ff1 0x197447e45038a06 0x202e4fc88fa9013 0x1e8c2ba85c511f5) (w 0x1fe44058a210fd6 0x197450d81ad1022 0x259426c480d8d42 0x204e0d68a4e9023)) (q (w 0x474404880d1165 0x14cc560480d8a06 0x204c53488cb063e 0x1fac16887a30da2) (w 0xbf450d81ad0fea 0x98c1e188030d26 0x242c1e188d084c7 0x140c08e880d04c6))) (q (q (w 0xf0e4b686e084c7 0x98e281826315dd 0x142a281c7410fc5 0x1e1a401c7d70e9a) (w 0x386070880d8dde 0x98a40bc9710fad 0xfdc4d84821965a 0xdf420848258bfe)) (q (w 0x98e13188211122 0x1432208c2830c9d 0x5f407d4829897e 0x3c00880349073) (w 0x2136417894a907b 0x1e1242ec2e50dc5 0x2cca430c56b0522 0x69c4904891867a))))) (q (q (q (q (w 0x15ac14886de912b 0x2060408572918b 0x15d4463c6570555 0x1eea490c7a30da2) (w 0x24de50c89278f42 0x251e2b385fd0ae6 0xddc1468a5d122d 0xb6c0d68920922f)) (q (w 0x95455d494b866e 0xc724b2c3170636 0xdaa4b8c317044e 0x266e18b831d044e) (w 0xc6a49cc9390e61 0x1e1439849a5825e 0x289e3d185729363 0x10a2519c3cb0809))) (q (q (w 0x1de426c4a4f896a 0x1aba3bcc4bd0156 0xd844a74a5d897e 0x1724a7c68306be) (w 0x10aa534c35f06c2 0x15c2fb4a758b26 0x2fc15d4a7b80b2 0x280a577c2ed15cf)) (q (w 0x57c2a84a03835e 0x2bd636487d695e7 0x2bde1ef83d71245 0x278457ec7730aa1) (w 0x77c2154aff82d2 0x178c2dc41df884e 0x3dc0a581829607 0x28345094b0f81f6)))) (q (q (q (w 0x1e2506c4bd0156 0x9b43d9458f8b1e 0x1bb637682ae8f67 0x37a589c7dd0ced) (w 0x15ac491480d901a 0x1ca44034b178ad2 0xabc32a88108e53 0x20460d683dd129a)) (q (w 0x2c662b4856b0d59 0x2cb6064815f01e1 0x25843c2856f09a5 0x2cce4ba86750adf) (w 0x97a59bc20f0b75 0x189a12fc1d104f2 0x1a3259cc267048a 0x49c5044b3f8bf6))) (q (q (w 0xe6c0918a08968f 0x11545084b49968e 0xe7409283989697 0x2d3e5568628969b) (w 0xd025a8c3430629 0x13a21a0c6bb0e86 0x13fc41c474381a2 0x2d4e32e80789073)) (q (w 0x240038b110f11 0x3f418b40078016 0x26344850d06da 0x19d2005c33d0dfd) (w 0x180c36c46ff8bbe 0x1a7c2c986709623 0x19e418f800896ab 0x26bc4ba87690fd6))))))))) (q (q (q (q (q (q (q (q (w 0x12fc50a4b578efe 0x52e0a580d8942b 0x27325acc3f709cd 0x34416349cd866a) (w 0xdd614682cf06ea 0xb140ed83370731 0x1b4439986c70556 0xa3416787eb0fe2)) (q (w 0xe3a5adc33706ee 0x1c240e54b5d84ba 0xaac10e839896bf 0xccc5784b618666) (w 0x2d8e3f589b295e3 0x134a5b2c4bf09ad 0xd3c15f4b6787ae 0x1cdc380845a96d3))) (q (q (w 0x2dae066845a8e6f 0x1292311c623081d 0x1c2438e44a588e6 0xa6426187848e3b) (w 0x2dbe11e839896db 0x2dc60c781870555 0x1d22121c24316dd 0x2dbe1cc867712ea)) (q (w 0x16e20a0c1410d11 0x12f42754b73891a 0x111430585b889d7 0x2dde256864896eb) (w 0x6b440886571299 0x2de64d7845a9023 0x25ac4084b7b8fba 0x1294206481187ba)))) (q (q (q (w 0x2cda206c03d10ca 0x165433844a58c2a 0x2df627d8b5490cb 0xaba5bfc0ab1021) (w 0x1b4a5c0c1a70522 0x2d1c2ba86b50442 0xabc15986570526 0x13640d68b8107ae)) (q (w 0x69449142b3897a 0x1a6c3fc41ab8356 0x248e30485848ff3 0x22561ef83d71129) (w 0x1fe25a3c37b0d19 0x4dc15d47f9800e 0xd843c482e71707 0x2e1e25e8a4c970b))) (q (q (w 0x2e260dd8137057d 0x7ca5c5c36105d6 0x2e2c15c81bb0b1e 0x1bc0118b850516) (w 0x247c1b085e30bd6 0x163e00380370066 0xaec15f82eb0375 0x1e225c5c137170b)) (q (w 0x2e0c4c6458f8b1e 0x1a641ac8683000e 0x4bc08c4b8d8066 0x1a0c5c4898c971f) (w 0xb8c019869906b2 0x1a0a5c4c007171a 0x1a645c48b8d8bde 0xb9c3c44b8986b2))))) (q (q (q (q (w 0xd6409983b91723 0x17d411982b89727 0x2e5e3418b9588de 0xcc5c98ac11712) (w 0xce00383591722 0x163c117846f0be9 0xcc5c483590d06 0x163e11282be8067)) (q (w 0x1e222fac2250425 0x1122019c0330d2a 0x13dc079445f88be 0x218c366802a9713) (w 0x2ac0b48b8101c6 0x38e003891e8057 0x172431c007125d 0x1c231405d800e))) (q (q (w 0x247e003893088c7 0x25ba497c0071395 0x1c4eb4931800e 0x2636003898c92df) (w 0x27524e5c007139d 0x1c53949cf800e 0x275e0038ac293ab 0x29da096c0070259)) (q (w 0x1c53c4a73800e 0x26fe00389be94ef 0xda01cc0070071 0x1c0384037800e) (w 0xd6003803480e3 0x2072036c00700d9 0x1c041481d800e 0x1be003806e8107)))) (q (q (q (w 0x207a0b2c00702c9 0x1c46f481f800e 0x272600389c891bf 0x209a3ffc0070ffd) (w 0x1c5604827800e 0x20f6003883c94f3 0x2132534c00714d1 0x1c4a7484d800e)) (q (w 0x253e135892a800f 0x2b0616380cd10ed 0x153a561c1670aa1 0xb3c1624b91893a) (w 0x340434b93851a 0x21e421800f0022 0x2b456187731411 0x2e406081189087))) (q (q (w 0x2e6e2b888c69733 0x2e76010801f0af5 0x2e7e34c82850ca5 0x154424981251255) (w 0x27c2092c4990a9e 0x231c2bb44938bbe 0x1a0a495c7a30da2 0x29cc4c689f186a2)) (q (w 0xa6c3c24ba18a66 0x1bdc35a841d020e 0x91c36a86dd1226 0x11e40a2808f023e) (w 0x1da428588290d12 0x133626584cc8dab 0x2e8e237813900b9 0x20a45d2c7170fdd)))))) (q (q (q (q (q (w 0xbac1768046974f 0x4e4113805c9753 0x1b3a5d5c317063a 0x19d433c85db0662) (w 0x8fe11f87128663 0x16c4119892d0259 0xd2c1a6805c8b63 0x16fa5d6c2b9125b)) (q (w 0x540124baf8422 0xc021f6c13707da 0x19642724301921e 0x2ec61a7831489cb) (w 0x192a5d9c35d01c5 0x28cc2154bb5850a 0x26406c4bb78852 0x26125dcc0fb01f2))) (q (q (w 0xe0c3894bbb92be 0x2ef62628ae08e27 0x2efe3c287311275 0xf7431289270ae5) (w 0x171c5314927893e 0x298e2ea89da8b8f 0x15d25e0c76d0945 0x45418d4bc38b96)) (q (w 0x2f1e1bb893a978b 0x261a5e4c3270ced 0x2f1a4c3c9ad12be 0x2ac19b828d1272) (w 0x10b4516493985ae 0x253e133894e945b 0x134a5adcb5b1365 0x1afc3bf43d987b2)))) (q (q (q (w 0x1a240a384e89797 0x2f3614682ac828f 0x2d8a5e7c1d703d5 0x6640df4b63935e) (w 0x28625e8c1f503e6 0x1faa568c5fd15a2 0x17643674b7996f2 0xc7c0d082b897a7)) (q (w 0x172c2b389eb0aea 0x2f5e1bd868897ab 0x2f6653a8a330851 0x2f2e25e8bcb09cd) (w 0x1eba5edca3d0d0d 0xb9457347af851a 0x2f7e3c2877e97bb 0x2f862b581870ae9))) (q (q (w 0xb225f1c7690a15 0x16642154be5851a 0xfc0548aae97cf 0x13dc05f8726955f) (w 0x8442dd4be985d2 0x2fb60cd81ba97d7 0x21525f7c4bd14c9 0x13945094bf18d3e)) (q (w 0x2fce1bb8b9289cb 0xaf25fac32d0ced 0x1eca5fbc0bf05d2 0x256c34447b3864e) (w 0x2fee4b08a1097f3 0x28c24f3c16313cd 0xdf44814a31859e 0x2ffe377877a97fb))))) (q (q (q (q (w 0x264246fc00f11bd 0x443c749919436 0x1e3e50d800f001a 0x3c006801100f1) (w 0xf442104c019436 0x17d60cd85f49807 0x121241fc253107d 0xf244024485891a)) (q (w 0x2b961e28ae4900b 0x2be2578c2db15e1 0x1f45a04af9901e 0x28361698a0c80fb) (w 0x98a48bc2cf122d 0x7c44a4263853a 0x7e00f81aa912b 0x6ae29c80590a79))) (q (q (w 0x14e630b80770c31 0x206a29ec5cf1405 0xa3450646178b42 0x206e16b8bc68c33) (w 0x20824a3c5c5128d 0x12f4571482183b2 0x252e4a5888c9407 0x96c46fca1b11bd)) (q (w 0x2b8e02281f2941b 0xfba5a0c04503e9 0x2f1e213842908ca 0x343c54c05880a) (w 0x1e2e50d800f0022 0x150a603c28d14d5 0xd9c28b812f08d6 0x11f422e82889813)))) (q (q (q (w 0x286c006883c9817 0x212616b8848907b 0x150a04ec09d022d 0x6b44414c0d80ae) (w 0x2bd657a8674981f 0xa5444b4c11897a 0x164c27d84209827 0x10a41e58028982b)) (q (w 0xbcc178804714ea 0x164c25a84fb16aa 0x159c3fb4c179436 0x91c23c87b48fef) (w 0x1d3434486850a16 0x26d43a5447992be 0x1ba60ccbc9136b 0x43c08a805d0b62))) (q (q (w 0x306e50d8447087e 0x1a3a60eca3913bd 0x30863c28c1f8fd2 0x73c0f84c2386fa) (w 0x309e0fb85aa984b 0x156c0bd89d70c9d 0x88c0bf4c299436 0xb2a616c64b1857)) (q (w 0x288a617c37d052a 0x246a511c37d052a 0x11f45984c318fd2 0x2cc617a872688fb) (w 0x2f6450d81e9008d 0x2f660ab809e83d3 0x2ce2619c5970ca5 0x1b4c36c87030362))))))) (q (q (q (q (q (q (w 0x1a8c5da41b18d9e 0x2ce62cb8ae28e07 0x27261ac10f0635 0x110c10a409d82a2) (w 0x1a7c4324443802e 0x1a543ff486585e2 0x29a453c4c379436 0x30e650d85270a52)) (q (w 0x84a61dc2550425 0x30f62df85b904ae 0x286c295852f00b9 0x310602d81be987f) (w 0x310e00a801307de 0x272562c15b1589 0x38c2dd4c45825e 0x4e41b44c479436))) (q (q (w 0x2b9c15e884d0462 0x286c49643699436 0x159423380c2909b 0x24a41488af08187) (w 0x44595492d8d62 0x8cc15f4b2b9436 0x286c53486831893 0x313611881be9897)) (q (w 0x1b725e1c5671785 0xda207fc6d301fe 0x148402e4369817e 0x1612627ca1b0a4a) (w 0x31462c4860f07fe 0xc6c18a8153171d 0x314e1108340971f 0x218a071ca1b01c5)))) (q (q (q (w 0x286c02e48639436 0x10e50d804280bb 0x118a023ca1b008d 0x286c48f44639436) (w 0x24be50d892e923f 0x25ba498ca1b1261 0x286c4c6496f9436 0x272e50d89ca931b)) (q (w 0x275a4e7ca1b139d 0x286c09649d79436 0x29ce50d8a72825b 0x26fa53bca1b14ed) (w 0x286c00849bf9436 0x3650d800c8023 0x2072007ca1b001d 0x286c0b2481d9436))) (q (q (w 0x207e50d881e82cb 0x1ffa4e4ca1b1391 0x286c41347ff9436 0x29e650d8a78904f) (w 0x1a534ca1b14d1 0x286c3fc40079436 0x2e8650d8ba08ff3 0x2eaa5d6ca1b1759)) (q (w 0x286c5d44bab9436 0x2e8e50d8ba29753 0x2eca2d8ca1b0b61 0x1a5c5d04a1b9436) (w 0xae417c82be9743 0xd4c1a8805c85f3 0xd1c1a2805c86a7 0xc6c0a981189767))))) (q (q (q (q (w 0x315e2f68a6898ab 0x209a62cc1b50571 0xd645cb4c5b8d2a 0x1a0c29a8a68972f) (w 0x315e4e78c5718bb 0xaaa55fc351157d 0x1a224c7c399131e 0xd5402e4c5f8fd6)) (q (w 0x18dc11b4c6186ae 0xbec34446378c86 0x318e05d82ba8c87 0x2c425cfc58b173d) (w 0x4cc02e4b118c0a 0xbc41d883b304fe 0x174097831698cb 0xc52633c46f045e))) (q (q (w 0x4cc02e8c698452 0x11bc34a8c67076a 0x31ae25e8a6a98cf 0xa2a636c22b050d) (w 0xa2e0f981f10456 0xe2637c1370049 0x111c61e4c71801a 0x1924117817e98e7)) (q (w 0x93c3274c758ca2 0x31e619b839a98ef 0x24da63dc27903d5 0x1092409c8130b8a) (w 0x40456c493786ce 0x31f60dc82c095b3 0x30924e2c4b51389 0x31846314c25836a)))) (q (q (q (w 0x11741e74c7f80ba 0xc02640c3e3084a 0x1392180c81d13ae 0x2e32272c77f0e62) (w 0x162c0f9435f86be 0x9641c74b8d850a 0x55c0a8831c9907 0x30d64268c3482a3)) (q (w 0x32162dd85e513ae 0x321e02e843f1039 0x241a644c46f0b71 0x92645c90b1002) (w 0x323615c82bf05d2 0x8da647c99f0ae5 0x171c4714c9184fe 0xae22e3c909120a))) (q (q (w 0x323c4054c9385d6 0x202e51087db11fa 0x240262cc2eb18b1 0x162432f480b9016) (w 0x1a2264ac3eb191f 0x24345e1899f933e 0x1fdc4864c97920a 0x6b444747f7920a)) (q (w 0x28842bb8617114a 0x22c264dc7a31933 0x214443b4c9d897a 0x23c445b88c91146) (w 0x3e409880c490a3 0x24d44834c9f81ee 0x328e3ed85729943 0x32866518ca11215)))))) (q (q (q (q (q (w 0x45a651c11d117d 0x47445b4ca58256 0x32a641088a8994f 0x32ae12e82550b75) (w 0x23f447d89471191 0x17144854947911a 0x32823edc7db120e 0x288434487eb0f46)) (q (w 0x836106819e9217 0x328620b846507e1 0x32b62c4859311fd 0x238c48684bd0b8d) (w 0x329604d8ca48b8f 0x2432657c6990c9d 0x1fa44ba890513be 0x4744584cb18d12))) (q (q (w 0x1fde4cf87f69967 0x2caa65ac2cf119d 0x119425b4b2b801a 0xba415d4417882e) (w 0x32e603b8548996f 0x32ee45c88011175 0xe42607cc0f112d 0xf443fb4cbd9972)) (q (w 0x1984208880a997f 0x12041f3805d0cba 0xf442a48083091a 0xf9e32e8c008107) (w 0xc12240c28f1449 0x289645e88a9051e 0x224a660c3c31421 0xe52654c8bd1952)))) (q (q (q (w 0x9742dc4cc398c2 0x331e42682be998b 0x45a664c57d0c35 0x276a665c12f02a6) (w 0x332c28b49db9442 0xd9c0148ccd802a 0x334658d8674999f 0x164c669c58d1015)) (q (w 0xfc41b683d11962 0x28444714cb188d6 0x32e266ac7a712da 0x56c1c8851d02b6) (w 0x335e03b83909973 0x332c6588cb90a2d 0x32c61b38029002a 0x32e64868a631211))) (q (q (w 0x1d40a9844b0a2d 0x33666478cb89997 0x45c66181a1192d 0x164465d8517023a) (w 0xe2c66c8a210b12 0x329a64bc07306da 0x19a428b81170f8e 0xfac64b85990b1a)) (q (w 0x11ac292852307a2 0x146403b844b00e6 0x1a7c2084c979962 0x276e4ed89008823) (w 0x1dc2258ccd192d 0x11c466683ea8897 0x332c1c84c9788d6 0x318415d444b8896))))) (q (q (q (q (w 0x31de12e8c769977 0x322e3ed8cd11915 0x1464225815b1979 0x32ac1c8444b9962) (w 0x54c04f806c9963 0xcb41938898997b 0x32f60ab8cbc9987 0x1cc65e8cc90e3d)) (q (w 0x32b46278cb100ea 0x325c66784e107ca 0x56c1c8471f8896 0x112c38f8511198a) (w 0x1c7e24680108897 0xafa64bc07519ad 0x172656c1370272 0x123430d4cb18a3e))) (q (q (w 0x186a65ec5110b72 0x111430d4cc580e2 0x32ac10585bb0b7e 0x32562358c949993) (w 0x333603b841718ed 0x322c105857d0b75 0x32541b683d10b36 0x112c0148c4f0a46)) (q (w 0x332e0ad8cca9917 0x23fa65ccb151971 0x11ac64583eb0b22 0x18d424780109917) (w 0x18de31b823718ee 0x323e2358c8f07e1 0x323c291836d197d 0x112c6478c4f158e)))) (q (q (q (w 0x242265fcc8b079a 0x24d666a8905126a 0x335665f8ccf87a2 0xc4c28b815b0e3d) (w 0xf342df8cab121e 0x33542918cb88e3f 0x322c38f83d1197e 0x191431b4c8b8896)) (q (w 0x145c189830f046e 0x9541278236861f 0x18de2c983ea8627 0xfbc1f5852319a5) (w 0x11ac645863707a2 0x313c2c68cc8997f 0x18dc22583ef07d6 0x32fe65f846b1916))) (q (q (w 0x242e1b6891f1215 0x33561a886610d05 0x202a66bc545091d 0x164c2c6890b19aa) (w 0x322c23583d107e2 0x242e2258cbf0e3e 0xc3a666c6611999 0x149400b80150106)) (q (w 0x1464666838f0a46 0x1c7c66583cd0796 0x313c2258c8b197e 0xb9c15d40839216) (w 0xd1404181bd061f 0x5c2ca8ccd071e 0x138428c871f1996 0x322c65f890b189e)))))))) (q (q (q (q (q (q (q (w 0x19744ed40838896 0x242c29180830fb6 0x32fc38f8c8b07a2 0x17f447d40838896) (w 0x277c538444b91fa 0x1464014471f8cf2 0x276e00681169217 0xfaa538c5230051)) (q (w 0x52c07b43eb88d6 0x22fa07dc0fb0f8e 0xdf43fb414b86fa 0x304a3e3c3d1117a) (w 0x18242dc47f7851a 0x16fa2cfc4710b3e 0x2c141814c138412 0x32fe1bb88ac9917))) (q (q (w 0xdf44dc8b05060d 0x2c1625e8080860f 0xae2665ccb51151 0x89c2c74ccd8372) (w 0x166c654857d0b76 0x325401484e1189e 0x16441f5458f8f8e 0x3dc17781828b37)) (q (w 0x26e445b4c959712 0x163c2cd88fe99b3 0x16e412b85be8b1f 0x26604c80348b37) (w 0x215a2c7ca710b1d 0x284c43b48579142 0x2dce2228b7299b7 0x22ea66ec277046d)))) (q (q (q (w 0xdc44644cdf93f2 0x98c4524ce1916e 0x98c4534ce39172 0x337c45c48a79176) (w 0x2fd445148bb9372 0x3396670868899bf 0x21e2322c645076d 0x23cc465888f05c2)) (q (w 0x22b2170c8b9120e 0x19e4661889713ba 0x26d64da8976920f 0xafc15c82ed0049) (w 0x23243e088a29987 0x98c4514ce7911a 0x19a415e4263916e 0x257c48d88b699d3))) (q (q (w 0x1e8c3f34ceb8fae 0x1b1c30b82e099db 0x24043f587f10f46 0x33a411882ba85c3) (w 0x13846278cef8cd2 0x242c653858f0052 0x33c61f5858f0b32 0x1f4a170c2e10fe9)) (q (w 0x17f440947d380ee 0x229c4418897115a 0x33c2409c11d19c6 0x186a2c7c58f0cba) (w 0x3a441c5b90b36 0x27ec30b420d841a 0x229e1bb88ce8c2f 0x331a4fdc34317b9))))) (q (q (q (q (w 0xc72549c84d1526 0xddc4644ce38422 0x33ce2258a3899e3 0x25f267ac207033d) (w 0x167a4bec9f90bfa 0x1a122cfc5890b16 0x26cc4654cf78896 0x33ee101831499f3)) (q (w 0x232267ec6171201 0x33fe4518901066e 0x3372680cb6b10d9 0x33761a282038406) (w 0x221e44e81ad110d 0x1fac67c8cff19f9 0x22e267cc9011936 0x1fac67248b98c2e))) (q (q (w 0x17264dc9011936 0xec2672cbb30406 0xb9c67ec3150496 0xf444054cff8686) (w 0xf8c6724d038cba 0x339600b81bd0b3a 0x34162a285470021 0x289a683c2e70571)) (q (w 0x943e24a279442 0x144c5d5858e9a13 0x2eaa685c46b0106 0x182447f4d0d8a26) (w 0x220a687cd0b121e 0x2dcc4878d0f0afa 0x2eaa685cd0b0a22 0x1f1c289846b0106)))) (q (q (q (w 0x323c687cd0b0a46 0x323c6858cce991f 0x33a46534c8f9a1e 0x161c492820b044a) (w 0x313c27085950c6e 0x11ac2c983f10a32 0xc7c45c4ccf991e 0x47414182371946)) (q (w 0x85c6778c9b037a 0xf443e98ccf1756 0x16542c385130106 0x313c2708637002e) (w 0x164c1f885190a46 0x334a10bcc8f08d6 0x146468283f10b36 0x144423583d11216))) (q (q (w 0x163a45cc217191e 0x144448785bd0416 0x23ec2258c1c9937 0x1f5464d8c1d9202) (w 0x1f5645c8c4f042e 0x19b61da866d075d 0x1f56647865d0fa9 0xfc42c68cbd1a05)) (q (w 0x11ac45c87d30faa 0x27223eac217191e 0x198400348b98d2a 0x25c445c88139026) (w 0xfc42cc858d197a 0x247c28e85230fa6 0x144c23580830faa 0xc6210bc217191e)))))) (q (q (q (q (q (w 0x11ac1f843199766 0x1f4e2c983f08a27 0x16fc3eac51512e1 0x2726627820b189e) (w 0xafc6518a39120d 0x89400881490cda 0x17ec3058635044e 0x243c492859b158e)) (q (w 0x148c62784e10106 0x11ac2ca86370a32 0x164c23882170a2e 0xbcc544463591fe) (w 0xa0c5d983b50762 0x2a4c67c466d8d3e 0x1044170466d8cda 0x52420b861d01e6))) (q (q (w 0x27408b807500e6 0xf4428b86350cda 0x138429284df0106 0x11c428c8523189e) (w 0x542c985950092 0x23fc10b846b0c6e 0xf444e4880a813b 0xb8604e85230106)) (q (w 0x45c03a88831015 0x163c00a83cd0a2e 0x148c29283d105c2 0x335a04ec217013a) (w 0x277446542e1895a 0x21346614411914a 0x236c24f88d2882f 0x199c33080c28c6b)))) (q (q (q (w 0x233c19b88a88187 0x19b64ef88fa8c6f 0x251c3508cff19c9 0x2b1c29c848f0022) (w 0x145c28f811300ba 0x85c04183d11812 0xfbc65083670352 0xfc447f85990fa6)) (q (w 0x1c7a405c09d08d6 0x1a84480844b19d6 0x1d40a488830aca 0x302428b851f022e) (w 0x106c6508367042e 0x23fc3e983ef002a 0x202c04e846b07e2 0x106c66a891e8837))) (q (q (w 0x220c409471f91fe 0x5438f811700ea 0xd9c28b851d0a52 0xfc41f785990fa6) (w 0x22e410b809d08d6 0x1f7204ec41b11fe 0x24143ed867519da 0x243428f805d158e)) (q (w 0xd9c1f885891812 0x11ac04e821707a2 0x233c5ad88a88837 0x1e5a38fc893121a) (w 0x6b42ab8bc30f46 0x243447b89051152 0x19041da815f1126 0x44307848f0922))))) (q (q (q (q (w 0x1c7c5d982830406 0x162c1f58017037a 0x1384549859f0b12 0x6a428c8083189e) (w 0x145c089809d08d6 0x32e20d4c41b042e 0x313c1e881a9158e 0x106c62787d50836)) (q (w 0x162449a40838106 0x6f62be890e8353 0x274041858f0f8e 0xfc456381a88107) (w 0x27423583d106ce 0x6a60418523123e 0x163c1e881bd1269 0x11ac1f885890352))) (q (q (w 0x20e04e80830a46 0x6a600881130a2d 0x20e04e865d0105 0xdaa04ec2e70f89) (w 0x95410a41bd8462 0x3032101c3170636 0x1104008421780b6 0x106e1188c4e87d7)) (q (w 0x2aaa220c51b1961 0x183459b448f9956 0x15f61728c7e8aaf 0x163e1a28a9b19e9) (w 0x110409c84610a85 0x25c418b8517189e 0x26dc343459f822a 0x16ec12d861a8c83)))) (q (q (q (w 0x2ebc108819f088a 0x16e424588828e3f 0x31a23e3c447079e 0x112c3434345868a) (w 0x1f5667886888fa7 0x202e196828f0605 0xc0c34381f714ad 0x170c409c73f0fd6)) (q (w 0x1eb63d687ec9197 0x2fb2469c1ad1785 0x82c02e490f844a 0xc5c18a810f126b) (w 0x16ea4dbc84d128f 0xdb44a349c98416 0x295e5d989469473 0x128c2a9c1630aa5))) (q (q (w 0x28e434444a39226 0x1db42514a399766 0x82c0dc82368947 0x1723b6c34b0502) (w 0x10fc2df4a89986a 0x2e0c02e4a9b9512 0x2dd42ab81a89557 0x2f640064b37888e)) (q (w 0x10fc5d74b5b8b3e 0x22dc4bb88c8975f 0xbbc0be83b892ef 0x303601f840e97b3) (w 0x6ce0d98209046d 0x31ca61ac6a312e5 0x6e46464c73802e 0x1db62f3876c991f))))))) (q (q (q (q (q (q (w 0x14f629e86c11121 0xb8c3518c610761 0x19541ec46c1850a 0x6e40f543d98926) (w 0x4c012449385c6 0x2ecc1c383b49937 0x1eae3d5879e9943 0x30a2651c0a11411)) (q (w 0xc5a614c27d0c1a 0x56c4a24cab84aa 0x32c6125864e928b 0x2a6a65cc20b0635) (w 0x2eba667c1bb0336 0x24c0584baf8bca 0x7ae01381ea8127 0x1720e6c1cd18f5))) (q (q (w 0x5e43934c7b999a 0x333627e82e90176 0x311c2df84870c35 0x9d62f5804b04ea) (w 0x1a3256dcadb0fd5 0x6740eb4cd38fd6 0x82c5e2419d84a6 0xa2424185b884a7)) (q (w 0x4fc0b64cd59816 0x5b60548894827f 0x2dd244ac0bb196d 0x17bc4f84ce593ae) (w 0x4a44ed49f1923e 0x9fc1d741298292 0x276e21f8c888293 0x32ea644c9a111f9)))) (q (q (q (w 0x55c07c4cbb85c6 0x11143e54ce9829a 0x33b6222879899d7 0x122c24383cf00e1) (w 0x8ec09e895299f3 0x5b209ec3990736 0xe6626b816d815a 0x22a24a9cc450a2d)) (q (w 0xf7464c48a985a2 0x32660cc8036988b 0x3e45dc81570765 0x1912681c17d09fe) (w 0x3e42b28bb902ae 0x124179817d09fe 0x191634e85930b2a 0x2fc17684f901f5))) (q (q (w 0x34164af8cd881f7 0x23541ee8a110ee2 0x342e46e88ff0b26 0xb6406687371581) (w 0x1cde45b829510ee 0x25de508899912ed 0x22dc670898919cd 0xb643998ac09313)) (q (w 0xdf414a88770fd6 0x146408e80fb19b2 0x12445b888d1a16 0x342e47f85930b2a) (w 0x17e2530c5d514c1 0x12c5e74d0f88de 0x4f25e7c027040a 0x2c6c644413d834e))))) (q (q (q (q (w 0x22dc1be8d0b1202 0x23545f788fc9637 0x23745f789009a17 0x341668287d69a23) (w 0x344e348835f123d 0x2e5a568c5c515a1 0x3456689869505ce 0x23fc58d8d1311f9)) (q (w 0x6c00f81e09a2f 0x1b3413682d51586 0x33c61b86b11192 0x284c51085690ad6) (w 0x1b7c5248add08b6 0x1fbc3ba870f135e 0x203c34484bd0fd6 0xdf4478885b1066))) (q (q (w 0x22dc46e888d052a 0x1474689859d080e 0x346668b88ff1636 0x1554050803b1659) (w 0x103c66d8b2d88b6 0x1d6c4d78a4909b2 0x1a243f587ef0eea 0xdf41ee849f097a)) (q (w 0x22dc46e88f111aa 0x345c68c859905d6 0x345e58d88ff0a3a 0x170c510844b124d) (w 0x187c45c86950ffe 0x1364596840e8fff 0x1dd43ad89af1492 0x346668b8ca6965b)))) (q (q (q (w 0x2d841ba8b9b0361 0xc841678add1692 0x1ccc36f8a510d8e 0x23243d187750da2) (w 0x20943f587ed0fe2 0xdf425e89b90ffe 0x237445188f111aa 0x22dc407883310b6)) (q (w 0x7642cc859511fa 0x1fdc58d88ff1a32 0x148c58d851d1a2e 0x274445841b19636) (w 0x26a450447ff91ca 0x3c418f80a10ffe 0x4c0948bed1986 0x16fc28b89530bf6))) (q (q (w 0x276c6728c3d0b36 0x31fc02c85e508c2 0xb9c10b80490a0a 0x14161ab8b828253) (w 0x31cc25884050849 0x14144eb854319ca 0x30240948501008e 0x6c410b82e70ce2)) (q (w 0x259c4354129994e 0x47464e8897181e 0x85e17987f71966 0x150c3ffc4670ca5) (w 0x4cc1dc489793ae 0xbc444b88b18272 0x4a60d88129050a 0x329408b80130139)))))) (q (q (q (q (q (w 0x194c128861d00ea 0x118423385170c92 0x4a4282854308de 0x1ffa08bcca70362) (w 0x22c42a1412988de 0x6c408b82850252 0xb9c1788216822f 0x232208bc117059a)) (q (w 0x22dc10bc901136a 0x1ffa08bc1170fff 0x9208bc1170d3e 0x1d2a458c09b0256) (w 0x1fa24a9c4bd0ffa 0x317a4d4c74b0eca 0x20dc501447f88fe 0x203c25e8c1109ce))) (q (q (w 0x24046828c8893a3 0x140443b4117822e 0xf744bb4a0391aa 0x19c427d88dd11aa) (w 0x25de08b81b10d3a 0x9643288563076d 0x7d40cc81d704b6 0x1cda2b1c28503e6)) (q (w 0x158c44688dd06fa 0x19c427f84fb0086 0x1cde08b81b10d3a 0x6fc1dc82331565) (w 0x7cc0fa8199189a 0x1cdc4bb4ab3850a 0x12f416f8b7e8e6f 0x1cde39b88b685bf)))) (q (q (q (w 0x194c32885e70c39 0x1d403981e912ef 0x15940998441010a 0x242a0f4c69d096a) (w 0x29d41e5c4290796 0x1a7425a89c501de 0x288446586769217 0x1cc439989750f0a)) (q (w 0xbd44c448cb864e 0x232c49d887705da 0x23241b78295097a 0x22dc39b88dd059a) (w 0x21dc16f88d49197 0xbcc16fc8a3111a 0x232c60b82e705e2 0x1cde08b873711ba))) (q (q (w 0x232e14a82d713d9 0xc9c33b87dd0e66 0x23f446488770baa 0xf2c215493b8e6e) (w 0xbd402286710ac2 0x1b1c27d87b3111a 0x23242ea8bc90fc6 0x45c0d8893b11fa)) (q (w 0x237439b8d0b0e6e 0xbc413143cb916e 0x6c427d867105ce 0xb4c3bc42638d42) (w 0x21522b0c295065a 0x342a3bcc6a109fe 0x45c39b83cb04c6 0x242c0f4411791ba))))) (q (q (q (q (w 0x7a634e84fb0ce2 0x232a08bc1171201 0xe0456a42638e5e 0x227443883710703) (w 0x16fa1e5c8db1186 0x19c22fac59b0bea 0xbb4338472f85ea 0x13fc397473789fe)) (q (w 0x21562808b308f67 0x21dc522899913c1 0x24ee1f98c029217 0x4224e2c4c913dd) (w 0x293443541098de2 0x1a1a378cc9d115a 0x192c2fd886b95b6 0x14a448f898d0502))) (q (q (w 0x47449783cb1442 0x1bc41be8d130d22 0x344c3fb892f0362 0x2b2425b43cb822e) (w 0x29bc08e49ed8ca6 0x1a0c11689ec93df 0x149c294891f131a 0x29344f788b6949b)) (q (w 0x344c34881b10796 0xf2e08b851d022e 0x107e338841f03e9 0x27c0648a5b1025) (w 0x109c0f3819f0046 0x249420f82cd0cd6 0x16fc28a811d0ca6 0x24bc06386f106fa)))) (q (q (q (w 0x1014118831f0a52 0x1474526822d1592 0x24945388d130fee 0x178c341891f044e) (w 0x27c01140c78d22 0x3b42df819f0a2a 0x754338842701d2 0x29c40638a6f0a02)) (q (w 0x1014325860d0462 0x1474526822d1592 0x1a0c48f8227124a 0x6c41e585e30d22) (w 0x17144934023822e 0x3a665182ba818f 0xa543f48a210f09 0x22dc46e891b097a))) (q (q (w 0x16fa0f3c0230896 0x33545e7842b06ce 0x19fc33e82750366 0x30dc2938529123e) (w 0xbd4280804514de 0x1fc4363885084eb 0x1fdc378837d0d12 0x45c0f38c370797)) (q (w 0x107c13a8ca6883f 0x45c0f380230362 0x107e4d78cda8363 0x1a2446e87eb097a) (w 0x204e45b86f186fa 0x24942dd806f1989 0xae40598225036e 0x247c33f867d0576)))))))))) (q (q (q (q (q (w 0x6c461c881305da 0x6c60f38023022e 0x13642078161155d 0x1dd43ad89af118a) (w 0x1a2424f83dd0fd6 0x338446a84bd1042 0x20cc46e88f11146 0x36c47e88b7101e)) (q (w 0x2cb43f743cb8796 0x1a241ee82ed0fd6 0x2354378849f097a 0x22dc46e88f119c2) (w 0x8c0d883cb11fa 0x147408b81e7186e 0x58c2a84023822e 0x6c61778b40822f))) (q (q (w 0x117a0f3c2351745 0x13841f643cb879a 0xfb603b8442879b 0x124a221c4b51829) (w 0x16c549445f84fe 0x1bc61c38cfe8927 0x20822aec55d1851 0x8442d84813853a)) (q (w 0x208602d8c4a8b63 0x319a2dac5b51835 0xe1c67e46818d02 0x1916322877890a3) (w 0x3252493cb9d1505 0x4545ad49ef89ee 0x296e3518ab2949b 0xaca092c8a10249)))) (q (q (q (w 0x7436a42b392f6 0xae16e802a8dab 0x29ca16ec8a11669 0x12ea1afc69706be) (w 0x1144f746818d02 0xcbe197833093df 0x1b52198c6050ba1 0x2b426b45d1897e)) (q (w 0x29c601188fe8dab 0x212a541c5950c95 0xb3c51882ad034e 0x6600780189097) (w 0x15240ac814f0941 0x140402285991082 0x340088018829f 0xbcc2808b548033))) (q (q (w 0x2a4e48889e08943 0x2322557ca6f11a9 0x237425e88b71352 0x30dc4978cf69353) (w 0x2acc16e89009567 0x1fa43ee896d0daa 0x1d9436f86e10f2a 0x22dc25e828f1352)) (q (w 0x20cc47888dd101e 0x1944044864a8dab 0x26a661b8a208113 0x26bc508840909cd) (w 0x53c3ee88d50eea 0x329c4858201148a 0x22dc32a829d1202 0x103a0a7c8dd11e2))))) (q (q (q (q (w 0x65442742018ebe 0xc0c1e38b23012a 0x1cf422d84e7060a 0x210c3f587e9135e) (w 0x23241908ce10e96 0x203c45b814f1352 0x195c41988f111ba 0x29c428386d50caa)) (q (w 0x65613d8a82829f 0x1a742c984b51375 0xbc452d88648dab 0x16540248bb88ebf) (w 0x5f417984ff0942 0x11c5db484f8ef2 0x26ee17b86709217 0x19e2397c5950e5d))) (q (q (w 0xcb414786c90fae 0x291646e84bd116e 0x53c522851d1201 0x85e28e8216948b) (w 0x296e17885990ce1 0x2374427861910ed 0x23f468289a28c33 0x26a4480832d0c32)) (q (w 0x291445b8547042e 0x23fc0a7ca71029e 0x186651a8a0e865b 0x237445b89531191) (w 0x1ffe68987fe909f 0x1b3c37a83231679 0x33c2b58b190d6a 0x139c5c88ac3078e)))) (q (q (q (w 0x26bc39e8a4908b6 0x1d2c3f587e90fde 0x232445187ff11fa 0x2374407885b116e) (w 0x213c32a883311e2 0x3452196c32d0a0e 0x1dd426b43c7986e 0x22dc3fe8cd88fff)) (q (w 0x213e46e84bd0ffb 0x2ccc4a9c7e919b1 0x195c4d488dd1202 0xcb6196884f0caa) (w 0x7d40f8824d03ad 0xcb619688fe8caf 0x2ee210bc217116d 0x146c630484f89fe))) (q (q (w 0x157613e855d0772 0x12f42ae8a210ff9 0xb9c35088dd1802 0x157601185470a8a) (w 0x5f41dc824f0765 0x284c33b8877063e 0x1fac3f489af12ea 0x23f425e85d519b2)) (w 0x157460088dd1202 0x15141e382e70d42 0x11c0230a8e 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089733908562725355524),(3,1153060608667066549),(4,14094870821151810740306),(5,1711436585461260333),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,954876382378442836),(13,145140366901257),(15,188186834760201105790816354310),(17,616563661100768456126187913397),(18,954848893111279762),(19,12080996517),(20,14228693186),(21,3791545958151199986923238489114099800038490116),(25,9334926305739763105938),(26,106663500767378),(27,106663836401810),(28,109414427410578),(31,145138219417609),(32,12396644407632502292552),(33,13423018121),(35,11275534473),(36,13423149193),(37,131954281685163),(42,15089778950057228369924),(46,13691617436),(53,14942214005766452543494),(54,106663500832914),(55,106664373272722),(56,113812473921682),(60,126456857641106),(61,1333096279584350225),(62,193137990638882247014594314246),(63,202317723713553),(64,486442641329258546),(65,129758010237125),(66,864779649745649816),(67,927837191354384408),(68,633898146676441619514552549552),(73,10182981076687983411221),(74,1270064574820999191),(76,106663500767381),(78,9187347842952517140628),(87,10182836931263069331474),(88,10182981046451145187346),(97,616566683710492424974672396448),(98,954862087519248530),(99,34156213169748532995465289),(106,10201784466),(107,14966522007),(108,10604437650),(110,231452902170649),(112,12654718653737749102600),(113,139104127639708),(116,1531327239748493397),(125,9187437914945064476808),(127,65798368007487139863547262943834980356),(132,14351972229807048187922),(139,193520556580895),(142,123157383282747),(146,7139648362918156270936512014630916),(148,1153054011328929968),(150,1071985916682657962),(158,239462111712264469002336358348481760792121526676840466),(159,10625756950164750401559),(160,25635856415),(161,7969822188495894118536),(163,210029672808479),(164,58337681405931763935813792),(165,138550948364351),(167,9187514497032403763253),(168,102815747006615),(176,22951829571),(178,1071985916682657955),(181,10625612834976808796184),(182,25692219556204164505796614),(191,864788446912544936),(192,1008894837821505688),(193,1008911880453079196),(194,1008911880453062808),(198,2292152470062705267505270049783812),(202,77380440019383342457020585),(203,128451984121095870547787811),(206,15436439719),(212,67103463590368790980288686),(213,138553499271380),(216,70125113998057619821199513),(217,71335294173751263377039523),(221,94569275629730),(222,9298023808193998921884),(223,98967590576290),(224,98967590600869),(226,27985420401),(229,1324083581899038754),(230,58337459986447837324140680),(233,95668787273890),(234,126455515512999),(235,126455515504802),(239,594281344819634415148780257416),(243,1941693),(244,5050916748534385542209742122328256),(245,55617229322867031479206024),(252,25703719025),(253,7017978669537972966061498037223428),(256,1400663469476839432),(257,8633923006041897058458),(262,7600900822769125843102),(267,1035951624051753146),(269,186923084324932),(287,210014304608303),(289,11806208974138999431207),(290,1396176911138701359),(292,128452426897000134244384806),(297,8670956106328527184019),(303,71939609532131683140452521),(305,176475978817561),(306,1468227909583437895),(311,11215908654132681343016),(312,14056689230934203318292),(313,11216124835161333661736),(314,23112771409782242479242542616042682915578610786457),(323,1080961229026328744),(324,1080987069898670284),(325,594281343638898662748470952072),(345,484618588932429861599493704732917465481222),(366,7748821409414879239944169414770692),(367,8486403092799189876821),(368,72846562295390820097409222),(380,74961259993876903796998308),(381,1585320399510954045),(383,22951927878),(384,8892402629445357707420),(387,32989308600346),(388,141304224751680),(391,1121502422705283220),(393,8707723493685574607012),(396,7527140881267734954138),(406,1035951074296103098),(407,117279824591127128993562628),(408,7707625167949095442413687710728196),(416,1541621604640814286542195166150660),(418,1067459227311104173),(425,139101912670395),(431,139104395993269),(434,1135012671898730676),(435,14228742341),(436,76170185867533629189955737),(442,170428664815647),(447,210014304690223),(448,3578961118364252413977),(453,12886466746),(454,131957302050973),(458,959370086870974611),(460,841824919413302203403563302918),(481,187473309876274),(483,1139547609620816053),(485,119860593516741),(486,109964384469141),(492,13135613073079688339529),(496,11953868503918762827842),(499,136903023509662),(501,986399931912011934),(502,932356736383549611),(503,116561924366530),(504,116561924391109),(508,1468216364308684866),(512,126457260597442),(513,126457663258823),(514,126457663250626),(518,6815701749346197538292087801585689),(520,14020579443897260810346),(523,616558220159672806966648078482),(525,120410818977957),(526,1769969080590188548),(527,231462633930834),(535,3121211),(544,15101288620),(545,9187564039926101622980),(549,131957100691567),(557,22951927830),(559,7121258459103539544200),(561,130305752391836),(564,9445818464106941358256),(568,13624737989),(570,25636249679),(572,1022572326283792932958074175494),(573,188023938105423),(574,123159329726664),(575,2287666511907509387284),(576,11584848046354197815322),(578,1058468521871622306),(583,1062978717293699247),(585,855786745685713044),(588,193520556679241),(592,1121528811856863385),(593,533621239635716106562445315098470609190918),(594,1062978720179380399),(603,1008921229322191048),(604,1121502422638174372),(605,1139547610761666747),(614,14647124667723489001476),(616,1603328202158407701),(618,12544740778328037949445),(626,1873536481407320089),(629,188022193176598),(641,3121467),(642,106115221594269),(649,14228717765),(668,131957436268774),(670,68726657818669),(681,1585320400517603359),(683,1085497268340482223),(688,4612068861783069597721),(689,42540184500305487750550506350929322120),(694,1896074272699867186),(695,1878060973702135858),(702,918840439003775129),(711,7121298999197035692195),(717,129758144315567),(719,9298158932676165722259),(728,71637525696214962529476771),(730,71637525768281353465749659),(739,9298276037814302441540),(744,8458710624463809781885655073292294),(745,3416427),(760,138554573168874),(761,1085498367852257482),(762,1062978718233215141),(779,1035896640953155644),(780,209464549187657),(785,99136086663492746806173704),(794,8265096218101628436561),(795,1116998272784769085),(800,68726859595838),(801,1720568578212110397),(802,9187564039927510868121),(811,70126183868677649702600840),(813,237501088940082),(822,208922914635901),(832,1139547607875961019),(837,210014103412795),(854,14351864145614343290884),(855,1531270608053510169),(856,14499438098204019703812),(857,118780098034396914232901636),(858,14647012050793696116740),(859,14794586003383372529668),(860,14942159955973048942596),(861,14794631044877875544068),(862,15089787958356128956422),(863,27985420396),(864,72846082585455016682102953),(865,441399498229973028),(866,3136198723250170396697),(867,3547457),(868,227055728476210),(871,14315015698961427202052),(872,3449141),(873,14610163604140780027908),(874,9187564045975026213039),(875,233103042428978),(876,14351918195407746891782),(877,15532428756830967447588),(878,14610172612439680614406),(879,231453774987314),(880,235302065684530),(881,869297544769216676),(883,3252501),(885,3449113),(886,138665304511909035328179175432),(887,3547417),(888,9445854468161928601775),(889,3219739),(892,3350811),(895,25502392397),(896,3514711),(897,72846562344937564031951017),(898,3186983),(900,3252519),(903,3449129),(904,3481897),(905,25636511791),(906,210014305083454),(907,3514715),(910,2498855),(911,594282554151345458039745708195),(914,3416373),(915,65289410679062857581273236),(916,267415602438437107638873694244),(917,77380144848956864553558189),(918,3547445),(919,9445854494552153727129),(921,3449143),(923,9445854489604955480217),(924,3547447),(925,11400367093718708535338),(926,3416379),(928,3547451),(929,22951903263),(930,927840490963058740),(931,27918213227),(933,25636118587),(934,3383643),(935,3219781),(937,13134590733973505613865),(938,3252551),(941,3449161),(942,3481929),(943,616566985905053824539883282568),(944,3219787),(946,1878054926186668085),(948,3416411),(950,8892389092256921264297),(953,2892117),(954,3449173),(956,1121523865665151129),(958,53331817406489),(960,28253503510),(962,229254751731762),(964,136352462291090),(965,1135020367473262716),(967,927847088032825408),(968,4169450602749797728288),(972,130857655943341),(973,6510092320),(974,1058466322244468931),(976,3416421),(977,3449189),(978,25636487233),(981,2974053),(982,3137899),(983,170428463489049),(985,9445854489604955381913),(986,277332120402480537225142599686),(991,508967238280945737),(992,1387144423317872681),(993,2809966),(994,828761848514101396),(995,72544257098552912358441155),(996,115708633757849303062952971453800430747652),(997,9298240007917838893258),(998,22951903239),(999,1071986469458288813),(1000,93997598262078939068661795),(1001,1720507014756220990),(1002,25637470400),(1004,11363577187812560371741),(1005,138554573144173),(1010,3121217),(1011,195720318378052),(1017,16711581748),(1018,25637159098),(1019,12483723315),(1020,139103993340097),(1021,106397499912183515443683394),(1023,231452902572052),(1024,7584178244),(1025,209463072669770),(1026,3652793136153727483908),(1027,1603340845535633449),(1028,16712073328),(1029,11585118262331840045098),(1030,12654718649889257062408),(1032,25692699261632521009700884),(1033,131945355190313),(1035,25569378366),(1036,1474612),(1037,170428664791065),(1038,1085498367852232860),(1039,8892402629444485013660),(1040,1153060604975882388),(1041,6577340475),(1042,62127910543433),(1043,1153060608600088769),(1044,190221619208218),(1045,22951804953),(1046,1270046982970499095),(1047,959372835851509917),(1048,170428262187030),(1050,72846562344929316084162736),(1051,210030344020047),(1052,75263934175139728844816520),(1054,113261375897751),(1055,102266125508775),(1056,8560293671679284551816),(1057,436895897461628957),(1060,11806479210458210852889),(1061,3434429106416450869538842444045957745015308292),(1062,112162871140533),(1063,75263934134594138394534024),(1064,9445602263834016809135),(1065,2318613),(1066,9187383865151929393300),(1067,23624155153),(1068,186922681409555),(1070,869297544567750809),(1072,229253677752355),(1073,1071985916615409820),(1074,1121528812863496361),(1077,495449840785276978),(1089,8855500134100697202890),(1091,954862088324022309),(1096,208915598319661),(1098,846776247090651289),(1099,5192920853161079106643369833922716),(1104,23623114769),(1107,16644571199),(1108,136351521906729),(1111,3578961118364319522841),(1112,116558635663509),(1113,16913473660),(1114,1703910586891928834940339568640004),(1116,1139547610761879745),(1117,210022828949690),(1122,231452701007907),(1123,11363640238757300838436),(1125,170428664864793),(1129,1603350194001715241),(1135,113261375971486),(1143,1008926177527169213),(1153,1396149973305196582),(1155,1711473424000778365),(1157,574473699432974590558946525336),(1159,11476992165),(1160,22885146732),(1161,14462598659850004201478),(1162,1582191371073917402547305542893572),(1163,563009331411722262),(1164,1711436585461358645),(1165,25636487227),(1166,869299194237984922),(1167,16980336812),(1168,15532644931812305838116),(1169,8892389116999288537254),(1170,1062978719374139562),(1171,107606351922296704683540516),(1172,14499483139698522718212),(1173,15532464787827211018276),(1174,4382515672016318803437522207894360869488869380),(1175,139104395944129),(1176,139101912703165),(1177,3137877),(1178,1058458075168858268),(1179,70125519893996081396629640),(1180,562996687028002841),(1181,8560262142083442729029),(1182,3481957),(1183,3984938122718229372978),(1184,186926976639058),(1185,1630365194897940522),(1186,9445737374571684036767),(1187,8670956115124821655739),(1188,3615944689500274729001),(1189,127247928773387091154837557),(1190,1603335349118509092),(1191,18776927656597554358921924727409786884),(1192,22951976982),(1193,27919171770),(1194,1153060608667033781),(1195,186923084324869),(1196,495430047629721638),(1197,3137879),(1198,1387139475112869893),(1199,3383679),(1200,3416405),(1201,71335294308875746953150634),(1202,8744810636617775857818),(1203,25692699185069677875593241),(1204,2924885),(1205,1607831801718931476),(1206,3514709),(1207,139104395894977),(1208,104466155413658),(1209,77380144655277889508679840),(1210,3416445),(1211,5192893615759947158607380237107373),(1212,1531270607113986073),(1213,22817710085),(1214,62129655603248),(1215,1139515171880214682),(1216,77380144655278989221634208),(1217,3383358),(1218,25636511823),(1219,27716632655),(1220,1035933479895204008),(1221,136905372803077),(1222,139104396091548),(1223,160950945671164982053787009060),(1224,113262516822174),(1225,25703489568),(1226,2891886),(1227,22818750469),(1228,3121493),(1229,76169411041232688092774554),(1230,4611956265194912890916),(1231,2924606),(1232,25502392433),(1234,103366643761309),(1235,851281496790900884),(1237,5),(1238,3383639),(1239,3449175),(1240,170980635459634),(1241,3129409),(1242,8389140539),(1243,8670956115124821647541),(1244,3129403),(1245,633900564306647844700418277528),(1246,72241877839983394625495176),(1247,9335137974922652352688),(1248,1603468390025469988),(1249,1139516820946329748),(1250,1751945887061426180),(1251,68010047216050380687458440),(1252,1071986469458370733),(1253,130307833209004),(1254,93090424349583742737989661),(1255,1153060609002741948),(1256,520009949624434461663876311544982214713394),(1257,136355617038435),(1258,7822248249101095469202),(1259,132507057873052),(1260,486442641933377609),(1261,130857656082637),(1262,208915598417973),(1263,25502392427),(1264,186922681409561),(1265,13134523179978826620969),(1266,1396149973103845398),(1267,16118471665027722502496899308154044420),(1268,53881573171225),(1269,208915598762044),(1270,633898146602654643219580125360),(1271,4543787174429467893747834472808596),(1272,1153060609002791099),(1273,959370086870974617),(1274,13577312604388260913200),(1275,13577312605488510935113),(1276,25636511851),(1277,959372836052836505),(1278,486442641329111076),(1279,210563725279268),(1280,70730351788226115544768659),(1281,1121522765615661080),(1282,60480388087844),(1283,508966138702217252),(1284,22817710100),(1285,11363577187812761837597),(1286,131405465313438),(1287,193521630584905),(1288,22817710148),(1289,22951903257),(1290,50033483751449),(1291,186923084324937),(1292,13577312605488510672937),(1293,1139541013624791229),(1294,193520556580889),(1295,5704687641),(1296,15705358435),(1297,188570204045334),(1298,94909827262577441050689562),(1299,1896144101419352132),(1300,3137847),(1301,35737886408742),(1302,130857655181387),(1303,190225914224722),(1304,1387144423384981540),(1305,126457663250629),(1306,3121505),(1307,68725986787360),(1308,14094370938636744532155),(1309,8389509228),(1310,25703718972),(1311,3137905),(1312,1724940787072729168),(1313,2892119),(1315,208915598811243),(1316,3514721),(1317,3959881750),(1318,623988883263422019092392083603),(1319,72846340934460285912662152),(1320,3481969),(1321,62129588412489),(1322,58337681405927365620793497),(1323,8670956115125022998715),(1324,1657393389933281360),(1325,9445854480807251943593),(1326,1531273906789720089),(1327,230905831235613),(1328,68727060938832),(1329,68727060840516),(1330,563012081533206601),(1331,8389492801),(1332,139101912670389),(1333,53881573261362),(1334,1585320400047890501),(1335,1153058407294771353),(1337,16980385964),(1338,75264524574546076341141640),(1339,16980287660),(1340,1153060608599883932),(1341,138554371817629),(1342,508967238280806459),(1343,3129375),(1344,172627352576026),(1346,72846562326919315621159088),(1347,119860995194963),(1348,8080592741425252499626),(1349,77378373754335464955224224),(1350,1058450378654703779),(1351,8670825501939333439642),(1352,8560118009301033877541),(1353,563009332753899545),(1354,210564866211900),(1355,116558433779735),(1356,3984978655114875707442),(1357,71335294313368899676373162),(1358,16711843924),(1359,1736788),(1360,60755311598650549368701076),(1361,130857723322443),(1362,3407934),(1363,1153060608667033787),(1364,22951649305),(1365,918837690426106028),(1366,1396146674166276143),(1367,9445854488501685526600),(1368,3121495),(1370,22951977030),(1371,13577366650332568428592),(1372,208915598319645),(1373,1067481766225600674),(1374,1071986469458534605),(1375,1139539911093215405),(1376,11438017237181262135346),(1377,193520556580893),(1378,122608164495519),(1379,1062978718233223341),(1380,9445818463007429746864),(1381,9445818460807802511536),(1382,77378373745326615895974041),(1383,1153060609002922172),(1384,508965586127536169),(1385,65289410679062857581273238),(1387,16711942240),(1388,15121510078609214046209153087049875460),(1390,186922681647181),(1391,1878046129221296178),(1392,53881573195826),(1393,70125113957525223174881433),(1394,2767335909264548052996),(1395,959370087072440473),(1396,1541621599501957116888347532460036),(1397,210563054059570),(1398,571692156697522556707578318904549401739268),(1399,1121513417821560985),(1400,11363487112521276825641),(1401,23623639137),(1402,563009333626552370),(1403,1724175665335251888982071854546948),(1404,69516112662215539636289564),(1405,14351949740946371952644),(1406,22884917280),(1407,436895897461628953),(1408,3136216739298148761620),(1409,1139543212849717450),(1410,486442641530585138),(1411,210014305083451),(1412,7139648363824961307097030182764548),(1413,11437260579666500247579),(1414,1603340846676647972),(1415,554662426678488025538321612936),(1416,14352066847730554765318),(1417,230905831325756),(1418,16644915299),(1419,245135098992517561557031370756),(1420,1751954682080706564),(1422,8389091381),(1423,10441199443482421362692),(1424,229256563482677),(1425,22951452691),(1426,520009944654590420814897950761167211249668),(1427,22951403539),(1428,196271215050812),(1429,136353267695774),(1431,12101501004952929599496),(1433,1878069769795158066),(1435,72846488553452171605598395),(1436,72845197051658138817970329),(1437,1396149972701093913),(1439,25637543998),(1441,1558295504352665629),(1442,1396148323836379161),(1443,210014103412767),(1445,186922681638989),(1446,11806208975238511067165),(1447,911217564834519616688388194351),(1448,869299194237984938),(1449,136902218104978),(1450,9187564034978299257016),(1451,1544837484914630738),(1452,188021991923785),(1454,131404525985950),(1455,1787954343518199842),(1456,792374714829109685930913316909),(1457,2809921),(1458,186923084324884),(1459,186922681647171),(1460,1139513522209980564),(1461,22951927833),(1462,229254751756307),(1463,37782916652445147639250992),(1464,11363464596172608692259),(1465,1062978719642771663),(1466,1085497268340744399),(1467,77380144857966264442429647),(1468,25703391254),(1469,25569173526),(1470,9187564039926101582008),(1472,1387139475112747028),(1474,9187325324954648723604),(1475,46733606666265),(1476,64382716206256697879199880),(1477,9187325324954648723613),(1478,72846303896839356083912840),(1479,981888085410529426),(1480,193521630584909),(1481,1396151622773940262),(1482,8855504637147750006965),(1483,77380587588830130597200053),(1484,8043739782374401204373),(1486,23891640325),(1487,76473450484245342916714665),(1488,139104395993275),(1490,3137883),(1491,210562584322074),(1492,136901614280841),(1493,112162938249370),(1494,918837140670292132),(1495,8892389109850718036131),(1496,1139515171880214698),(1497,112163139592379),(1498,77380144857966264442167465),(1499,70126184012814281074090120),(1500,7969822190145497145480),(1501,27716886607),(1502,53882177175602),(1503,3615931167705135464473),(1504,14462751801482010001480),(1505,195721459228708),(1506,986391685037899923),(1507,70125667485961969869537416),(1509,68726725189702),(1510,1387141674337476628),(1512,70124486750212318741995656),(1513,117269973957713831009583108),(1514,14021128878653820608619),(1515,25636118559),(1516,77379554359467530467483801),(1517,68726859219004),(1518,959372836119945369),(1519,188572821504050),(1520,195720317820963),(1521,229254281969738),(1522,1396146674367512598),(1523,75263602201309745218134152),(1524,7859218298442515480729),(1525,1071986469458370723),(1527,68727060734025),(1528,9187564043775398912153),(1529,170428664815654),(1530,1711436585125765173),(1531,959366237774971033),(1532,2809918),(1533,27985092676),(1534,170428262187046),(1535,2793753),(1536,126457663045790),(1538,574473699432992604957456220296),(1539,53881573261365),(1540,9298167941526634266821),(1541,131956429430987),(1542,99141657449598617896943640),(1544,563009333626576946),(1545,1062978718233108643),(1547,9187564039926839845057),(1548,68726725025851),(1550,138554573144294),(1551,27918188606),(1552,495449840583950386),(1553,495449840583925810),(1554,70126220762172394527023240),(1555,13356212885382383886434),(1557,864788446912536744),(1558,5192893617573557357036902855041192),(1559,170428262039574),(1560,27918188603),(1561,77380144848943669944123561),(1562,72846082535912671397879968),(1563,1139547610694770881),(1564,1153060608600137909),(1565,860289794953273506),(1567,15101239468),(1568,112712022794402),(1569,954871434978828435),(1570,881484038617951225741583229001),(1571,1139541563380416668),(1572,1067456477927940244),(1574,103915929772194),(1575,14698586284),(1576,1085494517682479270),(1577,2210970833029067331860461986643972),(1578,65893504672012992762839186),(1579,1153060609002741941),(1580,1121499673456353443),(1581,1139547610694721729),(1582,1153060608667197621),(1583,3440702),(1584,112163139592373),(1585,846777897163399321),(1586,77380439852725414145786025),(1588,1067457577909444781),(1589,53881774587954),(1590,1080961229026295973),(1591,116558434312338),(1592,7600954881358488158366),(1594,633898146676441610717519790248),(1595,9445818463005819003055),(1596,96718677547956825762471968),(1597,7527118359970660556956),(1598,6936804533563641110676),(1600,8560212598639050645640),(1601,105565935427742),(1602,72846562340426815028764842),(1603,8892402629446632571036),(1605,14130485216627722174506),(1606,64080005230591513344573586),(1607,64080005230593712703373458),(1608,71333744647247422305935524),(1609,1121499673456353444),(1611,13893099706),(1612,106663836426386),(1613,954852741670437013),(1615,534854176828936405283429826696),(1616,77378779596215884910551200),(1620,1117024661466939560),(1621,846779546028302490),(1622,12148048029),(1623,76473450493255290950525104),(1624,77380144857966262831407275),(1626,136352327213109),(1627,846776247090618516),(1628,1058449279075852442),(1629,918840439003750548),(1630,72544257098552912627065006),(1631,105565599031354),(1632,441399498229973042),(1633,75263454537274165730443410),(1635,918837140468826260),(1636,594282554151345458040014332077),(1637,136352328220729),(1638,8301940156211544694937),(1639,584378731015118026148848926885),(1640,8389492798),(1641,28186624062),(1642,8855500134100294574284),(1643,71939388288306286689861830),(1644,25637470394),(1645,188031924633682),(1646,8707732500335073534116),(1647,14020561422897990434875),(1649,1058450378587398298),(1650,1085496717511090332),(1651,11364230282884576247867),(1652,7969853728537095381128),(1653,76171182144862937220243660),(1654,1071985918628978861),(1655,1121524412468011156),(1656,15436611647),(1657,209473073135846),(1658,842268249215500451),(1660,1076474123549687954),(1661,855787295844196525),(1664,1540336635878219840),(1665,633900564048289842678300090504),(1667,1121502422705283236),(1668,524942193923181557990433161362),(1670,1004423127118627003),(1671,138554573168812),(1672,1135033564162564169),(1673,1139547611097424053)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2472828,get4 s2472828 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2472828 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f3445086b30945 0x292456e8a1112f6 0x1f743f08775135e 0xaaa251c4bd13ba) (w 0xddc570416d82da 0x17ec0b2455d851a 0x1ace344868506da 0x1a241ee83790945)) (q (w 0x257c4c38a1110b2 0x1f743eb8775118a 0x12f447888c913ba 0x228c480861f11ba) (w 0x128c34889f08947 0x29bc4a544a3865a 0x344443b87dd11aa 0x23f457f89dd0baa))) (q (q (w 0x23c435488dd1192 0x1ff622381a88f9b 0x228c25187cd1201 0x1bac368802a8f9b) (w 0x166413a402b8eea 0x1bae25188fc84eb 0x14045e38015193d 0x3241f9804505ea)) (q (w 0xac22d84e710ee 0x20cc40784bd135e 0xae46a859903b2 0x23ec13a8aff10ed) (w 0x235401587eb13f2 0x69c4a6402b91e2 0xfc3658b190d5a 0x136420781610152)))) (q (q (q (w 0x1dd43ad89af12f2 0x9d61ee84bd0f46 0xe5e34683970c51 0x2be413585d913e9) (w 0x58c1cb86010bfe 0x1ef43f58b910aaa 0xac24f82750f2e 0x210c419880f03b2)) (q (w 0xef42bb402b91e2 0x1b2c3668b19125a 0x139c05480ab0036 0x26bc3a982b303c2) (w 0x1e8c3ba870f0da2 0x9b40d682db097a 0xde42ec818c84eb 0x2d1c34686291432))) (q (q (w 0xace3f587bd04da 0x1764310855315f1 0xef63f587d4872f 0x216c419880f04ea) (w 0x270213ac88d1086 0x103e0d687a30eea 0x27d430085ff072d 0x1e5c3de82b31722)) (q (w 0x22341368275081e 0x20cc47888430056 0x128c3e686eb101e 0xae45188c911ba) (w 0xe7213ac10f0639 0x247a159c37304ce 0x332455f43738372 0xe5e1b981bb0466))))) (q (q (q (q (w 0xe5c1cec6650571 0x30221cbc34f1872 0x111c3e3859b197a 0x10fc555440f9a1e) (w 0x4542cf8517061a 0x2b1421f884c8947 0x128c5b985491106 0x103c03c8d0f1536)) (q (w 0x152619682eb0372 0x8cc1188cc90629 0xcb42a481bb121e 0x145c5b988828a93) (w 0x103c03c81151a1e 0x154e426834b087e 0x186c05b89db00b9 0xe3c207807500da))) (q (q (w 0xc6c18b820b041e 0xae415f82ed1162 0xac1cb85490aa6 0x33246674397865a) (w 0xc6c08780e31986 0x4c1a78bb118b2 0x343c667440f8422 0xe5c20781b5036e)) (q (w 0x324a207c32d0056 0x96c096454983ce 0x67c2a481d504b2 0xe5c108840f0e3e) (w 0x2f121cbc32d0056 0x103e48781bb0462 0x10fc04f80d70a2d 0xad608a884d056a)))) (q (q (q (w 0xe3c6728059136d 0x1e9446845498022 0x25d43f585538cf2 0xfcc273877f135e) (w 0x276c23585fb0f3a 0x6a4562831f109a 0x344c196854900ea 0x15de223802b072e)) (q (w 0x166e306820f1909 0x2b144d9831f1479 0x12f40d488c311ca 0x111c2a4857700ea) (w 0xe5c2cd8d1300f2 0x27a0d4c32d0056 0x29322a4c0b301a6 0x35e08a809f01ae))) (q (q (w 0xadc5e28ac50945 0x45403a854901ae 0xc5c0f38b74856f 0x3608a838f001a) (w 0x1dd44af87dd0aa5 0x26ca251ca090ee2 0x230c4728553947a 0xc7c64385fb0946)) (q (w 0x35c64980a1026a 0x3403a8549056e 0xbac3b681a9022a 0xac1cb859b1a26) (w 0x128c46e4135865a 0x16c18f8c870bf6 0x2dc0508bad0572 0x1d408a854901ae)))))) (q (q (q (q (q (w 0x225a15bc59b001a 0xad4334825302fe 0x35c05b82b70cca 0x3420780750a92) (w 0x166c09a81a9022a 0xac1cb8d13065a 0xc6c5d7884c801b 0x3214305800f0226)) (q (w 0x3406bc2110b36 0x36196802b072e 0xcb41a783731925 0x15c4878416826b) (w 0x6a6101831b00b6 0x28243b8895f0fa5 0x1a0c33287c50142 0x6ec5d8823306da))) (q (q (w 0x6a40878cc3121e 0xd3c006813511ba 0x1a0a09ac32d0056 0x80c4b28225073a) (w 0x3409a8115178a 0x4d6196802b069e 0x23d44798ad11115 0x1f5c4af87d48353)) (q (w 0x1f6c48082038cea 0x4d60068135056b 0x14a448f81b71985 0xcb4015834f0026) (w 0x4d600682b5026a 0x299a14cc2990d69 0x232447d89010b96 0xac09a8d13001a)))) (q (q (q (w 0x1a244998a08801b 0x1f743ba89d08057 0x19d43bf87950fd2 0x23f414685d51666) (w 0x237448084bd1146 0x4d60068c3711e2 0xdb40af89930fa5 0x1a541a483b10772)) (q (w 0x1f4c20f87ea856b 0xad4179868106da 0x247c1178135097a 0x2374006832d1172) (w 0x33cc33a42b591e2 0x4d415a8c1c856f 0x17544888a08826b 0xad646e88fd1202))) (q (q (w 0xd0c15d80a1078e 0x4d400682e7065a 0xb0c12287b4826b 0x20dc3428a7f0d12) (w 0x1dfc3ca87e908b6 0x12f41468b330e62 0x237447888a31202 0x187c2d0883310b6)) (q (w 0x9160068135125e 0x24042e5828d1821 0x288446e88a311f6 0x3409a892f048a) (w 0x1e5457983b2848b 0x2824015896106da 0x4d434f88dd11e2 0xcb41a182bb0142))))) (q (q (q (q (w 0x36122800d05ce 0x1aba015c90f0629 0x9c433c41358786 0x9c623683f0848b) (w 0x7ca196c23506d5 0x33c43e9436b84a2 0xe5e16789e486e7 0xf1e16782d51101)) (q (w 0x32fa207c8df0515 0xa2220fc2c71062 0x128e214842708ca 0x104633a85cb0821) (w 0x194c324825102fd 0x1526655831a84a3 0x75c0f94577821e 0x1cc03a87fc8c37))) (q (q (w 0x167c671806c8dd7 0xdca38fc6eb0226 0xc6a1b9c7d712be 0x1db6664820b03ce) (w 0xdce3ed83730ce9 0x11045d589010eda 0x3428e81130a36 0x1ed60a0839a8f4b)) (q (w 0x1f2c3ce8cf90805 0x1e4223851b07e2 0x79c28a85be8f7b 0x1f2a3e2c9471756) (w 0xe3c664876d0b6a 0x110410587c516ba 0x1e9448083730a36 0x1ef21b9c00d0a3a)))) (q (q (q (w 0x16d62208253151a 0x170c3b6c5fb0c81 0x30041b68cc919d6 0x2ecc2da8389070e) (w 0x1474480851b0882 0x3d22dac373001a 0x1e96179817d09fe 0xb7a3dec343061d)) (q (w 0x167448787790972 0x1f4c1b68c65062a 0x2ecc33a87d712be 0x23743ed89010a36) (w 0x14741b986a10b6a 0xbcc681459d801a 0x4c41dc45b58d42 0xbcc0be884e8f8b))) (q (q (w 0x9de13b8ca08f9b 0x53c10b80231145 0x53e006859d0047 0x6404389390e89) (w 0x194200cc78f0f16 0x5bc4cd4087849e 0x2e842cf80d502ba 0x44c34e85950f66)) (q (w 0x5be14688a281ab 0x70c451828d12b1 0x8c433881ef059a 0x192c18d855f0bf6) (w 0x1104140820b12ee 0x1a742ca87b30086 0x3541b6811300ea 0x110206ac00d029e))))))) (q (q (q (q (q (q (w 0x53c06a82178bce 0xcb418d40d5801a 0x1104140864b0452 0x16545d0869d0a3e) (w 0x1d406a861d0226 0xc5206ac14f001a 0xa045648229065a 0xe3c00c851f0882)) (q (w 0x16543d98ba101aa 0x66006814f0d3a 0x11042af828112ed 0x6e422040d580ea) (w 0xe3c2cf89d50b3b 0x64175867101aa 0x1a742ca87b31742 0x6f200cc00d029e))) (q (q (w 0xc7418a81ef021e 0x1cc03b8257141a 0x1741968cfa81ab 0x6542348bab021e) (w 0x35613d859501aa 0x16543d980431742 0x53c00c800d0d3a 0x7bc11984408e8b)) (q (w 0x1d145ae8c83032a 0x1a742ca87b30086 0x6413d8073001a 0x16740fa4745829e) (w 0x6413d874505d6 0x1a742ca87b30086 0x6fa00cc00d029e 0x1a7406a459d8466)))) (q (q (q (w 0x2e1c43b40d59742 0x245a3a2c16f1192 0x230c472889d152e 0x2d740ca85c30e8a) (w 0x151c600804301aa 0x16543d980190a8a 0x53c0068ba10d3a 0x156412d865081ab)) (q (w 0x354175867103e6 0x15142a38c0104f6 0x16543d980430032 0x660a7800d0d3a) (w 0x12b45d581131801 0x187206acc7508d2 0x31a20cac0750e3e 0x3004564844103ce))) (q (q (w 0xc5206ac0d5032a 0x9ee0bf8223045a 0x17ec5ed40d581aa 0x275c18f822d0c96) (w 0x11040628a0104a6 0x55c079851b0a3e 0xdb41c7807502e6 0x1a7427f890101aa)) (q (w 0x1240a7800d1742 0x8b418d41738032 0x31d44bb861d0b6e 0x44c28b84410abe) (w 0x26ec06a838f00ea 0x345d0869d02e6 0x330a06ac019029e 0x26dc2fb8a7b0466))))) (q (q (q (q (w 0x5ce234864b109a 0x29ec22080250925 0x6546008ac90c16 0x2e842cf827b02e6) (w 0x1a7406a87370032 0x11020b9c00d029e 0x213418d8c2d0452 0x94a28bcc750966)) (q (w 0x1b428d8441109a 0x145c30e86eb01ae 0x5cc1c780750226 0x53c006869d01aa) (w 0x151c60040d58032 0x146c5d541738a8a 0x156600685178226 0x5c007840105c1))) (q (q (w 0xcb418a8abb08c6 0x1a74327821714f6 0x12b460042e1801a 0x156413d800d05c2) (w 0x340a78ba10032 0x1e9c4b68a1085c3 0x23741ee8c45065b 0x2404600860b11aa)) (q (w 0x640b982e1032a 0x656006814f1742 0x13fc170c2df11b9 0x1006006869d0aca) (w 0x237406280f305bd 0x11042af89c91402 0x12425986390a3e 0xe3c0a6815700ea)))) (q (q (q (w 0x340b980d5032a 0x5342008019029e 0x53c00c8173071e 0x159216fc195001a) (w 0x18cc1c7814d0cce 0x35434e819505be 0x656006814f02e6 0xe3c0bf825300d9)) (q (w 0x21344db864f166e 0x85e06b851b042e 0x280420b81b71a11 0x147c22084ff0cde) (w 0x145c0a685650a36 0x105a16fc69d00ea 0x147c22084018466 0x167c13d864f0a36))) (q (q (w 0x1a7410b82df071e 0x280466142179742 0x147c220890f0416 0x300442681130636) (w 0x35410b84b3095a 0x53c00c819502e6 0x94c2204217801a 0x146c3ce884d00da)) (q (w 0x1d4201861d01ae 0x105a041c62d0106 0x146c28f884d0056 0x85c041838f0b3e) (w 0x2e840b980d5032a 0xae00c814f001a 0x179c03781c10419 0x20e03980770f3a)))))) (q (q (q (q (q (w 0x104206ac7a31889 0x235446e80d50fba 0x9d44eb40d79202 0x35c0b9c20f0b76) (w 0x640a7800d1742 0x2a5434440d78056 0x146c1f88082832b 0x235462288dc8107)) (q (w 0x19dc18f8bc50106 0x20e03b84030b86 0x23742dd80d511a9 0x1fa43d189750106) (w 0x95448086890fd6 0x2e8406b836d04b2 0xac00c814f001a 0x1fac67886868107))) (q (q (w 0x240446a88dd01aa 0x2e8404185fb0c1a 0xac00c814f001a 0x4544878cc28107) (w 0x35618b8315021e 0x23741ee861711f5 0x5cc06bc90111aa 0x100206ac0d5063e)) (q (w 0x21345448bc500ae 0xef20b9c4690c96 0x235446e83dd144e 0x3542cd8c770b86) (w 0xac04180190d3a 0x7060a7800d1742 0x235446e899f1299 0x2a2418981a11442)))) (q (q (q (w 0x7042598639109a 0x93c12a81730b36 0xac5d080d506da 0x53c34e80190106) (w 0xc7c06b4019801a 0x183412b825d062a 0x345d0802b0032 0x158c4324019829e)) (q (w 0x10a015c69d05e2 0x1a742ca875f0f66 0x19142a387cc8107 0x34041804905c2) (w 0x122041c019029e 0x3563bc85b50b2a 0xc6c48785950055 0xaec06a80431162))) (q (q (w 0x20c25c834305ce 0x8c006814f0032 0xfac66b4019801a 0xaea015c4a907f6) (w 0x146c68640839162 0x641b9859303d2 0x21c1c740d5801a 0x3540f4854716ba)) (q (w 0xdcc2c9869d096a 0x21da043c00d0032 0x35646e89011526 0x34043851b14ad) (w 0x1e40158c0081af 0x9c02e858f19ba 0x2eac18a8113021e 0x14e42cf851b1766))))) (q (q (q (q (w 0x6434080d70be2 0x172015c087001a 0x156c5d982770aee 0x1de44854079895e) (w 0x35e35084fb14b6 0x19a4428851b1765 0x151c600807901ae 0x1a8400c802b0a8a)) (q (w 0x228a015c00d010e 0x33243ed407981aa 0x11040be80790b86 0x30042a284a90aca) (w 0x13ec0158389070e 0x21c350851d0032 0x22c418d402b801a 0xee415d890f02fa))) (q (q (w 0xd0c17386f118da 0x13ec52d802b0972 0x3404386a10032 0x3400c8087182e) (w 0x1eca00cc00d0046 0x2b8a011c69d0b2a 0x1a1a015c59905ea 0x17142b385a90f5a)) (q (w 0x81c18d40798bfa 0x82c2f385ba810f 0xf744f0886e81ab 0x53e32e801881af) (w 0xe5a0b9c90f0635 0x119c14441c18e66 0x31e2b380c683d3 0x22da106cd011185)))) (q (q (q (w 0xe04455421799ce 0x22fc46888f910fe 0x95e131884884a7 0x25d44d784e51055) (w 0x28341b542598fba 0x4cc0c14263881e 0x89418d42759772 0xe6a144ccc70696)) (q (w 0x172c48642df82ce 0x5c452a42e1920a 0xebc0f282368627 0x2fc16041e584fe) (w 0xb0602181ee846f 0xdae14081b903e9 0x2ee2182c6590609 0x10921b9c3a50756))) (q (q (w 0xff41e74381808e 0xe9622a854e8737 0x31221dec2ef15a5 0x1ec42243cf83ce) (w 0x3ac1d8407b908e 0x282446d40eb876a 0xfc631a88e087d7 0x24a2200c9e910f9)) (q (w 0x302c49b43238646 0x10461ee88d6881f 0x1ab420bc0cf09d1 0xc401684ea8883) (w 0x18945a5894e8063 0x1fe03f897b0c4e 0x9ae13585c90c4d 0x1b3a231c2250429)))))))) (q (q (q (q (q (q (q (w 0x6640eb44418882 0x134a254c1b10333 0x5b64b0872502da 0x330a257c853015d) (w 0x1b4451844e5995a 0x145e2ed867489d7 0x14e62f387cf0c95 0x238a16bc2d710f9)) (q (w 0x70c2c245458822 0x15662628a128a8f 0x206c2adc73318bd 0x1c74137455f86ee) (w 0x61c11e821d0396 0x2a40568b16830f 0x8760d686c31022 0x1a0c2b1c53114d1))) (q (q (w 0x1a5434145778d26 0x290c274458f86b2 0x120c24685648b37 0x12364ba89de8907) (w 0x2a822cfc3fd1901 0x171a2dac0d302e2 0xe9c0f945c787a2 0x11401a8c991542)) (q (w 0x215447f45c985de 0x101400a80d88c2f 0x1dc12d84690946 0x129c214462583ae) (w 0x18940e8858311be 0x1092073c04501ce 0x218c23484a70b8e 0x7442bf858311be)))) (q (q (q (w 0x29bc1aa8343107e 0x39c1ab89ef1386 0x5f40b882bb0756 0x32ec15e81b503c6) (w 0x29bc32f804505de 0x39e17782bb0756 0x1a94212846d1069 0xe4446f83b7094e)) (q (w 0x160c64085c90b6a 0x13f430b81d10afe 0x78c07388550e4e 0xd0c65d89c3008a) (w 0xbbc15e81b50576 0x109430985c681cf 0x78e1ff84a70b0a 0x20f4069859f0069))) (q (q (w 0x6d465d89c303c6 0x29bc13c8285057a 0xe9c0788be90752 0xaec02280e703e6) (w 0xea4537865f05de 0x11415d80e703e6 0x31f402e403585de 0x109c0bb846518c2)) (q (w 0xbbc02287270852 0x396072803481cf 0x3920f1c50111fd 0x1092072c1e30b22) (w 0x7ca1abc3ff094e 0x1720e8c1d104f2 0x109c2328c610292 0x1c9c1fe80bb0852))))) (q (q (q (q (w 0x34c0ab817100da 0xbbc0228c2501ca 0x2cc06c40d38b22 0x20f41ff80e70723) (w 0x1142c881d101a6 0xd2069c0e505de 0x119c02e40e78722 0x1d45db86570372)) (q (w 0x1c9c05d80d3008a 0x39417780e702e2 0xe4400b8c048723 0x39c03a817117d2) (w 0x39606980e5008a 0x39e0da83591919 0x3942cc80d311fd 0x39622f805c81a7))) (q (q (w 0x2ec1c8c1770e4d 0x11bc29d43a985de 0xf8c233842288bf 0x108c647805c8847) (w 0xea4073803306b2 0x34c07b80b3017e 0x197a211c04505de 0xff41ac80eb0d2a)) (q (w 0x5c41fd801104f2 0x2fc1d480e70066 0x11417780f70166 0x23fa075c0d3077a) (w 0xff407589910056 0x5c41fd801104f2 0xea40738033077a 0xbbc07b80b3017e)))) (q (q (q (w 0xae21180d3008a 0x3e0da81cd001d 0x23dc4718afd1411 0x2fc05089c70067) (w 0x57c02282ef01ee 0x186a073c0d3077a 0x29bc1b983ad18b2 0xbbc02280e70b32)) (q (w 0x1dc06983bd02e2 0x6e413f81b081cf 0x10a4253805d01d7 0xea4022859107fe) (w 0x12c415a40e781ce 0x2edc32b81b900ba 0x3c01c83fd0142 0x2fc01580e702e2))) (q (q (w 0xbbc07b80b30752 0x3e06983bd008a 0x3c015c5990065 0x57c05f80a1138e) (w 0x11417780f7077a 0xdac02e400f81a6 0x2edc21384a308ca 0x445e3402b8056)) (q (w 0x3dc05f859103a2 0xef40b8804505de 0xac00780e701a6 0x2fc0af80e7001e) (w 0x271c1d483bd0142 0x34c177804501ee 0x10941f18036801f 0x11414284b11672)))))) (q (q (q (q (q (w 0x1141b5805d05de 0x12a40f9401185de 0x2a82015c2ef008a 0x34c17780bb02ee) (w 0xde0f1800e8067 0xe601b859101d5 0x13dc27e840f0735 0x3c02280370b22)) (q (w 0x309400785010f12 0xdc17780450b22 0x3ae1f1878881cf 0x3ac07383fd0f11) (w 0x1644612800f0a02 0x17401b82ef008a 0xd2007c0330072 0xdc2c8800f0166))) (q (q (w 0x183c236864c801f 0x326201ac4b106ae 0x3c4059801107fa 0x6c401a88df02e2) (w 0x1740078285171a 0x16440e88c250072 0x1140698033006e 0x73c0df400f85de)) (q (w 0xa141778b8d0362 0x150a008c045001e 0x33a434c86a309ee 0x89411881e50772) (w 0x310400880570466 0x6c40e788df02e2 0x7440078285171a 0x238a008c04505de)))) (q (q (q (w 0x160c21240339412 0x6fc02b80c51886 0x33a40ab84f701e2 0xe8c0f981b111be) (w 0xbbc0e8800f0742 0x9fc0df4035808a 0xca01bc1f303e2 0x170445d87eb0eea)) (q (w 0x442c1857f081e 0x3c4050803514de 0xe24109815702e2 0xbbc0e8803711be) (w 0xee2019c00f008a 0xcc13f81b10462 0x3c01b88df02e2 0xd402282ef03a2))) (q (q (w 0x33a41fe8c708067 0x13f401940358852 0xbbc0e8803509ee 0x79c62e4033808a) (w 0x11fa01bcae7006b 0xd445394039866e 0x104c02440c58d06 0x6b42ea892081a7)) (q (w 0x3ae2f58a7281cf 0x19d207bc5d717a5 0x7043f541b58c32 0x314a0dfc9b306ee) (w 0x19d433c84530242 0x73625e8a868383 0x2d720f1c37d197d 0x79618d831502a6))))) (q (q (q (q (w 0x84e344895b05fd 0x5ca13ccbf91425 0x1a0c4c68cad025e 0x206a1a8c691069e) (w 0x1fac39989af1552 0x21fc46883739366 0xe8e5fd877e8743 0x2c4a191c3250645)) (q (w 0x11ac29f43a99242 0x5660ac80f8875b 0x2cca1f1c08f1051 0x2c643c243fb8122) (w 0x1ba41fd80af0546 0x49c22c86cf0d76 0x19e433a84d30442 0x8864ba8961097e))) (q (q (w 0xfee35084fb14b5 0x212207c48b0851 0x1d442085650266 0x1d40614085976e) (w 0x1de40be86450f9a 0x104e2e886848187 0x1f22211c36d1515 0xcd43a982af0ad2)) (q (w 0x1e8c36886df0666 0x28ac3f5898f038e 0x6b41bb89b3051a 0x1502199c2db04da) (w 0x6640fa44598272 0x2edc3238b390333 0xbd413a807500e6 0x9d627c804514de)))) (q (q (q (w 0x311a17ac699159d 0x142a232c0570416 0x161223fc675145a 0x164c52744a38bf6) (w 0xb3c1468038894f 0x13ec25344a986ee 0x14fe146855e894f 0x150e2c9865d04e9)) (q (w 0x157e0668b6308b5 0x2caa2bfc7c312a1 0x162c49143e787ce 0xa142cb8a848b3f) (w 0x12d42cb84288b6b 0x172603e85508b8f 0x3ac06245d1906e 0x33441888ac81d7))) (q (q (w 0x8343c3873910da 0xf743118b0c8baf 0x23322f5c8c103c2 0x2da40d085eb06a2) (w 0x1bbc06f80a10bae 0x3343d087110eba 0x8343bf87830f0e 0xbac442803d059a)) (q (w 0xb9c460886d1186 0x283c3b98a1686a3 0x257c3a680088baf 0x185e4d785588bd7) (w 0x2f9a30ccc551761 0x135c1f8461b808a 0xfc4280861a87e3 0x17423584670a9e))))))) (q (q (q (q (q (q (w 0x3f418d890f044a 0xae434886930a1a 0xbb415d80bb0142 0x1da43f58775069e) (w 0xfc63f78a490fd2 0xfc61f88a0911b1 0xfae3f5877507d5 0xc5a30cc34f0c31)) (q (w 0x186e08c8549071e 0x53c0e680a107e1 0xd3c17682bb15ce 0x2841f587eb0eea) (w 0xbb415d8ae70d26 0x16e42fd8685069e 0x1cc10a80e3087a 0x89402e86950c36))) (q (q (w 0x2ec30c819b16a6 0x2cc15c8ae7029e 0x8561a782ed0576 0x17410a846f0d05) (w 0x2ec0598619044a 0x2b9c15c82bb029e 0x2e1210ac34f05da 0x17427281370336)) (q (w 0x11bc5c7822914ee 0x2e2a1f5c34f0d06 0x26c41043f180ae 0xfc453c805d12ca) (w 0xd3c341846f0026 0x188e291814e8c37 0x2e121f5c61b07d6 0x66c11283f1004a)))) (q (q (q (w 0x8941ce402589ca 0x188c5c7802514ee 0x961f58215069e 0xe7643b855f11b9) (w 0x1d543fd44e58cba 0xf140b486f510f6 0x142c2a88473020e 0x2b0c2a781170a1a)) (q (w 0x26bc3b48a4909ce 0x1a243f587e90fde 0x1896262877c8c37 0x1432316c87911d2) (w 0x1da45688889098a 0x21ea319c9f90fd2 0x18b431988eb0c4a 0x1dc22485bd0352))) (q (q (w 0x79407e8111071e 0x16c11982250512 0xe5415d8b8505d6 0x6a600a80130172) (w 0x186c439855f11b1 0x9e443a4395839a 0xbf40d481cd072a 0x124c5c2408b8116)) (q (w 0x4c1a7897f0136 0xdb404541a9804a 0x8541a783090352 0x188c01286910d2a) (w 0x1e4a012c3eb0d26 0x1dc1c7408b9306 0x8562998a788353 0x1cdc05f8cef187d))))) (q (q (q (q (w 0xb9c350867084f3 0xe5617789808613 0x91e34282470d11 0xb6016802f17c9) (w 0x2e0415581271169 0x2542017c1a70006 0x171a155c68912b6 0x4921f5c4fd008a)) (q (w 0x21da092ca7f048e 0x124e45b88c91196 0x1fac4d784e50419 0x24c41d9420d8fea) (w 0x183c1f344e58d36 0x6640f9455f8c22 0x6662ca84f90086 0x16f65d983890769))) (q (q (w 0x171e2f284b30c91 0x1794326845d0b71 0x29a444a445d8c12 0x1bc1f3461180b2) (w 0x318463d406f80e2 0x26e2038c2e3105e 0x1b4037461b8fd6 0x1be2fe890880db)) (q (w 0x172312c46f00e1 0xae405b823308de 0x189463740b79386 0x2dc1ac82e30576) (w 0x2e5205bc35905c6 0x25ca316c2e306b2 0xd6434c898d0266 0x18b430880e28c67)))) (q (q (q (w 0xf9a05bc0b70c66 0x30ec12a86118712 0x184c30a83e684ab 0x18ce1c483148c5b) (w 0x98e145807304c5 0xa2e33a899916c9 0x6446e8a1511cd 0x18e65d983168c6b)) (q (w 0xc5c1a2812f00b9 0x19162928018868b 0x29745078aaf10ed 0x1fac3f787751492) (w 0x239c45188fd0d12 0x4cc1dc828511e2 0x319432e853b06da 0xd2425d869508de))) (q (q (w 0x6ac0128a9f05e2 0xe343414647829e 0x2d8458f882c871b 0xa3416781bf12ae) (w 0x154422788a306ee 0x142c42b8ac30a9e 0x1da452486c71052 0x1fbc3f887750da2)) (q (w 0x239c4d987eb0fd2 0x73417e865d1192 0x53c0d580250c8e 0x2eda0d5cad7153a) (w 0x54c1c741bf83d2 0x23520f4c31b062a 0xd4a227c8fd0bae 0x11ac27146478a6a)))))) (q (q (q (q (q (w 0x16ec24385be8caf 0x197e18d838a890f 0x19a645b85c319bd 0x205c33482e711fd) (w 0xdb432f83890772 0x54c318862f0bf6 0x26c44814153829a 0x16cc0a9462f852a)) (q (w 0x183430583e703ce 0x178c30489010c12 0x1ac41ea892882a7 0x6a603a81a887ab) (w 0x72a2d9c0cd0555 0x200c33a465f8ad6 0x182c30683e68cd3 0x141617385048cdf))) (q (q (w 0xecc1dc824f050d 0x1a961768c62849f 0xaea361c8ef0d05 0xd644c6863b0f8a) (w 0x50e05d81428dd3 0x284a375cb7913f1 0x1c4606682d91446 0x15de10a81e70aed)) (q (w 0x14161ac850514f1 0xd841c6471d8d2a 0xe3622f868286c3 0xd1222fc5fd14f9) (w 0xee21a2c46f03ce 0x1862237c17d0d46 0x2da418d809b0256 0x934325409b869e)))) (q (q (q (w 0x148c006412b84b6 0x206c44c400d8cba 0x85c2a182ad10d2 0x1a3c3f586d10e66) (w 0x19c427182cd0142 0x27b4006853b09ea 0x17ec3fb81e30cba 0x258a006c6910c96)) (q (w 0x4ac0eb861d002e 0x75e01182c08257 0x93666986d1042d 0x147425a812b03ae) (w 0x192c56485fb001a 0x8c411681e30ca6 0x29a44988353044e 0x1a0c09c831f00ba))) (q (q (w 0xd8a006c65d0d22 0x75e09c82510356 0x2c041be816d183d 0x20cc44688b705a2) (w 0x197445188dd10b6 0x75c25d82850fee 0x19242fd81cd063e 0x2014411416d8d22)) (q (w 0x13a40678a170a16 0x237445b88e705fe 0x1dd44d78769101e 0x197434787eb0fd2) (w 0x17ec29a8527039a 0x5b42c7802503c6 0x149c29a84670c92 0x3402d81290a62))))) (q (q (q (q (w 0x14ea006c6910d06 0x11ac2898019096a 0x2e24064841e8253 0x1fac17b81830e66) (w 0x187434781ef00e6 0x27b42df82cd0832 0x13841e5812b0ce2 0x4a429184df0a5a)) (q (w 0x194c3258ac90bf6 0x8c411687f703c6 0x1744988353044e 0x1974006800708d6) (w 0x1e34886830272 0x1fdc3648723042d 0x3cc06c81571756 0x2372006ca2105ee))) (q (q (w 0x95418d87f71982 0x1cbc10640d9876a 0xfc406c800d0356 0x106400a80170ce2) (w 0x9c401484150956 0x4cc09781e707a2 0x272c32e8a21026e 0xbac15d400d839a)) (q (w 0x1b843808cda8053 0x6ac53780290fee 0x336c25087f481b3 0x1b7c37087eb0e02) (w 0x1f52079ca210fee 0x19740b741298cba 0x1fac0b786de8257 0xe2432e8a210252)))) (q (q (q (w 0x3cc18b854907ce 0x109a079c1cd0cba 0x5c023866b080a 0x3cc1f886a50576) (w 0x79c34884ab01b2 0x28844c68137025e 0x7342f189cb0cba 0x1c2f78a77123e)) (q (w 0xaec1ce835081b3 0x18d443b40f38d4a 0x4a20b7c65d02db 0x2eac094c7f715d6) (w 0x5bc17981838352 0x197445181cd1442 0x5bc1dc818282df 0x5be0e6865d1442))) (q (q (w 0x3406c84b701e6 0x4bc0f385ed0d22 0x19744c681370266 0x29dc48f85e31396) (w 0x4a2006c0070bde 0x187412e8549076a 0x73432e8a2102de 0x4cc09781e70bda)) (q (w 0x29dc48f85e3131a 0x3432880070bde 0xfbc53a40d98d22 0x3cc00b80470cd6) (w 0xfc435282bb0052 0x17b432e800d01b2 0x4dc2f78a7703ce 0x21ba006c007131a))))))))) (q (q (q (q (q (q (q (q (w 0x259c43988791532 0x159c09a40d9835a 0x36606c888f10ce 0x229444f8a991135) (w 0x24f42ba888701b2 0x235206cca210dae 0x2884660813587ba 0x60e1f9854682df)) (q (w 0x278466083dd1405 0x228c46e86e112da 0x23720ebca21039a 0x2042ba807b0732) (w 0x1cc449e896d005a 0x1b5c37088a30e1a 0x75c33882cd0f0a 0xb651081cd0256))) (q (q (w 0x5fc03b8bb701e5 0xaec5d482e70cd6 0x170c348865d005a 0x18fc4c6813703ce) (w 0x17bc48f8a77001a 0x4a2016c0070bc6 0x73432e80291442 0x79c01682850356)) (q (w 0x29dc48f85e31396 0x1c4c681370bde 0x27c0364007801a 0xa63bf8558801b) (w 0xb63488647139d 0x1c2c385230031 0x16542c3898880f7 0x11343614081800e)))) (q (q (q (w 0x2bc41e385c3043a 0x2324446828d100e 0x161c2ca86911146 0x1c4c583dd00f6) (w 0x24f4396803110b6 0x1dc43bb877b135a 0x7342c383dd1422 0x2040038ba100f6)) (q (w 0x1c2c9858711aa 0xc6003858711ba 0xb6018802d0101 0x258446e813509a5) (w 0x1c2c985870e62 0xb3417980d88063 0x170c2f1863b137e 0x164c2c385950976))) (q (q (w 0x2372040c07b000e 0x3662f1809f82de 0xe9c0b8866f195d 0x28456082f301e2) (w 0x161c1638b010192 0x1c2c985950092 0x3ce17a831f051a 0xdf407982d11119)) (q (w 0x27c361846711ba 0x3640188691116e 0x1ec146802d0102 0x1c2ca85870b26) (w 0x22344f188dc8063 0x288436b893d11aa 0x164c2ca80310ff2 0x1c2c3828d005a))))) (q (q (q (q (w 0x239a018c02d12de 0x161c03d8081898a 0x12fc46e409f800e 0x1ba434140d991ce) (w 0x22da079c2e706b2 0x285c3b8895f0e96 0x9400385871192 0x1c2c388e7005a)) (q (w 0x161c46a402d80f6 0xb60038593005a 0x3ca03dc5311261 0xb6003802d0d22) (w 0x161c04f80311145 0xb60168031800e 0x1a440188c5711b9 0x1e01680070b0e))) (q (q (w 0xb643b86af1145 0x21ba018c10b0639 0x1f7204fc873127e 0xb6c48c833701ce) (w 0x4a6594857a81e7 0x4d632e86231201 0x53a0b7c2cf1191 0x188c60e41d78a32)) (q (w 0x1efc47e41ef8cba 0x8363ed844b11aa 0x2fc65b841b0579 0x1dc044421785d6) (w 0x1a7c14284f50332 0x2262ca82f110ca 0x1b6a10ec0bf161d 0x201a118cc5f066e)))) (q (q (q (w 0x91c2e4425592d2 0x261c3ca8a5f14fe 0x1dc44b0877512be 0xaf60d6823084e3) (w 0x191c160c53714f1 0xb5414682bc859f 0xb6e2ad8b92857b 0x1b8c3788c6d0771)) (q (w 0x1c745cb42f78686 0xd4602480fa866f 0x5f43e681590185 0x202448440c385e6) (w 0xd6405b868282b3 0x2e4112861886c7 0xe6609b8a770a46 0x462016c02d11b9))) (q (q (w 0x5408c40138026 0x45608a806c802b 0x1b2059c0b300d9 0x44403640b5816a) (w 0x436086806c8223 0x2072036c0b900d9 0xa545a240b98c12 0xcde00383368233)) (q (w 0x202a13ac4a104e9 0xf521cecbf50a06 0x10742ba8573034e 0xf1e38581ca874f) (w 0x8864b0822116c9 0x1a1a0a0c14102d5 0x272a0b5c60106f2 0x165c32985e30bde)))))) (q (q (q (q (q (w 0x10e21e5c285096a 0x142c1f1810700ce 0x29fa033c4bf0a1a 0x12406143d592be) (w 0xfc627988650942 0x2fc201ac0350581 0x2ffc06f42c189f2 0x29606580a509b2)) (q (w 0xe52065c65d116d 0x11f21cac17d0d46 0xa145da864d0d46 0x32c45e44058b16) (w 0x3dc0d7857a882b 0x115c4f340f78d9e 0x192220cc54f0aa2 0x193220dc5890956))) (q (q (w 0x119c25b44bb8abe 0xf9c13e864a89b3 0x1a8c2af8b770abe 0x46451489b889bf) (w 0x144e2e588fa8a07 0x53e0a781d70111 0x75e1c48113062d 0x144c339865d05c1)) (q (w 0xa1425a8c328a27 0x16541a845318d46 0xdec3da43518582 0x876174821c86f7) (w 0x150e34e84f30ce1 0x1f743f58a7f0661 0x161e51f86848a8f 0x20222c7c17507cd)))) (q (q (q (w 0x3cc44645c98046 0x17b61ee87e681e7 0x18664648cf10579 0x272225c65d0895) (w 0x3844a8409d8142 0x3743ee867481c3 0x3762a785510c42 0x18863b889ad12a1)) (q (w 0x194a1d1c3a305fd 0x12d434e86d504f6 0x11c32e80848c6b 0x12d434e859309f6) (w 0x1dc2458c74810b 0x88c2df463b9466 0x11244bb861d0c62 0x152a224cc750906))) (q (q (w 0x1594224807700e6 0x129c0778519187e 0x12d41f283e90c76 0x197404284fb0ce2) (w 0x29d21f4c69d0b26 0x12d41f484e301da 0x13ec2c9869d0ce2 0x78c12640ed810a)) (q (w 0x18d42f28baa83c7 0x31d42fd861d03c6 0x152c039815b02aa 0x3b439b865d0032) (w 0x29d407785650912 0x13ec2c98671010a 0x3be221869d096a 0x2b1463a85fb03c5))))) (q (q (q (q (w 0x9ea0aac54b00e6 0x121403b8acb0352 0xfbc53d8155002e 0x5e42b2805704a2) (w 0x197400c84590a82 0x21439b84b5000e 0x3b427d85930d3a 0x11b4128408581de)) (q (w 0x12d4077808500b6 0x2eda042c5930d3a 0x18a2076c4fb0cba 0x14645cc40ef8b0e) (w 0xc6c319817d1162 0xd0c17b890f061e 0x2b9a0aac2e70972 0x6462780bf134e))) (q (q (w 0x1a5419b415b85da 0x197460e417985ce 0x272126c17903c7 0x1fac5048cd90d66) (w 0x284c3bf89af12c2 0x1fac0648780813b 0xd0c1d58cd901ea 0x19c415a80a1061e)) (q (w 0x73404e88770a02 0x93432e801911ba 0x1fa204ec2e702f2 0xd841c641799666) (w 0x9361ac86950e3a 0x2742c68019183a 0x136c047841c84a3 0xf5c21c427b94c6)))) (q (q (q (w 0x244c3b0827b08a2 0x1a2412385ff028a 0x257c3ee87750d0a 0x14342ea86750fae) (w 0x19a43eb874d04f7 0x203c42d88330cea 0x3662ea80d911ce 0x168448088090032)) (q (w 0x6412688dd04a2 0x26e204ec09d0b1a 0x32c404890103f2 0x1a8432e833702aa) (w 0x240204ec2e7013a 0x36646e85fd01b2 0x1fa44ba89a11201 0x202406c868502ab))) (q (q (w 0x142a06cc65d0032 0xefc21c41f9900a 0x111c1cd87c6849b 0xbde24b854e84a3) (w 0x165410b804306d5 0xac03b81be866f 0xbfa0dfc599008a 0x31da1d5c50b100a)) (q (w 0x5f423783b703ce 0x209a1dbc27d0d46 0xf0456f43bf8d36 0x11262c58bb487d3) (w 0x2452228c2d31495 0x2b2222cc83b102a 0x122241c46f03ce 0x3c607880f509fa))))))) (q (q (q (q (q (q (w 0x275c02e82810365 0x85c29280b506ca 0xeb207ac865000e 0x17209cc4e30272) (w 0xb94237421784fe 0x8fe11f826e86cb 0x29ca1d6c65d10bd 0xd646834485844e)) (q (w 0x1441d68af88913 0x1840278063009a 0x6e461f404d80be 0xd14062404f97ee) (w 0x43402e40518d36 0xd241a2868280bf 0xa141778b3880c3 0x5d425683e680c7))) (q (q (w 0x31635183b50ca2 0x9e013859d0b75 0x3132086c58104c5 0x73e0f981f5039e) (w 0x1882131c7670871 0x2ed21d6c859019e 0x1c47f44fb8b2e 0x16e423089308a03)) (q (w 0x1a6434186090bc6 0x7a2230c5010bc6 0x10f402e450180e6 0x84410581110216) (w 0xa6614b82988217 0x159221ec65d1065 0x10f441d454b928a 0x25441618688887b)))) (q (q (q (w 0xee4117824e8acb 0x1d344fc827a849f 0x19a433a87d712be 0x13421e84bf0baa) (w 0x160605089c284f7 0xc0c18581210129 0x91c52f85d08b0f 0xa5445e458d887a)) (q (w 0x174626287108b3b 0x18ca1c0c4fd0701 0x1864480461d8686 0x6230cc8a3111a) (w 0x128404246218a32 0x13d40cc40858046 0x219417882850c1a 0xc433740898112))) (q (q (w 0x16fc2e089d702a6 0x292450788fc8063 0x28e43ea41538fde 0x14840a989b90196) (w 0x23c446a865d0032 0x1974478820d0cba 0x2f5447d420d8c46 0x23243d1897505ce)) (q (w 0x47460c87eb0fd2 0x18c632e85131372 0x12e444681ad1145 0x23243d185750342) (w 0x32c33a8a670fba 0x19742898a210c62 0x66402189bc8c63 0x53c17882850582))))) (q (q (q (q (w 0x18c4101859510ca 0x144c32e820d0032 0x53e311865d1202 0x88c32786610c99) (w 0x179c3cc85bb08fa 0x83432e8019189e 0x313c00c4199829e 0xae408e42c18cba)) (q (w 0x194c140822b045a 0x8b633186670cd6 0x67c0ea82eb066d 0x197400c806d036e) (w 0x3d44838252833f 0x138c0cf811d0112 0x246c3f48975045a 0x197400c80cb06fa))) (q (q (w 0x179c30685fb0c46 0x182c160805b096e 0x16dc2388447041a 0x240207ac14f0332) (w 0xc6c1b6831f17b6 0x16dc07a8113063a 0x19bc2fd86230cba 0x3d6106814f0332)) (q (w 0x1654329866503d9 0xf343ce806c833f 0x12408e80fb057e 0x6741138223033e) (w 0x16fc60980cb0bea 0x179c25b80f5158e 0x182c20182c100b6 0x64106814f0332)))) (q (q (q (w 0xb9c5aa406d8cba 0x3ee289820281eb 0x19420a7c65d026a 0x9dc1f384ab081e) (w 0x32c5d981d70302 0x1a7c4328047023a 0x15c02d814f0506 0x197400c84f5189e)) (q (w 0x60603681ef0b26 0x7bc0c084a101f5 0x3ee32e806d026a 0x7bc07d80f5029d) (w 0x197400c806d09ea 0x17ec487812c81eb 0x3364342836d0972 0x45207dc65d0d12))) (q (q (w 0xc6c11981b704a2 0xc3c4878c4f09c2 0xb9c5aa83430972 0x4b632e801909ea) (w 0x1ccc08c82d91119 0x32c32e80fb0fd6 0x56c43b80f5025a 0x1484038865d00da)) (q (w 0x2cfa07dc65d0032 0xf9c3998ced0fd6 0x251c1b683870f5e 0x11440658bb303ae) (w 0x9fc0df8877019a 0x3d404487f3189e 0x6403684f50a42 0x2402044c0fb0cba)))))) (q (q (q (q (q (w 0x2b1c2fd85c30c82 0x11141b68c4f19da 0x75c4a3838707ce 0x22408e80cb1766) (w 0x6429080fb0c46 0xe82044c0f50cba 0xdb400680b517b6 0xc7c0de871f19ea)) (q (w 0x144428a81d502a2 0x24942fd866f03ca 0x275c06a80310aae 0x32c10586450112) (w 0x313c07a8523023a 0x2022006c65d0032 0x240446488a301e6 0x197400c8523001a))) (q (q (w 0xdcc43b400d8112 0x2d6464865d0063 0x224006859904ea 0x6632e801900da) (w 0x1aa44648a6f0061 0x22432e806d0032 0x2322006c623001a 0x224006815b0062)) (q (w 0x3632e86210cba 0x6621e804d03f5 0xc6026843d0661 0x24a2036c04d0d9d) (w 0x1343694089809a 0x156026805481e7 0x1aa07ac04d0d75 0x1af2035c43d009a)))) (q (q (q (w 0x1b6207dc43d009a 0x1b7208ec04d087a 0x244a096c43d009a 0x1ab209ac43d009a) (w 0x10f435a414f887a 0x13421e8aec82a3 0x60621e86b082b7 0x120ccc43d0d6d)) (q (w 0x10f435c4005887a 0x6f621e82dc833f 0x1f20c6c43d0319 0x134592407d887a) (w 0x10f420e41bf887a 0x75e21e8afa83ab 0x7e21e804d003d 0x11e20f2c43d0999))) (q (q (w 0x314a0f6c43d009a 0x10f407f41ef809a 0x13458840ff809a 0x10f458c41fb887a) (w 0x10f40268ad88407 0x88e0268340841b 0x89e21e804d129d 0x2712116c43d1095)) (q (w 0x1341974251887a 0x1fe21e807e84a7 0x9d621e804d0881 0x9de026843d0665) (w 0x2bda0e0c04d0381 0x104a140c43d009a 0x492160c43d009a 0x1340174125887a))))) (q (q (q (q (w 0xb760268322805f 0x88621e804d0441 0xe9a138c43d04e1 0x151a178c04d087a) (w 0x106218ec43d009a 0x3da191c43d009a 0x13457440f7809a 0x1360268458865f)) (q (w 0x1e6214cc43d0531 0x131461f8669085a 0xcce2fd8a3a8663 0x23f447385d50662) (w 0x34296865d1202 0x21dc066857e8663 0x14b40f1433791ce 0x123c0f441e38662))) (q (q (w 0x197447343318416 0x3b21d0c00d0683 0x12d42538a850916 0x19bc18040ed8b26) (w 0x1e142de84e31442 0x1dfc065815f0142 0x254438880e10dda 0x3b40d688d5007a)) (q (w 0x21941418047111a 0x131406682d31192 0x4ac45188770a7e 0x1a74279865d11ce) (w 0x14ac61f81e3001a 0x13142ae40e18a5e 0x8c1f8861881db 0x78c003865d01c2)))) (q (q (q (w 0x1654175854281c3 0xc062958c6085d7 0xf41d3c80d12a1 0x164c18788d50142) (w 0x239c27983090602 0x21dc16c80cd001a 0xbac446869d04f2 0xbae32e81e301c2)) (q (w 0x3341758cf10555 0x38413c88e710ee 0x78c34e800d0cba 0x232413b888c81c3) (w 0x78e0e6880f11ba 0x284213cc11d00d9 0x1fac3ba88dd07ba 0x197446a8cf10d12))) (q (q (w 0x16cc47342eb81c2 0x1a22180c00d0cba 0x55632e880902aa 0x2b44451857711f5) (w 0x1a4c537888d03c6 0x21dc042880902aa 0x19744648cf10602 0x216175800d01c2)) (q (w 0x3620aac14f00d9 0x30a06cc2e716fa 0x38454e40c389fe 0x336c4d085c883c7) (w 0x1dc43ba89ad0fba 0x235448083dd1422 0x36400681cd0cba 0xbae0f180e1010a)))))))) (q (q (q (q (q (q (w 0x143428589b90381 0x7063c687dd0fd6 0x2402061c0c30109 0x32a180c8e70382) (w 0x2d9438880a10f7a 0x2584473888d10ee 0x1240618cdb0efe 0x197406c81e305d6)) (q (w 0x21400680e1039a 0x110c13d88088187 0xf4441c80d30092 0x7345b284d30142) (w 0x240446e88e7101e 0x34e0ec877905e6 0xabc20381a315c9 0x1e9407c80a10092))) (q (q (w 0x254455a850b0192 0x1dec4d6874d0e5a 0x7341d680d30ee2 0x5f417984ff101e) (w 0x239c46e8a1510ee 0x2022024c2d103b2 0x296c01188d517de 0x21dc27f8049111a)) (q (w 0x240409588a3142a 0x38432e88e711ba 0x30c00680850d42 0x5f45ec824e8047) (w 0x136a024c6a105e6 0x12404f80d70156 0xa34370896d11ba 0x8cc11784891146)))) (q (q (q (w 0x29cc1ad86830b86 0x1a8400680e1039a 0x8c3fc8a21000e 0x4aa024c65d010a) (w 0x21402483fb013a 0x126011800701c2 0xdb41be80510195 0x1246108023010a)) (q (w 0x1c3fc844b1442 0x3840e680850046 0x84a011c00d0cba 0x239c067815303f2) (w 0xb444ae82c711e2 0x1da43f587330da2 0x113a024c88d0fd2 0x23c4473802d14de))) (q (q (w 0x1fac3ba88a30092 0x19745108505099e 0x1a54003800d0046 0x288462d88dc805b) (w 0x3084347802d0cba 0xdf403080ca8093 0xb4028c69506da 0x316c32e88dd19b2)) (q (w 0x1c02880490896 0x5b2016c0cb1046 0xa1c09983b905e6 0x11941c3838d1146) (w 0x6ac1a480250d02 0x17ec2258c5b005a 0x8c006865d0092 0x2040288695000e))))) (q (q (q (q (w 0xb7a016c00d0cba 0x66437b4049866a 0x143428581070792 0x2c4156832111ce) (w 0x33c46486e50092 0xb14163819101a2 0x5bc3d784cf0ed2 0xe5c067820280a3)) (q (w 0x3432e80511192 0x26ac36f87330da2 0x1b1c3f488f10fe6 0x1f543f580810fe2) (w 0x33c400680230cba 0xda028c02d0cba 0x124c1768aef0cfe 0x1fac3998051004a))) (q (q (w 0xde016865d0faa 0x116c0678a0f0755 0x203c47888e711ba 0x1fa43b487eb135e) (w 0x19743ea87ef1492 0x8c0068809039a 0xdc0e686df000e 0x197401687d50fd6)) (q (w 0x940954007801a 0x1e00382950196 0x964ba876908fd 0xd443f4822111b9) (w 0x203c19b868501b6 0x25d4012866c805b 0x17ec32e80071202 0x33640af8422806f)))) (q (q (q (w 0x1e543f485510d12 0x1974480802d006e 0xb9c262800d000e 0x8c32e88f10d3e) (w 0x144c14588dc805b 0x21c40128028806f 0x2d5427a84a1098a 0x16ea012c02d05ce)) (q (w 0x170c27d8029921e 0x28401b80250516 0x1a7c32e830f0572 0xb41738b5509ea) (w 0x10bc06540258bf6 0x9418f83430cf2 0xde1a18008804b 0x26bc0a587690fd6))) (q (q (w 0x3342ac82ab0efe 0xb425084c510fe 0x88454b4051800e 0x15fc3f489ab019a) (w 0x13d402880250d0a 0xb9c01684a116aa 0x11dc02a8262804b 0x17742ed8121078a)) (q (w 0x19d433c850d0a16 0xb63b48975148e 0x27ec05f865706d1 0x1c173865d10ee) (w 0xc3c1a1895280a3 0x135c17f80a1005a 0xc0446e8271135e 0xe4c404880f11e2)))))) (q (q (q (q (w 0x940068901098a 0x197401180070fe6 0x25844cb81c0804b 0x94509877f135e) (w 0x197448084c50726 0xdc66c4025800e 0x1dfc4d787690fd6 0x13e443b402d8cba)) (q (w 0x94016855900a2 0xd0432e84c50fe6 0x2a44024025801a 0x203c3348c111796) (w 0x20242ea88dd056a 0xe84262828d0cba 0xb62038007004a 0x1e543f485590b19))) (q (q (w 0x1e1436f83850efe 0x5b201bc4c5177a 0x9432e802d0942 0x146123812c805b) (w 0x285a030c7970b19 0x237446a8a1504e2 0x8c32e802d11e2 0x941d084c50726)) (q (w 0xabc19f80b0805b 0x1b9c0a8818b118e 0x184161812d0da2 0x33c1468689048e) (w 0x224424c8b088103 0x1fbc4ba8a491572 0x25443a180810fd2 0xdc262816116b2)))) (q (q (q (w 0x22440924037851a 0x25d43cb87eb0cf2 0xde01b877f135e 0x10b42dc87991a1d) (w 0x28ec33482b70bf6 0x235425088090baa 0xe4c0038877006e 0xb42678025098a)) (q (w 0x197447883a1101e 0x2d5c509402d8046 0x131458e80cb005a 0x1c45980250742) (w 0x2bbc05f8138804b 0xde09d8106805b 0x206012865d0169 0x1974067845b11b9))) (q (q (w 0x1352042c7eb135e 0x1b9c07a80af0042 0x21408386f50dee 0xc5c2a4838f0276) (w 0x143428580fd08a6 0x1fac3ba808101b6 0xc7c06581cd0ed2 0x343f489750cf2)) (w 0x85804a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1842008533760098308),(3,2072825),(4,14094870821151810740306),(5,1711436585461260333),(6,2040027),(7,905329640121639065),(8,596757225156414555084433989785),(9,981874339568910491),(10,981891931754954907),(12,104576031409769847483359236),(13,145140366901257),(15,2804202359321729925138),(17,2040033),(18,2040001),(19,1071985916011389090),(20,1071986469458215077),(21,574473698879504697858763071641),(22,623997043697225917717481431193),(23,51176981748309780735544665969199874052),(24,114852565049366585052217348),(25,38552297629426327288967101697735540889),(26,1153060608600088757),(27,10404679761800655495186),(28,37781330218940710731005972),(31,145138219417609),(32,12396644407632502292552),(33,13423018121),(35,11275534473),(36,96717644530288698027581469),(37,131954281685163),(38,74956278805445373977673746),(39,1013427026294808729),(40,217728938524702),(42,1842014031989407748),(46,13691617436),(47,7527145383217088184475),(48,126951304935011661472055320),(49,8892235973167320187033),(51,471005632193306940237365983933411050618901),(53,222656339492894),(54,1747438439814627332),(55,136355548881003),(56,959378883769442473),(60,62129588224062),(61,139103321989309),(62,23576414872910430543773720),(63,61151384105179070044934180042745036828),(64,2039960),(65,7822266265150013268120),(66,63641841143118516291869587119530147868),(67,846779545894019226),(68,1769956437951479812),(69,2891838),(73,10182981076687983411221),(74,1270064574820999191),(76,106663500767381),(77,9335034388832285180068),(82,25692699239114520993619976),(89,873797844385079445),(91,1139541010806120617),(92,1085496718316355740),(98,4888650044064751854962995279298734),(99,4169459615447751761993),(106,1085498367852109997),(110,106390084321073582060511257),(113,139104127639708),(114,61662338058802992224895112),(115,127244054709397895025958953),(116,1531327239748493397),(117,1153060608600187067),(118,53882177200181),(119,62129789599792),(120,68008866511834724789567636),(121,1783467236833591300),(122,1805985234970443780),(123,960749069052707266935260413956),(125,224855362748446),(127,980472087971674499862600310788),(132,14351972229807048187922),(133,8670884048183659585691),(134,39881687943916750231799607849148293256),(136,873801142920011931),(138,986394983572717723),(139,193520556580895),(140,170428262187033),(142,213860246470686),(148,563009331613106212),(150,217708537167902),(154,215509513912350),(158,239462111712264469002336358348481760792121526676840466),(159,10625756950164750401559),(160,14094609544193367048216),(161,7969822201690302128264),(163,210029672808479),(164,58337681405931763935813792),(167,1751936541212688388),(168,1787965338231652356),(170,22972025741072761161400324),(172,1966192),(173,8518876980208196590953742249377796),(176,22951829571),(178,1071985916682657955),(181,210014304739375),(185,846779545558491290),(188,1724947382464561202),(191,864788446912544936),(192,1769950939722170372),(193,1071984270165729319),(194,1008911880453062808),(195,288257316871266341),(198,279803768318201326599764410372),(202,68726725001276),(203,128451984121095870547787811),(204,1805979736741134340),(206,15436439719),(207,1823994135250616324),(212,13893107903),(216,70125113998057619821199513),(217,71335294173751263377039523),(218,563012083076833353),(221,94569275629730),(222,945901050953964750969747243012),(223,7748752007701850247605114441531396),(224,126941823155427141094899716),(226,27985420401),(229,1324083581899038754),(231,574474000668197213549538648200),(232,70126220802706440843501704),(233,95668787273890),(234,216060678782980),(235,1751946989861617668),(239,594281344819634415148780257416),(242,1787979085415464964),(243,1941693),(244,864794495098929322),(245,55617229322867031479206024),(246,15237515066322578980894),(247,269893900516243570783747801092),(253,213862461562910),(256,1400663469476839432),(257,213861655527428),(262,225328059175747842285173432324),(265,5704826942),(266,1153060608600187068),(267,918840438735315100),(269,186923084324932),(270,4543794605697329718690700487499912),(272,15385147557460670873604),(273,188186231035255650212670308356),(275,279798025736176287515788148740),(278,419241834279351912785503228032953826295812),(280,37781330218940710731005988),(283,7859159753297432445081),(287,115463631902535847145472040),(289,11806208974138999431207),(290,4611956265194912890900),(291,3129391),(292,128452426897000134244384806),(294,12175328513094859710533),(296,213860581916676),(297,14316384837784073363460),(298,1535786851125076009),(299,563003284097818649),(300,209460723499033),(303,71939609532131683140452521),(306,1468227909583437895),(309,13577312605488443564077),(311,11215908654132681343016),(312,12581242461555152912408),(313,11216124835161333661736),(314,846775772654704568899878486020),(315,34155290719936711938613252),(316,23576857594774246886965252),(320,25692219515670119061798916),(324,7527113854721228750996),(332,218257487716356),(341,6107414550),(345,11806425149669892284448),(350,562985691710398505),(352,15386304982564905435157),(359,1153060608600088763),(363,136349642924089),(365,35738289086502),(366,14499483151245609754628),(368,138555110015085),(376,973128469260990032959909281796),(378,1139543212648046780),(379,193521630584911),(380,74961259993876903796998308),(381,1585320399510954045),(383,22951927878),(386,11584929111147557642266),(387,32989308600346),(393,58337681405927365620785305),(396,7527140881267734954138),(398,15495828032899521093636),(401,871542734464511878981797380100),(406,23958560836),(407,188186230407953749620159610884),(408,8707921654269074694317),(409,16040042604),(418,130305081458875),(425,139101912670395),(427,70126220865768382243831944),(431,139104395993269),(432,9445872508402115453085),(433,1153060605781254313),(434,72846082535912671397937305),(435,14228742341),(437,72846340749793457857699976),(441,532505),(442,170428664815647),(445,14094753659933010886687),(447,210014304690223),(448,574472188312593557670917079208),(453,12886466746),(456,534850852614991881575043637396),(458,8892344059559786389657),(459,1396151622773940246),(460,9335011870834148286613),(461,1040442578087477443),(462,4612172441275964235818),(465,5704826948),(466,193520556679237),(467,3357559636739643047944),(468,4612172440176251281444),(469,7018560503774620892528320293519364),(470,50033483751443),(475,72846082603469414788882585),(478,65289410719595254227607702),(479,1139539913442238657),(481,187473309876274),(483,1819479540909793314),(485,77380587593328782959190185),(487,130304276013204),(490,3383327),(492,13135613073079688339529),(496,11953868503918762827842),(497,1558295504553680915),(499,13825851550),(500,229252805451826),(501,8892344063958369771673),(502,932356736383549611),(503,116561924366530),(508,1468216364308684866),(512,1116976277048934459),(514,596759038729724008855957414057),(518,6815701749346197538292087801585689),(520,136352864313413),(522,1523770),(523,22951903251),(525,77380144857966264375173321),(527,11437846119086717026326),(548,77380144857966264375058601),(549,136905305702511),(552,32439149994006),(557,22951927830),(558,8892389116999288594608),(559,508966138702069819),(560,139104396075201),(561,1053937981793280162),(562,1139541563380555949),(564,9445818464106941358256),(567,72846082535912671599263897),(570,25636249679),(573,188023938105423),(574,123159329726664),(576,11584848046354197815322),(577,5192893615759762686655897225527449),(578,139103321956523),(579,129758144356522),(582,27985420395),(588,193520556679241),(593,1044962120431878255),(594,1062978720179380399),(596,68723839246356),(599,10441091348295003054098),(605,72846488539946319787458718),(616,1603328202158407701),(620,123159329751240),(623,72846488539946320928448670),(626,76472860044298904206246048),(629,1896051181277847588),(637,77380144857966262361792681),(640,864794495098896543),(641,3959881753),(649,15704498285),(651,208915598811213),(664,8892393616748611903657),(668,9445818464107142906029),(670,68726657818669),(674,136353670561861),(676,103366643802266),(677,5192853996842175023676933530714271),(681,8389140540),(684,22951976985),(685,2547774),(686,53881573220405),(687,132507192058014),(688,4612068861783069597721),(689,139103321956533),(690,210029672882233),(694,1896074272699867186),(695,1878060973702135858),(702,918840439003775129),(704,1139516820946329621),(707,777511577262194832877031866391),(711,1013423178809458849),(717,23690100758),(718,16644522035),(719,8892389116447317893286),(728,71637525696214962529476771),(729,6107414553),(730,8892402623947866644649),(739,77380144857965714686615757),(744,50031738822681),(745,3416427),(747,508960090314416201),(757,1860090012747128914),(758,1603340848153141321),(760,138554573168874),(761,1085498367852257482),(776,927847638929727662),(779,28253577241),(781,3440699),(782,869297544567799967),(786,1067470222628659369),(790,131407411994782),(791,3615931167705336840230),(793,869298094726267039),(795,1116998272784769085),(796,918840439607877786),(800,68726859595838),(801,1720568578212110397),(813,237501088940082),(815,1324112719359836199),(820,563009333156790346),(823,132507192090782),(837,210014103412795),(863,27985420396),(864,72846082585455016682102953),(866,3136198723250170396697),(867,3547457),(868,227055728476210),(872,3449141),(875,233103042428978),(879,231453774987314),(880,235302065684530),(885,62129588314134),(887,3547417),(889,3219739),(892,3350811),(895,25502392397),(896,3514711),(897,72846562344937564031951017),(898,3186983),(900,3252519),(903,3449129),(904,45083936497689),(905,25636511791),(906,210014305083454),(907,3514715),(916,267415602438437107638873694244),(917,77380144848956864553558189),(918,3547445),(921,3449143),(924,3547447),(925,11400367093718708535338),(926,3416379),(928,3547451),(929,22951903263),(931,27918213227),(933,25636118587),(934,3383643),(935,3219781),(938,3252551),(941,3449161),(942,3481929),(944,3219787),(946,1878054926186668085),(948,3416411),(950,131400029012030),(954,3449173),(962,229254751731762),(968,4169450602749797728288),(972,130857655943341),(973,6510092320),(976,3416421),(977,3449189),(981,2974053),(983,170428463489049),(992,1387144423317872681),(997,9298240007917838893258),(1000,93997598262078939068661795),(1004,11363577187812560371741),(1010,3121217),(1011,195720318378052),(1017,16711581748),(1018,25637159098),(1020,139103993340097),(1023,231452902572052),(1024,7584178244),(1026,3652793136153727483908),(1027,1603340845535633449),(1032,25692699261632521009700884),(1033,131945355190313),(1036,1474612),(1037,170428664791065),(1039,8892402629444485013660),(1041,6577340475),(1042,62127910543433),(1043,1153060608600088769),(1044,190221619208218),(1051,210030344020047),(1055,102266125508775),(1062,112162871140533),(1068,186922681409555),(1070,869297544567750809),(1072,229253677752355),(1073,1071985916615409820),(1077,495449840785276978),(1096,208915598319661),(1107,16644571199),(1108,136351521906729),(1111,3578961118364319522841),(1112,116558635663509),(1122,231452701007907),(1125,170428664864793),(1129,1603350194001715241),(1153,1396149973305196582),(1159,11476992165),(1164,1711436585461358645),(1165,25636487227),(1166,869299194237984922),(1168,15532644931812305838116),(1171,107606351922296704683540516),(1173,15532464787827211018276),(1176,139101912703165),(1178,1058458075168858268),(1180,562996687028002841),(1181,8560262142083442729029),(1182,3481957),(1184,186926976639058),(1185,1630365194897940522),(1188,3615944689500274729001),(1192,22951976982),(1194,1153060608667033781),(1196,495430047629721638),(1199,3383679),(1200,3416405),(1202,8744810636617775857818),(1205,1607831801718931476),(1206,3514709),(1207,139104395894977),(1208,104466155413658),(1209,77380144655277889508679840),(1210,3416445),(1212,1531270607113986073),(1213,22817710085),(1214,62129655603248),(1215,1139515171880214682),(1218,25636511823),(1219,27716632655),(1222,139104396091548),(1224,113262516822174),(1225,25703489568),(1226,2891886),(1230,4611956265194912890916),(1232,25502392433),(1234,103366643761309),(1237,5),(1238,3383639),(1239,3449175),(1241,3129409),(1242,8389140539),(1243,8670956115124821647541),(1244,3129403),(1249,1139516820946329748),(1253,130307833209004),(1254,93090424349583742737989661),(1257,136355617038435),(1259,132507057873052),(1260,486442641933377609),(1262,208915598417973),(1268,53881573171225),(1269,208915598762044),(1270,633898146602654643219580125360),(1273,959370086870974617),(1275,13577312605488510935113),(1276,25636511851),(1277,959372836052836505),(1278,486442641329111076),(1279,210563725279268),(1282,60480388087844),(1283,508966138702217252),(1284,22817710100),(1285,11363577187812761837597),(1287,193521630584905),(1288,22817710148),(1289,22951903257),(1291,186923084324937),(1292,13577312605488510672937),(1293,1139541013624791229),(1294,193520556580889),(1295,5704687641),(1298,94909827262577441050689562),(1303,190225914224722),(1304,1387144423384981540),(1306,3121505),(1307,68725986787360),(1309,8389509228),(1310,25703718972),(1312,1724940787072729168),(1316,3514721),(1317,3959881750),(1320,3481969),(1321,62129588412489),(1324,1657393389933281360),(1327,230905831235613),(1328,68727060938832),(1330,563012081533206601),(1331,8389492801),(1332,139101912670389),(1333,53881573261362),(1334,1585320400047890501),(1337,16980385964),(1339,16980287660),(1340,1153060608599883932),(1341,138554371817629),(1342,508967238280806459),(1343,3129375),(1344,172627352576026),(1346,72846562326919315621159088),(1350,1058450378654703779),(1351,8670825501939333439642),(1352,8560118009301033877541),(1359,1736788),(1360,60755311598650549368701076),(1361,130857723322443),(1362,3407934),(1363,1153060608667033787),(1366,1396146674166276143),(1368,3121495),(1370,22951977030),(1371,13577366650332568428592),(1372,208915598319645),(1373,1067481766225600674),(1374,1071986469458534605),(1375,1139539911093215405),(1377,193520556580893),(1379,1062978718233223341),(1382,77378373745326615895974041),(1390,186922681647181),(1394,2767335909264548052996),(1395,959370087072440473),(1401,23623639137),(1402,563009333626552370),(1409,1139543212849717450),(1410,486442641530585138),(1411,210014305083451),(1412,7139648363824961307097030182764548),(1413,11437260579666500247579),(1414,1603340846676647972),(1418,16644915299),(1422,8389091381),(1424,229256563482677),(1425,22951452691),(1427,22951403539),(1431,12101501004952929599496),(1433,1878069769795158066),(1437,1396149972701093913),(1439,25637543998),(1441,1558295504352665629),(1446,11806208975238511067165),(1447,911217564834519616688388194351),(1448,869299194237984938),(1455,1787954343518199842),(1456,792374714829109685930913316909),(1458,186923084324884),(1459,186922681647171),(1460,1139513522209980564),(1461,22951927833),(1462,229254751756307),(1463,37782916652445147639250992),(1464,11363464596172608692259),(1469,25569173526),(1480,193521630584909),(1481,1396151622773940262),(1486,23891640325),(1487,76473450484245342916714665),(1488,139104395993275),(1490,3137883),(1491,210562584322074),(1496,1139515171880214698),(1497,112163139592379),(1498,77380144857966264442167465),(1500,7969822190145497145480),(1501,27716886607),(1502,53882177175602),(1503,3615931167705135464473),(1504,14462751801482010001480),(1505,195721459228708),(1510,1387141674337476628),(1512,70124486750212318741995656),(1515,25636118559),(1516,77379554359467530467483801),(1518,959372836119945369),(1519,188572821504050),(1520,195720317820963),(1521,229254281969738),(1525,1071986469458370723),(1527,68727060734025),(1529,170428664815654),(1534,170428262187046),(1539,53881573261365),(1542,99141657449598617896943640),(1544,563009333626576946),(1548,68726725025851),(1552,495449840583950386),(1553,495449840583925810),(1555,13356212885382383886434),(1557,864788446912536744),(1559,170428262039574),(1560,27918188603),(1562,72846082535912671397879968),(1567,15101239468),(1571,1139541563380416668),(1576,1085494517682479270),(1583,3440702),(1584,112163139592373),(1589,53881774587954),(1596,96718677547956825762471968),(1598,6936804533563641110676),(1601,105565935427742),(1605,14130485216627722174506),(1608,71333744647247422305935524),(1611,13893099706),(1613,954852741670437013),(1620,1117024661466939560),(1622,12148048029),(1624,77380144857966262831407275),(1626,136352327213109),(1627,846776247090618516),(1628,1058449279075852442),(1632,441399498229973042),(1635,918837140468826260),(1637,136352328220729),(1638,8301940156211544694937),(1640,8389492798),(1642,8855500134100294574284),(1671,138554573168812)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2472828 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x227c46c82ed01d1 0xc7c19c833b010a 0x26d4533867913ba 0x1fac3ba8081001a) (w 0x2164d987e912ea 0x1c011800d0059 0x1fca006c08109f2 0x25d4042800d13ba)) (q (w 0x197446489b30fd2 0x19740038901004a 0x36084806c800f 0x224a011c16702c6) (w 0x27ac48640259152 0x1be0378904805b 0x1ba040c5130ce9 0x1d8409a406f8896))) (q (q (w 0x19fc1748c7c810b 0x10e204ec0bf14ee 0x24c46484085810a 0x63c0c98248813f) (w 0x2be2b18a788157 0x2dba058c5ff0269 0x7ca05ac5d504da 0x1d42061c1f10456)) (q (w 0x12ac21440cb800a 0x50c10e40d387fe 0xe4206bc04505d2 0x89453b40d985de) (w 0x2f605e80d881c3 0x26c1cf83991385 0x148c53b820b157e 0xb9411b409b904e)))) (q (q (q (w 0x3a60cf83c681b3 0x2a605480ad02a9 0x3e61ee896b1619 0x1dba084c07d0aa9) (w 0x283a020c04100aa 0x1b2092c9af0f2e 0x7244ac412b83f6 0x47c28641398c02)) (q (w 0x1da43f5877509ae 0xf7c50841438fd2 0x44608883168297 0x284426b83d70581) (w 0x1dfc4d789610fd6 0x4c6098818482a7 0x8820afc4bf14c9 0x41a0b6c55102d2))) (q (q (w 0x5b20b7c08f023e 0x1fbc3ba8a4912f6 0x193a0b6c7eb0fd2 0xb1a0c2c5bb1856) (w 0x5443b1408d811a 0x63e1be8bbe8317 0x28da0c9c37705b5 0x18f41d9419f82ce)) (q (w 0xa145ec41a3875e 0x72634c89548357 0x142a0e6c2ef1599 0x1c47f41e38862) (w 0x5ec4c880e483e3 0x1b046308973029a 0x39625684b30d46 0xba455080c912a1))))) (q (q (q (q (w 0x6f422b81ee83f3 0x297c2a786750cf2 0x6f63cb87dd0fd6 0x25cc5da814d0abd) (w 0x1c20a6c2850762 0x88a0f7c28508ba 0x2f840e54127824e 0x88e142846e843b)) (q (w 0x8ae2ba82a70ced 0x3c06bc4f701ad 0xdfc08e8252846f 0x93e2ef80888493) (w 0x85a129c3870c21 0x24c427283b102f6 0xfb402f42178d36 0x82c08583e70876))) (q (q (w 0x30fa02fc5b9041e 0xd6417a410b81aa 0x7ee0fd891a84c7 0xafc15d82e30375) (w 0xcbc2aa427b8686 0xc541058a76850f 0x62e0c584368517 0x23214ac0bf196d)) (q (w 0x1c476408d8122 0xab60448bc08123 0x55621a843102a9 0x13a215acabd00b9) (w 0xb0626282b797be 0xb3c33f8a8f14ed 0x8b6146822c858f 0x1a120cdc19b08c5)))) (q (q (q (w 0x143a168c7eb063a 0x76c0c342db841a 0x4140808154830f 0x1c40a88bd120a) (w 0x3ee07d87b683b7 0x22f202fc05f0b75 0x233a16fc0070802 0x9d216bc00705ae)) (q (w 0x23da13ac5690ad6 0xcec0cf42e7800e 0x1e4c17d8678833f 0x2f5c34481ed0fae) (w 0x12f42d0861f02da 0x102423982ac82db 0x292450883a50a9e 0x84c3f587ef0eea))) (q (q (w 0xce44db836d0d12 0x1c40a83930c6e 0x10fc05c88fe8427 0x2442a9821300b2) (w 0x67c4da841502da 0x23dc48688e30c3e 0x1c43e4059800e 0x5b600388d68173)) (q (w 0x1a9a0cfc0071219 0x1c4824213800e 0xbae00386aa855b 0x224a176c007119d) (w 0x1c4e942f3800e 0xbee0038ca885eb 0x289217cc00705f1 0x1c65a4301800e)))))) (q (q (q (q (q (w 0xc3e00386368613 0xb8219ac007114d 0x1c20842e1800e 0xce60038544866f) (w 0x13219dc0071629 0x1c2ce404d800e 0xb6003802c8683 0x332a012c0070049)) (q (w 0xc846454007800e 0xd6e34d83ca86a3 0x34a1b4c60f0835 0x13dc05e40d38b12) (w 0xa2602d8288817b 0x42010c0210501 0xe0421040118b22 0xdfe31985008503))) (q (q (w 0x27a00ec01d0151 0x12fc0f1409f80b6 0x29626180a48153 0x7ba0f1c6a30905) (w 0x12fc0a141ef8b2e 0xce2c880328287 0x4e2178cb9d05e1 0xb8c0a641398706)) (q (w 0x6000802e829b 0x242017c4c502a5 0x111c0484153887e 0xe3622280908703) (w 0x2421c8c5190121 0x147404843998a36 0xec628f80908743 0x2421dcc5270121)))) (q (q (q (w 0x44c04843c58a46 0x43e08780908227 0x2421e3c5150121 0x149404843c98a52) (w 0xf3629080908797 0x2421eec5110121 0x141c00a4091822a 0x4e2838012802b)) (q (w 0x150208ac5070a75 0x13c11b43ed8a0e 0x17e5f5805e846f 0x20a6c58b0299) (w 0x8fc13940018522 0x9ce32a8274847f 0x93213ac2d505e5 0x58c09a850b0ec2))) (q (q (w 0x17140ac416388aa 0xa6c106424d855a 0x8363b487851052 0x1da410684350a15) (w 0x105414d81da841b 0xa6e3f4874a83b7 0x1cf45a181010609 0x40c09a42d58ed2)) (q (w 0x40c0808278860b 0x180c30285a30a1e 0x7fc26582da8203 0xc2a13cc5af0a16) (w 0x308216dc6590a12 0x4020edc50d03b6 0x159c13c41018ed2 0x173c08085d30ed2))))) (q (q (q (q (w 0x9e64d582ad0b9a 0x9e42d382db03b5 0x26ac39e87690202 0xab42e785cd0ace) (w 0x406176837105fa 0xc0c18582dd0609 0xbb4080829a83b7 0x1fbc52483228203)) (q (w 0xb9c17689ab0d12 0x181430185cf066a 0x26541914279855a 0xbb415685cf1356) (w 0x142a16dc27905ce 0x1a143f48769098a 0x9e416d82ad0866 0xbb450e82e685b7))) (q (q (w 0x1240f280f285bb 0x2064003855d0002 0x2ec2024c2ed1356 0x1241a789f301c2) (w 0xb7405c8a9f0352 0x1fac36884150ace 0x1fc436387ef1492 0xb9c17683790d1a)) (q (w 0x29dc112837e81c3 0x2e4024834f13e6 0x1b4420a82ad0ace 0x2a7c3f886c70fd6) (w 0xf9c17683790d1a 0x29240708a1d0472 0xb6c1bc868d0fde 0x1734173810104f2)))) (q (q (q (w 0xbb417082ad0b9e 0x20640038bcc8093 0x2a7c02483c481c3 0xd04611404985c2) (w 0x2a7c4b780488203 0xd02024c24d05c2 0x2b0c17641a985fa 0x1fbc0e4806d1492)) (q (w 0x26ac610868f03ae 0xc9418341e585ce 0x1b40e480ff05da 0x130c26081d702a2) (w 0x18142d288231356 0xdf42e181e50c06 0xc2c011855081ff 0x1fa43f7873d1492))) (q (q (w 0x12fc0e489b905da 0xc1be82e71356 0x170c07f81ff1046 0x8e2e785cd0ace) (w 0x1cf43ec800d0615 0x4ec3f587e90da2 0x362fd855f0d1e 0x940e387d11205)) (q (w 0x1a6422440ff85e6 0xc8427587ea8393 0x3fc0e482ed0fea 0x69c41184bf001a) (w 0x159c4d5800303fe 0xe40c837d05fa 0xbf417683510fe9 0xcac036400d86fa))))))) (q (q (q (q (q (q (w 0x1cf45b6814f0606 0x3fe3f587e90ada 0x1cfc39c8b0b0615 0x4d40eb86df0cb6) (w 0x1f620a7c08900da 0x6b40a7832b0e76 0x18140e482f3004a 0x3fc34785fb0c06)) (q (w 0xdf42b389ab001a 0x21aa001c0031032 0xdf401180030b4a 0x173c2e685670b86) (w 0x1a0c1dc89308007 0x7c207fc6990047 0x93402481a90006 0x1362001c2ad05c2))) (q (q (w 0x53e0e48b9f0c1e 0x2f5c561812b0d09 0x1e5c3f580ff05da 0x26ac2e184bd0dbe) (w 0x173c2e6856705ce 0x124156824d05c2 0x41c0a2868e81ff 0x142c41485a3011e)) (q (w 0x12fc36f878d0fd6 0x20a408f80f50dee 0x26ac26b86df0f1a 0x12fc2e785cd0ace) (w 0x3fc25f85670786 0x23e0018049055a 0x3d6039819b06fd 0x3fe18d85490335)))) (q (q (q (w 0x3cc34481671325 0x45404883bb0532 0xb9c4d581bb00b6 0x172079c12f099e) (w 0x4c0db81078772 0x6e4079412b825e 0x2e9c4d940f385da 0xbb4079805d0772)) (q (w 0x3fc095812f01fa 0x105440c834f01ea 0x2843ff8c5e81e7 0x105440c80f316d2) (w 0xc04783350cb2 0x17342e782e10092 0x8449540f3855a 0xa8c152829f015a))) (q (q (w 0x1a243f5877509ae 0xcd407982910526 0x196402482ad0b9e 0x1a645534049811e) (w 0x93400184150092 0x41a001c5c305c2 0x7dc5a840498792 0x3ce1be8414811f)) (q (w 0x3d6001852d05c1 0x41e18185a50d1d 0xc170835f0499 0x1fa439f81068257) (w 0xab419d87650dbe 0x2064190836f0682 0x12fc20a82ed0256 0xc1d080f5153e))))) (q (q (q (q (w 0x169448d410785c2 0x1b2095c6df0fd6 0xc0c090810303f6 0x17344d5812b0616) (w 0x1fac32d87410b9e 0x8c1be84bf0dbe 0x2a7c15685c30676 0x1a8c1a0841501ea)) (q (w 0x3d60838003049a 0xb82083c2d30171 0x2e8400140f581ea 0x93407a8513033e) (w 0x4ae089831681eb 0x1720b3c1750abd 0xfb20cdc3990762 0xc6a02bc05b00ae))) (q (q (w 0x834414841501fa 0x6a625f89ab0ed2 0x1dc25584bb0055 0x4203bc597050a) (w 0xa1412d802b0c1e 0x16e2015c0630b2e 0x2ecc20a4063871a 0x75e1b6837d075e)) (q (w 0x4220e6c35d0399 0x8d45ec41098e86 0x79634d8a7304fe 0x7ee3d089750455) (w 0x17e4248846d0855 0x7d4130827f0c56 0x10541b68165004e 0x1a144dc86890bf6)))) (q (q (q (w 0x13dc0fd87bb0fd2 0x170c1668c11153e 0x11440c828d02b2 0x13ba013c5f1033e) (w 0x4b4161875504ca 0x261453f86890e26 0x1afc32a877f0fd2 0x67c20385c3004e)) (q (w 0xf842bc402782b2 0x131c02a82a70ea2 0x224433b86ff1572 0x30443d089750f0a) (w 0x7c42c8802682cb 0x116c05e8a9e804f 0x1a2415682c301c6 0x7fe3bf87e913f2))) (q (q (w 0xbc3b483ab0f09 0x26ac25f81ff075a 0x2a7c1e48407051a 0x56440c80e3017a) (w 0x7fe0038025004e 0xa34106c7850e8d 0x12f41e28a9e8457 0xab419d822b098a)) (q (w 0x94003802703fe 0xb9a013c1591032 0x5b40ac81b5836a 0x113404241ff833e) (w 0x10b44af87cb14fe 0x17ec30085ff0ad2 0x28ec57a86690fae 0x16840cf81590cea)))))) (q (q (q (q (q (w 0x8e61468085898a 0x343a126c7d70ce9 0x29c036425b8432 0x15ac4d5811d009a) (w 0x1e8c36885750562 0x1b419f86770fba 0xf4c12d811d1356 0x67c0b685c307b6)) (q (w 0x1eec24d862a814f 0xcfc3d0823f0112 0x29c094857b067a 0x67c0b689ab0b86) (w 0x261408e8719026a 0x105c0ea40a782b2 0x132402641298caa 0x1f7409486df098e))) (q (q (w 0x29c15381a70cee 0x29fc4c28713026a 0x67c126895f135a 0xa340ac89ab0b86) (w 0x127c0f282e6814f 0x9c0b68159004a 0x166c2aa4129800e 0x80416541e585ce)) (q (w 0xefc10b833906da 0x33c08d807d03ca 0x75432f80e30bd2 0x26ac1c986550676) (w 0x4b4384813502da 0x76408e86cb007e 0x6bc11f403f81b6 0x29443f585750c56)))) (q (q (q (w 0x79636b86df127a 0x87c02980930561 0x1cb43dd862b047e 0x1e7c3d487a112be) (w 0x13240c081a70aea 0xfc0f284bd098e 0x4d437287190252 0x36c2e182cd023a)) (q (w 0x29c14681591356 0x940ec8819004e 0xab201fc0070726 0x1a6c4a18bd91436) (w 0x189c17382610476 0x1fb42e98a5113ee 0x170c30087130fd2 0x17fc52089848127))) (q (q (w 0x2c9c0ea41e5892a 0x61c10f85750562 0x4a438c862b04de 0x2f840e587070e0a) (w 0x1ccc4d78a510596 0x1fac3f687a30da2 0xfc1c28a7f01a2 0x26ac2e1809303ca)) (q (w 0x29c0b6828d02b2 0x940ec8819004e 0x132013c0070726 0x206201fc0d1019e) (w 0x8cc0fa4093820e 0x29e022859717a2 0xa144c686990399 0x4a653684ec820f))))) (q (q (q (q (w 0x1f8416189af1492 0xc7c33b81950fba 0x5b4083819f0b86 0x9c14280a705ce) (w 0xb3400380250126 0x68c1b68cd0830f 0xb340cf81870b86 0x24c0138025020e)) (q (w 0x61e1738af3000e 0xb0c09a83f709d9 0x2ae434482470112 0x25d44af83d51122) (w 0x1e5c3ca8793135e 0x41c0cf89ab030e 0xa14053816d07b6 0x9404980271032))) (q (q (w 0x11ba0c3c2cd000e 0xa140c381a383ce 0x940498027000e 0xa140d14187859a) (w 0x940498027059a 0x2cbc09a41a3800e 0x60401d8383070a 0xa9c0d381f5032a)) (q (w 0x131c26485790342 0x162c36f87a30eb6 0x26ac16681f105a2 0x72e173816d051a) (w 0x6fe1c18385037d 0x224437f8ab90d0e 0x257c52487df063a 0x1e7c3d3893d0f46)))) (q (q (q (w 0x26ac2e182ad0fce 0xb9c0c3819f1032 0x24c01381070346 0x33420c3c007004a) (w 0x17944eb817703ae 0xb3414285c3030e 0x24c0138107033e 0x13ea013c007004a)) (q (w 0x54c02e402b8056 0x68e2dc80d5030f 0x1a6c5ec827f14e5 0x4403a8076839b) (w 0x1de0c385b880eb 0x1f2031c61300c5 0x257c5dd83d50e26 0x1941378ab680fb))) (q (q (w 0x1264044832f0e36 0x1f5c3c987b90016 0x28d455c406580fa 0x176c3c8407d941e) (w 0x4d43908089047e 0xf54005871300d6 0x1e4c4ba895f1776 0x127c03285550f2a)) (q (w 0x26ac06d81d900fa 0x1a12005c15902da 0x1963898a7f0162 0x44203ec6010161) (w 0x54c12983e71766 0x2fac2dc838d0702 0x2c17340b1894a 0x24c0038393004a)))))))) (q (q (q (q (q (q (q (w 0x562005c19f1032 0xce20c3c19f14c2 0x14c10c80f7187e 0x474313872104de) (w 0xe143d18a5100d6 0x19043ee87df0706 0x125424d85d50cea 0x7640038393030e)) (q (w 0x56440c89ab004a 0x2e005819f02da 0x2c420a837d0739 0x17542dd81f70472) (w 0x1bc0f8819f02b2 0x9c003800b0bf6 0x1bc063400b9032 0x26e420a4053855a))) (q (q (w 0x1742fd846500d7 0x5b42eb83b90792 0x94c1e38318818f 0x137207bc20b158e) (w 0x1e8c3ba856f09a2 0x246c53e87eb0fd2 0x311c0d085fb0672 0x9c0128007013e)) (q (w 0x133c24f8819051a 0xaa4181409f82da 0x1fa43ba873d09ba 0x31c48d41878fd6) (w 0x17403180f7082a 0x5b42eb83b90792 0x61a063c007004e 0x27c0fb80c70672)))) (q (q (q (w 0x18c07b841506fa 0x174267828d004e 0x20642eb83c90772 0x5b4029800702da) (w 0x14e0ac81f10016 0x1e4c4d7895f0ac9 0x127c1e2854f0f2e 0x14c54f815902da)) (q (w 0x1ec0e640538016 0x24c0038025013f 0x2e005805305ce 0x10941f9802f05fd) (w 0x24c01280450b22 0x119c23581f1153e 0x14e00585350772 0x832063c19d03d5))) (q (q (w 0x206414682ad0676 0x3240178950830f 0x4540bb81371542 0xf9c019831282ef) (w 0x16440e8806319aa 0x121c07b4033808a 0x6cc01981f081ef 0x56416684bd030e)) (q (w 0x24c013800b013e 0xf2402e827f1262 0x5dc003802500a6 0x24c005809f059a) (w 0x2a7c0038053004a 0xef40ab8bb88067 0x13dc49880450292 0x28bc163414994ee))))) (q (q (q (q (w 0x208c1b6878d082a 0x13145de86df030e 0xf140ac8819051a 0x18b40f841578066) (w 0x5c40ab833b188e 0x2f402982cd0292 0x94049800b0066 0x16440d84053800e)) (q (w 0x9fc0298225018e 0x1c166803314ee 0x24c012800b008a 0x257c058806a8067) (w 0x21451d87d70bf6 0x1c0f885d50cea 0x56440c828d004e 0x1fa2029c033033e))) (q (q (w 0x1bc19d868502ca 0xa344d5805301ea 0x67c00584071032 0x2c84618400b8066) (w 0x14e1c483128067 0x2062035c3810b71 0x29fc03040c7963a 0x94a030c7eb05ce)) (q (w 0x162c030839503c6 0xe4c16686df03e2 0x2c262828501b6 0x940498819051a) (w 0x5260638415000e 0xc3412984870675 0x1c1668223072a 0x2c0138093004a)))) (q (q (q (w 0x22442ef8b0882af 0x25d435f8a491572 0x1d0c2b287e90fde 0x13144d58061135e) (w 0x10540a4815705ce 0x24c06d8393018e 0x67a030c0071032 0x9c0058061029e)) (q (w 0x31e0f88007004a 0xac063807b0445 0xb34030819f0d32 0x1c00580270126) (w 0xdb459f402b804a 0x2ecc20a8b210fd2 0x1ec0cf88190732 0x24c111802b072a))) (q (q (w 0x1c00582cd004a 0xac22481f08057 0x2c01280270d46 0x9c4508402b800e) (w 0x31e20285b880c3 0xcec17a814983e2 0x2c0138025000e 0x59603a81f082af)) (q (w 0x24c012800702ae 0x1a220abc00b004e 0x5240034171837e 0x5260058027004a) (w 0xcf419f8a49050d 0x34434481950fde 0x29fc02840d18586 0x7ec0d387e902a2)))))) (q (q (q (q (q (w 0x34427683f70aea 0x5843d181cb07b6 0x1b7c264816d135e 0xa3417389ab05a2) (w 0x724326819f0922 0xa1440c83930b16 0x52415681f101ea 0x24c06d8025000e)) (q (w 0x55c015800b004e 0x194c23389ec80a3 0xc7c02940d1850a 0x67c0198677082a) (w 0x1fa44ba80d10d32 0x7c42c5855f0d0a 0x2064013809301ea 0x94003800b050a))) (q (q (w 0xae02885fb0056 0x144015860903e1 0x9c04981650016 0x1e01280070016) (w 0x43c035881f0121 0x94c09583e68017 0x961a18063094a 0xa142c584670c99)) (q (w 0xae02f891c804f 0x2692019c2f50b75 0x14640f8211068e 0x2a7c19c832d0bd9) (w 0x14e07a82ad02da 0xafc15d82e302e5 0x22c507405f8686 0x24e1f2839a8117)))) (q (q (q (w 0x2f72068c22b02b1 0x294c156412b86b2 0x40608084148293 0xa220abc27505d9) (w 0x14341a080bf01fa 0xdcc2628bbd0172 0x29dc4d987e90ed2 0xbb41bb833b078a)) (q (w 0x2e40b4879a82c3 0x59629682e705da 0x1824623822505f1 0x14dc33f809d03e2) (w 0x58401a816514ee 0x584175803482cb 0xdfa01ac52d02ca 0x259400a80731576))) (q (q (w 0xdfc0094015802e 0x19ba009c207010e 0x3b2005c00b0226 0xd417688190676) (w 0xcd43444017878a 0x21e2ae82ec80e7 0x157417a846514ed 0xb3c1e282eb098a)) (q (w 0xd440c82ed002e 0xdb414540178a5a 0x24a0b0c68901db 0x15a411640938702) (w 0xf145de82d5020a 0x1fa4368873d0602 0x133c3a588af0fd6 0xa3c29682e71356))))) (q (q (q (q (w 0x5c20a832106e2 0x5e01a881905da 0x3a201ac24301d1 0x22c44b241658ad2) (w 0x3ec30341699936 0x446108811081f7 0x18a203bc0e300ed 0x1fc11385d90082)) (q (w 0x1fac3ba8a108083 0xcdc00b8a9f0d12 0x1fe19a8017153e 0x5ce1a7833114e5) (w 0x4c00a80b302d1 0xd3c53983a1079e 0x250c0fb81a88027 0x1fa43b485d30152))) (q (q (w 0x2a7c037833b13f2 0x29cc10c82ad02b2 0x561a780170742 0x206454f84bd01a1) (w 0x5400b82ad0676 0x1fac1a086de802b 0xcec20a84bd0d16 0x5c1768a9f00de)) (q (w 0x11945394015802a 0x5ca0bbc0150bf6 0x3ae00a80eb0cfa 0x1dd40a581430081) (w 0x2a7c3f68a510fd6 0x101c4d582ed02b2 0x1fac39982ed06ea 0x157406781648083)))) (q (q (q (w 0xcd41cb8b9304ee 0x59625e82ed1356 0x1ccc0ac804100d2 0x12f43f488610fd6) (w 0x1fc2a683a1153e 0x3ac3428819002e 0x15a401f404182ee 0xb5c666827480d3)) (q (w 0x107c2b5806881d7 0x1a639983410dbe 0x5ce00b8a9f097a 0xfc0f981c3185d) (w 0x311c2b585690096 0x3ac36f80450b22 0xbb41a082d704ea 0x5c54f84bd082a))) (q (q (w 0xc2440c82cd0e66 0x7c43fa87eb02e6 0x1fc2fd85ff0c02 0x5ce0ac8041002a) (w 0x99c1598b4d027d 0x28642b881e0827f 0x6c09f80e904da 0x33c0ea86cd0dfa)) (q (w 0x107c40d81910ad2 0x26ac1a089590dbe 0x1fac399870f06e2 0x1fc436387ed14a2) (w 0x153417684150d16 0x2a7c25e807f080e 0x5640208173002e 0x7d40dc883e81d3))))))) (q (q (q (q (q (q (w 0x432025c04b03e6 0x16fc1b38427090e 0x7c42c8804b0b76 0x3ac27e804501c6) (w 0x5c00382d704ea 0x10407482cd05da 0x2e8400ac01500fe 0x12e2c581848083)) (q (w 0x1fe34b84850429 0x180c302801903b5 0x10544d581010152 0x1bd2074c4bd0682) (w 0x2dc404a81fd16be 0x282c3e084810606 0x1c190839717e6 0x1c5c074835f1032))) (q (q (w 0x1b8439887230e82 0x12f43c286c90cb6 0x540208341082a 0xcd400b8a9f05da) (w 0x16ea020c33b055a 0x7c42f1860900fe 0x1a0a00ac0150082 0x27e41564041869e)) (q (w 0x25c010407f82b2 0x12f43758ac30f0a 0x9ac0c48a9f05ce 0x174c2d587e70aea) (w 0x1fbc3d18a511492 0x1fc3f587e90fda 0x5c0ac82ed0676 0x54156806f01ea)))) (q (q (q (w 0xee45348a7880ff 0x55c03440958792 0x4cc0fc890f198e 0x170407185e9026e) (w 0x5b421680b90b72 0x292450b850b05ba 0x1fbc3ba89af0ed2 0x12fc4d987eb0fd2)) (q (w 0x2a7c17682eb012a 0x18042ff85fb002e 0x1a603f8159002a 0x1ccc25e88c502c9) (w 0x206400b8a9f02b2 0x180403480730fd6 0xde4055406982b2 0x20140b18ae50dbe))) (q (q (w 0x134c17b8b23044e 0x45c2a78ab50aa2 0x1fb44d581430296 0x285c3f78a49135e) (w 0x142c41487eb0eea 0x12fc17387e90ed2 0xbac04a8685153e 0x54176807f0b42)) (q (w 0x1fe034801702b2 0x9ca034c0690d09 0x1c146855d16c2 0xcd425e88191356) (w 0xb9c1768ac31722 0x5c54f8159002a 0x1fac4d786d100fe 0x1fc436387ef1492))))) (q (q (q (q (w 0x5bc414406980d2 0x206203fc76909ae 0x320c2c24087810e 0x7dc2fd8bb106fe) (w 0x2b942c485ad0b52 0xa5c1a785ed02da 0x25c4d580690682 0xfcc00b8a9f08b6)) (q (w 0x26bc36f85d305fe 0x26cc3f587e90f46 0x21c00b8a9f05da 0xcec15680150006) (w 0x7c400b8a9f097a 0x12fc4b0807e8007 0x264098815c80ff 0xe2c15f83e70166))) (q (q (w 0x68c1048225040a 0xf241ee83c700ee 0x1ac2dd815314d2 0x5430480631606) (w 0x18e03480030bc6 0x1ae32c8b670531 0x122031c06303e1 0x178c00583531972)) (q (w 0x1de1dc800300d2 0x2d845408b6d0279 0x1b1c0198a31139a 0x1fc40fb86d10e7a) (w 0x1a2400687eb0fd2 0xa3403b84150642 0xcd40318819000e 0x1a400185e30b42)))) (q (q (q (w 0x3600b8a9f05da 0x135c03f808d095d 0x1dd43f484bf0286 0xaea019c7eb0e66) (w 0x135c01980a1059a 0x25fc2a4838f0276 0x292428682dd01fa 0x1fa43f787750ed2)) (q (w 0x12fc4d9834f0fd6 0xbb454f8335082a 0x3400a8017053a 0xbd4551850a802b) (w 0x1fa42ae80338ed2 0x2a7c40c89b3097e 0xcc3f4406385da 0x2a7c3a584bf1046))) (q (q (w 0x5c031801505da 0x3403480030bc6 0x362168be28007 0x3fa00ac533015d) (w 0x1044c68cad025e 0xfcc1404017869e 0x1a6c00980408067 0x4e29980030ff2)) (q (w 0xa031c0cf12a1 0x197c5fe40698ff2 0x27c00140779026 0x25e0ea8572810f) (w 0xc04cc3490515 0x2ae2648180813f 0x38c02e820b01ed 0x2be00183c90772)))))) (q (q (q (q (q (w 0x6b440383a5124d 0x2afc458827a81d3 0x20a075c003123a 0x82c55f831b073e) (w 0x2541e483b900ba 0x3aa041c0030692 0x3ae0018349151a 0x17f41b6808f1285)) (q (w 0x12fc2f5408f8e2a 0x194379807e81ef 0x274413407f94fe 0x4ac001409d8006) (w 0x16fc08a838081ff 0x243c05981bb00b6 0x2ce1f984a280b7 0x436001869b06c5))) (q (q (w 0x12208ac2530769 0xada011c0230bde 0x3341468a9f097a 0xcec29681178172) (w 0x1a6086881900d2 0x4ae54f83391609 0x1052034c08700d1 0x116c05789af0c36)) (q (w 0xb9c0ac8a9f0bae 0x10541b68098810f 0x20641e284510556 0x5b405c80cd010e) (w 0x3cc04540998006 0x2640ac80030136 0xb9c05c80cd010e 0x3032045c06902da)))) (q (q (q (w 0x1fac101875b0d96 0x2bc20a89b91046 0x21c25e85d7019e 0x26ac0ec8a9f0672) (w 0xb9c0ac816d093e 0x29443008b4e810f 0x1fac3f6803f0e66 0x256204cc9b91496)) (q (w 0xe0c30080ef047a 0xfc07682aa81df 0x15ac2b48099082a 0xa3407784c5104a) (w 0x36c043809d1032 0x564173816d093e 0x1e143ca8a0e8133 0x5640b684c50132))) (q (q (w 0x27440c828d05ce 0x1c1e280db010e 0x21c29a809d1262 0x1a4001808b01b6) (w 0xb9c0ac816d0292 0x1fc057408780d2 0x26bc3f589b9082a 0x1fe54f81590efe)) (q (w 0x7542858ba500c9 0xd24004408b900a 0x208c3c687eb082a 0x564001808b0dbe) (w 0x9042c340099356 0x1c1c5fe86f500ee 0x754399873d02a2 0x1fac3f4856b0ad2))))) (q (q (q (q (w 0x10544dc837d1046 0x1c1468009015e 0x33c05c800f1032 0x1fc22d8b6b09ce) (w 0x26ac0018a9f097a 0x105203bc087080e 0xaac1b6837d013e 0x1fe05c80cd078a)) (q (w 0x335406185830851 0x13dc05e80e300ba 0x1fc17780450a6a 0x1644034800300ee) (w 0x3c05c4077810e 0x1bac06880cd1032 0xc54f84bd02b2 0x2e42ac83c480ff))) (q (q (w 0x9fc54885788117 0x2f40ef805d07a2 0xbbc022853509ee 0x1fac3d189af0116) (w 0x16440ac800313f2 0x3d4156833b00fe 0x1a6034808700ee 0x7c203bc1171031)) (q (w 0x25bc001406980d2 0x53a043c06900ff 0x5c03b810700ea 0xc23086990202) (w 0x7c454f84bd00d2 0x2e450f881880ef 0x17ec2248107016e 0x1a4001869900ee)))) (q (q (q (w 0x6aa03bc1f1153e 0x25b44bc80b900f6 0xce440c828d0dc2 0x12f403b835b021a) (w 0x118419d8087153e 0x1a600180690d32 0x8e00186990045 0xfe40b786f90ead)) (q (w 0x14342198c070e86 0x1c0438b84d70a16 0x330437083d712da 0x206414684bf13b2) (w 0x3d401182fd153e 0x281203bc2ad0676 0x3d417981ad00de 0x2164010407b8676))) (q (q (w 0x25b40e3832b0652 0x1b8436f862f02b6 0xdf414684bf1982 0x1ec03b84150046) (w 0x26ac00382ad0676 0x2a7c40c806905e6 0xeb40048ab48043 0x12f414685d7005e)) (q (w 0x11840ac82fb015e 0xb9c03480030042 0x562004ca9f1032 0xab419d807f140e) (w 0xbcc0d6800901ea 0x582017c81900d2 0xd2414686df0fd6 0x4944a840778006))))))))) (q (q (q (q (q (q (q (q (w 0xb9c0b68825007e 0x32c074407b898a 0x1e8c4d78a4900c6 0x3a203fc7eb0fde) (w 0x1dfc4d787a10f2e 0x1943a781d500c6 0x1fe2b4856b00fe 0x29dc3f4800d158d)) (q (w 0xf14001834902c2 0x1ec203807e801b 0x15a42b582e71356 0x4e403b800d0b86) (w 0x56417d83c5098a 0x1c001802f08c2 0x2064146806905e6 0x5a004c009099e))) (q (q (w 0x3600182630d32 0x13400f81c7032d 0x143421a81050206 0x2a45a180190a16) (w 0x1b5c30286030f1a 0xd0420a81010dbe 0x24011800d097e 0x2a7c03482f31356)) (q (w 0x174c61381a8801b 0x20043f4826907be 0x241ac89f912fa 0x2a7c03482f30006) (w 0x23a00bc00d02b2 0x664ff85750f56 0xe7c1b081690081 0xae415f88b112fe)))) (q (q (q (w 0xd6400c81a110ba 0x6940c540198006 0x1fa44ff856d16da 0x1e424b849d0fd6) (w 0x10541be845f160e 0x1bc00b80190682 0x26ac004800d02b2 0x2a7c173806905e6)) (q (w 0x3619d82ad01ea 0x3ac3b4836d1549 0x270c07e82e51052 0x25040018a9f00be) (w 0x2a7c25f80f70ee2 0x24001800d06b2 0x6dc02d89c2802f 0x1241e482e510ba))) (q (q (w 0x5c04a80830cfa 0x3400480690006 0xbcc38880b8801b 0xb942c084d6802f) (w 0x26e43f58775002e 0x3420a8069097a 0x360048a9f0006 0x2e200bc00312de)) (q (w 0x27e45ee87eb0c2e 0x241ac801702b2 0xf14156800d0006 0xd0459d4017801a) (w 0x1ccc034837d05e6 0x26c20a89b90fd6 0x240068003002e 0x2400680ff0172))))) (q (q (q (q (w 0xf9c0ba83b28013 0x1fe4010400d84a6 0x2429680030012 0x66004835f002f) (w 0x4c54f84bf0201 0x5403783a10676 0xc004869b002e 0xe004852d0032)) (q (w 0x2608989710335 0x18242c485390335 0xcec08b40138d46 0xa340d686c4802b) (w 0x661a38114802f 0x5ec00c85610829 0x19444eb8339095a 0xa142c584490b6a))) (q (q (w 0x54304801705e6 0x2e449c82ed0d46 0x1c0cf8819153e 0x17cc1f740158006) (w 0xfac21583fd06ce 0x13f42c48609008a 0xf440198a6a802f 0xa3436b893d0af2)) (q (w 0x162425e82f3035a 0x441764019896a 0x6402280d30aba 0x3302008c4bd09fa) (w 0x540088339051a 0x3d454f84bd1032 0x24ec66040118676 0x282200cc4bd18d6)))) (q (q (q (w 0x1da45908add00ce 0x2ad2010c4bd12c2 0x1c343bf81dd0306 0x1d9c37b801b0042) (w 0x80c00281990d96 0x46c00c856b0ad2 0x171c1d6826107da 0x36c3518013150a)) (q (w 0x162420386090b42 0x6b414684b509fa 0xaf417640058006 0x26ac002801b866a) (w 0x160018a9f033e 0xbca00bc4b5002d 0x5400b8007000a 0x2522002c0111032))) (q (q (w 0x5e0b68a9f097a 0x6b42f0833d0e51 0x177c12a8adc8043 0x15ac2b48021003a) (w 0x12f40cf8811002e 0xc19c816d153e 0x70c1f9859e802f 0x1cc43ac82c50816)) (q (w 0x124420a803b1642 0x75c3288253039e 0xe540d585c703c6 0x1a8c0be828505de) (w 0x20641468609033e 0x72010c0030b16 0x23142b481af15ba 0x317c2ae82310eea)))))) (q (q (q (q (q (w 0x8419a82ed0072 0x1c146801705e6 0x44002816d0672 0x12f440c819f002a) (w 0x67a002c003153e 0x2a008c0030036 0xea2005c10f13ae 0x91200ac33d035e)) (q (w 0x7c200bc33f015a 0xbbc0534005800a 0x1824058401b850a 0x1e543f48170803b) (w 0x287c1388b3315ba 0x67c17389ab097a 0x267419e8003051a 0x67c0d6828d002e))) (q (q (w 0x1d2010c0030726 0x287c05c401b8036 0x206401082f30036 0x6e54f800503e2) (w 0xb9c50f84bd00c1 0xe4c40c8003033e 0x1454f801b0672 0xc2a9819e800b)) (q (w 0xbb40cf830f0037 0x1c00280218006 0x140e28158800b 0x2962011c003033e) (w 0xbe09a807d08ea 0xce44885170111 0xe619e81af1241 0x22417884c315b9)))) (q (q (q (w 0x1f743d187750072 0x1c4c00b802f0066 0x20644d5828d14fe 0x1fa4001819f0baa) (w 0x140ac80230f76 0xdec0174005953e 0x1c002401782d6 0x12d42c48648800b)) (q (w 0x12d43958c3e8047 0x3ea019c6a30b12 0x1a144c38147048e 0xee4d6895f098a) (w 0x1e12020c47d0b71 0x144a022c2a104a2 0x170200ec5c3003a 0x92c0bf40498702))) (q (q (w 0x1362dd85390c96 0x162423e8cb10309 0x18242dd85b9009a 0x1922026c5c30a26) (w 0x5d42a540418082 0x8d411786510abe 0x162425a8033187e 0x14ac5d9403389e2)) (q (w 0x18e202dc6a30356 0x11202fc00b079a 0x17841274045834e 0x19e00185f880c3) (w 0x67a034c0030bed 0xc10940758006 0x1e60018a7a80ef 0xb203dc0031a1d))))) (q (q (q (q (w 0xc02c402d8006 0x1fe00181fe80b3 0x15a041c0030109 0x51428640038006) (w 0x1a1202bc74d03da 0x1d2018ca7f0062 0x181a042c819163a 0x2ae403087b108f6)) (q (w 0x1fa43f082470d0a 0x1e343b48717135e 0x13142dc842d0a16 0x3d42e5801d0c12) (w 0x187c03a89ab0b86 0x17c262805680c3 0x1f5c4af868906da 0x15e30f85a10cea))) (q (q (w 0x15c15689ab0061 0x1d440c800500c2 0x1e8c0228bc28063 0x1b401887eb0fd2) (w 0x26ac01686ff1572 0x15c156853d0676 0x206403a800500c2 0x4d426380aa805b)) (q (w 0x180c1468a7f0d92 0x2f0c1238685034e 0x1f743eb87a312be 0x15c156833b005a) (w 0x7c4042841500c2 0x206403a89ab000a 0x2ae40448064805b 0x56444889ab0dfe)))) (q (q (q (w 0xe14162403180ea 0x116300807d043a 0x1143138aad04dd 0xfc27440458e36) (w 0x19542b581e5007f 0x4e42ba892707d2 0xa3402281ad100e 0x1e8c39989af14a2)) (q (w 0xc43f587e90fda 0x22402a87050ea2 0x224437f8ab900da 0x17541c989ab099e) (w 0x2bd2018c07502b2 0x40ea8151098e 0xb2424e80cd019e 0x175411f821d0c56))) (q (q (w 0x1c2408e8719051a 0x64c28a7f025a 0x7540c680a30211 0x15d4157833f0caa) (w 0x29fc00081ad01ce 0x91c4c2828d00ca 0xe4528895f1492 0x1e8c3688733135e)) (q (w 0x1f743ef87d70fc2 0xb9c4d584cf0062 0x1d40ac85d50726 0x640c8005005a) (w 0x16e4020847d0095 0x82016c609094a 0xe4400240018002 0x42c20a40218002))))))) (q (q (q (q (q (q (w 0x140f88609010a 0xa3404140318002 0xc40ac85d50722 0x440c8075000a) (w 0xdb412f80c48063 0x1a43d78bb30452 0x162c22480b908d2 0x2064002805b050a)) (q (w 0x142a01cc0010d46 0xa44149874d02aa 0xea44fe879f067e 0xe417981ad11a6) (w 0x17ec0f88085082a 0xcec01084c50d0a 0x1fa439880f5002a 0x26ac03a82ad091a))) (q (q (w 0x27e40ac40219032 0xab424687e90042 0xa6a010c0750062 0x35415a40319642) (w 0x106304810a8073 0x15743a483c10069 0xab419d8573091a 0x69c046804101ea)) (q (w 0x317c11887a30e66 0x4414681930952 0xc420a81f1066a 0x440c89ab000a) (w 0x8403a830f05da 0x31e409182f08003 0x5c19a80e1011a 0x1ccc528895f0d8e)))) (q (q (q (w 0x1f5c3f187a30da2 0x246400a87dd0fbe 0xc3c00081590baa 0x206403a802105da) (w 0xf2c1e6805c8003 0x46105819a800b 0xa74000c0070001 0x19e40938b64800f)) (q (w 0x1c0de4015800e 0x16d40b38c34802f 0x11b41ab40218002 0x9f4141805d07ce) (w 0x157c26f8a8500f2 0x189406340318b12 0x201ac0010c12 0x1c4000404597ba))) (q (q (w 0xce35180328097 0x30d464b825d0b1d 0x1560008c610d82 0x202dc2830335) (w 0xccc326404f809e 0x7bc28980710962 0x4142858b0c4a 0x1894013807080bf)) (q (w 0xf3402540278002 0x144c199802680c3 0xe343cc4027806a 0x24414440658c26) (w 0xf9402e8cc7036e 0x13dc27183cb079a 0xc6a034c001017e 0x2005c00b0022))))) (q (q (q (q (w 0xba4000406d85ca 0x1e6171800080e3 0x203ec3550001 0xd3400040858686) (w 0x2261a58000810f 0x2045c2bb0001 0x2474000408d857e 0x25605d8000811f)) (q (w 0x204cc0bf0001 0x25cc000409b8182 0x27e5738000813b 0x2051c84d0001) (w 0x318400040a78afa 0x2ae4fd80008153 0x2056c36b0001 0x3c00040af8512))) (q (q (w 0x2c63128000801f 0x205bc61d0001 0xd9400040bb846e 0x2fe06b8000817b) (w 0x2060c0d90001 0x1c0e040c396a2 0x3160a68000800f 0x2063c27b0001)) (q (w 0x39400040cb83de 0x34614a8000819f 0x2015c02b0001 0x2bc0024001804a) (w 0xe1c10780c2800b 0x2dc1c48110804b 0x243c04640af810a 0x32c01a40b78186)))) (q (q (q (w 0x31c04d8038806b 0x3540158beb04a6 0xe605880008057 0x275a025c52b0095) (w 0x35401580c70136 0x261c480088057 0xd140cd806504a5 0x224005409b8002)) (q (w 0x43c49a400b8336 0x2260518317062a 0x11602283cd0151 0x156400bc9af002d) (w 0x65418f808a8147 0x2ac20a837d0132 0x7c401a80f500da 0xa4060403580ea))) (q (q (w 0x2042e1831f0c12 0x1fa44ba86bf0cf2 0x10540f880351372 0x1fd2014c0750156) (w 0xbb420a8327147a 0x3d201ac0750052 0xc7c0ca85c3005a 0x1dc01a809f066a)) (q (w 0x1c401481f1017e 0x299a016c04f00ea 0xb417681f1009a 0xb603a802900ee) (w 0xd4016804103e1 0x26cc3f489750102 0xa603a802905da 0x1d40f8805f004d)))))) (q (q (q (q (q (w 0x9c12b82ec804f 0xb9c20a80290172 0xb64281402780ea 0x105401480b9005b) (w 0x9e013803585e6 0x1c0c32984b300a9 0x162c14280b10d46 0x156c465404183e2)) (q (w 0x2e402082ed06e2 0xd401384150052 0x9c00e8674804f 0x1a1201ac07503e2) (w 0x257c0e184ed0166 0x1f743eb8259135e 0xb640668589006a 0x2e40f8806105e6))) (q (q (w 0x19d403a40358052 0x292409487e68083 0x1f743f087a3135e 0xab401a816d0082) (w 0x9c0f8801d00ae 0xa405c80cd05ce 0x2e41c980a300ea 0x1d44d582e70052)) (q (w 0xd61b982ec803b 0x7601480b9003a 0x2c406240418722 0x144015404d83e2) (w 0x6845e182ad0c12 0xf406f80a1011a 0x1bbc02682f305b2 0x284c3bf87870f42)))) (q (q (q (w 0x5b402084c5019a 0x7c43518033010a 0x7401380290172 0x16cc05c401d80ea) (w 0x7419a80410052 0xd040bc89b8803b 0x9e03a84bd082a 0x28401380850115)) (q (w 0x1b425e82711412 0x2a7c173839301b6 0x2daa014c075003a 0xe4c01480b9002e) (w 0x26ac00e8a9f05ce 0xe64054401780ea 0xa600b805b017a 0x84298807d1395))) (q (q (w 0xae00b81f10026 0x2420a8341031d 0xbcc02382d90062 0x7c4009833b0056) (w 0x7454f84bd002e 0x66a004c0290172 0x7c42c58079015a 0x1dac1ec840c8027)) (q (w 0x80c3d089610eba 0x4645df87310e6a 0x187c20a834106fa 0xb6401e80a5097a) (w 0x26ac03a801d153e 0xac00580528057 0xce4021801305e6 0xa405c800902da))))) (q (q (q (q (w 0x2600e80170a9a 0x292417386430035 0x4e3eb895f0fc2 0x2417680590102) (w 0x1d200dc075003a 0x170c60c402994ce 0xbb407a80288057 0xc0c39e8aa48053)) (q (w 0xbb420a83270682 0xac2dd403380ea 0x2c20a803303ee 0x7c419a80290c12) (w 0x1d400d800905da 0xbf43eb80148013 0x1c3ba80270076 0x2a7c00484bf0c3e))) (q (q (w 0x177c2f085cb003a 0x1e1c980751356 0x5d4067855f0ca1 0xa14111809d0086) (w 0x1a8c0f8858b00f2 0x16242e380a68017 0x7c430480230bce 0x94c04740158d46)) (q (w 0x14340e980fd18a2 0x1dfc20a876900a2 0x5405c8b6b0ba2 0x16d454282f304fa) (w 0x7454f84bf0c12 0x7c42c48009002e 0xda4042800c802b 0xedc00c89cb0682)))) (q (q (q (w 0x2a7c03684fd0006 0x162400486a3003a 0xcec00b84b503e2 0x1bd401b4003802a) (w 0x1ac2868031023e 0x1da45b6804716ca 0x1dfc160802112c2 0x2dac06689e9010a)) (q (w 0xcec00180b905be 0x2a7c25f81f1002a 0x26ac0048017003a 0x174226801e8007) (w 0xa0c050809501f2 0x2c23780f105e6 0xc7c090806d02fa 0x143433d80b90192))) (q (q (w 0x1f74509845b00c6 0x1dd41fa89ad0e9a 0xce410d83a30ee2 0x2425f800302da) (w 0x5c003801d153e 0x334110400380ea 0xcd44d982ab0fd2 0xbb4004801d153e)) (q (w 0xe03a89ab0006 0x2ac42ac400782b2 0x2600380751342 0x2e00385d500e9) (w 0x1f743f58a7f0491 0x3600380751356 0x18454f8b7b0ce9 0x2c00780b9019a)))))))) (q (q (q (q (q (w 0x2c33a401580ea 0x5417687e500ea 0x18460c82ec802b 0x5e03a84150016) (w 0x15a42b589af007d 0x2c25e812b001a 0x1c2ff8601153e 0xdf40058640801b)) (q (w 0xd0400b800d00ea 0x218a006c015082a 0x34400280870622 0xdcc05c40058132) (w 0x3401c82ed000a 0xe419a876d03e2 0x7c403a800d0016 0x1c5f78074800b))) (q (q (w 0x540b68005153e 0x3653382ec800b 0x2605d80090171 0x12c05c83350b65) (w 0x2c004807f009e 0x2e2004c003000a 0x1f744d7800f16d6 0x1cc03a800b0cea)) (q (w 0x2a7c33a87d712be 0x3e03a800b0012 0xbc26d83e3012d 0x1c4c53f800f0672) (w 0x1dd4528895f0e9a 0x1f743ef87d70f46 0x2454f84bf0cea 0x26ac03a800b000a)))) (q (q (q (w 0xb41794005800e 0x26d41764009800a 0x105400480b9008a 0xd04041400980ea) (w 0xc03a80090baa 0x9c54f4009800e 0x19403d40098012 0x9400080af07ce)) (q (w 0xd40f880030012 0x2404980690172 0x1bec0a0400183e2 0x154408e80dd0246) (w 0x91c34284d7106e 0x257c52484bd028e 0x1f5c3f08775135e 0x26c17386750fba))) (q (q (w 0x2a7c00485d50726 0x3e0f8800700ea 0xbb42ea80130ce9 0x1d40038001001e) (w 0x561cc80888027 0x2440a985b100cd 0x83c2a480490b82 0x18540f88003094a)) (q (w 0x440f4401783e2 0x55c05a831f002e 0xbb4009801506da 0x141798001001e) (w 0x600380750012 0x1a242f580850669 0x1afc3eb87e9098a 0x1d400485d51342))))) (q (q (q (w 0x6d2000c001000e 0x1d4000816d0baa 0x2fbc54f400f800e 0x40b6800f0722) (w 0x2a7a007c00700ea 0xdb405b401182be 0xb641d382ab0142 0x2ac05c803d019a)) (q (w 0x5b400282f3010a 0x34004800f0002 0x4400380750baa 0x1c000816d001e) (w 0x1bc51d400180ea 0x400180750016 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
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
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u46 := (R u110 Z2329 110)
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
  have good : Claims4 f s2472828 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3913,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1027 u5 5),(R Z1796 u107 107),(R u63 Z2815 63)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4032,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1202,(R u71 Z1993 71),(R u110 Z3204 110)⟩,⟨⟨Z590,(R Z4156 u51 51),Z590,Z590⟩,Z1440,Z2269,Z3483⟩,⟨Z787,(R u63 Z1550 63),Z2639,Z3719⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3945,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1077 6),Z1846,Z2862⟩,⟨⟨Z421,Z4055,Z421,Z421⟩,Z1274,Z2033,Z3309⟩,⟨(R u6 Z641 6),Z1482,(R u110 Z2360 110),Z3550⟩,⟨Z845,Z1622,Z2700,Z3776⟩⟩,⟨⟨⟨Z163,Z3976,Z163,Z163⟩,(R u7 Z1122 7),Z1889,Z2902⟩,⟨⟨Z466,Z4090,Z466,Z466⟩,(R Z1321 u122 122),(R u57 Z2072 57),Z3333⟩,⟨(R u7 Z694 7),Z1502,(R u110 Z2380 110),Z3596⟩,⟨(R Z897 u114 114),(R u1 Z1649 1),(R (R Z2752 u113 113) u125 125),Z3830⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z4010 u60 60),(R u7 Z286 7),(R u7 Z286 7)⟩,Z1163,(R u110 (R u70 Z1940 70) 110),(R u123 Z3083 123)⟩,⟨⟨(R Z552 u44 44),Z4119,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1392,(R u110 Z2161 110),Z3388⟩,⟨Z746,Z1526,(R u110 Z2475 110),Z3663⟩,⟨(R Z977 u52 52),Z1715,(R u50 Z2771 50),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3921,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1037,Z1800,Z2833⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4039,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1212,(R u71 Z2002 71),(R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R Z602 u5 5),(R Z4162 u60 60),(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1453 u61 61),Z2294,Z3501⟩,⟨(R u1 Z798 1),Z1563,Z2679,Z3733⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3953,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1093 70),Z1850,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z431,(R Z4060 u60 60),Z431,Z431⟩,Z1281,Z2042,(R Z3314 u127 127)⟩,⟨(R u70 Z661 70),Z1486,(R u110 Z2365 110),Z3568⟩,⟨Z856,Z1628,(R Z2721 u61 61),Z3783⟩⟩,⟨⟨⟨Z189,Z3984,Z189,Z189⟩,Z1132,(R Z1900 u69 69),Z2906⟩,⟨⟨Z474,(R Z4096 u51 51),Z474,Z474⟩,(R (R u27 Z1346 27) u59 59),(R u57 (R u43 Z2080 43) 57),Z3341⟩,⟨(R u71 Z714 71),Z1511,(R (R Z2433 u107 107) u127 127),Z3615⟩,⟨(R u27 Z903 27),(R u1 Z1659 1),Z2757,Z3839⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4016,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1176,(R u70 Z1947 70),(R u123 Z3087 123)⟩,⟨⟨Z561,Z4135,Z561,Z561⟩,Z1415,(R (R (R (R u43 Z2193 43) u44 44) u47 47) u59 59),Z3417⟩,⟨Z758,Z1531,(R u57 (R u50 Z2496 50) 57),Z3672⟩,⟨Z994,Z1730,Z2787,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3928 u51 51),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1048,Z1828,Z2839⟩,⟨⟨(R u1 Z376 1),Z4044,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1225 57),Z2011,Z3301⟩,⟨Z618,Z1462,(R u110 Z2304 110),Z3512⟩,⟨(R u1 Z808 1),(R (R Z1586 u91 91) u127 127),Z2683,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3961,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1100 70),Z1860,Z2889⟩,⟨⟨Z443,Z4079,Z443,Z443⟩,(R Z1294 u58 58),Z2049,Z3319⟩,⟨(R u70 Z670 70),Z1491,(R u110 Z2369 110),Z3574⟩,⟨Z866,Z1635,Z2729,Z3820⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3994,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1146 71),(R u6 Z1912 6),Z2910⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z4100,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,(R u27 Z1377 27),Z2126,Z3373⟩,⟨(R u71 Z723 71),Z1516,(R (R (R (R Z2458 u44 44) u46 46) u47 47) u64 64),Z3641⟩,⟨Z931,Z1693,Z2761,Z3861⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4021,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1186,(R u7 Z1962 7),(R Z3104 u122 122)⟩,⟨⟨Z574,(R Z4141 u51 51),Z574,Z574⟩,Z1419,Z2260,Z3441⟩,⟨Z771,(R u63 Z1538 63),(R u50 Z2548 50),Z3707⟩,⟨Z1001,(R Z1745 u114 114),(R Z2800 u114 114),Z3886⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3935,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1057,Z1838,(R Z2854 u127 127)⟩,⟨⟨(R u65 Z396 65),Z4050,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 (R u27 Z1232 27) 57),Z2022,Z3305⟩,⟨(R Z628 u69 69),(R Z1478 u125 125),(R u110 Z2356 110),Z3545⟩,⟨(R u65 Z821 65),(R Z1609 u64 64),Z2693,Z3761⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3971,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1110,(R Z1875 u5 5),Z2897⟩,⟨⟨Z457,Z4085,Z457,Z457⟩,(R (R Z1317 u89 89) u122 122),Z2060,Z3325⟩,⟨(R u110 (R u70 Z679 70) 110),Z1496,(R u110 Z2376 110),Z3579⟩,⟨Z882,Z1639,(R (R Z2747 u113 113) u125 125),Z3826⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4000,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1153 71),(R u6 Z1924 6),(R u57 Z2928 57)⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z4114,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,(R u27 Z1383 27),(R (R Z2141 u44 44) u58 58),Z3382⟩,⟨(R u71 Z730 71),Z1520,Z2466,Z3653⟩,⟨Z951,Z1704,(R u50 Z2766 50),Z3874⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4027,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1194,(R u7 Z1974 7),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z578,Z4145,Z578,Z578⟩,(R Z1423 u91 91),Z2265,Z3449⟩,⟨Z778,(R u63 Z1543 63),(R (R u50 Z2566 50) u58 58),Z3713⟩,⟨Z1009,(R Z1769 u51 51),(R Z2805 u114 114),Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3914,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1032,(R Z1797 u107 107),(R u63 Z2820 63)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4034,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1204,(R u71 Z1994 71),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z596,Z4158,Z596,Z596⟩,(R Z1450 u61 61),(R Z2270 u107 107),Z3491⟩,⟨Z789,(R u63 (R u27 Z1552 27) 63),(R u123 Z2640 123),Z3721⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3947,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1086 70),Z1847,Z2875⟩,⟨⟨Z424,(R Z4057 u51 51),Z424,Z424⟩,Z1275,Z2034,Z3310⟩,⟨(R u6 Z644 6),Z1483,(R u110 Z2361 110),Z3563⟩,⟨Z847,Z1623,Z2703,Z3778⟩⟩,⟨⟨⟨Z164,Z3980,Z164,Z164⟩,(R u7 Z1127 7),Z1890,Z2903⟩,⟨⟨Z469,Z4091,Z469,Z469⟩,(R u27 Z1328 27),(R u57 Z2074 57),Z3335⟩,⟨(R u7 Z697 7),Z1508,(R u110 Z2381 110),Z3602⟩,⟨Z898,(R u1 Z1650 1),Z2753,Z3833⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4011,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1168,(R u70 Z1941 70),(R u123 Z3084 123)⟩,⟨⟨(R Z553 u44 44),(R Z4120 u60 60),(R Z553 u44 44),(R Z553 u44 44)⟩,Z1412,(R (R Z2167 u105 105) u122 122),Z3390⟩,⟨Z749,Z1528,Z2479,Z3665⟩,⟨Z978,Z1720,Z2781,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3922,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1039,(R Z1821 u44 44),Z2835⟩,⟨⟨Z368,Z4040,Z368,Z368⟩,Z1213,(R u71 Z2003 71),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z609,Z4163,Z609,Z609⟩,(R Z1454 u61 61),(R (R (R Z2297 u46 46) u47 47) u61 61),Z3505⟩,⟨(R u1 Z802 1),(R (R Z1582 u91 91) u127 127),Z2680,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3954,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1095 70),Z1851,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z437,Z4061,Z437,Z437⟩,(R Z1291 u58 58),Z2043,(R Z3315 u127 127)⟩,⟨(R u70 Z664 70),Z1487,(R u110 Z2366 110),Z3569⟩,⟨(R u50 Z858 50),Z1629,(R Z2722 u61 61),Z3801⟩⟩,⟨⟨⟨Z190,Z3987,Z190,Z190⟩,(R u71 Z1139 71),(R Z1901 u69 69),Z2907⟩,⟨⟨(R u43 Z478 43),Z4097,(R u43 Z478 43),(R u43 Z478 43)⟩,(R (R u27 Z1348 27) u59 59),(R u57 Z2081 57),Z3351⟩,⟨(R u71 Z717 71),Z1512,(R (R Z2434 u107 107) u127 127),Z3619⟩,⟨(R Z921 u51 51),(R u65 Z1670 65),(R u50 Z2758 50),Z3840⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4018,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1178,(R u110 (R u70 Z1949 70) 110),(R u123 Z3088 123)⟩,⟨⟨Z565,Z4136,Z565,Z565⟩,Z1416,(R (R (R u43 Z2194 43) u44 44) u59 59),Z3434⟩,⟨Z760,Z1533,(R u57 (R u50 Z2497 50) 57),Z3689⟩,⟨Z998,(R Z1742 u114 114),Z2788,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3931,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1051 u69 69),Z1835,Z2844⟩,⟨⟨(R u1 Z377 1),(R Z4045 u60 60),(R u1 Z377 1),(R u1 Z377 1)⟩,(R u57 Z1226 57),Z2016,Z3302⟩,⟨Z622,Z1468,(R u110 Z2306 110),Z3517⟩,⟨(R u1 Z809 1),Z1587,Z2690,Z3758⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3967 u51 51),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1102 70),Z1866,Z2891⟩,⟨⟨Z450,Z4081,Z450,Z450⟩,(R Z1295 u58 58),Z2051,Z3320⟩,⟨(R u110 (R u70 Z674 70) 110),Z1492,(R u110 Z2371 110),Z3575⟩,⟨Z872,Z1636,Z2730,Z3823⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3997,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1148 71),(R u6 Z1915 6),Z2911⟩,⟨⟨Z501,Z4102,Z501,Z501⟩,(R u27 Z1378 27),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3375⟩,⟨(R u71 Z726 71),Z1517,(R (R (R Z2459 u46 46) u47 47) u64 64),Z3644⟩,⟨(R Z945 u91 91),(R u50 Z1696 50),Z2762,Z3866⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4023,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1189,(R u7 Z1965 7),Z3158⟩,⟨⟨Z575,Z4142,Z575,Z575⟩,Z1420,Z2261,Z3443⟩,⟨Z772,(R u27 Z1539 27),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3708⟩,⟨Z1002,Z1746,(R Z2801 u114 114),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3936,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1063 6),Z1839,(R Z2857 u127 127)⟩,⟨⟨(R u65 Z399 65),Z4051,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1234 57),Z2023,Z3306⟩,⟨Z633,(R (R Z1479 u89 89) u125 125),(R u110 Z2357 110),Z3546⟩,⟨(R u65 Z824 65),(R Z1610 u64 64),(R Z2695 u114 114),Z3762⟩⟩,⟨⟨⟨Z141,(R Z3973 u60 60),Z141,Z141⟩,(R u7 Z1113 7),Z1881,Z2898⟩,⟨⟨Z459,Z4086,Z459,Z459⟩,(R (R Z1318 u89 89) u122 122),Z2061,Z3327⟩,⟨Z686,Z1497,(R u110 Z2377 110),Z3589⟩,⟨(R Z894 u114 114),Z1640,(R (R Z2748 u113 113) u125 125),Z3827⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4003 u51 51),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1155 71),(R Z1926 u46 46),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z527,Z4115,Z527,Z527⟩,Z1386,(R (R Z2142 u46 46) u58 58),Z3384⟩,⟨(R u71 Z732 71),Z1522,Z2470,Z3654⟩,⟨Z952,(R u50 Z1705 50),Z2767,Z3875⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4028,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1196,(R u7 Z1977 7),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨Z579,(R Z4153 u51 51),Z579,Z579⟩,(R Z1426 u91 91),Z2266,Z3469⟩,⟨Z781,(R u63 Z1544 63),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3715⟩,⟨Z1013,Z1773,Z2806,Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3917,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1034,(R Z1798 u107 107),(R u63 Z2821 63)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4035,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1207,(R u71 Z1999 71),(R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z599,(R Z4159 u60 60),Z599,Z599⟩,(R Z1451 u61 61),(R Z2271 u107 107),Z3498⟩,⟨Z791,(R u63 (R u27 Z1553 27) 63),(R Z2643 u113 113),Z3722⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3948,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1089 70),Z1848,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z425,Z4058,Z425,Z425⟩,Z1277,Z2035,(R Z3311 u127 127)⟩,⟨(R u6 Z647 6),Z1484,(R u110 Z2362 110),Z3564⟩,⟨(R u50 Z849 50),Z1626,Z2704,Z3780⟩⟩,⟨⟨⟨Z187,Z3981,Z187,Z187⟩,(R u7 Z1129 7),Z1892,Z2904⟩,⟨⟨Z472,Z4093,Z472,Z472⟩,(R (R u27 Z1344 27) u59 59),(R u57 (R u43 Z2076 43) 57),Z3337⟩,⟨(R u7 Z700 7),Z1509,Z2410,Z3613⟩,⟨Z899,(R u1 Z1653 1),(R u50 Z2754 50),Z3835⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4012,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1170,(R u70 Z1944 70),(R u123 Z3085 123)⟩,⟨⟨Z557,Z4121,Z557,Z557⟩,Z1413,(R u43 Z2185 43),Z3412⟩,⟨Z752,Z1529,Z2486,Z3666⟩,⟨Z979,Z1721,Z2782,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3924,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1041,(R (R Z1823 u44 44) u52 52),Z2836⟩,⟨⟨(R u1 Z370 1),(R Z4042 u51 51),(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 (R u27 Z1220 27) 57),(R u71 Z2004 71),(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64)⟩,⟨⟨Z612,(R Z4165 u60 60),Z612,Z612⟩,Z1456,(R (R (R Z2299 u46 46) u47 47) u61 61),Z3509⟩,⟨(R u1 Z804 1),(R (R Z1583 u91 91) u127 127),Z2681,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3957,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1097 70),Z1852,Z2886⟩,⟨⟨Z440,Z4077,Z440,Z440⟩,(R Z1292 u58 58),Z2045,Z3317⟩,⟨(R u70 Z667 70),Z1488,(R u110 Z2367 110),Z3570⟩,⟨(R u50 Z860 50),Z1633,(R Z2725 u61 61),Z3803⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3989,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1142 71),Z1905,Z2908⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z4098,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,Z1375,(R u57 Z2083 57),Z3352⟩,⟨(R u71 Z720 71),Z1513,Z2435,Z3620⟩,⟨Z925,(R u65 Z1673 65),(R u50 Z2759 50),Z3841⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4019,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1181,(R u70 Z1950 70),Z3096⟩,⟨⟨Z567,(R Z4137 u60 60),Z567,Z567⟩,Z1417,(R (R (R (R u43 Z2195 43) u44 44) u47 47) u59 59),Z3437⟩,⟨Z761,Z1534,(R u57 Z2505 57),Z3690⟩,⟨Z999,(R Z1743 u114 114),Z2793,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3933 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1053 u69 69),Z1836,Z2845⟩,⟨⟨(R u1 Z379 1),Z4046,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 (R u27 Z1229 27) 57),Z2017,Z3303⟩,⟨Z625,(R (R Z1476 u89 89) u125 125),(R u110 Z2311 110),Z3522⟩,⟨(R u1 Z811 1),Z1590,Z2691,Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3968 u51 51),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1103 70),Z1869,Z2892⟩,⟨⟨Z451,Z4082,Z451,Z451⟩,Z1307,Z2054,Z3321⟩,⟨(R u70 Z676 70),Z1493,(R u110 Z2372 110),Z3577⟩,⟨Z873,Z1637,Z2736,Z3824⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3998,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1150 71),(R u6 Z1918 6),(R u57 Z2926 57)⟩,⟨⟨(R (R Z524 u91 91) u107 107),(R Z4107 u51 51),(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,(R u27 Z1380 27),(R (R Z2139 u44 44) u46 46),Z3376⟩,⟨(R u71 Z727 71),Z1518,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3645⟩,⟨(R Z949 u91 91),(R u50 Z1699 50),(R u50 Z2764 50),Z3868⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4024,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1190,(R u7 Z1968 7),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z576,Z4143,Z576,Z576⟩,Z1421,Z2263,Z3445⟩,⟨Z775,(R u27 Z1540 27),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3710⟩,⟨Z1003,(R u43 Z1748 43),(R Z2802 u114 114),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3942,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1069 6),Z1841,(R Z2858 u127 127)⟩,⟨⟨(R u65 Z405 65),Z4052,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1269,Z2025,Z3307⟩,⟨(R u6 Z635 6),(R (R Z1480 u89 89) u125 125),(R u110 Z2358 110),Z3547⟩,⟨(R u65 Z830 65),(R Z1612 u64 64),(R Z2696 u114 114),Z3763⟩⟩,⟨⟨⟨Z161,(R Z3974 u60 60),Z161,Z161⟩,(R u7 Z1116 7),Z1884,Z2900⟩,⟨⟨Z460,(R Z4087 u60 60),Z460,Z460⟩,(R (R Z1319 u89 89) u122 122),(R u57 (R u43 Z2067 43) 57),Z3328⟩,⟨(R u7 Z688 7),Z1499,(R u110 Z2378 110),Z3591⟩,⟨(R Z895 u114 114),(R u1 Z1644 1),(R Z2750 u125 125),Z3828⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4004 u51 51),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1156 71),(R u70 Z1935 70),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z528,(R Z4117 u51 51),Z528,Z528⟩,Z1387,(R (R (R Z2143 u44 44) u46 46) u58 58),Z3385⟩,⟨Z735,Z1523,Z2471,Z3656⟩,⟨Z972,(R u50 Z1707 50),Z2768,Z3876⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4029 u60 60),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1198,(R u71 Z1988 71),(R u110 Z3198 110)⟩,⟨⟨Z580,(R Z4154 u51 51),Z580,Z580⟩,Z1428,Z2267,Z3470⟩,⟨Z784,(R u63 (R u27 Z1547 27) 63),(R u123 Z2625 123),Z3716⟩,⟨Z1019,Z1775,(R u63 Z2808 63),Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3918,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1035,Z1799,(R Z2829 u51 51)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4037,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1210,(R u71 Z2000 71),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R Z601 u5 5),Z4160,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1452 u61 61),Z2276,Z3500⟩,⟨(R u1 Z795 1),Z1562,Z2678,Z3724⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3951,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1091 70),Z1849,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z427,Z4059,Z427,Z427⟩,Z1280,Z2038,(R Z3313 u127 127)⟩,⟨(R u6 Z650 6),Z1485,(R u110 Z2363 110),Z3566⟩,⟨(R u50 Z854 50),Z1627,Z2710,Z3782⟩⟩,⟨⟨⟨Z188,Z3983,Z188,Z188⟩,(R u7 Z1130 7),Z1895,Z2905⟩,⟨⟨Z473,Z4094,Z473,Z473⟩,(R (R u27 Z1345 27) u59 59),(R u57 (R u43 Z2078 43) 57),Z3339⟩,⟨(R u7 Z703 7),Z1510,Z2412,Z3614⟩,⟨(R u27 Z900 27),(R u1 Z1656 1),Z2755,Z3837⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4015,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1172,(R u110 (R u70 Z1946 70) 110),(R u123 Z3086 123)⟩,⟨⟨Z560,(R Z4134 u51 51),Z560,Z560⟩,Z1414,(R (R (R (R u43 Z2191 43) u44 44) u47 47) u59 59),Z3415⟩,⟨Z755,Z1530,(R u57 (R u50 Z2493 50) 57),Z3670⟩,⟨Z985,Z1724,Z2783,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3927 u51 51),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1045,(R (R Z1825 u44 44) u52 52),Z2838⟩,⟨⟨(R u1 Z373 1),Z4043,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1223 57),Z2005,(R u63 (R (R (R Z3237 u47 47) u59 59) u61 61) 63)⟩,⟨Z616,Z1457,(R (R (R Z2300 u46 46) u47 47) u61 61),Z3510⟩,⟨(R u1 Z806 1),(R (R Z1585 u91 91) u127 127),Z2682,Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3958,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1099 70),Z1853,Z2887⟩,⟨⟨Z442,Z4078,Z442,Z442⟩,(R Z1293 u58 58),Z2048,Z3318⟩,⟨(R u110 (R u70 Z668 70) 110),Z1490,(R u110 Z2368 110),Z3572⟩,⟨(R u50 Z863 50),Z1634,(R Z2726 u61 61),Z3806⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3993,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1144 71),(R u6 Z1909 6),Z2909⟩,⟨⟨(R u43 (R u27 Z490 27) 43),(R Z4099 u60 60),(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,(R u27 Z1376 27),Z2117,Z3372⟩,⟨(R u71 Z721 71),Z1514,(R (R (R (R Z2456 u44 44) u46 46) u47 47) u64 64),Z3633⟩,⟨Z928,(R (R Z1687 u105 105) u113 113),(R u50 Z2760 50),Z3854⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4020,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1184,(R u110 (R u70 Z1951 70) 110),Z3098⟩,⟨⟨Z570,Z4138,Z570,Z570⟩,Z1418,(R (R (R u43 Z2196 43) u47 47) u59 59),Z3439⟩,⟨Z769,(R u27 Z1535 27),(R u50 Z2547 50),Z3696⟩,⟨Z1000,(R Z1744 u114 114),Z2794,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3934 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1056 u69 69),Z1837,(R Z2853 u127 127)⟩,⟨⟨(R u1 Z382 1),Z4049,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u57 (R u27 Z1231 27) 57),Z2019,Z3304⟩,⟨(R Z627 u69 69),(R (R Z1477 u89 89) u125 125),(R (R Z2328 u105 105) u125 125),Z3540⟩,⟨Z814,Z1595,Z2692,Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3969,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1105,(R Z1874 u5 5),Z2896⟩,⟨⟨Z453,(R Z4084 u51 51),Z453,Z453⟩,Z1312,Z2059,Z3323⟩,⟨(R u110 (R u70 Z677 70) 110),Z1494,(R u110 Z2374 110),Z3578⟩,⟨Z876,Z1638,Z2742,Z3825⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3999,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1152 71),(R u6 Z1921 6),(R u57 Z2927 57)⟩,⟨⟨(R (R Z525 u91 91) u107 107),(R Z4110 u60 60),(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,(R u27 Z1381 27),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3380⟩,⟨(R u71 Z729 71),Z1519,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3651⟩,⟨(R Z950 u91 91),(R u50 Z1701 50),(R u50 Z2765 50),Z3873⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4026 u51 51),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1191,(R u7 Z1971 7),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z577,(R Z4144 u60 60),Z577,Z577⟩,(R Z1422 u91 91),Z2264,Z3446⟩,⟨Z777,(R u63 (R u27 Z1541 27) 63),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3712⟩,⟨Z1004,(R u43 Z1751 43),(R Z2804 u114 114),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3944,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1071 6),Z1843,Z2859⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4054,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1272,Z2028,Z3308⟩,⟨(R u6 Z638 6),Z1481,(R u110 Z2359 110),Z3548⟩,⟨(R (R Z840 u89 89) u113 113),Z1620,(R Z2697 u114 114),Z3775⟩⟩,⟨⟨⟨Z162,Z3975,Z162,Z162⟩,(R u7 Z1118 7),Z1886,Z2901⟩,⟨⟨Z463,Z4088,Z463,Z463⟩,(R (R Z1320 u89 89) u122 122),(R u57 Z2070 57),Z3331⟩,⟨(R u7 Z691 7),Z1500,(R u110 Z2379 110),Z3593⟩,⟨(R Z896 u114 114),(R u1 Z1647 1),(R (R Z2751 u113 113) u125 125),Z3829⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4009 u60 60),(R u7 Z285 7),(R u7 Z285 7)⟩,Z1158,(R u70 Z1938 70),(R (R u123 (R (R Z3050 u91 91) u107 107) 123) u127 127)⟩,⟨⟨(R Z551 u44 44),Z4118,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1389,(R u110 Z2154 110),Z3386⟩,⟨Z739,Z1525,(R u110 Z2472 110),Z3658⟩,⟨(R Z973 u52 52),(R u50 Z1710 50),(R u50 Z2770 50),Z3877⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4030,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1200,(R u71 Z1991 71),(R u110 Z3200 110)⟩,⟨⟨Z583,(R (R Z4155 u51 51) u60 60),Z583,Z583⟩,Z1431,Z2268,Z3472⟩,⟨Z786,(R u63 Z1549 63),(R u123 Z2638 123),Z3718⟩,⟨Z1022,Z1778,(R u63 Z2814 63),Z3911⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
