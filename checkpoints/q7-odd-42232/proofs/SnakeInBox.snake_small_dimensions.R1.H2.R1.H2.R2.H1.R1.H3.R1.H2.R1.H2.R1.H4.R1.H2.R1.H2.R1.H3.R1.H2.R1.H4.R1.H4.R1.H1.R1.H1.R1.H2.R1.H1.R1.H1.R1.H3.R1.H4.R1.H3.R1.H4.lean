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
private def s1473399 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 14227767303) (lf 286739) (lf 286739)) (lf 10994736881380318609451) (lf 1044949476048404616) (lf 1974385)) (node (node (lf 1712273) (lf 123157785346106) (lf 1712273) (lf 1712273)) (lf 132504104607917) (lf 12396644407632502292496) (lf 3227907)) (node (lf 50031738707987) (lf 105016045559979) (lf 53332555816989) (lf 3391803)) (node (lf 7084274890716363292816) (lf 105565935485086) (lf 23891312676) (lf 3482023))) (node (node (node (lf 565253) (lf 12080021521) (lf 565253) (lf 565253)) (lf 4094042157) (lf 129207314800843) (lf 9445818464106941382832)) (node (node (lf 46732801187861) (lf 128657491050586) (lf 46732801187861) (lf 46732801187861)) (lf 1482805) (lf 6107586579) (lf 3293453)) (node (lf 6241361947) (lf 68723570860077) (lf 123709890978005) (lf 3342667)) (node (lf 2751766563) (lf 141300197744801) (lf 130307900137643) (lf 3506557))) (node (node (node (lf 6198790635083801870468) (lf 16912449553) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288719399) (lf 100344827939109294114947140) (lf 208915598770268)) (node (lf 1677910035) (lf 1396149973103820822) (lf 5570617367) (lf 3195163)) (node (lf 1302559) (lf 103916399665309) (lf 9298167940976811344076) (lf 3473751)) (node (lf 1368103) (lf 5570601027) (lf 68727060930605) (lf 11275378728))) (node (node (node (lf 1433745) (lf 119858042454056) (lf 1433745) (lf 1433745)) (lf 8781505959783715651750) (lf 7449731147) (lf 25636487230)) (node (lf 10330428896601853558792) (lf 106115288703129) (lf 1794139) (lf 3244337)) (node (lf 8191210140627843104918) (lf 4362592315) (lf 193520556703776) (lf 3424613)) (node (lf 10920724715757726105608) (lf 581699) (lf 7584211051) (lf 16107217008)))) (node (node (node (node (lf 1597573) (lf 15033171975) (lf 1597573) (lf 1597573)) (lf 129204227498147) (lf 1663051) (lf 1657386792527724592)) (node (node (lf 3422773267) (lf 116561118134336) (lf 3422773267) (lf 3422773267)) (lf 8855301943827497320592) (lf 16174948559) (lf 3416479)) (node (lf 120407194837147) (lf 104466222637226) (lf 68725718605901) (lf 3277117)) (node (lf 1335331) (lf 35738356260897) (lf 24025874470) (lf 3473779))) (node (node (node (lf 1613957) (lf 12885426193) (lf 1613957) (lf 1613957)) (lf 11611234469) (lf 1053962173263995074) (lf 2105577)) (node (node (lf 117108257235091) (lf 131956428636256) (lf 117108257235091) (lf 117108257235091)) (lf 11363446580124630417428) (lf 12544200348022960848916) (lf 3244303)) (node (lf 6241624093) (lf 68723839311925) (lf 121510733455565) (lf 3211601)) (node (lf 3557105701) (lf 141300197728417) (lf 129758144315562) (lf 3408255))) (node (node (node (lf 1417361) (lf 102264782405656) (lf 1417361) (lf 1417361)) (lf 7449468967) (lf 15906480331) (lf 141304224653533)) (node (lf 2080563219) (lf 1515577) (lf 22951804950) (lf 3277089)) (node (lf 2080595991) (lf 106115557138605) (lf 9298154428528259072156) (lf 3391835)) (node (lf 3154452519) (lf 13624729795) (lf 132507057873101) (lf 12483338298))) (node (node (node (lf 1695879) (lf 138549740404776) (lf 1695879) (lf 1695879)) (lf 62126769446959) (lf 14966989007) (lf 141304224686305)) (node (lf 101715094446217) (lf 12416622745) (lf 122610379350219) (lf 3391797)) (node (lf 53328528777241) (lf 532543) (lf 141302345474265) (lf 3359079)) (node (lf 101716705222793) (lf 15637995717) (lf 7584211023) (lf 1105937)))) (node (node (node (node (lf 1335443) (lf 16107044871) (lf 1335443) (lf 1335443)) (lf 129205167055019) (lf 58829979607107) (lf 132507192107185)) (node (node (lf 10403111059) (lf 131954281152576) (lf 10403111059) (lf 10403111059)) (lf 3959857203) (lf 8855446076609906966672) (lf 3547567)) (node (lf 120409073868947) (lf 1548349) (lf 53332555767837) (lf 3440961)) (node (lf 3422871587) (lf 11806208975238511067168) (lf 16175145129) (lf 3449251))) (node (node (node (lf 581639) (lf 14630469649) (lf 581639) (lf 581639)) (lf 12685025453) (lf 6241755211) (lf 1908921)) (node (node (lf 117108525703317) (lf 138554572243056) (lf 117108525703317) (lf 117108525703317)) (lf 103366442524836) (lf 1531274456545656852) (lf 3178773)) (node (lf 14832345243) (lf 68723570810909) (lf 139103053766813) (lf 3391829)) (node (lf 99517145063587) (lf 9445602264933595545776) (lf 68727060930667) (lf 3539327))) (node (node (node (lf 1679517) (lf 123155503644696) (lf 1679517) (lf 1679517)) (lf 12819243183) (lf 14832738501) (lf 140754468831420)) (node (lf 83573018345606) (lf 4362543145) (lf 123709622493337) (lf 3408169)) (node (lf 12819112095) (lf 139101174472861) (lf 123160269373646) (lf 3318163)) (node (lf 96218610196643) (lf 5704884293) (lf 139104396091597) (lf 14228168788))) (node (node (node (lf 927837191354318982) (lf 119858847760436) (lf 927837191354318982) (lf 927837191354318982)) (lf 91882494582086001678942224) (lf 16040714443) (lf 17248952513)) (node (lf 7969714099905612644488) (lf 12416524441) (lf 122060556427466) (lf 3522869)) (node (lf 87046201075363972919820304) (lf 4228341807) (lf 8302034753247350751392) (lf 3539303)) (node (lf 8560118005452542083208) (lf 15638077637) (lf 909391) (lf 11274616839)))) (node (node (node (node (lf 1089541) (lf 10200743953) (lf 1089541) (lf 1089541)) (lf 3288703019) (lf 120410282221763) (lf 9445818464107210014928)) (node (node (lf 46732801122323) (lf 128657088397396) (lf 46732801122323) (lf 46732801122323)) (lf 417827) (lf 745555) (lf 3178765)) (node (lf 1286173) (lf 68723839311931) (lf 68725718556701) (lf 3227973)) (node (lf 11476983971) (lf 141300197744829) (lf 1630363545496281162) (lf 3391869))) (node (node (node (lf 1630343) (lf 15704342545) (lf 1630343) (lf 1630343)) (lf 15906349229) (lf 7315529805) (lf 17248755897)) (node (lf 7822122132367603810436) (lf 846777897163456660) (lf 120960776315028) (lf 3408153)) (node (lf 12684861589) (lf 106115557187757) (lf 139103322218701) (lf 3539285)) (node (lf 774711505958748292) (lf 9445602263833815416992) (lf 8389533805) (lf 1187973))) (node (node (node (lf 647199) (lf 98967321215016) (lf 647199) (lf 647199)) (lf 16040452267) (lf 5436465227) (lf 25636487230)) (node (lf 18143619768341) (lf 35737953542169) (lf 1843417) (lf 3244331)) (node (lf 14966579355) (lf 9298023808194401632412) (lf 1843297) (lf 3490145)) (node (lf 26940786663461) (lf 117111747289283) (lf 1080994218401956012) (lf 15033475168))) (node (node (node (lf 663569) (lf 138550545711156) (lf 663569) (lf 663569)) (lf 106114751783081) (lf 8781650092566125297862) (lf 3162371)) (node (lf 7969822190145161560200) (lf 11584834534455804051498) (lf 122060489179290) (lf 3473719)) (node (lf 106113677893785) (lf 106115691405487) (lf 9445746396616225063072) (lf 3375473)) (node (lf 58827831877675) (lf 15638143185) (lf 131957436268750) (lf 12482723847))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14228185172) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 102816082665643) (lf 1044953874094915720) (lf 1657386792662171728)) (node (node (lf 1812111379) (lf 128655343566906) (lf 1812111379) (lf 1812111379)) (lf 132504104607913) (lf 12396716465226540220432) (lf 3260675)) (node (lf 10404224882845128286226) (lf 105016045559963) (lf 51133398294605) (lf 3440955)) (node (lf 8264866511433774596240) (lf 105015844126878) (lf 195720318058532) (lf 3359091))) (node (node (node (lf 1122437) (lf 12080783412) (lf 1122437) (lf 1122437)) (lf 4094009381) (lf 129207314768067) (lf 9445818463007429755056)) (node (node (lf 83417800140907063963435012) (lf 131956025983066) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 33538661834773) (lf 1744981) (lf 3326221)) (node (lf 4093911069) (lf 68723570860061) (lf 123709890977997) (lf 3391821)) (node (lf 3557072931) (lf 106115557171361) (lf 130857723322570) (lf 3539325))) (node (node (node (lf 630829) (lf 16912621692) (lf 630829) (lf 630829)) (lf 4228259887) (lf 14027432139) (lf 208915598770236)) (node (lf 2080579607) (lf 1396146674166186006) (lf 22951903302) (lf 3244315)) (node (lf 2214846491) (lf 139100906021045) (lf 8265136760400524181660) (lf 3490135)) (node (lf 2751782947) (lf 5033746499) (lf 8389501005) (lf 12080021509))) (node (node (node (lf 1695889) (lf 123156577386536) (lf 1695889) (lf 1695889)) (lf 1450033) (lf 7449731143) (lf 17249050865)) (node (lf 10330428900450345598984) (lf 12953526453) (lf 51133398278171) (lf 3260721)) (node (lf 1318945) (lf 4362592315) (lf 123710025212121) (lf 3457381)) (node (lf 10920724719606218145800) (lf 647239) (lf 7584211051) (lf 16912449541)))) (node (node (node (node (lf 1204359) (lf 15033491552) (lf 1204359) (lf 1204359)) (lf 129205167038635) (lf 43435877294147) (lf 132507192107241)) (node (node (lf 5570256915) (lf 119859653066816) (lf 5570256915) (lf 5570256915)) (lf 8855301943827497287824) (lf 15101206733) (lf 3449251)) (node (lf 120409073885339) (lf 104466222637210) (lf 68725718605853) (lf 3350935)) (node (lf 2617548835) (lf 11806208975238779568176) (lf 24025546790) (lf 3506547))) (node (node (node (lf 73735) (lf 12886089792) (lf 73735) (lf 73735)) (lf 12684992683) (lf 1679437) (lf 2105561)) (node (node (lf 99516339626131) (lf 138553498501216) (lf 99516339626131) (lf 99516339626131)) (lf 11363464594523139899412) (lf 1531274456545771540) (lf 3260687)) (node (lf 10805813403) (lf 68723839311917) (lf 139103053766869) (lf 3260753)) (node (lf 3557138469) (lf 106115288670369) (lf 130857655943338) (lf 3441023))) (node (node (node (lf 1679505) (lf 105563317338136) (lf 1679505) (lf 1679505)) (lf 7449600047) (lf 14027432133) (lf 141304224522429)) (node (lf 188435) (lf 4362543157) (lf 188021991850006) (lf 3522851)) (node (lf 4228112407) (lf 106115557138589) (lf 9298167940976408625308) (lf 3440987)) (node (lf 335911) (lf 111063963566275) (lf 132507057873069) (lf 12885426181))) (node (node (node (lf 1433759) (lf 102266661453876) (lf 1433759) (lf 1433759)) (lf 62126769446957) (lf 16040730831) (lf 141304224686273)) (node (lf 119309428007061) (lf 106115288604825) (lf 122610379350171) (lf 3424565)) (node (lf 53330676293661) (lf 4362592303) (lf 141302345474257) (lf 3408231)) (node (lf 6789194545579406164104) (lf 13356277897) (lf 7584210991) (lf 1187975)))) (node (node (node (node (lf 1597587) (lf 16107233392) (lf 1597587) (lf 1597587)) (lf 129205167022243) (lf 12175256455500821782594) (lf 141303419363537)) (node (node (lf 84672462880915) (lf 138551351017536) (lf 84672462880915) (lf 84672462880915)) (lf 3557187619) (lf 696403) (lf 3383707)) (node (lf 837756402579759250) (lf 35738222026805) (lf 68725987057741) (lf 3522881)) (node (lf 10699336765825203077155) (lf 11806208974138999439392) (lf 16175145129) (lf 3187075))) (node (node (node (lf 1122439) (lf 14630920282) (lf 1122439) (lf 1122439)) (lf 15906250925) (lf 7315497035) (lf 1777849)) (node (lf 117110136316053) (lf 103366442524820) (lf 121510599237829) (lf 3227925)) (node (lf 10805813397) (lf 95507501207548606221221916) (lf 123709890928845) (lf 3424597)) (node (lf 99517413499043) (lf 9445602264933595545760) (lf 8389501035) (lf 1105925))) (node (node (node (lf 1679533) (lf 128653061865496) (lf 1679533) (lf 1679533)) (lf 16040468655) (lf 15906480325) (lf 140754468700348)) (node (lf 86871620378758) (lf 4362543129) (lf 1777877) (lf 3424553)) (node (lf 14966595743) (lf 139100905971885) (lf 123160269373598) (lf 3375457)) (node (lf 95668787273862) (lf 11953868503918561476612) (lf 139104396091565) (lf 14630469637))) (node (node (node (lf 139273) (lf 123157382692916) (lf 139273) (lf 139273)) (lf 91882494649641645491191824) (lf 14966972615) (lf 17248821441)) (node (lf 7969822190145161576596) (lf 864792845361676440) (lf 122060556427418) (lf 3359031)) (node (lf 123705863954589) (lf 4228341791) (lf 9445746397716005191840) (lf 3391851)) (node (lf 8560118009301034123400) (lf 14027366537) (lf 909359) (lf 11275395112)))) (node (node (node (node (lf 73733) (lf 10201735192) (lf 73733) (lf 73733)) (lf 3020251173) (lf 129206375243971) (lf 9445818464107210014896)) (node (node (lf 29139004497941) (lf 131955623329876) (lf 29139004497941) (lf 29139004497941)) (lf 417811) (lf 680003) (lf 3195149)) (node (lf 2214830107) (lf 33539064504365) (lf 105180088500219139439820828) (lf 3293509)) (node (lf 93469629776035) (lf 106115691389105) (lf 1630363545496281130) (lf 3416479))) (node (node (node (lf 1122313) (lf 15704662122) (lf 1122313) (lf 1122313)) (lf 8707709976289488486564) (lf 6241755205) (lf 140753059381432)) (node (lf 7822230220957683957892) (lf 4228325399) (lf 118761551593620) (lf 3490073)) (node (lf 14832345237) (lf 106115557187741) (lf 139103322218653) (lf 3359063)) (node (lf 810740302977712260) (lf 1597507) (lf 7584194637) (lf 10200743941))) (node (node (node (lf 647215) (lf 102265856147496) (lf 647215) (lf 647215)) (lf 12819226791) (lf 5436465223) (lf 3129406)) (node (lf 13745439023113) (lf 31339638497305) (lf 15101272217) (lf 3309867)) (node (lf 12819095703) (lf 9298010295745849426076) (lf 53332555735073) (lf 3514795)) (node (lf 31338833174565) (lf 14295867589) (lf 1135037413930401964) (lf 15704342533))) (node (node (node (lf 1187977) (lf 105565599039546) (lf 1187977) (lf 1187977)) (lf 132504104607919) (lf 1712209) (lf 3187075)) (node (lf 1269787) (lf 11584834534455804051482) (lf 1810525) (lf 3506487)) (node (lf 123705863938201) (lf 106115691405471) (lf 7315431461) (lf 3408241)) (node (lf 58827831861283) (lf 15638077577) (lf 131957436268718) (lf 12483354682))))) (node (node (node (node (node (lf 1204357) (lf 14630469639) (lf 1204357) (lf 1204357)) (lf 129204361732267) (lf 1044953874766020744) (lf 1657386792662171696)) (node (node (lf 3422724115) (lf 131953878499386) (lf 3422724115) (lf 3422724115)) (lf 7084346957107568115856) (lf 14027448525) (lf 3326211)) (node (lf 10404368998033204142098) (lf 103916399583387) (lf 68725718605909) (lf 3522875)) (node (lf 8265006124671624773776) (lf 1581121) (lf 195720318058532) (lf 3391859))) (node (node (node (lf 1220741) (lf 12482723857) (lf 1220741) (lf 1220741)) (lf 7315365933) (lf 981897982156300482) (lf 679987)) (node (node (lf 83418980732527781374738436) (lf 138553095848026) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11363464596172608782372) (lf 46734814781461) (lf 3162383)) (node (lf 4093878293) (lf 35738221977645) (lf 139103322218715) (lf 3490127)) (node (lf 29140078370853) (lf 141300197728441) (lf 130857723322538) (lf 3359103))) (node (node (node (lf 9887797121271134814212) (lf 92369177608216) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7449485359) (lf 13758980293) (lf 208915598639164)) (node (lf 2080579607) (lf 1396149973103722518) (lf 22951903254) (lf 3277083)) (node (lf 2214846487) (lf 139100906021037) (lf 9298167940976811344028) (lf 3539287)) (node (lf 2751782947) (lf 13356277955) (lf 8389500973) (lf 12080685108))) (node (node (node (lf 1302663) (lf 128654135607336) (lf 1302663) (lf 1302663)) (lf 35737416622121) (lf 12322920481182758551622) (lf 17249050849)) (node (lf 101715631349909) (lf 101716973658265) (lf 1558296054712647754) (lf 3309873)) (node (lf 53328528793625) (lf 4362592303) (lf 123710025179297) (lf 3506533)) (node (lf 97318121824421) (lf 13893165251) (lf 925807) (lf 16912523388)))) (node (node (node (node (lf 1335431) (lf 15704342535) (lf 1335431) (lf 1335431)) (lf 102816082649251) (lf 58829979623499) (lf 141303419363565)) (node (node (lf 10134659219) (lf 123158187999296) (lf 10134659219) (lf 10134659219)) (lf 8855301943827363070096) (lf 16174948557) (lf 3482023)) (node (lf 102815008776339) (lf 103366643761306) (lf 53332555767885) (lf 3375425)) (node (lf 2885984291) (lf 11806208975238779568160) (lf 196819963920422) (lf 3539315))) (node (node (node (lf 188423) (lf 14227767313) (lf 188423) (lf 188423)) (lf 15906218155) (lf 5436448843) (lf 2105529)) (node (node (lf 117110136283283) (lf 131957099724906) (lf 117110136283283) (lf 117110136283283)) (lf 103916265447573) (lf 1531270608053633044) (lf 3293455)) (node (lf 10537361557) (lf 68723839311901) (lf 121510733455517) (lf 3342673)) (node (lf 88253503491431971867082756) (lf 141300197630113) (lf 1941613) (lf 3473791))) (node (node (node (lf 1286277) (lf 116558433779736) (lf 1286277) (lf 1286277)) (lf 11879702699) (lf 14832771277) (lf 139104127525053)) (node (lf 253975) (lf 3825639465) (lf 15101272277) (lf 3227941)) (node (lf 10805829787) (lf 139101174472885) (lf 123710025195727) (lf 3277149)) (node (lf 319523) (lf 1613893) (lf 139104127639757) (lf 12885991488))) (node (node (node (lf 1695903) (lf 105565196386356) (lf 1695903) (lf 1695903)) (lf 62126769446953) (lf 13893198023) (lf 141304224555201)) (node (lf 101715631349897) (lf 12953526441) (lf 121510733373595) (lf 3473717)) (node (lf 53330676293657) (lf 4362592287) (lf 141302345375905) (lf 3424615)) (node (lf 8560118009301034123428) (lf 14027382921) (lf 909419) (lf 10200743943)))) (node (node (node (node (lf 1597603) (lf 16912449543) (lf 1597603) (lf 1597603)) (lf 837765199746654370) (lf 12175328513094859710530) (lf 132507057660081)) (node (node (lf 1220629) (lf 119860995244116) (lf 1220629) (lf 1220629)) (lf 3557187603) (lf 6107603027) (lf 3178761)) (node (lf 981871590655615122) (lf 35738222026797) (lf 68725987057693) (lf 3547567)) (node (lf 11208532131) (lf 106115691421881) (lf 1908905) (lf 3219847))) (node (node (node (lf 1237127) (lf 15033171985) (lf 1237127) (lf 1237127)) (lf 12684992677) (lf 5436448837) (lf 17248887001)) (node (lf 117110136348821) (lf 101167217803412) (lf 121510330671253) (lf 3277077)) (node (lf 12684894365) (lf 95509714830349899919622172) (lf 139103322218709) (lf 3473749)) (node (lf 99517413531813) (lf 9445602264933595480224) (lf 7315742797) (lf 1187845))) (node (node (node (lf 918828892453732484) (lf 131951596797976) (lf 918828892453732484) (lf 918828892453732484)) (lf 11745452199) (lf 15906611405) (lf 139104060407996)) (node (lf 86871553228934) (lf 3825541145) (lf 14564368537) (lf 3522857)) (node (lf 10671579287) (lf 139100905971869) (lf 123160269275294) (lf 3408225)) (node (lf 95668720124038) (lf 13758931139) (lf 1135039063399416012) (lf 14630821978))) (node (node (node (lf 270353) (lf 128654940913716) (lf 270353) (lf 270353)) (lf 97318524526761) (lf 16040714439) (lf 141303419248833)) (node (lf 7969822186296669536392) (lf 1531963) (lf 999920078253801626) (lf 3408183)) (node (lf 106113677910169) (lf 516143) (lf 9445746397716005126304) (lf 3457387)) (node (lf 8560118009301034107016) (lf 15638143173) (lf 132507192090831) (lf 12080021511)))) (node (node (node (node (lf 172037) (lf 11274616849) (lf 172037) (lf 172037)) (lf 7315234859) (lf 129207314784459) (lf 8892402629997261095088)) (node (node (lf 46731190542357) (lf 138552693194836) (lf 46731190542357) (lf 46731190542357)) (lf 3959840803) (lf 679955) (lf 3244301)) (node (lf 1946378261) (lf 33539064504349) (lf 105181121531399715726917660) (lf 3162443)) (node (lf 1351717) (lf 106115691323553) (lf 131407546245323) (lf 3441021))) (node (node (node (lf 9739988966106397196292) (lf 16107044881) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1433647) (lf 7315497029) (lf 2072701)) (node (lf 1237015) (lf 3422871575) (lf 120960574849172) (lf 3522841)) (node (lf 14832607389) (lf 139101174472891) (lf 139103053717709) (lf 3408215)) (node (lf 810742502000967812) (lf 4765294659) (lf 7584194605) (lf 10201636888))) (node (node (node (lf 9961593105864873607174) (lf 105564391079976) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040452263) (lf 7449747535) (lf 25636487230)) (node (lf 10330320810210796666888) (lf 35737953443865) (lf 15101272217) (lf 3178801)) (node (lf 14966579351) (lf 9298023808193998979228) (lf 193520556802128) (lf 3375461)) (node (lf 31339370061861) (lf 954875284410613892) (lf 1135039063399170220) (lf 15704563818))) (node (node (node (lf 1319057) (lf 116560715481146) (lf 1319057) (lf 1319057)) (lf 106114751766697) (lf 62128917192783) (lf 3195139)) (node (lf 50029859676187) (lf 11584825526706189451290) (lf 53332555817045) (lf 3522871)) (node (lf 123708011454621) (lf 105565935583406) (lf 23891640388) (lf 3441009)) (node (lf 10994520702001000833058) (lf 1044953874766020804) (lf 131957436039342) (lf 12885426183))))) (node (node (node (node (node (lf 1335429) (lf 14630838362) (lf 1335429) (lf 1335429)) (lf 102815948431523) (lf 1044953874766004360) (lf 1657386792661942320)) (node (node (lf 1812127763) (lf 138550948364346) (lf 1812127763) (lf 1812127763)) (lf 8855234388183685070992) (lf 15101206735) (lf 3350935)) (node (lf 102815008792731) (lf 105015911211163) (lf 51133398294557) (lf 3178813)) (node (lf 8265006124671490523280) (lf 35738356260913) (lf 24025874502) (lf 3424627))) (node (node (node (lf 1351813) (lf 12483436602) (lf 1351813) (lf 1351813)) (lf 11879686315) (lf 1053955576194228418) (lf 24830951474)) (node (node (lf 99516071190675) (lf 128657893703776) (lf 99516071190675) (lf 99516071190675)) (lf 11363464596172608782356) (lf 1531274456545771588) (lf 3211535)) (node (lf 6241361941) (lf 35738221977629) (lf 123709890977949) (lf 3178833)) (node (lf 3020234789) (lf 141300197728433) (lf 1071986469458493610) (lf 3383707))) (node (node (node (lf 1286289) (lf 98966247473176) (lf 1286289) (lf 1286289)) (lf 4228243499) (lf 14832738507) (lf 1711436585126035516)) (node (lf 204823) (lf 1396149972701069334) (lf 188021991850006) (lf 3211553)) (node (lf 4228128799) (lf 139100906021021) (lf 9298167940976811278492) (lf 3359067)) (node (lf 3154452519) (lf 13624713411) (lf 139104396091627) (lf 12482723845))) (node (node (node (lf 1433735) (lf 131952670539816) (lf 1433735) (lf 1433735)) (lf 62125695688745) (lf 14027448523) (lf 17249050817)) (node (lf 119307817394325) (lf 12416622761) (lf 1558296054712647706) (lf 3375413)) (node (lf 53330676293663) (lf 4362592287) (lf 123710025113761) (lf 3539301)) (node (lf 97318121808009) (lf 113263053914246) (lf 7584211023) (lf 139271)))) (node (node (node (node (lf 1597575) (lf 15704580202) (lf 1597575) (lf 1597575)) (lf 129204361715875) (lf 58829174300739) (lf 132507192107217)) (node (node (lf 10403094675) (lf 128655746220096) (lf 10403094675) (lf 10403094675)) (lf 434227) (lf 16175079633) (lf 3514795)) (node (lf 120409073901723) (lf 104466155389082) (lf 68725987057749) (lf 3408193)) (node (lf 2886000675) (lf 11806208975238779502624) (lf 1974505) (lf 3252619))) (node (node (node (lf 319495) (lf 14228267092) (lf 319495) (lf 319495)) (lf 11879686309) (lf 5167996997) (lf 1908953)) (node (node (lf 99516339658901) (lf 138554169589866) (lf 99516339658901) (lf 99516339658901)) (lf 103915996881045) (lf 12544200348022960848916) (lf 3326223)) (node (lf 12684861595) (lf 68723570810925) (lf 139103053766861) (lf 3375445)) (node (lf 95119098552483) (lf 7121298999747529801888) (lf 7584194667) (lf 3506559))) (node (node (node (lf 1417373) (lf 119856968712216) (lf 1417373) (lf 1417373)) (lf 11879702695) (lf 15906513101) (lf 140754468831452)) (node (lf 87421443301523) (lf 3825639449) (lf 15101272277) (lf 3309861)) (node (lf 10805829783) (lf 139101174472877) (lf 123710025195679) (lf 3342685)) (node (lf 385063) (lf 5704818755) (lf 139104127639725) (lf 14227767301))) (node (node (node (lf 1695919) (lf 116560312827956) (lf 1695919) (lf 1695919)) (lf 91880723694654925561987088) (lf 14966972619) (lf 17248952545)) (node (lf 6789122479188201341064) (lf 12953526425) (lf 122610245001371) (lf 3506485)) (node (lf 87045020344130017658339344) (lf 516155) (lf 9445746397716005191888) (lf 3457383)) (node (lf 8560081976655523119240) (lf 14564335813) (lf 7449960527) (lf 10201653272)))) (node (node (node (node (lf 873787397950718084) (lf 16912539772) (lf 873787397950718084) (lf 873787397950718084)) (lf 1053937981860438178) (lf 120410416455883) (lf 141303419117745)) (node (node (lf 29138736029715) (lf 123159530176596) (lf 29138736029715) (lf 29138736029715)) (lf 483379) (lf 5704933395) (lf 3211529)) (node (lf 981886983952629915) (lf 35738222026781) (lf 68725718556749) (lf 3178821)) (node (lf 11476967587) (lf 106115691421857) (lf 1925227) (lf 3375485))) (node (node (node (lf 1368199) (lf 15033573472) (lf 1368199) (lf 1368199)) (lf 15906218149) (lf 6241787981) (lf 17248886969)) (node (lf 6641530511650192507012) (lf 103366241058964) (lf 120960776315076) (lf 3375385)) (node (lf 14832378013) (lf 106115557187765) (lf 123709890928797) (lf 3490133)) (node (lf 6641602578041397330052) (lf 9445602264933327044768) (lf 7315742765) (lf 1089553))) (node (node (node (lf 385055) (lf 138548666662936) (lf 385055) (lf 385055)) (lf 12819226795) (lf 8707854109071898132676) (lf 3129454)) (node (lf 1253401) (lf 35737953542185) (lf 14564368537) (lf 3162411)) (node (lf 12819095707) (lf 7084401006900703232156) (lf 122610177917086) (lf 3440993)) (node (lf 1384489) (lf 14295802051) (lf 1135039063399415980) (lf 15033171973))) (node (node (node (lf 401425) (lf 131953475846196) (lf 401425) (lf 401425)) (lf 106114751783085) (lf 16040845519) (lf 1157563658807279808)) (node (lf 7969822190145161576584) (lf 34638576115739) (lf 120960977551514) (lf 3424567)) (node (lf 123708011454623) (lf 516127) (lf 9445746397715736690848) (lf 3285391)) (node (lf 1400875) (lf 15637979273) (lf 132507192090799) (lf 12080701492)))) (node (node (node (node (lf 303109) (lf 11275477032) (lf 303109) (lf 303109)) (lf 3288703013) (lf 120410416439491) (lf 9445818464107209818288)) (node (node (lf 46732801155093) (lf 123159932829786) (lf 46732801155093) (lf 46732801155093)) (lf 3959840787) (lf 6107586627) (lf 3260685)) (node (lf 4093878299) (lf 68723570860085) (lf 105181121517887267174711324) (lf 3244363)) (node (lf 29139809902627) (lf 141300197744817) (lf 131407546245291) (lf 3473789))) (node (node (node (lf 11342651529) (lf 16107315312) (lf 11342651529) (lf 11342651529)) (lf 3288719403) (lf 7315628109) (lf 68726792364093)) (node (lf 1677910035) (lf 1396149973103820838) (lf 990910679573102740) (lf 3162395)) (node (lf 8117414157133615939732) (lf 103916399665325) (lf 139103053717661) (lf 3424599)) (node (lf 810742502202318980) (lf 5033730115) (lf 68727060930637) (lf 11274616837))) (node (node (node (lf 1302673) (lf 116559507521576) (lf 1302673) (lf 1302673)) (lf 16040583343) (lf 5302214727) (lf 25636487230)) (node (lf 10330428900450345598996) (lf 106115288703145) (lf 1777817) (lf 3211569)) (node (lf 14966841503) (lf 1564735) (lf 193520556802080) (lf 3391845)) (node (lf 10920724719606218145828) (lf 1630279) (lf 1957999) (lf 16107044869))) (node (node (node (lf 1450129) (lf 119859250413626) (lf 1450129) (lf 1450129)) (lf 132503030833321) (lf 62128917192781) (lf 3219847)) (node (lf 50031738724379) (lf 11584834533905444192282) (lf 68725987057755) (lf 3359035)) (node (lf 123708011454617) (lf 105565935583390) (lf 23891640356) (lf 3457393)) (node (lf 10994736874783114616866) (lf 972891882010476680) (lf 131407344681134) (lf 12886007872))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x168a459c0b30975 0x1a2c3ce48b5878e 0x17245cc641116f 0x1e5435348bb8d4e) (w 0x22f6001805d0cfa 0xf2a45fc1cd039e 0xca432148c1883e 0x1962462c5b91187)) (q (w 0xcdc18548c786de 0x173c2e680549193 0x23360ce857e9197 0x1a62467c7a70de5) (w 0x234602286790f26 0x108c2d448d38006 0x19e633c800291ab 0x1a6a46bc5e10b11))) (q (q (w 0x1a9c33fc0450cfe 0x1a9e20e80548d37 0x15246cc25b0335 0x16942d582390892) (w 0x23761a388ca91b7 0x234246fc52f00a9 0x1cba468c0030356 0x1ba415348e18d26)) (q (w 0x238439d48e38d12 0x239e26284ab11cb 0x72c15f48e9813e 0x23b606382c091d7) (w 0x13ca477c68d0ec5 0x57c27948f18222 0x25425548f38616 0x23de3c0876e91eb)))) (q (q (q (w 0x32c45f48f98df2 0x112432748fb819a 0x23fe22484f691fb 0x166a480c5b30b31) (w 0x84c2d549038b5e 0x1c743c98716920b 0x7f611f81fc8e2f 0xe3438ec0d90581)) (q (w 0x1b9c38686f7054e 0x1e943d586930d16 0x111c47e4907851e 0x24261a4805491fb) (w 0x4f4485c45100a9 0x243625c84bb0566 0x1b9c487c7a70ed1 0xa4418f82a49223))) (q (q (w 0x24561a683b89227 0x1eaa254c4a90f9d 0x246639f89178f22 0x74154491b8cc2) (w 0x1a4c37f491d803e 0x191248fc2f90dff 0x1e9c3d2492189fe 0x249647786ec9247)) (q (w 0x1bba493c79b0e61 0xaa439b89298eb6 0x24b634787369257 0x7ca497c34f00a9) (w 0x1bc2498c2ed0506 0x1e9432c46f18d22 0x1a243b549338d26 0x1a343b185808d13))))) (q (q (q (q (w 0x1bb6010801f0dda 0x12c249ac79b0f31 0xf6425b44b18a1e 0x24e618c8644926f) (w 0x74256c4930959 0x1de4302493b8042 0xc2a49ec7a50d26 0x1e9432d493f8686)) (q (w 0x118c32b49418d26 0x250437349438986 0x1b063ca86c0928b 0x160235fc7930d7d) (w 0x1e9c38649478eba 0xf6c25b49498de6 0x19624a6c5331297 0x245c32c494f8bca))) (q (q (w 0x1aee3ad86ba92a3 0x1d7a4a9c5d300a9 0x1e6c374475f8f36 0x1c1e38383348dd3) (w 0x1c3a22ec45d0cad 0x23843d249558dd2 0x255e12d807091c3 0x16224acc9230ea5)) (q (w 0x17942c3495b8bca 0x257e45b873292bb 0x254a4b0c8b70dd5 0x7c2c049638ba2) (w 0x258432249658042 0x25a6491875c92cf 0x195a369c7910da5 0x1a4436a496b8be2)))) (q (q (q (w 0x25b61a686528dab 0x19024b7c111061d 0x1e6c3aa49718b72 0x1d8c4b247318e62) (w 0x25ce18f82fa8ec7 0x1a1e02e86870d5d 0x1abe16f8283075d 0x12c24bac3370561)) (q (w 0x190a258c021003a 0x8d415a49778b72 0x2cc48682b312f3 0x196a3dac7b50032) (w 0x24363e7893b11c2 0x1ed4486497b89ae 0x1eec174836912f6 0x238432b490d818e))) (q (q (w 0x1ed43e785e51276 0x1e9c39d497b85d2 0x239647284c292fb 0x1eea4bfc4df0c75) (w 0x1d8a4c0c0c709be 0x1f3c49d87350d1a 0xba44c0868d8f6a 0x1cfa39ac0c70f76)) (q (w 0x246426147638f22 0x26061b4865a8f6b 0xaa24c1c7a70eb9 0x7c00e828f0dda) (w 0x1f7a376c7350f86 0x24343e5867112f6 0x31c3dd87c30c56 0x243649187968e6b)))))) (q (q (q (q (q (w 0x9540ea497b8c82 0xc240fa81f3032e 0xfc07b83a1075a 0xaac188831f0f8e) (w 0x196c3d286930dce 0x1efc3e586670fc6 0xa3c15d82cd0596 0x7439a86290c56)) (q (w 0x1eec05e87b3003e 0xaee37682c9018e 0xb24063897f0f75 0x1eec26f868c8743) (w 0x16543df468d818e 0xe8434687c3059a 0xaee37682bb0592 0x1944159813b1195))) (q (q (w 0x1a3c3b243a18ca6 0x1bb61b486588d1b 0x196a39ac5b30fb5 0x94c30c476586de) (w 0x11544a949858c46 0x136c2bb4953826e 0xbac0bf80f6930f 0x11c423386209313)) (q (w 0x237e29888de9317 0x26363278651069e 0x1544c7c3510ca5 0x26342e985d111be) (w 0x264e22883dc9323 0x115402a853b0bb5 0x24be1a8892e932b 0x194c328853f12c5)))) (q (q (q (w 0xf1c22283dc932f 0x19761b1865c9333 0x404208840d11a5 0x7ec27384e501fe) (w 0x22e43b041f983f2 0x27c15341fb8afa 0x10461948644881b 0x19e24cdc5b30c81)) (q (w 0x27c25546798cf6 0x206c4cec4930cf7 0x1a64022499f89be 0x2686189838c8d33) (w 0xb02256c09f0959 0x31c16149a3851e 0x1a6e34d805c934b 0x15f233ec7950cf9))) (q (q (w 0x254437b47958b5e 0x189a4d4c2bf134f 0xda416049ab852e 0x26be2d98642935b) (w 0x38c37987a70d6d 0x16d41e8857c81c7 0x26ce28786409363 0x31c4dac3610581)) (q (w 0x26e624d8678936f 0x209a4ddc5ed0b11 0xd7c1b783b5067a 0x22de45b8760937b) (w 0x18124dfc1d90c09 0xe0c1db41dd83ba 0x1fc03e806100be 0x270e2f186569383))))) (q (q (q (q (w 0x271634987831355 0x143c255895f0c8d 0x17b42c349c78926 0x272e3ae857e9393) (w 0x1c4a4e6c7a50d26 0xd8c32d46918d22 0x273e21384f88e27 0x27462f189cd0cad)) (q (w 0x12aa4e9c5250ca5 0x16bc4e849d58926 0x275e4be86e693a3 0x13124ecc493094d) (w 0x1a4c39d89db818e 0x277e136860493bb 0x1cba4ebc9d7054d 0xacc41149dd93ba))) (q (q (w 0x239a4f0c095013e 0x239e05e80950926 0x239c06982e901f1 0x1f403d805f0fd6) (w 0x278e0e582c291cf 0x1bec34787430989 0xb24178881f13c6 0x354147808d01f2)) (q (w 0x1f403d805f0fd6 0x208c05e882f0926 0x278c474881a93c7 0x239c41180bd0926) (w 0x157a473c82f09f6 0x157a474c82b02da 0x131439d86930ea6 0xb124f1c0c702da)))) (q (q (q (w 0x1a3c37d81cb06d2 0x20ac06384c50e86 0xb9c171881b103e 0x2796164849305d2) (w 0xffc1e681a90b01 0x279e1ef808100f6 0x277604f89dd13a9 0x279441189e98926)) (q (w 0x239647289d493d7 0x1bbc347873713a9 0xa3c41781a90552 0x3c41788095103e) (w 0x279441189eb1036 0x13ec03e807b0592 0x1912347c8e7105e 0x27544f089e58622))) (q (q (w 0x210c349872f0f2e 0x155c4ed85250e76 0x13ec031805f0aaa 0x1a3c07b881b0926) (w 0x20bc03d88e700fa 0x1e6c3c245638ac6 0x1e0c313468f8e7a 0x1d6c37d473b8d26)) (q (w 0x7342c447838e86 0x2786185882691cf 0x18c02f85630aa9 0x177c2d1883a8ac7) (w 0x27b62e385fe93d7 0x1eac4f7c7910ed9 0x27ce3c886f693e3 0x27de15f89f58f56))))))) (q (q (q (q (q (q (w 0x1e124fcc3691302 0x72c31385890d12 0x27ee0e585888d13 0xaa24fec595103e) (w 0x23a440d49ff813e 0x15f2474c2e905c6 0x22d43ae8a018b5a 0x27f43b483dd0d26)) (q (w 0x1ee41ff8405079a 0x280e040807b0096 0x195a502c5ad0b45 0x1db43458a078f56) (w 0x28262f286568d17 0x1fc31086490c39 0x260c3794a0b8102 0x260e0d4857e8de7))) (q (q (w 0x206a506c3cd0975 0x2545064a0f82da 0xc442d68650941b 0x284e07d84e69423) (w 0xa9250ac28f0549 0x24d43aa4a178352 0x286e48686569433 0x24343224a1d8c82)) (q (w 0x28862fe85a2943f 0x1e94511c7a70ef1 0x287a513c603144b 0x14842ab4a298652) (w 0x158c031805f0aaa 0x1a4c3cb86408ac7 0xc7c32246938ed2 0x28b64b382a49457)))) (q (q (q (w 0x1d62517c5b10c81 0x27d416047598eb6 0x28c61b782970cb6 0x161a519c9590abd) (w 0x1d043b7c7810ede 0x1cfc4ed4a358986 0x28e63ab8a378f22 0x11c02584d30a85)) (q (w 0x1aa6354805c9477 0x28f616088fb057d 0x2452508ca110715 0x245603f807d05c6) (w 0xda451fc7830581 0x290606382d313b6 0x28ea521c5af0afd 0x24a41534a3b89b2))) (q (q (w 0x10942d449298e6e 0x291e3328576948b 0x130a524c7810efd 0xd8c4f04a4b87be) (w 0x10244f549e186be 0x1e9427286571386 0x19043cb87a70e8e 0x19bc41f85dd0b72)) (q (w 0x126442180490096 0x12c27d85470aee 0x158c040807d008e 0x25724f5ca3b1066) (w 0x29361ef85e50d16 0x3e440f82dd1035 0xffc20284b50b2a 0xb24040807d00f6))))) (q (q (q (q (w 0x198c41f8a3b149a 0x29364f586671056 0xe4431b80f9141d 0x12d42ca881f04da) (w 0x1f403d83ff080a 0x3ec4f08a4b0102 0x1cfc3a4870d09ce 0x1e943c8879b0f4e)) (q (w 0x12644c087ab0f52 0x20fc3258a3b09f6 0x20cc333882b0cc6 0x29344f58535106e) (w 0x25744f8865a93c3 0x207c2ca8404941f 0x1e043bf860504da 0x283c32d83df0f5a))) (q (q (w 0xda4040807b0bca 0x207a526c6510b5a 0x5b4136881b05e2 0x293e164838d0716) (w 0x293c31d85e513f9 0x1e443d3876d0e1a 0xda44c087ab0f4a 0x1e1a526ca4d0622)) (q (w 0x245e3138657122e 0x208c14784990bca 0x1f44de4a4f922a 0x293c41549bd80fe) (w 0x20ea526c833149a 0x177c30f85c70bda 0x188a527c08100fe 0x1840318a0b13da)))) (q (q (q (w 0x27b62c7808100fe 0x278451d8a4d107e 0x27864f58535106e 0x101420383d707cd) (w 0x20403d87eb00c6 0x1d0647b874093d7 0x27842a18a470a91 0x1f4023804b1476)) (q (w 0x16924f0c5630102 0x1c5437e4a0b8bbe 0x1e744f982c08dfb 0x48e091855e9477) (w 0x1a4e2dc869312b9 0xa3c20882cb1475 0x1dbc3d64a4786d2 0x1d6c3d786568edf))) (q (q (w 0x1e443b04a4d8e86 0x22e645c873294a3 0x15f2529c7910e65 0xffc3c883cd0ec2) (w 0x1a4c32083df0f3a 0x15a4337883f0b72 0x1a4e040807b09f6 0x152c34984d90aed)) (q (w 0x20403e80470096 0x134c349c8430ac6 0x13ec4b8884294ab 0x1ec1ef83fe94af) (w 0x1e6452b4a598102 0x295e2c3876b0f36 0x295c52c83cd03f5 0x13ec4218a550b72)))))) (q (q (q (q (q (w 0x295e136860894ab 0x187a52ac5e514a9 0x1e944c04a5b8c52 0x297e3cb8a5d8f4e) (w 0x163c4f54a618c82 0x295441f869314c7 0x27b2349c69309a6 0x27524f6c6930cc6)) (q (w 0x3bc40d4a5581b2 0x23a404a80d9017a 0x1d4c25584c50abe 0x1e443d387330e7e) (w 0x1f403d87ab0f4a 0x13ec32b87a58926 0x149441b883f0bca 0x2784295882f13da))) (q (q (w 0x1ccc4cf48e98d26 0x208c32b87ab0f22 0x27b441f85e511d2 0x2784295882f09f6) (w 0x1a344f347338d26 0x1654253881f0e6e 0xf7c52c8405079a 0x20403d85e5146a)) (q (w 0x20ea346c82f0926 0x1e941ef89c31406 0x208c2fe85e5146a 0x18403184fb0d1a) (w 0x20bc2498525106e 0x1ccc4f086930a56 0xa92346c9ed107e 0xa425e46938522)))) (q (q (q (w 0x1a3c2614733804a 0x4e44b147378c4e 0xf1c21347a5804a 0x20ee49282a4884f) (w 0x276a352c7930d49 0x260a347c9ab0d1e 0xd5a41dc1a91076 0x193c311813d0462)) (q (w 0x9401484ba91d3 0x255e01b8956924b 0xafa3c2c7850c4d 0x267e168829706c2) (w 0x26ae4418319111d 0xad415881390171 0x158422d84c293c3 0x14e429d805493cf))) (q (q (w 0x14fc29e805493db 0x9b41b1838a9407 0x296643188a91102 0x196a4a8c9510ed9) (w 0x48c3224a6586ee 0x48e3ce87570a2a 0xdf61bf806b06f9 0x8e409788fd00a9)) (q (w 0x194c1bfc4f309e2 0x13c2ec4a678a56 0xdbc17d4a6980a2 0x1db42c44a6b852e) (w 0x14c2eb4a6d8f22 0x4bc46d45d58baa 0x1dea2ebc30f0612 0x29be3028643126a))))) (q (q (q (q (w 0x29c633a848f0c41 0x226a539c4991129 0x288c3b44a758b72 0x288e23d83fe8ed3) (w 0x29de0a6812b0305 0x180c21a83bd07a5 0x1db43bf857d12ba 0x1eb43c887810ec2)) (q (w 0x288a53cc5e50f56 0x6640ea4a2387be 0x29f6109830894f7 0x9ba53fc5ed0cad) (w 0x181437081cf0446 0x1e3c2bf895b0c86 0x1d843b687990efe 0x1e443cd87810e32))) (q (q (w 0x1eac3d487ad14f2 0x199c44e85b90cae 0x17941c2882d0f9e 0x2a06114830894f3) (w 0x276a541c90d0c85 0x7040f64a859232 0x2a26063884c950f 0x3da545c4ff0c81)) (q (w 0x1822546c03f09be 0x24f432b4a8f8ab6 0x6660cc83089523 0x2a4e23d83df0809) (w 0x75c3388a791135 0x2a560cb81bc94f3 0x2ee047812d0175 0x1cfe3c8873f0989)))) (q (q (q (w 0x19424bfc59512fd 0x16e444e8a97867a 0x29e44bf4a998b5a 0x2a5453d81ec9537) (w 0x29dc0c1830f00d6 0xedc19b833b0672 0x17945484a7b8762 0x98c141889b1532)) (q (w 0x165431d84d914f6 0x29e4401882f0fa2 0x18944ed4a799536 0x2a46188830894f7) (w 0x1c6254cc2110611 0x1d4438d47198f1e 0x9bc21a86e507a6 0xa372c6050c06))) (q (q (w 0xef4372467d8cfa 0x1c6e1768a788dcb 0x225253cc153076d 0x1e644bb4a9b89fe) (w 0x12642614a9d8f36 0x1143a886a0953f 0x2a8627888948d43 0x26e04d8331054d)) (q (w 0x2a8e28a83310c89 0x172552c22d042d 0x82c18446a58d4a 0x2aa64658650954f) (w 0x2aae2e485cb00a9 0x254e32889530ca5 0xeca556c1590615 0x1e6c3b94aaf8256)))))))) (q (q (q (q (q (q (q (w 0x1bae3c886ea8ee7 0x168427b4ab1854a 0x2ad601f80f89567 0x1b923bac7810ee9) (w 0x73c2be86430446 0x256c2dc857f12ba 0xb3c47646e58bca 0x16a255cc84d156f)) (q (w 0x108423c4abb8416 0x2afe4ed884c957b 0x2b0630d846b0c45 0x2b0e23b84690c41) (w 0x152562ca250cb1 0x25d45348455036a 0xcf41d086510ca6 0x199c372889c8743))) (q (q (w 0xe140eb882d0f9e 0x1eac3c8876d0ec2 0x1dfc3d4879b0f32 0x179432f87ad0f02) (w 0x1b92563c71b06be 0xe140eb882d0f9e 0x1eac3c8876d0ec2 0x1dfc3d4879b0f32)) (q (w 0x179432f87ad0f02 0x2ae2372c71b06be 0xe84437828f12fe 0x1bdc176882f0fa2) (w 0x179432f87ab0f22 0x226c563871b06be 0xe84372889c8743 0xcf44e943a19136)))) (q (q (q (w 0x13ec27f8aa08dcb 0x1ea43cd87990c82 0x254c1dc46f78cb6 0x136444b4761867a) (w 0x2b0c3b0889d0dee 0x262c560863b0b5a 0xe8414186710b22 0x1c41af87d105da)) (q (w 0x200c417837906f6 0xfc07b43a18e36 0x5b416c838c8def 0x1d8611382888e37) (w 0x1db60d881b5042d 0x109a3bfc0291331 0x9405d4427888a 0x1e0603e8a768177))) (q (q (w 0x6ea0dbc027036d 0x9c0dc41bb804e 0x6f601381bc8373 0x7521eec02907b9) (w 0x1f40c241d5806e 0x6fe01381be830b 0x352144c07f0511 0xdc0e940d5806a)) (q (w 0x34601a80d083a7 0x60a069c03501a5 0x8640fe418380fa 0x61e03e818683fb) (w 0x602020c0330081 0x1fc146418180fa 0xa2e03f828a8433 0xa1a142c07f0509))))) (q (q (q (q (w 0x9405c428780fe 0x2de01280b68173 0xf9a146c0810921 0xa44c943e78072) (w 0x1e6633389148923 0x25d23b0c07f0ec1 0x199c54b491585c6 0x264e1148a9492a7)) (q (w 0x120a051c01d0145 0x6c01e448380f2 0x120603c8480807b 0x6b21e9c02107a5) (w 0x1dc13741ad803e 0x29600e80a484df 0x5ba0b8c07502e1 0x1dc138416f80ea))) (q (q (w 0x9ce03b827284e3 0x25fa4ccc2f11519 0x134c531497f85e2 0x2646335899094c7) (w 0x23ea45fc02f117d 0xb3c48348fb805a 0x1a063408002920f 0xa341c6830005)) (q (w 0x1a7c02240038d0a 0x1a7634e80448d0b 0x172022c6a30089 0x1ab402e469f8d56) (w 0x64e365819280bb 0x1192220c7230881 0x1e2431344658e4a 0x1aae3c386268d47)))) (q (q (q (w 0x189a356c78b0c4d 0x1d6c3a146278f1a 0x11963ad84648d97 0x1c1235ec7150d79) (w 0x1c540c947058e2a 0x1c563d387468327 0x1d22380c79b0e01 0x1e6c22047238f36)) (q (w 0x1c963cd87848883 0x1b5a355c7910d55 0x1e3c35946d78f26 0x1b363c786cc8d67) (w 0x1b8a340c78f0d01 0x1ddc39546e38eee 0x1a0e3bb86828e57 0x1a7a342c7770d09))) (q (q (w 0x1d4402e469f8eee 0xe385800280bb 0x5a022c70b0089 0x1a400b4035806a) (w 0x1c2e3d9801680d3 0x5a019c033002d 0xe400b4037806e 0x19603280168073)) (q (w 0x5a033c067002d 0x1fac00b47438fd2 0x1d2640380168e8f 0x5a3a8c7fb002d) (w 0x1fbc00b475b8fe6 0x1e163fb80168eef 0x5a3c3c80f002d 0x205c00b47899016)))))) (q (q (q (q (q (w 0x1e363ff80168f17 0x5a3c7c803002d 0x2c03840179026 0x3600680708017) (w 0xf2007c00f00e1 0x102015c0730056 0x9343b0403d8046 0x1c601389928083)) (q (w 0xca00cc0190e15 0x1edc3a140338046 0x1d0e3dc87468e17 0x1d423a3c7d50e91) (w 0x1f043ad47498f92 0x1d6e3de87768ea3 0x1e1a3b0c7c50f09 0x1f643c447778fba))) (q (q (w 0x1e1e3f2878a8f0b 0x1e3a3c4c7cd0f19 0x1f8400b478b8fa2 0x1e360d3857e802f) (w 0x72c15f89490715 0x1e3e14b836105a2 0x16aa0dbc229036d 0xf2a3c8c5a3045a)) (q (w 0xb5c50b47938846 0x8d40dc479b8522 0x2b43d3c2b50566 0x14b43c880548f67) (w 0x6a448947b789d2 0x6de0cb81b68fab 0x1f762d187910bb9 0x190a3f2c4c10585)))) (q (q (q (w 0x16e43ea87e992c2 0x443d947eb863e 0xf1c1ec87dc8f67 0x21cc27f88708fdf) (w 0x1fce4b88643063e 0x1ede2b185290f6d 0x1fca3fbc0c7109d 0xb4c42247f38b72)) (q (w 0xfdc07c47fb85a2 0x200e1eb83fe8fff 0x201e03480650aa9 0x15462a9806d0aa1) (w 0x154e01380250569 0x17f4405c06b0aa9 0x16cc456480f88ee 0x260443d48138b72))) (q (q (w 0x25262d9857c902f 0x264e031805f0aa9 0x166250bc1590225 0x1d9440b4a778bc2) (w 0x2a363b28848902f 0xf2a54ac15d01a5 0x85254bc47308de 0x1bc23785ab0f22)) (q (w 0x2ae655585a29543 0x2b1e12c825d0335 0x2b2625a83c709ed 0xaca565c0c70991) (w 0x1a6a566c0b50696 0x175a567c47f08fa 0x11cc2024ad18426 0xa5c15f4ad388d2))))) (q (q (q (q (w 0x1e6e189879a95ab 0x22ea56bc4990989 0x25143cd46c18d82 0x294c3a54ad986c6) (w 0x129a56dc4e70956 0x1c9256ec50d07a2 0x1ea43b24adf8522 0x2b8e2498adf15c3)) (q (w 0x193a572c6850d91 0x23f41e5845308a2 0x2ba639287a895cf 0xd444654aeb8eca) (w 0x2baa576c64f0ca6 0xa4457188950932 0x10542db878c95d7 0xa74340871f0d3a))) (q (q (w 0x2bbe3af845f0e4a 0x1ebc32d82f70e49 0x40457784c30d96 0x13941e883cf01fe) (w 0x249c39184a709ce 0x21c427e849515c2 0x21cc3e187f51042 0xbde575886f10b2)) (q (w 0x514043811b0205 0xf442f2848295d7 0x139c3a58a53094e 0x1a7c39686c515d6) (w 0x116c0a2824b0d0e 0x15742af865b0cae 0x1d543d484c3098a 0x13f441287f90e7a)))) (q (q (q (w 0x21f4440887f092a 0xa4c34086c2828b 0x13140a487250206 0x92c360810295d7) (w 0x195c2af814708c2 0x25f43d787530cb6 0x28404c8aeb0d96 0x275427384e5079e)) (q (w 0x5144938723094e 0x21ac43f84fd092a 0x21f43e387f9104a 0x1e3a0a2c2f71102) (w 0x343a342f784da 0x1186419800f0016 0x1e3e3918aeb09cd 0x20ce465892f0ca1))) (q (q (w 0x2bbe576853f0a7a 0x2bc603c80750ac1 0x196a579c6b30d39 0x126457ac7250f52) (w 0x2be608088d295ef 0x1eac57dc2970d55 0x2bfe1b7865b15fb 0x2a3c1c74b018932)) (q (w 0x16b42e3887704da 0x13ec329864f0622 0x29434186b4951f 0x70c063831d0d07) (w 0xafc16086930552 0x126c24e836f059a 0x1eac37589f30d56 0x21c40d482910eca))))))) (q (q (q (q (q (q (w 0x2c043e9880510c2 0xdc434d48058946 0x20140a24b0386e6 0x1ea432b414585ea) (w 0x245e2f68916900b 0x1b0a582c36f0581 0x50c08280a50d66 0x1c6c1c6811b0106)) (q (w 0x18ea08dc2a705f6 0xb5c1c54b0785de 0x27d456a4b0984da 0x1d941b782cd0396) (w 0x2c3634887b09617 0x2c3e04f84fd0955 0xa92588c1cb1375 0x187a0d2c31b034a))) (q (q (w 0xc4c153461f88f6 0x2c5624f87249627 0x1ba42c08a0d0551 0x19fa506c1a90ebe) (w 0x2c5e2c088bb087a 0x19ea250c4a10d01 0x1602495c09f1256 0x692252c2a9094a)) (q (w 0x143433f41a58522 0x1c143d84b198a22 0x2c7624a8ae89637 0x14ac58fc4d30971) (w 0x13dc0478a169643 0x2c8409c805511fa 0x193c11c873314ce 0xbea533c52b0ca6)))) (q (q (q (w 0x2c8632d8b1b9636 0xd5c27989bd01f6 0xc4417a80471326 0x14ac329864f0472) (w 0x2c8e2378426808f 0xa4417a804714cd 0x14bc2988832808f 0x274444c883395da)) (q (w 0x2b6444489911136 0x2c963e8882f0352 0xdfe329837f0c9d 0x11e0238b2510bd) (w 0x147a38ec2910e39 0x158421b80450e9e 0x147e3f188410abe 0xbbc25d87ff0c75))) (q (q (w 0x58c38e885709ae 0xc6c28f836f012a 0x1d6434982a9063a 0x1eac3d786eb13e6) (w 0x2b6444981a90522 0xb343b28869113a 0xc4c08d431b90d2 0x1eac375829106c6)) (q (w 0x1ec434887a90e02 0x1384023831a8237 0x6a42c24047828a 0x147e0d489d08637) (w 0x6a44c185f3162d 0x16ec23f86028e3b 0xa9c08e82fa8fff 0x3c005803693a3))))) (q (q (q (q (w 0x41411f86c0962f 0xbe4153838b0106 0xa441b1831305f6 0x1ea438087ab0dd6) (w 0xa9a11fc7b10d22 0xa4418e86c18142 0x2c9e24986aa964b 0x2ca632b87ab0522)) (q (w 0x102c2dd847f0881 0x1a141e782710a1a 0x1b0c36286810dc6 0x16c041818d020a) (w 0xbec17c8693054e 0xd8c189823f0716 0x1a443d487010522 0x1eac3758b250f62))) (q (q (w 0xc4c0b3838c847f 0x110624984c48817 0x1a4c20581ab047d 0x1fc43df881d09c2) (w 0x1eac375831306c6 0x196c16587b10d22 0x169211fc85d06c6 0x99c567440b8412)) (q (w 0x15fa133c6050c06 0x14c44c746e38b5a 0x2c964918764931f 0x29442bf4b2b8dce) (w 0x117622e855c965b 0x916122824903bd 0x1ea2124c73b1395 0x2b8c02349cb95be)))) (q (q (q (w 0x2cbe249873a808f 0x26342d6857f0eba 0x20dc3ec82910352 0x2b6656c888c9663) (w 0x225a598c8631662 0x22ac41b8b3114ce 0x11e0a282f5008e 0x208c3e286e31319)) (q (w 0x2cce2f288769663 0x178c30281d915a9 0x2cc42d6887710ea 0x1f144c689911066) (w 0x163c4744b359046 0x15744b1847b0ca2 0x208c3e284fb0a62 0x23a4371864e91d3))) (q (q (w 0x9b450889de8dc7 0x284614f867891d3 0x1a642be86ab077e 0x21d408c89b10b32) (w 0x1f142d685c712c6 0x20843fa88230f86 0xf4434d4b3794a2 0x5ac132845b1673)) (q (w 0xe2c2ae89d902ce 0x193c18884fb071a 0x6840d38b370ca2 0xbd447488770dc6) (w 0x294441087f50f86 0x124c261886d14a6 0x1b8c59948e98ec6 0x1a641e78a108dc7)))))) (q (q (q (q (q (w 0x4644d8857d0d56 0x16b42e3896310ea 0x1fd441187c30f8a 0x187a508ca511042) (w 0x13ec46f855d0462 0x1f1450886510c9e 0x2b3c2ae461f9046 0x21d418b8167151e)) (q (w 0x17ac2f1838b0722 0x69c30f887704da 0x23a42ef86e30342 0x20843fa87c305ea) (w 0x1ebc3ac87a90ee6 0x2cd443687b10d22 0x29444f987ad1492 0x686249865b0f56))) (q (q (w 0x294452481dd1661 0x178c32c87ab0f5a 0x20cc2d6887710ea 0x208c3e2898d1322) (w 0x187e168886c83bb 0x21641b781a103ba 0x21ba0d0c87910e6 0x208c43c81a114ce)) (q (w 0x11e17a8145008e 0x1e740a2c6eb0fa9 0x7763da896a8343 0x26624b80990955) (w 0x1e5a371c0a10555 0x23a651587b59282 0x247c3734a118a1e 0x2bd248fc1a5043a)))) (q (q (q (w 0x1b140824a8f8926 0x69415386850106 0x21c2624b318522 0x67c4694b35893a) (w 0x38259bc693034a 0xaaa070c6ef0d76 0x2bcc05246bb8352 0x247e148891e8ddf)) (q (w 0x26e55189610135 0xbec0a485131661 0x24d438082c11456 0x1eac3d486eb13e6) (w 0x1384148831f0cb6 0x2742579c82d0f9e 0x1e743cb86eb0dfe 0xc7c57986ff9546))) (q (q (w 0x120c2b049d18522 0x1640a181ff0b62 0x2cc439486db00ae 0xa4418f86fe80b3) (w 0x19fc35080588287 0xbec17c819f15e2 0x1c043ac891d0d26 0x1eac3d487af0dd6)) (q (w 0x190c289891f0cb6 0x50c148831f1456 0x13840d0c1a100b3 0x66c03581d28dff) (w 0x2bce237819d0aaa 0x7fa37fc2cd0dfd 0x1b1408289af00ae 0x144c35086850db6))))) (q (q (q (q (w 0xbe410d818d0106 0x1a4c1538a2b05f6 0x1ea437589350e02 0xc7c0a1865b0f56) (w 0x50e3df881d0522 0xaaa59dc00d0ea1 0x13cc27b875115e6 0x12dc56480950152)) (q (w 0x2112564c4d70972 0x7dc5648af3859e 0xbec17c84fb01f6 0x1bac49a87011456) (w 0x50c32d87ab0f52 0xc7c1b786ff10be 0x2b8c2708291008e 0x146c342874c8287))) (q (q (w 0xa9c37587028a37 0x146c090812705f6 0x28ac321843f123e 0x1f5c3da8291063e) (w 0x218c1b782cd106a 0x2b8c27080470286 0x5240438104824f 0x1143f38002810f)) (q (w 0x23a2001c4150e42 0x25143ea414389fe 0x50a0a4c04706de 0x218c43086ff86de) (w 0x49c02381490e9b 0x1ed62878a9a8293 0x11c3a682cd0291 0x343b04127824e)))) (q (q (q (w 0x526411800b001e 0x1d3618c816d0719 0x1a6a3f3c5c50c85 0x157422e83210872) (w 0xdc41b986450c82 0xd8c3a6491f8cb6 0x251614b8b048e9b 0x2b923c6c5c50f19)) (q (w 0x157c2ae816f0872 0xdbc0e582c7019a 0x2a6e41087c3052e 0xdbc14b82d511d9) (w 0x24e419083231536 0x2a6e49a86450c82 0x239a133c5eb04cd 0x2b2645d81ff0be2))) (q (q (w 0x2b2402d82670905 0xbec17f85610c7e 0x26ec168808702de 0x1fd40e582bf058e) (w 0x1ca4363836f052e 0x1a6436b86bf0cfe 0x144c3e188210a2a 0xa5c0e582c7019a)) (q (w 0x87417c405b86de 0x16c10ec3210c86 0x166202dc29706de 0x18fc0ff85ef081e) (w 0xbec17f86791176 0x2fc04381c3038e 0xb541608ad50186 0x1a6435f86d700b6))))))))) (q (q (q (q (q (q (q (q (w 0xa5c1b7821d0cfe 0x1d6454d85130a2a 0x24d438087731492 0x1eb43d789f313de) (w 0x13843b287ab0f52 0x1fd43e1887310b2 0x16e09380471042 0x1ebc4f987591535)) (q (w 0x13fc3b287ab0f52 0x2164439805b10e2 0x2da023c047024e 0x78202dc12d011e) (w 0x1a7c36440bf8352 0x56427b40c382de 0x5be1b788ec824f 0x1c6a133c2d70235))) (q (q (w 0x13c217fc3630626 0x16f43024127824e 0x103e2f288908643 0x2943588b150cf1) (w 0xd8c1898b088bdf 0x1a7e4a0870c8c7f 0x46a358c4930985 0x128c270811b8596)) (q (w 0xa9c0c785ee8d93 0x3fc17c82cb13f2 0xd8c38082fb0202 0x1b2443082910626) (w 0x1ec4375869105fe 0x1efc32d87ab0f52 0x199c42e83630fe2 0x128c585804710d2)))) (q (q (q (w 0x8fc58e88608203 0x21741b182910cb6 0x21a4080885f0cce 0x2cda080c0471616) (w 0x1c942d888110936 0x1a6417e86d703fe 0xdcc1b88af11662 0x190c0cf80970a26)) (q (w 0xa9c0d28a2b00b2 0x1c043ac8913123a 0x1ea43d786eb126a 0xb6c04d87650f56) (w 0x19c4080831f0522 0x25da02cc4e1008e 0x25435d409b863e 0x215426b819f8972))) (q (q (w 0x1e4567423f8522 0x13ec2dc823e86e3 0x1bac49a8a2b0c86 0x1643b287ab0f52) (w 0x11c3388101063e 0x1ea449a87f280b3 0x19c437f88a2847f 0xdce023810100b2)) (q (w 0x1641b9823f1412 0x126c26140598202 0xdbc0a181a0847f 0x13ec0cf41a185b6) (w 0x24d44258a2b09ae 0x1eac3d482670dd6 0x6841b781430cb6 0x164251831f0522))))) (q (q (q (q (w 0x143c53a40598202 0xa9a0cfca2b0c86 0xb6c20641a192c2 0x1ea449a819e84cf) (w 0x27420cfc31f0cb6 0x50c444889505ae 0xdbc0cf86711422 0x166080804700b2)) (q (w 0x67e18f8a9d0f51 0x196a16dc9350de9 0x111427b419f833e 0x2174251811a86e7) (w 0x67c433865b0ce2 0x404023836f0286 0x2c943cb411b80b2 0x17be2878a2b0287))) (q (q (w 0x40402c811b10be 0xb5c34f8a5880b3 0x198c44683630626 0x40643182f50cce) (w 0x1faa08dc6eb054d 0x22ac43188a9059a 0x40602c80470202 0x218c080867115b1)) (q (w 0x12e202cc04700b2 0x13ec25c41018a56 0x59c13288ba8d77 0x7142c442658cfe) (w 0xb740b68390838b 0x19fc2dd86088d93 0x17ac2f488bb06e2 0x17a641087f50f86)))) (q (q (q (w 0x1a5c01581c703c5 0x181c23f8acf0cfe 0x20843fa87c30bd2 0x1eb452487ab0da6) (w 0xe2c18a83170d92 0x2164136839102ce 0xd8c32d87b10d22 0x216443688730c3e)) (q (w 0x21e4333866310ee 0x19020e3c059008e 0x15fa18ac55d1432 0xc5e4ad85b9137e) (w 0x1d8c5298a550881 0x27bc52883168bd3 0x1eac2f287ad1492 0x71c43b836f0cb6))) (q (q (w 0x19122f5c05910b2 0xe2a191c5150646 0x16042c481d903b6 0xb7616e874c83b7) (w 0x16942d182090d4d 0x17b443a88b50ec2 0x12dc41187c50bbe 0x135c25c80b10152)) (q (w 0xf340ed884709f6 0xb7442384d7096e 0x13fc2d6886f10e2 0x24e432184fb0a1e) (w 0x29444f789350d22 0x196c3d587a90f62 0xd8c18c887310b2 0x71c2f5867110da)))))) (q (q (q (q (q (w 0xc6a023c04700b2 0x1b8a02cc3d10b76 0x1cb20e3c291063a 0x1a5401541db808a) (w 0xb4263402b8d4a 0x14d4329431d8062 0x1f404085768bd7 0x2aa41a789ec8c13)) (q (w 0x14d425c434f95da 0x2042b185788c3f 0x14d425f456380fa 0x1a5601280290fa2) (w 0x181a2b1c5630c11 0x270a304c07900ee 0xd3a34bc79512d2 0x290a1a7caed0a76))) (q (q (w 0x148425c46a78352 0x1b5e11c83568d93 0x2182371c49310bd 0x124c24c885f14ce) (w 0x207c1a78865122e 0xa4417a86650f82 0x187c593885e8dff 0x1eac37582a7012a)) (q (w 0xc4c1b182910cb6 0x217416586ff10ba 0xb64206470d8dfe 0x133c422885f081b) (w 0x1eac375870d09ba 0x21741b183130cb6 0x1ab237fc2910dfe 0x1bfc434470d925a)))) (q (q (q (w 0x1e8a37fc0471616 0x1c54272471b8e0a 0xb340a2474d8f2e 0x5161b7865b0f56) (w 0xaec48e80e10f75 0x146a00dc01d0036 0x24cc3cb40e18242 0x5160a286fe8a37)) (q (w 0x1efe0c6821b03fd 0x514433836f033d 0x125427341458dfe 0x1cec37382a8833f) (w 0x9401484be8dff 0x1fce0bf80f88fd7 0x24b6006800f0069 0xa9a484cacd1211))) (q (q (w 0x25d204bc097052a 0x230c0d6429585c2 0x1a8436f86cf04de 0x10ec12081290cfe) (w 0x182430282230316 0x256c18b86410c86 0x29242bf857d12ca 0x1eb452889ef126a)) (q (w 0x17942dc87ab0f52 0x1f9a094c5e50cae 0x68c4684223865e 0x9be14986aa8483) (w 0x20dc006800b0f09 0xf4e21783d2862f 0x277a36fc1530301 0x1dea3f3c65d144a))))) (q (q (q (q (w 0x230a468c9df0ebe 0x24ce1b4828f1476 0x2a924b0c1a91659 0x2596185830d04ae) (w 0x72c3ae890f12b5 0x8ac18749779306 0x8ac1ae49bf8616 0x1bd24e8c30b061e)) (q (w 0x27e616088e391c6 0x15f2508c7250de9 0x123c2bc4a1994a2 0x290e1e283e69477) (w 0x2c3a52ac48f0809 0x114c02a4a59892a 0x194c3278345068e 0x193a53aca670a56))) (q (q (w 0xd1c501805508a6 0xe2406f4a9b868a 0x1ce446786bd0582 0xd5448543898e5e) (w 0x1ce6328864f06a6 0x242e1a9835500a9 0x22f61f083e31179 0x162a54ec58f080d)) (q (w 0x176a552c4c70e82 0xaca564c051009e 0x2b661748acf8166 0x1d1a571c1ab0afd) (w 0x110424c878b14ce 0xb0437d86cb13b6 0x240038005018e 0x11bc27b47b98f72)))) (q (q (q (w 0x2c1639d879695cb 0x234e1e883cf11a5 0x157a584c1a90ea1 0x5b44ce8b0b8e62) (w 0x27c4eb89da961f 0x1fa415349d78926 0x9c14181f48fd3 0xda415f4b1d8046)) (q (w 0x2cb629584bc964b 0x13ec28787330f15 0x1cce0048007000a 0x197a598c2110b49) (w 0x10dc4ec4b378bbe 0x19b44e94435886a 0x1d1c24a84aa886f 0x1c00284fb0a4a))) (q (q (w 0x17843444b3d8012 0x2d0617182b4967f 0x94013834d056d 0x940138b409687) (w 0x2d1608784f29683 0xcce34287090665 0x104a5a3c0cd0989 0x1ccc4744b49877e)) (q (w 0x143ec8b410ec2 0x1f241b78009000e 0x1fce26e87f28e67 0x8c16482cf0f7a) (w 0x4a400b48e9804a 0x2400380051697 0x2d3e25d878a969b 0x2d3631d858f1699))))))) (q (q (q (q (q (q (w 0xb0437a86e90fa9 0x1d444748297018e 0x1d6c0048007000a 0x1c00282ed05de) (w 0x19cc1b78b4d0012 0x31c04f89f8969b 0x133c26e87d10eb6 0x240038005169a)) (q (w 0x23a418f836f052e 0x23a45a087c491d3 0x1a52399c7c90e66 0x1c002878b099e) (w 0x5d406a48e98012 0x1417780f901ea 0x1ee24fcc0250046 0x1ee63e4836f052e))) (q (q (w 0x1f261b78297151d 0x2d063de84df13f1 0x1d845a082cf0f71 0x1ccc3c386671686) (w 0x1cce00280070012 0x1bee37d86cb13b5 0x1c3c584d10d29 0x1c2234ac0050012)) (q (w 0xc2a19ac3350d0a 0x1c26273835f01f6 0x9459647b98cb6 0x10ec3204b2d8052) (w 0x1b9a18dc5c30636 0xa3c0d482a9165e 0x2c72597c09f059e 0x2cbc3e082ed0b22)))) (q (q (q (w 0x24543b081290fc2 0x1400480270e66 0x163c31d47c1800e 0x137c5a587e18ce2) (w 0xbbc0048007000a 0x27623e0c7c10f7a 0x134c4924b1d8a1e 0x243e089258f16)) (q (w 0x1c223e0c007000a 0x1d1437e82c10e46 0x1d1c24c84c50e7a 0x31c4f4878b165a) (w 0x240038005059e 0x137c3de4709851e 0x24543b08709165f 0x1c0028009004e))) (q (q (w 0xcf4333865309f6 0x13ec4f487d08e13 0x1c244fc875b0976 0x24543b08029004a) (w 0xcf43338653004e 0x1c00487c10f0e 0x2772384c733000a 0x19943294733892a)) (q (w 0x1418883290f0e 0x26b23b0c009000e 0x27c15386e7119e 0xa401284bf0fa2) (w 0xca4063828f0596 0x26723e0c7090f9a 0x13ec5a7809f1252 0xb2c01480250f82))))) (q (q (q (q (w 0x243c38329051e 0x1c243e68005000e 0xe2459e402989b2 0x1c243e682cb0ec2) (w 0x23a404f80c7051e 0xa447489d70052 0xa3c38487cd0596 0x1adc4be84408053)) (q (w 0x5b4165809f01be 0xe2606387090f9a 0x2cb43a384991481 0x1c00283890f16) (w 0xa43ec828f0012 0x10421c4c7090f9a 0x143c15386eb0f3a 0x1e1c4928329013e))) (q (q (w 0x1401487d90712 0x1f341658009000e 0x1a02014c28f0e12 0x53c06a4389879e) (w 0x1407a80f9029f 0x2c2235bc0250046 0x144b382a505e2 0xa3c1658009000e)) (q (w 0x13ec38487cd0652 0xa43de86b70fd6 0x128c26886950f0e 0x1ef40048007000a) (w 0xc2c3a446958052 0xb2c1b089a08ec3 0x1b0619386c08f83 0xafa3ecc3290715)))) (q (q (q (w 0xa3c16581cb1422 0x1d4434a87d10926 0x1ef426e86b705e2 0x2400380050052) (w 0x1a5638487cd06d2 0xa9415f81d90fb1 0x1ec437589f30d22 0xda414782cb0f56)) (q (w 0x97c1c046b78652 0x1f0418887608fa3 0x240038005071a 0x1d8638487cd0596) (w 0x1d823ecc50f1455 0x58c0c28151029a 0x64c19282008ec3 0xa9410f838a8327))) (q (q (w 0x1d840784201864a 0x9401182c1017a 0x1c243e682cb009a 0x1a5401487bd051e) (w 0x1363d589808047 0x26043e6469593e6 0xa459747618e12 0x1c2434a87cc8053)) (q (w 0x1ec434880228f7b 0xda401487bd0ec2 0x12aa011c7090f9a 0x1912014c4950a0a) (w 0xb242a947618a0a 0xb122a9c0230f8a 0x26043d580c713e6 0xba43a8875b0396)))))) (q (q (q (q (q (w 0x1c004855305ce 0x1c243e68369000a 0x1f140128027056a 0x31c22040058046) (w 0xa6c24b8724800f 0x8e49a870e8013 0x96136832914dd 0x168a013c1470cb5)) (q (w 0x125e278814788ee 0x154e21085f50b45 0x7c206fc16d01bd 0x17b432c47098382) (w 0x1ef63b184408e1f 0x15d23e2c79d1185 0xcac321460f8c1e 0x164431d47cd8b8a))) (q (q (w 0x23a626c87e08fd7 0xa4e0d182930551 0x16221a7c66d069d 0x902122c1c9048a) (w 0x197a120c3d1079e 0x141a7492586da 0x24a609d82b2869f 0xb8c33389678ca6)) (q (w 0xa341ff49a186aa 0xf7432986650c72 0x6e415b80b50276 0xe4019806905ce) (w 0x7ca4d6c00506aa 0x26b415881b90b2a 0x19c01989a10512 0xd542e385cd0b9e)))) (q (q (q (w 0x1401b87431196 0xadc17381b8806f 0x26b609d89a18566 0x1944002896712c5) (w 0x259e3a1866b069a 0xada4fcc1310229 0x19444b1813b0372 0xb7c3a1866b069a)) (q (w 0xd34329800512ce 0x174c32849678cd6 0xd34335896714df 0xd3409b86528cd7) (w 0x2c2617183b892cf 0xac24b3c34d12ce 0x194422a85d9046e 0x1d0c4b38aa90cd6))) (q (q (w 0x194c002834d05c6 0x11542ec4967869a 0x194401b8233165b 0x259c335834d12da) (w 0x19ae1148214806f 0x109201bc667006d 0x13540784967888a 0x2cf626a80b6965f)) (q (w 0x232a46ec00511b9 0x1446d48cb800a 0x156002805491b7 0x264246fc00511bd) (w 0x144974991800a 0x258e0028962925f 0x265a4cac0051329 0x144f04997800a))))) (q (q (q (q (w 0x2aae0028aaa93c3 0x27b22ebc0050bad 0x1450149ed800a 0xe600280389407) (w 0xd2034c00500d1 0x140324035800a 0x1ede00287b680cb 0x201a55cc0051571)) (q (w 0x140334807800a 0x2b460028ad080cf 0x2c5a576c00515d9 0x144c64b17800a) (w 0x20ce0028832931b 0x2bba1bfc00506fd 0x145544aef800a 0x24b6002892c9553))) (q (q (w 0x2422485c0051215 0x1454d4909800a 0x29d60028a749537 0x8fa002c0050e71) (w 0x9ac34d423f877a 0x5ac288855e877b 0x11fc286855c8e73 0xa3c16582be88ff)) (q (w 0x2d0e14787369683 0x34007800b0eb5 0x1cc44ea475b9036 0x13ca398c0a10e72) (w 0x2d408a4ae595ca 0xa643404b4d815a 0x19d42bc4b4f8012 0x29442c04675891e)))) (q (q (q (w 0x232c1aa865296a3 0x193c1a3896296a7 0xd143284b558ca6 0x14ec4f6896316af) (w 0x127c2504b5996aa 0x115409e8054893f 0x2d6e01e84008943 0x2d7617382e90079)) (q (w 0xc3c09e822b00a9 0x23642eb4b5f8616 0x15246cc59d046e 0xd0402a4b618472) (w 0x2d961588b63867e 0xad4158813916c1 0x2d9e10985a896c3 0x1f925b4cb111105))) (q (q (w 0x16bc2cc47e58c4a 0x2db61a1830896d7 0x101a5b7c2830c35 0x12e25b8c4051486) (w 0x23406a4b738166 0x276a5bac0f901ee 0x16440f94b778e7a 0x7040e5881f05da)) (q (w 0x23b25bcc07f00f6 0x13da5bdc7250dea 0x4a44214b7d8222 0x5b45194b7f8cca) (w 0x8e011838c9703 0x7ea5c1c5050c81 0x1ca42414b858b72 0x76e0ed8482970f)))))))) (q (q (q (q (q (q (q (w 0xc325c4c5c30c81 0x5942af4b8b8222 0x158e26c856282cb 0x23b25c6c42309e1) (w 0xc643214b8f86d2 0x2dfc337883e9723 0x25f4491894296ff 0x31606284c49287)) (q (w 0x258646189610f39 0xca414788e3171d 0x158a5c9c2d3013e 0x1024502456396fe) (w 0x9a613483bc940b 0xcb41dec5190c89 0xca414782a696ff 0x2e5e0ea81ea972b))) (q (q (w 0x5b44a087530ac1 0x2e663b1804c9283 0x2e6e202863303e5 0x256c1ef81c10b2a) (w 0x197c3d589ef12ba 0x20403f807b0bca 0x7045cd4b9d86d2 0x1ec2c3858907be)) (q (w 0x16444f7808100fe 0x206c17881f29737 0xa3c5a088ed0382 0x27cc03f807b0596) (w 0x20fc5cd87aa973f 0x171c3274b9b973a 0xda45cd86589743 0x7d40ca81f29737)))) (q (q (q (w 0x1f125d1c07f00f6 0x29823e2c369173e 0x2e8c0ea4b9f89fe 0x1f1441182e703e6) (w 0x187433185ad1086 0x2e6c2ef85910c42 0x1ec0308b9d107e 0x271a03dc08100fe)) (q (w 0xac441780950622 0x20dc3a187b30f4e 0x1d0e02481b90ac6 0x158c211899309e1) (w 0x18b43a1468d8d1a 0x29b2346c5ad0d1a 0x19643a1c7ab0396 0x209a4c9c5df0f8b))) (q (q (w 0x209e188831914fa 0x209c4e3ca5f0c85 0x16b45cf84610d1a 0x1840318563106e) (w 0x163c310468d80be 0x20403f868d104f 0x17c03083850702 0x258441183691326)) (q (w 0x176c03d881f0b5a 0x210c024804b0bba 0x264c52d861c8093 0xda4040807f0097) (w 0x176e03d881f0092 0xe42346cac513bd 0x1a443208a570ab6 0x1eb43d889351492))))) (q (q (q (q (w 0x20fc4c0826d0f52 0x207c16883690bb6 0x158c41b884300f6 0x176e2f1868c8ab7) (w 0x156c2dc804b107d 0x20403f88430092 0x12603d881f06d2 0x179441f8663149d)) (q (w 0x1ef43d540498092 0x156e4a885888097 0x124346c3690f89 0x66a024c07b103e) (w 0x290c202407b837e 0xf141ee47bd953a 0x20fc33888269047 0x20403f85df0bca))) (q (q (w 0x1962040c0491056 0xd7c1888827943e 0x1fc03e83b70772 0x27fc488858892c3) (w 0xa3c0d48b791223 0xbbc0a4881f1036 0x258416482e305da 0x4a4287883f0ce2)) (q (w 0x20dc030805f00c6 0x204024882b0ac6 0xee419e89c08ac7 0x210c333807f00fa) (w 0x1f6024882b0ac6 0x72c14781a91221 0xbb4177881f1036 0x1e640a4807d0592)))) (q (q (q (w 0x18c04085631086 0x124415806100be 0x27ac4a889fc80bf 0x210c33389bd09a6) (w 0x298c41f81290bca 0x17c41780491056 0x17e1478ab68093 0x1cf2030c2e1159d)) (q (w 0x62c2bf40638e4a 0x1b9c4678ad480fb 0x2062878b8480ff 0x101a0c5c28f0585) (w 0x90c13845638b2a 0x2b2a121c38d0726 0x16e44bb427187c6 0x13540598ab48f33))) (q (q (w 0x135425c481b85ca 0x20ae1a18654903f 0x2c1a417c1970371 0x1f944ed48378ce2) (w 0x210e1b48b40907f 0x1fa2488c31f0c85 0x13fc2ae4961863e 0xda40e58b4092ef)) (q (w 0x26f61658a149327 0x22724e0c33d0ca5 0x3458b49eb8882 0x255e024895693fb) (w 0x34005800f0f11 0x65c33547898092 0xefe1df83d28cd7 0x30a1e9c4771541)))))) (q (q (q (q (q (w 0xb3c4eb40c380ea 0x24ce165893293af 0x22f20a2c2a10289 0x7c12048bd8062) (w 0x1e3e24c878e8483 0x151250acb3515d5 0x17ea2a0c54100a2 0x1522a2c5f900de)) (q (w 0x275a2fcc049025a 0xb4c5c745fb851e 0xc7618e8a1493af 0x9744fec04913f9) (w 0x293e01f81f2942b 0x100a52bc03f03e9 0x112c1ee4a5b879a 0xf9c52fc403080a))) (q (q (w 0x3c005878694c7 0x130a536c049001a 0x238c4764aa1917a 0x13642ca83fc91c7) (w 0xf8437e8a3c956f 0x124c39b862707c6 0x17840c982a4947b 0x1a0436d85890346)) (q (w 0x1aa402e80cb11f6 0xd841b283670882 0xf8437888f70e7a 0x1a8c3928a3d07c6) (w 0xa3c2498b430c4e 0x4e41ae405d8596 0x27c16c80de8327 0x5b4585867a81bf)))) (q (q (q (w 0xd9e0b1899886cb 0x13c409884510a95 0xa32351c77f09f2 0x152a221c4670886) (w 0x13e42788131089a 0x98c0f644678886 0x115a562c19d0382 0x227a1f5c3eb07da)) (q (w 0xfb63da88970a0a 0x1ed6024800b1259 0x2212496c0910225 0x13c2a54aeb8b72) (w 0x2c5e0d4885a9617 0x1e66442879910b5 0x16e42498b050c81 0x223444888890a1e))) (q (q (w 0x26d616589b4966b 0xff25a0c29710d5 0x12425a1c58f09b2 0x2a742028b79878a) (w 0x15bc17782ed007a 0x163c24784d90fc2 0x17b43464b858092 0x2e6e4868712971f)) (q (w 0x23640334b9d9722 0x1074085811100aa 0xc2246cc0490846 0x286c4cd4ba3846a) (w 0x1c943d48660974b 0xe08e8002974f 0x21da216c42d0905 0x11c4354ba98252))))) (q (q (q (q (w 0xdbc14b82c69757 0xdbc14b8a3e975b 0x2ebe1788ab4947f 0x2ec602481e90079) (w 0x16b418a47bd8f7a 0xc56310861b08f6 0x4941f185c503b5 0x1904322855d07a2)) (q (w 0x1d644ec89d50986 0x1ebc5298763126a 0x143c24987ab0f52 0x2ece0ad809283b7) (w 0x6b25dacb4f0e49 0x13ca5dbc1cb039a 0x4a443c4bb982ae 0x2ef62c98a4e9777))) (q (q (w 0xc325dfc5ed10e9 0x57c5dc4bc18216 0x24b60aa892c9773 0x154293810909e5) (w 0x1322084c049083a 0x19c43f544c98e82 0x199c5dd474185da 0x1d0443b85950c76)) (q (w 0x89433f47eb85da 0x191432088bb086a 0x25ac2f9855d0246 0x1d5c32b850f14ca) (w 0x199c41944358f56 0x2d4c32748338092 0x242c5544b538092 0x2eee024852f0a62)))) (q (q (q (w 0x1d225e1c2570429 0x124006800b001e 0x9ae13583208e93 0x16a42d182590429) (w 0xc8629484f6842b 0x2f162f2895112b5 0x1a725e3c9f10b11 0x14dc02a4bc9969e)) (q (w 0x1c1a5e5c0490a66 0x8841c381250d4a 0xa9415484630296 0xafc161824503be) (w 0x1b5437885890b16 0x1d743b3890f119e 0xb340e581a90b02 0x8860af8aac8297))) (q (q (w 0x2cea122c1311259 0x183a1c3c049001e 0x232c2d2460f8c1a 0xb8415947078092) (w 0x8dc15c42e1815e 0x4f41ac42b98472 0xad44848235155b 0x2d8a484c049159e)) (q (w 0xda44484b3b8092 0x194411b82b696c7 0x6f25e6c0491216 0x2cc4844bcf846a) (w 0x14b429480549213 0x8941524bd18092 0xc240ab89f897a7 0x89419949f9861a))))))) (q (q (q (q (q (q (w 0x237602488dc8667 0x236a465c0491195 0x12402a48db8092 0xf6024803c80ab) (w 0x264246fc04911bd 0x12449749918092 0x258e0248962925f 0x265a4cac0491329)) (q (w 0x1243d249978092 0x2aae0248aaa8f4b 0x27b22ebc0490bad 0x12450149ed8092) (w 0x3e024800e9407 0x32005c0490015 0x12455c400d8092 0x2b460248ad09573))) (q (q (w 0x2632576c04915d9 0x124533498d8092 0xdfe024837e94cf 0x2aa2577c04915dd) (w 0x1244854aa98092 0x2a6e0248a9a9217 0x1253ac04914e9 0x1241a740058092)) (q (w 0x2d560248b54869f 0x2d6a5acc04916b1 0x1245b24b5b8092 0x2d860248b6096cb) (w 0x2d725afc04916bd 0x1242504b5d8092 0x1286054881e8093 0x2c925eac2070611)))) (q (q (q (w 0x70e16882990386 0x152334c66916b1 0x1525acc347068a 0x1ee219dc33b0672) (w 0x55c08a4bd789fe 0x83c0064bd9861a 0x2f6e01e83fe841f 0x194c32785d11215)) (q (w 0x2f7e0d882b097bb 0x26ea5f0c66715dd 0x195a345c5ed0d16 0x2cb24ddc5df178e) (w 0xac4328896d046e 0x14f4485496d869a 0x15ba596c6510c9e 0x2a9a36fc5790dbe))) (q (q (w 0x1eac32d4bc7868a 0x42c20e805497c7 0x1525f2c4f309e2 0xaca5f3c34b0692) (w 0x4dc02a4be9815e 0xbb41d883b304fa 0x154098830a97d7 0xc225f6c4550466)) (q (w 0x4dc02a8bef845a 0x11543338bed076a 0x37c0d5833497db 0x17ec28785110a1a) (w 0x37e4f480c713fe 0x12e2084c54f0211 0xa1a19ac4d11796 0x13c0dc450d845e))))) (q (q (q (q (w 0xa224f0c9e10172 0xa260f981f1045e 0x8524ffc1350301 0x1b3434e42158846) (w 0x186411982848d9b 0x9e40f54bf18c42 0x1a9c2d788d097e7 0x962d8802497eb)) (q (w 0x261a07fc0ff15f1 0x11445f345b1891e 0x2b9421384f6930f 0x1cf437a883e95f3) (w 0x29be1a98a6e907f 0x2fde028805306b5 0x2460aa809101a9 0x2fe60ad8155061d))) (q (q (w 0x2aac5e0cb3b1781 0x2ae25fdc5a50b92 0x168a55cc055083a 0x22fc15f4bfd88aa) (w 0x42c09c830c97ff 0x300e5ac86549803 0x30164588697115d 0xac415b82e50171)) (q (w 0x25a64b4857c980f 0x16163d58a510b09 0x1a2c4574c098cb6 0x30360e9819a9817) (w 0x204c6044c0f80de 0x21a40e58bc49813 0x6fc4158c091162 0x13dc1838c0f033a)))) (q (q (q (w 0x14c2ca8b6706be 0x541e683dd0efe 0x303e34588ac837f 0xe7448a8b75016d) (w 0x1b411d828b0736 0x17b43e240b780de 0x28221cec8ad10ce 0x52a2c2c8130b0a)) (q (w 0x21044348879051e 0x16141ce414b902a 0x2dc0ce81b30296 0xfdc2ca84b9016f) (w 0x105c210805507ea 0x441af83cd09e2 0x1954085830705ea 0xe760df8ae50606))) (q (q (w 0x2f7a2c2c2e70561 0x72c3454bdf85ce 0x12e405b80549823 0xfd41fb859507b6) (w 0xf341ce846f16ce 0xc1c17a801106be 0x2b9418186550216 0x6a443240b7837e)) (q (w 0x6fe2c0894910ea 0x2f8a1cecbe314a2 0x2da5a8c19d16a2 0x44c27b40b78b1e) (w 0x541ee80511827 0x2dc036877f0022 0x305e249887c982b 0x226a60cc1cb10c5)))))) (q (q (q (q (q (w 0x1e544574c1b8926 0x25ce14889728f2b 0x22c260ec8130af9 0x307660e87958f2a) (w 0x1c3a60fc3f50971 0x11c4434c219246 0x309609681129847 0x11c613c1291109)) (q (w 0x12e2611cc231853 0x1b40088ae5184a 0x2de05b8c1507ea 0x13d2572c0111825) (w 0x2b94609c15f02ae 0x541ee877f00a2 0x97c12b85a495cb 0x30ae2f1868c982b))) (q (q (w 0x2264444889b10be 0x30be4f88b10985b 0x30243ae8c21115d 0x16bc4584c098b02) (w 0x3072618c813115e 0x307632d87ab14a2 0x163c60e882b00f5 0x344ab820d0b2a)) (q (w 0x14c5b384f102be 0xd7c1e683dd0efe 0x1ee57280b7002a 0x2b9612d820d0335) (w 0xfd425c8c2515f1 0x30ce035807b0022 0x30ca16ecb0d05b9 0x2dc5dc800d182a)))) (q (q (q (w 0x1540d9823a961b 0xe740a54c3387b6 0xe742c88c1c873b 0x95c1af83cd1866) (w 0x195408582f504a2 0x2ee40068af90606 0x305458680b700f6 0x1ee05b8bb9001a)) (q (w 0x2de028805306b1 0x2cfa1cec8130c85 0x189a586c2970926 0x23c61247058e0a) (w 0xf342c78c1c984b 0xe6432a4c3386be 0xe5e1cb85788733 0x30cc1be83991319))) (q (q (w 0x30d6023887c8733 0x2d4602a8b510475 0x195246bc1cb11ad 0x1dfc61984f70606) (w 0xb941594c338732 0x30de2f688ae85cb 0x155216ec2dd0e25 0x269c02f4c3980de)) (q (w 0x21e442b85ed134f 0x2c5c4354c3b915e 0x30fe61c8382987b 0x310621383c700d1) (w 0x94403383d916a1 0x2ee41af83cd0702 0x444181810b060e 0x30cc1cc807b15f2))))) (q (q (q (q (w 0x310e0da858496a3 0x1d72622c3d7100d 0x29b43bb89491842 0xde4622854d001e) (w 0x195462084f116a2 0xe6457c81110606 0xd7c1e68c331772 0x2ba4387439980f6)) (q (w 0x305c4ed88489293 0x308638689d896a3 0x21625b4cb6910b5 0x21ac43a886f161a) (w 0x2cfc4424b0d90ee 0x5144418c1710b6 0x21a2619cb0d051e 0x2df2622c8af1622))) (q (q (w 0x13c2623c00b08de 0x31264788c419882 0x168a625c9f10e1d 0x19cc1cb4c4d84be) (w 0x313e60a8398872f 0x307e2798c25183d 0x31466278bb90705 0x314e12f88b500cd)) (q (w 0x1a462ac58f0bf9 0x168c23b800f18af 0x304c5be84f118a6 0x31441cc807b0efe) (w 0x16940338c5698a7 0x2e344788be50416 0xe66628839900f6 0x219c44886b710ed)))) (q (q (q (w 0x1e1c2c78b4a98af 0x313c623807b07ae 0x314c5dc8c510732 0xc0c1b9805480f7) (w 0x1ec32a8345068e 0x2cec15b407b98a2 0x4c40ab811286e7 0x24d432087948733)) (q (w 0x30c40fd4c4f8ebe 0x4c1cc84f898a3 0x3012629c77f0922 0xf342c78c5998a2) (w 0x30e262dc07b09f6 0x57c1c1852502be 0x317603783829873 0xe6462d8c3909f1))) (q (q (w 0x1ec3bf84910026 0x55c21384f88733 0x30c46274c3980da 0x3d46148c3a989f) (w 0x13e4089892d0f66 0xfdc2c785950c62 0x12cc29584b506be 0x1bc213806b0a5a)) (q (w 0xfde03d83990a42 0xfde1fb8c390705 0x14841fb815f187d 0xe0a1ccc07b0732) (w 0x24c03243f7982a 0xc64436492d82ae 0x56c4964c29863e 0x24b42fe840a925b)))))))))) (q (q (q (w 0x2f441fb806d00d6 0x314c25a83d70b1e 0xe0a1fbc39900f6 0xfdc2748c4d02be) (w 0x3a1ccc39900f6 0xa5c59f43f788ee 0x30ee0cd8066925b 0x317261fc0c71091)) (q (w 0x4f415b4c4d80da 0x5144374c538276 0x149c02a4c5b90fa 0x168c23b85fc98bb) (w 0x1a42fe4c5f89d2 0x16a421085fc98c3 0x318e60a820b0b4a 0x319643c805f10ad))) (q (q (w 0x30e61c0815f1871 0x1814458899b1159 0x23bc3af879f0ef6 0x57c1fb4c678afa) (w 0x305445a830709f2 0x52a183c3c70b52 0x18c415943f783f6 0x165461883f71676)) (q (w 0xf341ee84b50a56 0x163c1cc82f509f6 0x2f421fbc07b08a2 0x163c1cc83dd18c6) (w 0xfde1fb807b08a2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,144292685089085652270550895188233391587332),(2,1153060608667066549),(3,22951927833),(4,27985092627),(5,113261375897747),(6,113261375938718),(7,113262785314974),(11,1080970574069645424),(12,106663500726277),(13,684577933243072517),(17,14056711752231344865312),(18,37783101322572607313584169),(19,25635856415),(20,1531292598890307604),(21,23575750718061234219982854),(25,106663500726409),(26,106663500767378),(27,9334926305739763105938),(28,109414427410578),(30,11275534473),(32,131954281685163),(34,15089778950057228369924),(35,123157383282747),(36,130306960498860),(37,25703391254),(38,3440705),(42,13691617436),(44,13134590733973505613865),(45,98966449619093),(46,34155290643368918720233476),(47,170428463489049),(48,959372836119945369),(49,23019012146),(50,106663500832914),(51,106664373272722),(52,113812473921682),(56,12080996517),(61,8707912662465063198911),(62,195720317820963),(63,1391646373677826086),(64,563012082338537540),(67,1270064574820999191),(72,1269911),(75,11363464596172608577555),(76,1531274456545533971),(77,1711436585461309493),(81,10182836931263069331474),(82,10182981046451145187346),(91,1135019818925662394),(92,954848893111279762),(93,116560313409685),(95,10920724722354997215240),(97,193137990638882247014594314246),(98,188021991530521),(104,10201784466),(105,10604445847),(106,10604437650),(111,419274400994052857934810353839312696639492),(112,1947341606001797778061369744162820),(113,11474127033020337799176),(127,15121510078609214046209153087049875460),(128,1139531116745236628),(132,8670983144969795371167),(141,15532428756830967447572),(145,230905831235613),(147,120960977551519),(148,1024113),(161,3121211),(162,131952670105653),(163,1062978719642673354),(164,927840490963058740),(165,9297969753449839493178),(167,10805764242),(178,1585320401322631193),(183,1396148323836379161),(184,10625756967207516225564),(192,864779649745649816),(193,1008894837821505688),(194,1008911880453079196),(195,1008911880453062808),(197,1396146674367512598),(201,9298023808193998979221),(204,855787295844130979),(207,1558296054712672282),(208,14056689230934203318292),(210,11363460092572981370921),(214,10773132750418941878306),(219,98967523492005),(220,94569275629730),(221,98967322140834),(222,98967590576290),(223,13135135721761327259716),(225,170428664717347),(226,196819963682851),(227,11363577187812560371741),(233,11678318759),(234,11678310562),(237,115759259418575661149847556),(238,5503574086),(252,57491281263333675548262985215131041796),(253,68726725247044),(254,1342104578082299938),(256,792374714829109685930913316909),(263,1058459173606678686),(266,71335294313373298058428578),(268,1080969475564863656),(270,114859537981652103437107245),(272,122608164495519),(273,208915598319661),(287,22951796803),(288,210470662604424519479910858758),(289,6491123774564741343056225133461536),(290,121508518387863),(292,59379131236388),(306,1081692322856198993077444607029363975877869572),(307,93090424327064095132295193),(308,18776927656597554358921924727409786884),(309,1657386792661819437),(311,231452701007907),(312,22951878681),(313,11216124835161333678124),(322,864788446912544936),(323,1080961229026328744),(324,594281343638898662748470952072),(325,1080969475564880040),(326,1080987069898670284),(329,1387139475112747028),(330,869297544567750809),(348,1067454278904684692),(349,188421),(365,3121463),(366,4612122903329330503705),(368,869298094323507353),(370,846776247090618516),(379,508942496047783977),(383,11806353092076055732249),(387,71335294313374398174191803),(394,633898146676441593120836821084),(395,8265069193209423577184),(397,14021128846211247677481),(398,8458611580495032300449579854422020),(400,986405430141468826),(401,1711436584387567645),(409,2210970833029067331860461986643972),(410,1013427025690697876),(413,112163139592379),(423,139103993340097),(434,29319845709415372709863449),(435,92919001432097),(440,2292152470062705267505270049783812),(441,918837140468826260),(446,12886466746),(447,1153060607727730907),(451,7600842277073078861864),(452,119989023854011543407607812),(459,68010194893607204954824893),(460,8707912661913830940858),(462,1711499815500619836),(464,954869236425367636),(478,1711436583582269469),(479,178126521458757),(489,1058468521871622306),(494,116561924366530),(499,13826056386),(501,8707854107422429339785),(502,1008926177526521949),(507,8707912661913830965439),(517,1071986469458256035),(518,93090424349585941761245209),(519,131954281144384),(520,1711436584052072501),(531,128656686538949),(534,1513271052884099147),(538,8519552970726865257224570285375492),(539,1139534415481282748),(544,22951927830),(545,131956429430987),(558,1720568578212331599),(560,981897980142665818),(562,15827801855187573358662),(563,76171182081805395611517137),(575,1585329197751640141),(576,1513262256791076940),(577,1513271052884099148),(584,121510263562434),(587,8707921669664318021834),(591,14647124667723489001476),(592,120960574496915),(594,881506398395621404264207106084),(596,102766516501106982958301189),(598,1531270607113986073),(600,1531292599292960773),(612,24092655638),(646,1080961229026295973),(653,25569378366),(655,62129588052009),(672,1135030266232520916),(674,16108085482),(680,15034212570),(681,1085497268340744399),(685,7382482982),(689,972891881876037768),(706,103366241099940),(728,9445818456959444320409),(746,138554573168874),(747,1071985916682657962),(749,4169450608246349348905),(756,1896066026362380313),(757,1153060607929000124),(759,563003285439995957),(764,112161730027669),(765,46733271146521),(772,202317723713553),(775,72846599242925462586622112),(783,1139534415280119956),(787,28991701042),(799,11806425149670093660201),(814,210014103412795),(820,139104395993275),(821,102266259726501),(826,8892344074404938391712),(828,14351864145614343290884),(829,12544200348022960726041),(830,14499438098204019703812),(831,14499483139698522718212),(832,14647012050793696116740),(833,1703885825068828578298268649308164),(834,14794631044877875544068),(835,15089787958356128956422),(836,60478642864169),(837,876582),(838,7382507561),(839,5503410201),(840,3547457),(841,11363464597822077575204),(842,2547777),(843,7584178244),(844,14315015698961427202052),(845,1582216129875072045039775274549252),(846,14610163604140780027908),(847,2629694),(848,14942204997467551956996),(849,9298167941526634266821),(850,14351918195407746891782),(851,1603343596931948585),(852,14610172612439680614406),(853,28253503538),(854,28723265586),(855,72844901930781155104465056),(856,22951927878),(857,3252501),(859,1724947381122146345),(861,118761551200349),(862,3547417),(863,3186971),(864,93090424349583742737989661),(868,1013430327178862740),(869,3514711),(870,10810134324956612395012),(873,3449129),(874,3547433),(875,8744621485983115149468),(879,633893310309008307953239031960),(881,116559507513384),(882,9445872500154771710139),(884,3416373),(885,3449141),(886,25636487233),(887,1703910586891928834940339568640004),(888,3547445),(889,2924855),(891,7969822195093433688214),(893,20871528473),(894,3547447),(895,3025518258807913086996),(896,3416379),(898,21139963954),(899,1139541563380416668),(900,8560118005452407636007),(901,106663500726289),(902,22884794418),(903,25636462654),(905,25636118587),(906,3383643),(907,2711877),(908,3252549),(909,3121467),(910,484580535116017071708273308581172393066500),(913,3416411),(914,27985068082),(917,3285329),(920,3579082728198977789981),(921,414381199201837081),(922,128651249950725),(923,5503500338),(924,1585320400853147677),(925,27716632626),(927,28253503510),(928,132505648242857),(929,25703596073),(931,981891382267494490),(932,927843789497942074),(934,1715922041670615114),(936,873790697559441448),(940,3514721),(941,927837191354384408),(943,3416421),(944,1711436583985127484),(945,3449175),(946,3129403),(948,3023207),(950,8633891473697612832933),(951,25703596102),(953,3416427),(954,3481963),(955,1053948976305422442),(959,14228742341),(960,123156108107928),(961,2810167),(962,1008912980031717472),(963,1135013769598091388),(964,927847088032825408),(965,954869784503271508),(966,195721458720809),(967,567647814387152170782995185821301432434692),(968,130857655943341),(969,1058466322244468931),(970,13135216819544397938756),(972,8855274917278641504309),(973,1387144423317872681),(978,1139543212782231701),(979,828761848514101396),(985,959367887847751827),(986,113261375897751),(987,8781708647608557986005),(988,115465181766875633651769426),(990,596757224603021242820644446360),(991,1342130966160039973),(992,1441187618846318624),(994,7382482985),(996,696379),(998,208915598417965),(1000,131404525985950),(1002,11363757331797856657449),(1004,14020088499304699224117),(1006,9298240007917838893258),(1008,132505648242872),(1010,1396161518982594598),(1011,4169459615995359879209),(1012,37782916629923850497703956),(1013,972883634465087540),(1015,76171182144862936817508547),(1017,8301904129062719357064),(1019,119856968712215),(1021,92369177813049),(1023,1657386792662081613),(1025,7969952820925654655112),(1026,3407982),(1027,1008928925097934994),(1029,123160269275311),(1031,131957436186847),(1033,131957099831405),(1035,25637159098),(1037,959366237774938265),(1039,120960574496916),(1041,116561924382917),(1043,563010432735363132),(1045,1139540462862295221),(1047,94569476980901),(1049,139103993290945),(1051,1085495068042207385),(1053,3984766966688788135977),(1055,1873536481407320089),(1057,170428664815654),(1113,972894630655205529),(1115,3121509),(1116,187475122028636),(1117,14462598659850004201478),(1118,21460130551753330342887428),(1119,23576488628359877917540356),(1120,986402131136774339),(1121,1711436585125814325),(1122,1711436585461358645),(1123,25636487227),(1124,869299194237984922),(1125,139104127639708),(1126,23892107372),(1127,3383607),(1128,13171484235866900537385),(1129,1724175665335251888982071854546948),(1130,1062978719374139562),(1131,196820165550121),(1132,586854611093760847591421329563),(1133,1071985916615409820),(1134,1139541013624758459),(1135,139103053766828),(1136,3137877),(1137,18740564065546316900671508),(1138,414377900465766420),(1139,24025874467),(1140,132506252222648),(1141,1396149973103820841),(1142,1396149973103820825),(1143,3481957),(1144,999920078253678739),(1145,8117553784117240520858),(1146,1531305793096949842),(1147,3481959),(1148,2941239),(1149,2877989334516116881412),(1150,140754468577483),(1151,1067474072664383642),(1152,1630371791967707210),(1153,1630365194897940522),(1154,1071985917487964323),(1155,14130498728526183047193),(1156,623988580810597178802244591769),(1157,139101912670389),(1158,3137917),(1159,3383655),(1160,1711436585125765173),(1161,11363757331797856657444),(1162,106115422920868),(1163,7181320242),(1164,3137879),(1165,23019241534),(1166,1387139475112869893),(1167,520014602124711450491054257581354672766980),(1168,1711436584387829820),(1169,3383679),(1170,210014103412767),(1171,3416405),(1172,995398884091404445),(1173,227806659927695040259314450457),(1174,508965587268362281),(1175,139101912703165),(1176,8892375584755768672392),(1177,563009331411722262),(1178,3416445),(1179,990910679573176515),(1180,1711436584052072507),(1181,22817710085),(1182,1724940787072729136),(1183,1139515171880214682),(1184,436893148682633241),(1185,27716632655),(1186,170428262187030),(1187,27649409060),(1188,58829375520818),(1189,120960776315085),(1190,123709555384525),(1191,25636511806),(1192,24092983358),(1193,139104060186811),(1194,2629941),(1195,113262516822174),(1196,3137889),(1197,24025899046),(1198,24025899078),(1199,3121493),(1200,37782916625420250870333460),(1201,139104396091548),(1202,8744810636617775857818),(1203,981897982089142466),(1204,25703579716),(1205,3129423),(1206,77380587588830130597200053),(1207,986392784549527699),(1208,208915598811228),(1209,11585118262331840045082),(1210,869297544769216676),(1211,1585335794821455952),(1212,851281496790900884),(1213,210564866211932),(1214,3383639),(1215,17181253785),(1216,3129409),(1217,195720317935657),(1218,9445818463007429755055),(1219,995403832497774773),(1220,68010047216050380687458440),(1221,9445818460806728736944),(1222,1153060608667246785),(1223,1153060607526183069),(1224,139104395944129),(1225,170428664815657),(1226,1067481769648562348),(1227,1153060609002741948),(1228,92919471218838),(1229,208915598762076),(1230,1531274456545533977),(1231,1396151622572515366),(1232,846776247292018836),(1233,1396149973103845398),(1234,1396146674166186009),(1235,60477300711449),(1236,495430047629721638),(1237,8633941019887496151101),(1238,8154307656826913833117),(1239,208915598762044),(1240,195720251088973),(1241,1711436585126076501),(1242,11437274092114851282966),(1243,11437274092115052609561),(1244,14351940706808008589316),(1245,1957926),(1246,1387144423384981540),(1247,104466155413658),(1248,1153060607593291963),(1249,25636511851),(1250,27716632635),(1251,68726725025852),(1252,24025849926),(1253,210561980129333),(1254,25703579684),(1255,70730351788226115544826010),(1256,76169411041232688092774554),(1257,1153060607929049276),(1258,186923151433748),(1259,170428664791065),(1260,186923151433796),(1261,22951903257),(1262,414377900465627161),(1263,13577312605488510672937),(1264,524942193923181557990164701330),(1265,436899746893275161),(1266,208919893876828),(1267,12988048112295902568480),(1268,50583239565337),(1269,1540369625253904406),(1270,139103322218668),(1271,3449191),(1272,3137895),(1273,3449143),(1274,3137847),(1275,1724912745901867046),(1276,8154442768665032343698),(1277,24025874473),(1278,113261375971486),(1279,864795043109781656),(1280,23892697156),(1281,139103053717676),(1282,130857655181387),(1283,3440750),(1284,3129457),(1285,129758144053359),(1286,126038486647562444502089769),(1287,7583875134),(1288,20871528498),(1289,1558330689396105298),(1290,131405465313438),(1291,1004404981955256466),(1292,28253716548),(1293,3121262),(1294,68726859595868),(1295,210564866080828),(1296,8855500134099086557358),(1297,972885280779018311),(1298,3137905),(1299,1724940787072729168),(1300,1724947382934183989),(1301,1711436584052023349),(1302,37782326334113491792052260),(1303,1711436585461702748),(1304,3959881750),(1305,210562987032608),(1306,7382646854),(1307,28253503513),(1308,23690100761),(1309,9445818456959310561440),(1310,25691961315305077944139780),(1311,188570204045334),(1312,45084339224601),(1313,13826056389),(1314,71335294308875746953150634),(1315,563000535318700054),(1316,3481969),(1317,22952861778),(1318,2809966),(1319,8560118009301034123417),(1320,3449189),(1321,3449173),(1322,8892375602351109095560),(1323,8560118009301034107033),(1324,12544222869319833788441),(1325,1044953874094424133),(1326,3383361),(1327,8560262144282265665672),(1328,68726725247041),(1329,8560262144282802536584),(1330,3129375),(1331,1153060607526346938),(1332,131957302050973),(1333,172627352576026),(1334,1135020367473262716),(1335,1153060609002479789),(1336,8892402627797767954608),(1337,119860995194963),(1338,1153060607526346949),(1339,1630365194763722826),(1340,77379480572492335677833375),(1341,22951649305),(1342,1058450378654703779),(1343,3129451),(1344,855787295844180133),(1345,210564866211900),(1346,25703366681),(1347,8560118009301034106919),(1348,116558433779735),(1349,1711436585126076507),(1350,210019204399128),(1351,5704761394),(1352,104466155388989),(1353,1044953869933224007),(1354,14966522007),(1355,122609439637699),(1356,1058450378654703791),(1357,9445872493556225515707),(1358,1085486271412338824),(1359,22951977030),(1360,846775771547755801591574298628),(1361,1711436584387518493),(1362,45084674670614),(1363,1058450378654703789),(1364,1153060608599883932),(1365,132507057873052),(1366,9298154414233064259756),(1367,77378373754336014710841499),(1368,15532428756830967447588),(1369,8744815157811736830106),(1370,7969822195093433688212),(1371,1013424278656811177),(1372,8892402629446632571036),(1373,1062978718233223341),(1374,71939757236704607144108230),(1375,1540347630994489426),(1376,9445818463007429746864),(1377,9445818460807802511536),(1378,8560118005444689322021),(1379,131403384914083),(1380,138554371817629),(1381,22951804953),(1382,959372835851509917),(1383,959370087072440473),(1384,1071985916682657955),(1385,1044957723593662600),(1386,1396149973305196582),(1387,22951976982),(1388,117110606307481),(1389,3394610783863395532820),(1390,1531277205324841037),(1391,229253677801525),(1392,3407931),(1393,195720317935661),(1394,860290344910356643),(1395,1153060606586699971),(1396,25703366706),(1397,1080966173539803194),(1398,1153060608600146113),(1399,1153060608600088769),(1400,23623114769),(1401,756688304107593768),(1402,5503434802),(1403,6107414578),(1404,1053963273782206618),(1405,28253503547),(1406,25703366715),(1407,671803),(1408,745531),(1409,1582216135013560243774555336785924),(1410,25569148978),(1411,1153049062452764825),(1412,9445602263833614090400),(1413,9298167940976408625325),(1414,72544183207969634217426996),(1415,3579082728198977789977),(1416,24025849897),(1417,93089686452799196591702036),(1418,229254281846834),(1419,837761893560393765),(1420,118780540864369113610452996),(1421,14130485216627722174490),(1422,1531292599292960836),(1423,14765695124),(1424,279256166205636634),(1425,128657827389637),(1426,1396151622371262502),(1427,28253528114),(1428,60478844264501),(1429,2531387),(1430,1153060608667197621),(1431,7859033635463355334792),(1432,1071986469458370735),(1433,131953475838004),(1434,72543814273091454869438514),(1435,25637543998),(1436,14124629654013445671652665942165471236),(1437,112162871140533),(1438,8006846293677092020370),(1439,508965587268288553),(1440,102266661404723),(1441,1085491219214680260),(1442,999920078253678751),(1443,22951903263),(1444,12175256455500821782597),(1445,1080970574069645437),(1446,8043739782374401204373),(1447,126045163792461872479911940),(1448,1540347633276747834),(1449,1153060608600146101),(1450,1153060609002799291),(1451,1153060608666984621),(1452,139101912670395),(1453,8560226107788530876568),(1454,12416622729),(1455,995407680587128986),(1456,1067465274222354596),(1457,131954281152575),(1458,918837140670292132),(1459,1062978718233223331),(1460,1612417321942712378),(1461,1630365194897940554),(1462,1139515171880214698),(1463,77380144857966264442167465),(1464,1044953874766086280),(1465,990910679572979865),(1466,7969822190145497145480),(1467,27917959193),(1468,121510263578821),(1469,369329258063347737),(1470,990912328102273171),(1471,1711436583582310429),(1472,1724931989771395097),(1473,1711436585126027349),(1474,9445818456959444746433),(1475,1765472632016846924),(1476,208915598639181),(1477,986391685037899923),(1478,1058467972988494019),(1479,7181180969),(1480,1711436585125814331),(1481,562996687028002841),(1482,11363757335096391540756),(1483,55617081739906142700847240),(1484,2809921),(1485,25569009723),(1486,68726725025851),(1487,563009333559517249),(1488,1153060609002922204),(1489,855786745148817573),(1490,68726859587676),(1491,60478642962482),(1492,131953475952692),(1493,1008908583193346100),(1494,170428262039574),(1495,972870438983245972),(1496,101716705083529),(1497,860274950338150547),(1498,126045163792470669579567108),(1499,1315079681447616549),(1500,120960977461407),(1501,9445872505652464279733),(1502,8892159402627806052505),(1503,128654940954676),(1504,8080592741425252483229),(1505,860289794953273506),(1506,7583809574),(1507,1139539911093215405),(1508,69287733473291885396264490995736952836),(1509,123709890928812),(1510,9445872488607349317780),(1511,103915929772194),(1512,121510733455532),(1513,93091309752765234681323556),(1514,855787295844180131),(1515,945890769034245209017639723090),(1516,65893504672012992762839186),(1517,7969930297429825224856),(1518,1153060609002799285),(1519,103366241099939),(1520,139103993241793),(1521,3440702),(1522,8670969634721742938284),(1523,112163139592373),(1524,846777897163399321),(1525,77379406835057286410895529),(1526,76473302842717866900816059),(1527,1067457577909444781),(1528,633898146676441610717519790248),(1529,58337459986447837458366600),(1530,4169459615445604016169),(1531,1135019818724311220),(1532,102815747006615),(1533,72846562340426815028764842),(1534,1071985918763180234),(1535,51509167028041400507450347241076817924),(1536,986391134141128853),(1537,1139540462862434491),(1538,1135039063197188164),(1539,64080005230591513344573586),(1540,9298240005707607293988),(1541,138554169589798),(1542,783719804926460067),(1543,131957099724838),(1544,876585),(1545,990912328102305951),(1546,129758144225455),(1547,116560715472954),(1548,123156577386535),(1549,131955623329875),(1550,1135039063196729406),(1551,576947161807529617883995259038),(1552,414377900465750066),(1553,9298240000217968967848),(1554,102265185853589),(1555,131953878605882),(1556,864790092890742843),(1557,62129588150313),(1558,8855491114254508294228),(1559,25703571497),(1560,138554573144173),(1561,8855491114254105739432),(1562,8265096210409544024148),(1563,138554169589871),(1564,8634062623129246097582),(1565,7158124924003725639826),(1566,837768498012176421),(1567,102264782405655),(1568,70730351792736861527752850),(1569,103366241132713),(1570,1612427220768587900),(1571,67405731997299143102152851),(1572,70730351792736861527957666),(1573,24092958782),(1574,13893099706),(1575,15385719596536962973764),(1576,9298240005711432745028),(1577,121508182917277),(1578,131407277572270),(1579,115763502530046219839840368),(1580,1135039063196926020),(1581,8855392020768249675860),(1582,1013431426891743404),(1583,72544257098549064202150062),(1584,8855513622355832488082),(1585,72544257098546863165366445),(1586,11438116331772267429950),(1587,623994323982580218134524362800)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1473399,get4 s1473399 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1473399 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22d61af88df1839 0x30761a286290ca1 0x7ec627876b1889 0x153423c41fb9862) (w 0x13ec60e81fa98d3 0xf342c78595116a 0xe641fb830700f6 0x7ee17182b280f7)) (q (w 0xc1e2f285ed1159 0xe66322899b1355 0x12421fbc5210921 0x6a443c48b58a56) (w 0x22bc2f688c69357 0xfc42b74c6b910e 0x53c07a4c6d87ea 0x221a07cc0f90f66))) (q (q (w 0x564612414f86de 0x2d061478b408f67 0x17e4047840b00c9 0x13da637c4f3183e) (w 0x21ea3d9c4f10f66 0x15340064c7186d2 0x4a444d4c738a9e 0xc1c4b4865698eb)) (q (w 0x31e6094889098ef 0x6d41584c7b9126 0x31fe45b891098fb 0x13d42b8814d0225) (w 0x31bc03585fc9903 0x13c421084b9183e 0x31be0d7819a983f 0x227443c84ad10ad)))) (q (q (q (w 0x29b40068b4a9907 0x1d944424b4b8016 0x9642d44c858bca 0x31d444e4c878b46) (w 0x32262a78c8098eb 0xd21b0c3611111 0xa5c5204035811a 0x22f2645c493011b)) (q (w 0xa5c3924c8d8196 0x6b636681ac991f 0x1cda366caf11069 0x4bc5574c91852e) (w 0x324e48e87c2955f 0x7fa64ac32910f5 0x7fe17e82fb048e 0x225c43984ad10a1))) (q (q (w 0xbf64ed8852848f 0x169450a8c3b0bf9 0x10842a684f09877 0x326640784f0992f) (w 0x326e3c487130e91 0x30ea0a3c421028d 0x9dc11d420f841e 0x125e21084969877)) (q (w 0x21f264ecc850cad 0x327e44388810a1e 0x3286441814510e9 0x328e442814510ed) (w 0x31aa268c4d116e5 0x195a622cc4513e2 0x32963898c6b881e 0x329e6148c9510d5))))) (q (q (q (q (w 0x30a4435841110f5 0x72c4cf4ca98c8a 0x32ae2f2865c933f 0x2e25cdcb9b1271) (w 0x32b615b82b105d2 0x32be458850f1151 0xada3ccc79910d5 0x125c5104cb18f66)) (q (w 0x267c4364a21990e 0x92659c14510b2 0x21ac43d88830bca 0x3092012c85b110a) (w 0x1ecc57c842700da 0x216417b886c996b 0x940a28c2910ee 0xbde4fd8858804b))) (q (q (w 0x231a65bc6310569 0x179416a836f13ee 0x21dc42c88470396 0xb344fb4cb9828a) (w 0x53c0e585e5118e 0x221c458886910f2 0x9845a549f79682 0x322464085450a9a)) (q (w 0x65c0ca80110b52 0x2dc10c8cb10372 0x1dfc1ee805300a2 0x4450b4c818922) (w 0x31b43d984f70f4e 0x32042ca82e30ce6 0x1dfc1f8849100f6 0x163c1fa83dd00a2)))) (q (q (q (w 0xdbc64f4c818b2a 0x16a46228c0918a2 0x32c40ce81b9032e 0x2da2604c053016e) (w 0x1e5c4f78923118e 0xc1c3218c518f3a 0xc445108c31188a 0x32243d982b29913)) (q (w 0xf343bf8c0905c6 0x163c1ee84911902 0x946224c098b2a 0x163c3bf84911442) (w 0x1e62012cc090b2a 0x32065a089f71972 0x3226339857902fe 0xfd41f88491004a))) (q (q (w 0x308c60485950b1e 0x962c785951812 0x2dcc1f886290dbd 0x133c36480b507ee) (w 0x8bc1584c09804a 0xb8c5f386730762 0x1ec05a80551812 0x941ed84cf0d92)) (q (w 0x27cc65987989813 0x302440b89f70f56 0x16546048c890b2a 0x9426783f707e2) (w 0x203c20547998b1e 0x2b43cc8c1f100e 0xfd425c80b500aa 0x12e465a802507b6)))))) (q (q (q (q (q (w 0xaca604c3f5004a 0x307e3188cb7046a 0x224c644c5e50d19 0x2f42658c8b110d2) (w 0x9460484b5183e 0x962ca87991846 0x19c03480651695 0x30263d984b88f33)) (q (w 0x92405c06f1015 0x178c5fa40258b1e 0x328c42d886b10f6 0x193a5fac0471942) (w 0x9445a8cb38c52 0x168c64385fc804b 0x43c2a784f4916b 0x22245c78898996f))) (q (q (w 0x24d41ce4cb990be 0x7042c48cb10ed6 0xcdc10c830704c2 0x2d2c10683090622) (w 0x1e645b3854518d2 0x8665be882b196e 0x5c3c380810f09 0x143c44c40818f16)) (q (w 0xc240cb8cac9977 0x224c2f089de997b 0xe7443488b1115e 0x23bc3af879f0ef6) (w 0xc4419b8c310afa 0x8640408b67197a 0x144029858f0b2a 0xf341ee83f107d2)))) (q (q (q (w 0x1ec3bf8b7d1056 0x3ac1584081804a 0x124404040eb856e 0xc2410387988103) (w 0x223a10ccb3b00aa 0xcdc03045e18b66 0xf6c2c7821880c3 0x2d403d80251056)) (q (w 0x18bc04084b9015a 0x2cec54083728433 0x114425a8bd10c5f 0x9403d80810432) (w 0x866109830e8103 0x21a23cfccaf1135 0xc1c50d48ef9356 0x2a06103819a9357))) (q (q (w 0x178e4e185e31279 0x223a49ec3450ca9 0x42c02a4cbd86d2 0x32fe27884f3088a) (w 0x16a2660c3070cad 0xc2a661c4f7060a 0x2df43cc4cc589de 0x9453e8cc5198f)) (q (w 0x2f92662c58f00f6 0x1ec32a8cc5154e 0x4e44e84aa7804a 0x1dfc19d83f50972) (w 0x94040844509de 0x2a9c0128cc300f6 0x31542d244459966 0x1084107842100ce))))) (q (q (q (q (w 0x43c18282350b1e 0x23c427884f317ca 0x83e0128aa7088a 0x2822182cb23198d) (w 0x1e7c0df875d1246 0xf6c60289ab0c82 0x342a68c310b2a 0xc24103820d00aa)) (q (w 0x49c1e6858f060a 0x6fe59184f70216 0x6fc6248bd5197d 0x94040807b0caa) (w 0xe743ca4081841e 0x1eac3d48a51126a 0xf342c783070cae 0x32cc040820f0622))) (q (q (w 0x125c643800e8103 0x260444741bf824e 0x83e003884a841b 0xc1619c82031875) (w 0x832222c9a51099 0x13be32b84978bda 0x2abc50b47958f56 0xc2412683b08f3f)) (q (w 0x285e0948b62934b 0x2692553cc3118ed 0x2152557c33705c6 0x2a9a5eac89b0bf6) (w 0x32ec4534aa7879a 0x163c0df8aa69877 0x3a040c081078e 0x2dca62ac54d0a9e)))) (q (q (q (w 0x32cc0404c7789ae 0x32ce2758b5e8103 0xfdc62a8c8718b1 0x20427484fb079a) (w 0x317c5534cbb8b1e 0x163c0408cbb1016 0x2636333898c954f 0x32ee5fa86290009)) (q (w 0x165462f89bf131a 0x2a9c46f85251016 0x163c04084eb00f6 0x219c0e58c0e89d7) (w 0xa0419d823a954f 0x16a427689be997f 0x31645e8820b17a2 0x14ac27d807b079a))) (q (q (w 0x9262cc0810b1e 0x217a012cc5907ae 0x2cec6564c598396 0x3ae48580ea998b) (w 0x704130826318cd 0x313c183876b0b12 0x3c10185451862 0x15455d854508f2)) (q (w 0x1a8c27c8527021e 0x13ac27d807b079a 0xf741f8877f07d2 0x9404084510b1e) (w 0xc1c628839880f7 0x22d42bb8673188a 0x149c089806d029a 0x13ac27d86a309f2))))))) (q (q (q (q (q (q (w 0x4c1fa83f10efe 0x11442ca858f07ba 0x1ee03d80250102 0x20403d8c1d11bd) (w 0x1b445a8cba8407 0x14c400982030226 0x163c3bf84f90a4a 0x20422883dd0b2a)) (q (w 0x1ec4c684eb004a 0x3c08784f8804b 0x20617187a680f7 0x85a101c23506b9) (w 0x986185830d04ae 0x3a1ccc0531615 0x8d45e843e9883e 0x1a9436e827287e3))) (q (q (w 0xfd629084b684e7 0x2a6220fc52318b9 0x17dc59844eb982a 0x15d41fc85728a4f) (w 0xce40cc8a8087f3 0x15ce20f83f88333 0x1b7625e8b3d096d 0x107c09e84470a95)) (q (w 0x26fc18584f917a2 0x12f254cc11111e2 0x25ec32c4b0b97a2 0x169412e85fc9663) (w 0x2d9c109819b0842 0x168c23a88b4967b 0x2c9260ec4230796 0x72c588828f11f2)))) (q (q (q (w 0x2c9662388f091f3 0x2fba622c1cb0589 0xc1c32c4bef8672 0x195c2f28b62988f) (w 0x10ac02a4c4f8cb6 0x134629084d08857 0x314618f829105f1 0xbe432c81f71415)) (q (w 0x2c2a381c7030f56 0x13544594a0b816a 0x1dd63ba87ac89ab 0x2212459c54f09e5) (w 0x2b425e4b0b918e 0x1c762f8871c98bb 0x4ae0a6812b0301 0x319e1e885c30af9))) (q (q (w 0x92417c229105d 0xfd2500c3cd1402 0x144c5c443f5899a 0xef619883bc9713) (w 0x32ee018802f0b15 0x15ca663c20b00a9 0x16220bec05502fa 0x331a0e4c1c90be6)) (q (w 0x15ce18583090216 0x2c0c32d4cc79676 0x242c32a4cc992d6 0xf4421c857c9997) (w 0x9c35287270906 0x161a013c55f0aba 0x2c1c3443988b6 0x1d403b8390870f))))) (q (q (q (q (w 0x333619d85728723 0x26ca667cbd117c9 0x170c63388b7916e 0x1e342e288b69367) (w 0x17c41f18586916f 0x319e14786aa8be3 0x8ea63fcc7f1305 0xcfc13f820b036a)) (q (w 0x2f065e0805499a3 0x334e5e0841d0b51 0x15266ac10b09f1 0x2ecc0054cd79252) (w 0x10745b34bb39532 0x6bc104823a99b3 0x2204515887299b7 0x85600a821499bb))) (q (q (w 0x31f266fc1b5180d 0x172c6684ce1867e 0x2204148887299a3 0x1ba4252872499c7) (w 0xde41da44a58ebe 0x3c18b4ce58676 0x15940bf8bda862f 0x4bc57c84bc8acb)) (q (w 0x2e8432789630f4a 0x27524cbc52b132e 0x95c1854bdb812a 0x2c44252876a99cf) (w 0x2c4614781a9059a 0x334a674c20b0619 0x3362675c1b9032e 0xae40124ced8b92)))) (q (q (q (w 0x148c245856e8573 0x4cc09a82b299df 0x224c655888699e3 0x1d3c28e4cab9162) (w 0x7445f9451d808a 0x1d3e09488a883a3 0x2f425f9cc7d00a9 0x31dc05984d50572)) (q (w 0x33ce0da80548573 0x2f325ddcbbb16a5 0x2bc4654cf5812a 0xf9a67bc65505ca) (w 0x2f0267cc4170832 0x1c0a559c10b1566 0x1c0e1b183130522 0x1c1c2d484710bf9))) (q (q (w 0x9d62e7804104ea 0x180a383c8cb0ca9 0x243c3bd85871446 0x17942bf875d0ebe) (w 0x231c376887a8ef7 0x2c9e59387aa921f 0x256a402cadf1009 0x7aa67dc44111f6)) (q (w 0x7041318a51119a 0x330434585e30f56 0x9f41d841eb8b5e 0x1942131c8df0c92) (w 0x2e2a67ec52f16b2 0x11ac2d14cff8416 0x2be2680c443051a 0x12e425b8d0380b6)))))) (q (q (q (q (q (w 0x15fc120857c9a0b 0x14c446e86529a0f 0x14941bf4d099196 0x207e058881e9a17) (w 0x343644689391101 0x6fa505c04f1415 0x30a432141bf8846 0x343e24e88be9853)) (q (w 0x207261dcc3b115d 0x33445e4d118352 0x2f261f08bc89a27 0x1e5c4e2c4931389) (w 0x345e55585529a2b 0x2d5e46f85d316ad 0x2b52222cc590889 0x21e268cc87d18b2))) (q (q (w 0x13c268dc89d133a 0x271444e4d1d88aa 0x10745fe49c5910e 0x323e60d8c8e97fb) (w 0x2bac2dc83191121 0x3da68fc6410c8a 0xd62690c15102b6 0x23ea1acc8db0456)) (q (w 0x10843ee4d2387c2 0x349e21087909a4b 0x42620f810909e1 0x34a611a812f00a9) (w 0x34ae448899f10cd 0x221442d89df10f5 0x13c412284f89a5b 0x34be2f68898848b)))) (q (q (q (w 0x31fa698c36f10f9 0x226442f886f0b66 0x76c3b24c7f90fa 0x34d64fa82c49a67) (w 0x2cc17484d701f1 0x20f469988a881f3 0x34de63a81290fbe 0x34ee2c78d39984e)) (q (w 0x323c44886f5133d 0x1d0c32b4d3d90ce 0x21a445885e50e87 0x34ee2ca8d3b0b1e) (w 0x97c21081770015 0x16a41d883b90f32 0x8dc11788d50b4a 0x2f9c15881b30452))) (q (q (w 0x19cc1718cef02fa 0x4a469e4d3f89b2 0x163c69f8c271a83 0x1da44fd4d439a76) (w 0x350a6a2c9df0ed3 0x4c4e74d438b2a 0x5fc0bb80b9184a 0x8bc1d883b9189a)) (q (w 0x2f9c0278c1f0562 0x19cc1718cef02fa 0x350c69d8d4109b2 0x5de2ca858f184e) (w 0x5f62c78d3f1961 0x21a40be892d115d 0x163c45888870b2a 0x34ec0bb889d0926))))) (q (q (q (q (w 0x34e069809282ef 0x2c2a0beccf10765 0x24b64568867185e 0x1e624e7c4cf096d) (w 0x2c2e11b81b3183a 0x16a41ff842107cd 0x2d841158d01183a 0x2b43188b0b0562)) (q (w 0x12ec01e852917a2 0x134c1fa84d5096e 0x18c45b04b0b8b1e 0x941ed85dd046e) (w 0x24b2585c58f1616 0x307e1838cb10252 0xec41dc81510305 0x2f9c31482b1045e))) (q (q (w 0x14a45e88c1f05c6 0x282c1fa84d5096e 0x134c58585d5004a 0x5de2ca81770b1e) (w 0x8be651812913ed 0x1dea0bbc58f02ee 0x11542ee477b91de 0x282e68d885693ef)) (q (w 0x1c41028041172d 0x2c2e2f288b08083 0x306a5cbc25b03a9 0x2c0c3304c1f8252) (w 0x1d742f881c700b2 0x1cec3b587a90de2 0xa442498adf0c4e 0x227443488ef1616)))) (q (q (q (w 0x1f8c40a88411162 0x16540bb41c7910e 0x29bc46f8bdc82ef 0x34f444248ef8cc6) (w 0x103c1b787c494df 0x23dc4ad4b0390ba 0x30be0e5899f0df2 0x1b8c2f28afd0cb9)) (q (w 0x21ea371cb03185e 0x1b8c581c85b1912 0x23bc4198a6f0dc7 0x16bc2ed4a6f82ee) (w 0x220c615887a8bb7 0x110444c4c2b90b6 0x24b6183892c985f 0x199c68dc2e312d9))) (q (q (w 0x24b43718d3b91de 0x29be0bb88ef14de 0x3472685c6651a15 0x274c327890b0892) (w 0x29ba68ec6650a4a 0x26344484a6f8b2a 0x1b9c4c1879b0b5a 0x306c148873b0eba)) (q (w 0x163c442887710ce 0x216a69eca6f02ee 0x2eac0238ca10a3e 0x20cc371451f8c02) (w 0x5dc2c78d3d0a3e 0x328a28fc59514de 0x5444ab46e39912 0x13c25d5c3b9189a)))))))) (q (q (q (q (q (q (q (w 0x274c292892f11fa 0xd5c09a83f8989b 0x274c3278239189a 0x29bc28f86650a4a) (w 0x4bc27943f982ee 0x242c11b86508a3f 0x21b2537c52f11be 0x21d2650c85913be)) (q (w 0x232c65a4ca38b5e 0x13cc25b812d004a 0x299c29586350972 0x24a20bbc17707f2) (w 0xf9c20043f98696 0x152c68b8215091a 0x137c01e83f91556 0xe64171863b0d46))) (q (q (w 0xb3451e421582ee 0x2054420886910f2 0x10060a78b410fc6 0x30f442482cd1255) (w 0x11c60b885b10d6 0x18ec26f8b41186a 0x30f449588488c6b 0x30d40238c1710d6)) (q (w 0x24ae17789299682 0x85427d86350592 0x1134311421582ee 0x34fe555854b1a7b) (w 0x350e09e81370771 0x85414182ed1a7e 0x44040421582ee 0x17fc0368c250226)))) (q (q (q (w 0x13e430c862304a6 0x152c22a8447089a 0x18d40bb821507f2 0x34f2040c17709f6) (w 0x350c2a5421588aa 0x2041418d3d842a 0x2c44453408182ee 0x2c4644b887310c6)) (q (w 0xb2417182ed1255 0x2222040c4fb0102 0x227442f884d05ba 0x1f2c41481da85bb) (w 0x24ae1b7865b1736 0x53c14b82d11479 0x205442088691126 0xb7616e892b0fc6))) (q (q (w 0x21ec6a1c1db1301 0x21f46a4c8871a8f 0x137c16e87c7104a 0x345668a8d0c9a97) (w 0x353645588971102 0x2e3c4534d4b9a96 0x35225c7c863111a 0x22226a7c7c7104a)) (q (w 0x34ca6a8c89d1736 0x224a699c7cb1052 0x24ae49588571916 0x225a645cd5112fe) (w 0x322e64588ab1a2a 0x21f44438d471101 0x322c68ac7c7104a 0x24aa6a5c63b1a96))))) (q (q (q (q (w 0xb726a9cd5109be 0x267a16ec04705d2 0x218c4468d0d05b6 0x345464582dd1156) (w 0x18040bb80811a96 0x354443e408189f6 0x353c27d8d5285b7 0xa1216ec4fb05b6)) (q (w 0x16a42ff861d03ce 0x1ac0a6866b01ee 0x91427c8c2500da 0x152c22a8447089a) (w 0x5dc15982b10276 0x6f207bc399155a 0x185c1f381f5002a 0xfc54e84030912))) (q (q (w 0x5dc35180f7008e 0x3de04086710732 0x3dc17482f1008d 0xb7427d82db1a9e) (w 0x3de30080810ce2 0xb6c6a7892b05b5 0x20433884fb01ee 0x26455040f78c02)) (q (w 0xdb4529876304de 0x195c32d879d0be6 0x305c43d81db1952 0xb6c3e38825110e) (w 0x189447a82b2829b 0x13ec07b8d4c848b 0xeca040c0810ce2 0xacc0738c2502ae)))) (q (q (q (w 0x23c09680b881ef 0x188c12985fe85bb 0x112424684170c32 0xacc1b6cbe7083a) (w 0xdb407b439985ba 0x18ec27984f10732 0x3de338817705c6 0xa0c1db835f1641)) (q (w 0xa44287831f186a 0x8d40f6436d993e 0x4bc0ab835b12ae 0x1e044c583b9076e) (w 0x18ec31a84df0506 0xdb4437412f8ce2 0xb3c51e435b8a1e 0x21e41b6c857029e))) (q (q (w 0x1f8c40a8841113a 0x4bc26f878106b6 0x13cc2788b4101f6 0x19c431d808101ee) (w 0x5c406e412f82ee 0x19fc060803b0d8e 0x6ac120828303ea 0x99c1558863033a)) (q (w 0x2144123809f018a 0x337428c851709be 0x1cf43ce872f0dce 0x2b7c355873b0d72) (w 0x21cc671831f0926 0x202441a88971102 0x18ec09788ab0fae 0x3dc338838502ee)))))) (q (q (q (q (q (w 0x143c494403b8102 0x1fa060cc350802 0x218c60c87d506de 0x304455888110e6) (w 0xec16482ed05de 0x2c6a01dc08101ee 0xd8414b89810632 0x29aa03fc50f1112)) (q (w 0x34cc18c89390e36 0x1f1c4128d468183 0xb6c27980fb0182 0x30601d80810c02) (w 0x327c27980fb00fd 0x30601d80810182 0x224c2498afd0e25 0xec0608887113a))) (q (q (w 0x31611a80548183 0xacc15a80b71a51 0x272c38940b785ba 0x1c1453540dd8926) (w 0x124c27980fb052e 0xec4468319112e 0x20406088811156 0x20608d8be28077)) (q (w 0x195a060c03b1a71 0x2c2c07bc49315fa 0xec0608887113a 0x3063a788aa8077) (w 0xbea097c9011131 0x212a070c21d01c2 0x22fa0b8c2cb059e 0x12742f8858b14ca)))) (q (q (q (w 0x1c9447b87ab0936 0x91e37a86f913e6 0x12b4488857b0555 0x1cec39787970dce) (w 0x27c18f82910926 0x5dc26c863a84cf 0xea16dc03b0cde 0x172c2ff42fb89b2)) (q (w 0x1ef41adc6230c42 0x107c0c0806d00d6 0x123c2bb856f026e 0xe660bb83618cde) (w 0xf1620283c507ed 0x16c42b780ed153a 0xe641fbc66f091e 0xec16d82fb02ee))) (q (q (w 0xb6e01d866f170a 0xbee1ef847b07f9 0x21da1ccc2db18e9 0x16e444888551726) (w 0x2d04355879d1852 0x11b41f344018926 0x105e3bf83fd0792 0x2dc27984f90ad6)) (q (w 0x5dc31d840102ee 0xec26c839905b6 0x10041738d40816f 0x2de05b839905b6) (w 0xe6614b82d3136d 0x18ec17882e9045d 0xec26c82db02ee 0x15b4203422f816e))))) (q (q (q (q (w 0x24426c803f1332 0x24627884f30efe 0xf162b583c5080d 0x8bc6a0803f0122) (w 0xec26c82db02ee 0x2de16d8c27016e 0xb8c17682ef1901 0xb6c0bb84d90c76)) (q (w 0x2de01d80b70ce6 0x8be33984dd160d 0x136431d83f706c1 0x2bf465542db8cde) (w 0x221c01d817705b6 0xfde05b889d0926 0x71c43486e70349 0xb8c17689c510f2))) (q (q (w 0x2e1426c863b0592 0x5dc1fb8673110e 0x214201dc0b70076 0x1a7c17f40b78732) (w 0x2224437884d06c6 0x19ac2d441a5912e 0x29c15941c7990e 0x5c4169884685ff)) (q (w 0xfde178863a85a7 0x100626e82e90c75 0x17a223c4dd07ed 0x34c4426876513ea) (w 0x245c441446d90de 0x146626f8bae895b 0x152e04f82cf11c5 0x26e221dc43b0a39)))) (q (q (q (w 0x2904424451d893a 0x19622b5cc1710f6 0x9fc30d85df164e 0x15ee29888df12c6) (w 0x6922d8c66306fd 0x16c402389910af6 0x15ac1b788ef0cc6 0x23bc5a0899102ee)) (q (w 0x25fc023457b8076 0x21ec1b48a3c8b63 0x1f1c412887d0ff2 0x18ec1648b410b62) (w 0x5dc2bd863589be 0xec4c888ef0cc6 0x193c28f89628af7 0x198c2bd852513a6))) (q (q (w 0xdbc547457b8076 0x15ae5a0856b034a 0xbb41318bab03d9 0x8cc11b852f125e) (w 0x19ae61988df131a 0x15ec01d81770ad6 0x294c67a84aa8d73 0xc1c24988c70f56)) (q (w 0x30ac44246c7985a 0x161469d86c70dcf 0x15ec35c8a6f1216 0xec46f852f09f6) (w 0x19ac4bf8bf48d73 0x29bc075863a8cd7 0x5dc35c866b05d2 0x3ae01d852f0af6))))))) (q (q (q (q (q (q (w 0x3ae075837f0075 0x8e4626851f06ad 0x149468e89d30c9e 0x15aa075c03b01d6) (w 0xec07586650cce 0x124c0f5889886ff 0xc1c46387a9191e 0x231c3d586ab007e)) (q (w 0xc1c5fa82f11682 0x21ac02e888483d7 0x209443e87f910f6 0x34620f5c1eb0f8e) (w 0x147e444886f0596 0x199c2bd81eb06fd 0x7ae01d80eb0cca 0x224442a8b810cb9))) (q (q (w 0x2e044e1437f9152 0x225c444884d1132 0x1ae669185888cd7 0x2bc426182bb08fa) (w 0x1b1e24984410aba 0x27cc36380b71119 0x1d643d589ef0ec6 0xdfc33588c70f5e)) (q (w 0x310c373437f860e 0x13ec332866706fe 0xec2bd864b11be 0x9121bfc1eb01d6) (w 0x197448b87ab14a6 0x226c60d8891115a 0x1c2232ec307110a 0x30b44ad81b5007e)))) (q (q (q (w 0x1b1e5ed82b28cd7 0x1eac4f7866b14a6 0xba432e8307118e 0x197463e86e68cbb) (w 0x192c0f5837f05d2 0x15ec0bb84fb11be 0x7ae01d80eb0cce 0x12b21bfc4490bb1)) (q (w 0xe6442644ad982e 0x2a144e1465d9112 0x305c44288491106 0x27cc07b865c8cd7) (w 0xc1c33588c70f56 0xec07586670af6 0x306c4ed885481ef 0x1b9e00388468cd7))) (q (q (w 0x1f041b3c0bd06cd 0x2224437851f136a 0x105a28fc9f31682 0x105e26f84f10886) (w 0x3ac33280f703d6 0x3ae0bb803b0af6 0x104203877f0b51 0x192413a8cdb1a02)) (q (w 0x14bc29888df0c96 0xfc4bf8833082e 0x15aa020c2f109be 0x3de01d80eb1066) (w 0x11c43d86e310b5 0x15ec0bb80f70082 0x10601d80eb1066 0x279c1f0867d170d))))) (q (q (q (q (w 0x130c14e829f0ac2 0x1d8c355875915ba 0x1c4c3d587af14a6 0x306c448885502da) (w 0x22143ef88111136 0xf8c35c40f79152 0x2bc426182bb03d7 0x124c4f785e50882)) (q (w 0x83c4f980b70ec6 0x1ebc3ac87ab0ec6 0x27cc32e85e5118e 0x2de2f288c70f56) (w 0x21242f28a850dd9 0x3dc05b8c1710f6 0xec07588330af6 0x16940338c6081ef))) (q (q (w 0x29c11481b311aa 0x192c32482b30562 0x3dc174841711be 0xec0bb80411776) (w 0xec68580eb0af6 0xdac2f9865e8077 0x3ae0b3855e8083 0xe4a07bc1671541)) (q (w 0x295a0bbc07500ee 0x2c14515427585d6 0x12214ec2910a1e 0xf1c4b340498472) (w 0xe4e2178b48853f 0xb4a1e3c52b096d 0x123c5a142d3870a 0x110e296881e885f)))) (q (q (q (w 0x15722b5c29112c1 0x12d465a457b89fa 0x18be029862e8c93 0x2aba33ec053197d) (w 0x144439846e386f2 0x1c260298bcc8e0b 0x236238dc6711709 0x19345f645a18b42)) (q (w 0x1cc60078b4a8c9b 0x23e23a7c3791349 0x1dc139477f85ae 0x98e024826284e7) (w 0xf122b2c5670ac9 0xf8c0ee43c58ad2 0x15a60888bb283bb 0x10d23c0cab300a9))) (q (q (w 0x1d407b44358962 0x37e16780de81ef 0x2ffa3decaf1123d 0x1f0616080cd0196) (w 0xb8240fc601060d 0x19344a942e18696 0x152e147854a8697 0x12aa326c5bd15c5)) (q (w 0x193433f8b190142 0x1794402488395ba 0x22fe0ba83b6915b 0x28605085110955) (w 0x23662028b79080d 0x1cda471c3ab0c45 0x155247ac49b07c2 0x1afc23781050282)))))) (q (q (q (q (q (w 0x87407d869909ee 0x24d4380849d12e6 0x14543d587a90d56 0x2e741b184fb087e) (w 0x225c3e78b9b0e26 0xa442708889105a 0x1eac389888c91f3 0x23e424986ab053a)) (q (w 0x327c0a649018522 0xa8430089011102 0x113c146414d8c7a 0x22a43cb88c49203) (w 0x124c148829d0e76 0x53447c8291166a 0x294c04c8d06853b 0x2bac322879d14a2))) (q (q (w 0x1c1419488250ff2 0x21f4440887b193e 0x53631e814d053a 0x16c214ec2a10349) (w 0x227414e86630542 0x2c9c40b429d829a 0x37444945b18522 0xec2d8829c81bb)) (q (w 0x16c62c78634853b 0x13ec5d08b410959 0x21f433182a1161e 0x16c442446359102) (w 0x221c43d86630c6a 0xec0a682a1053a 0xa9c0d18682829b 0x1e2a14ec2cb137a)))) (q (q (q (w 0x1a4428f45b1801a 0x32940d287ab0f62 0x696150888906c6 0x266228fc9cb1949) (w 0x2b4c2aa815d02a6 0x57626f803f0b2a 0x5340d284930a3d 0x1f1c3fc805c834b)) (q (w 0x176442887d104a 0x73e0e781cd1919 0x5340d2805d10f5 0x2c00785b080bb) (w 0x210440a836c829b 0x69614885ef0fc6 0x69442882671155 0x696150899108da))) (q (q (w 0x2b0c2aa815f117d 0x19c402382830b22 0x137c3f0426785de 0x99c0d2436d85de) (w 0xdb442441a58542 0x69443e8c9f13d2 0x22e44ce41a59322 0x16541768ac484cf)) (q (w 0x316c2bf895b0bc6 0x20cc4c688990b5a 0x1eac4f78a510542 0x31d444d85e50cae) (w 0x2c2c594446d834a 0x17bc45688a88b63 0x20122d8c4930b62 0x1c9439e866b103e))))) (q (q (q (q (w 0xa4424985b11066 0xa840ae80468b63 0x11b623681a50b62 0x12b22d8cc27110d) (w 0x11b42d88833051e 0x17601d805d034a 0x2b0c2aa815f14f1 0x69633882ed0506)) (q (w 0x382236c78300bd 0x10fc3d489350e02 0x2e6c1b18b9d0e26 0x20b43e7889d0626) (w 0x2612070c2911112 0x12b6337858f091e 0x30a464d85ad0a3e 0x1cec39287970f52))) (q (q (w 0x124c14882a101ba 0x3762ac84e101c2 0x29c43a085f718fd 0x31d413d858f09b2) (w 0x1f82070c14d113a 0x1364247867511c6 0x244427d85ad0ce6 0x124c39d87971456)) (q (w 0x2dc213dc58f0522 0x123c3a0851f807a 0x9ec07045ef89b2 0x332213dc2a101ba) (w 0x16e440887df107a 0xef448882230a2e 0x1c943cb87a91456 0x9ec1488c1f0e76)))) (q (q (q (w 0x153c2a680dd01c2 0x163c2f7427b8542 0x53c33043bd86da 0x1c943d483bd1616) (w 0x374070827b0926 0x1742a6854f0542 0x28ea06ec2910076 0xd5c09a80e189b2)) (q (w 0x194c150864f0472 0x197213dc6650a4a 0x1a4431f885f0a32 0x19843d587b113e6) (w 0x222444d83630bca 0xdbc4a78bd48c6b 0xbcc31d463f8a32 0xdbc4a78d2a8ceb))) (q (q (w 0x1c9437e87a90c7e 0x18d424982910c4e 0xd5c09a813904f6 0x194c11c83110542) (w 0x9ee33285250c9e 0x13dc1f380130f3d 0xe8c31d85950aca 0x153426c8579072e)) (q (w 0x24bc1bf8453089e 0x9ec419899106ff 0x199432786530472 0xec02e80dd0a4a) (w 0x9ee5a086aa81bb 0x12b42d688c30f3a 0x309c43d88870542 0x249459c4397910e))))))))) (q (q (q (q (q (q (q (q (w 0x248c2be864d0be2 0x1df43bc8a5113de 0x221423d85e50c06 0x1fe426c80e10af2) (w 0x16b433288250f8e 0x8e41ab8119026a 0x1494332864f0ca6 0x21f4150887b072e)) (q (w 0xef46134119847a 0x8e41bf4135910e 0x20cc4c68991086e 0x46433981350a4a) (w 0x153c06e8c170e92 0x17601d805d0a9a 0x18ea06ec59107ed 0x104a08cc2ed0b2a))) (q (q (w 0x2eb209acb6b1362 0x21c17c851d031e 0x225c03f829715f6 0x27cc1b188010f9e) (w 0x1a6435f88890632 0x190c6a88323087e 0x225c41684e10f9a 0x1c0449a87ab0f9e)) (q (w 0x227418c87130f52 0x57462c407f9112 0xd8c44d8bc5016e 0x21bc03f88ef1112) (w 0x1eaa03fc03b00ba 0x2794122408784f6 0x2de49389350e4a 0x352203fc7c900fd)))) (q (q (q (w 0x20943e3860111de 0x16220c7c87d1102 0x7ac261423d91f6 0x1eac3b189ef0882) (w 0x22142f283690cbe 0x20943e38c17031e 0x1fc435887d10f6 0x16440d2407f80ba)) (q (w 0x21c32b418f808e 0x124c0c788770bca 0x63e01d886b10de 0x162a0f5c8331a75) (w 0x69462c82c70982 0x27bc4f982970b1e 0xec698865b0f56 0x9141b68abe848b))) (q (q (w 0x34c432d87ab0ec6 0x157c06c8a8c848b 0x248c3ac89d50882 0x1e5c3d08a530ec6) (w 0x36628786450f3a 0x124c06c868f10a1 0xbe652984aa81b3 0x215a191c36d01b1)) (q (w 0xc8c1bfc68f06da 0x54c1d983110926 0x7ac171803b02be 0x1520a9c2450ce2) (w 0x364229831102fa 0x1864140836d16b6 0x19c417181a51586 0x155423b846908e6))))) (q (q (q (q (w 0x54c01d880b0706 0x124c1bf858f048a 0x2ed206cc1eb048a 0x72c552873d07c2) (w 0x1aa442d80c713b6 0x29940d288490be6 0x76c2c7836d0cae 0x20943e387f90c02)) (q (w 0x22044438c1703ba 0x7ac01d80d910fa 0x3640f58d3681b3 0x27ac35c84c282a7) (w 0x7743d5876313de 0x210458584930cae 0x3640a9889d0fc6 0x7ac06c85b103d6))) (q (q (w 0x1fe02e807f031e 0x7d40f8824f03a9 0x16b4256887681b3 0x54e4368b9d0252) (w 0x5f65df8ba11665 0x5f4043c0870cc1 0x54c43c85250cca 0x124c2a7854d0292)) (q (w 0x21b401d836310de 0x2e742d684ac82a7 0x534444889d18ea 0x5f601d854f0a9a) (w 0x217c4f9897f0cb9 0x179450487e70f56 0x1994327889b0b5a 0x22240be88ef0a4a)))) (q (q (q (w 0x2dc20a9c1530f92 0x1364247863b16ba 0x63e2c7817d8cde 0x2ada122c887184e) (w 0x113c507885b07be 0x242c1b48d4508a6 0x221432985ad0bca 0x23bc29286650c9e)) (q (w 0x21ec01d854d048a 0x211a0a9c15310d6 0x21bc249836d0d1e 0x136408c8b0c848b) (w 0x21dc09488791066 0x9160a98673048a 0x63a191c4dd16e9 0x31d21bfc03b0a9a))) (q (q (w 0xdfe1bf81eb0f92 0x222444e8a291301 0x643858d428707 0x3c0068789062e) (w 0xe5e536800b029a 0xda4165828f1479 0x224c3f188151082 0x335468b43a3913a)) (q (w 0x3dc2af43bd8842 0x1d6425880990082 0x294c3b1826f1246 0x10443ce87970f42) (w 0x9a04cc50f0926 0x1cec1ba87570eba 0x124c0ee828f0d56 0x20a4013c1db0cb6)))))) (q (q (q (q (q (w 0x143c04c87cb0ffa 0xa3c1b48af48133 0xd7c2ef8ad081ef 0x2232137c65b0cae) (w 0x21e204cc09901ee 0x21bc439886d1a86 0xa721fbc8210f86 0x1eac24d849d0dd6)) (q (w 0xda407b89070a2a 0x1f3c1c1828f1302 0x222419488971002 0xa742498098853b) (w 0x18041fb83a30c02 0x198c5ab8b548133 0x1a6204cc07f0132 0x10449286a504d6))) (q (q (w 0x1d5c3be87ab08fe 0x1062498a3507c6 0x21e2135c42300f5 0x33f4327429d9752) (w 0xda416587c08707 0x17c41f083a3851e 0x1eac4f989ef12ba 0x222441687cf0dda)) (q (w 0x260a1fbc89b0bca 0x2641fb443791a2 0x1342498c6687ef 0x236420b404d87ee) (w 0x105e2ca803f09be 0x11a63b189ef19f5 0x157a23fc8290f96 0x12c6288816982d2)))) (q (q (q (w 0xf841f1847f140d 0xfdc2078493146a 0x13602680991122 0x22ec064c0c90d01) (w 0x11040e481c50d3a 0x193402c88830142 0x2944529876313de 0x124c51a83e107c6)) (q (w 0x20842344059940e 0xfde1f083e30f86 0xfdc3ab87390081 0x21dc2498b33146a) (w 0x1f0c437887310da 0x26402688210fea 0x266085830e809b 0xfde42b80c713d5))) (q (q (w 0x2112234c3e10b0d 0x1ea223fc2fd11ae 0x42c1304589816e 0x1e0231acb3b00aa) (w 0x173646f882b0b9a 0x318c5e3463f836a 0x18fe31f81b9046e 0x18fc32ec62d0561)) (q (w 0x1a8a31fc3431776 0x288460e8c8718be 0x2a5c2aa465f8846 0x114c5c681270d07) (w 0x108c32f85dd13ee 0xc0420e8cd68cbf 0x4445f28a9909f2 0x17744fb88fe8603))))) (q (q (q (q (w 0x88420e8b3a8d47 0xc040a38555116a 0x1e6408886a319a6 0x1fc17381b50cbe) (w 0x8d463183088d73 0x1ae40dc882f046e 0x51c45a46b980fe 0x1e6408886a309f2)) (q (w 0x2cec19f841d0cbe 0x2ac5fe8054828f 0x1b40328bb90bfa 0x82c10883810cbe) (w 0xba416e830d0616 0x1ae40a382b1056e 0x51e03f804d0c7e 0x232c6568c6319d5))) (q (q (w 0x2db45ef830d0216 0x18fe10980110686 0xc446588a1b0c85 0x13d408787d114fa) (w 0x112448285df101e 0x33ac5e085ad13ee 0x18fc10981b10366 0x13d603f804d028e)) (q (w 0x12446d880f17c9 0x1fc2c2833f0682 0x96c12e85d68c7f 0x2cf40cd863f03a6) (w 0x1340a3821309ea 0x1941c0414780fe 0x173467f8bc700ce 0x8d45c544f58686)))) (q (q (q (w 0x13e22e6c82f0372 0xab420e8093152a 0xa22156c1111676 0xe5a27cc2e70b2a) (w 0xe5e033806900ca 0xe0468b8051198d 0x1bb4449463f801e 0x1eac35cc6450cbf)) (q (w 0x130c39e8763126a 0x11442ef879307be 0x8841888b3b17fa 0x1b4093807b09f6) (w 0x51c477807f0c7e 0x2fea3bcc423009a 0x287a3bec5f70422 0x227411089810622))) (q (q (w 0x124c03d84fb1112 0x18fc3bc806d024e 0x23bc30083970846 0x1fc02681470efa) (w 0x29c067809280f7 0x24c54a8568819f 0x88418045698222 0x33c2b482af1716)) (q (w 0x154a180c11100da 0x2c592830b0092 0x1ae22a9c1110702 0x1cbc52989230f3a) (w 0x287c4c0463f93aa 0x13ec31f8889113a 0x107455c8cc30bbe 0x25409c83110b92))))))) (q (q (q (q (q (q (w 0xc042b4858516ca 0x4442a9806d019e 0x23bc1738cd100f6 0x1fc02681470efa) (w 0x224c34688688603 0x1de624988e48d73 0x18fc444868d10bd 0x2ae45be85df09f6)) (q (w 0xac4029841d0622 0x15a4055809516ca 0x154c0368111019e 0x34fc5dc463f8efa) (w 0x18c467f830b050a 0x2ac31f862d055a 0x173403680cf0ad2 0xc0403d81110aa6))) (q (q (w 0x51c477807f0efa 0x33b459d407b809a 0x17d4006810f061a 0x2ae109877d17f6) (w 0x1fc026814700f6 0x13c4341880680f7 0x20ac2298449021e 0x6d446f863504c2)) (q (w 0x33e03f83430b0a 0x14c027882f1989 0x311a0a3c261061a 0x2544ea872f1246) (w 0x194427d862d0f4e 0x2db411b835f1056 0x42c656882f0372 0x1ec0678c2d028e)))) (q (q (q (w 0x33e03f804d0686 0x2594114865d0ca1 0x33c0888b8b04c2 0x1fc026834300f6) (w 0x25fc3b183f6819f 0x1f8c42088150082 0x32bc2888b0b1126 0x31d406086770a1e)) (q (w 0x2dc4bf83f68083 0x19dc3d587a90ec6 0x10462782e70926 0x248c627404198ea) (w 0x32c428786410f2e 0x30c40608c750082 0x1ec02680cf0083 0xd7c4e68c46819f))) (q (q (w 0x32b40ce819716da 0x4441585ad14d2 0x13403f834300f6 0x6cc6564147819e) (w 0x51c008853111be 0x33c03f804d0686 0x10603d804d0082 0x1d6426187391791)) (q (w 0x1eac3d487af0ec6 0x260448b85b70b6a 0x1f8c4208815115e 0x832067c4931126) (w 0x33c2d9850f0b12 0x2d3c38f40cf8926 0x16641f08413028f 0x1d8c3b98add0986))))) (q (q (q (q (w 0x245c3d587a914a6 0x22bc4c08c3703ba 0x124c44987e3102a 0x25446682b48373) (w 0x1e745288a5313aa 0x33c0dc850f0c82 0x1a041dd8396819f 0x1a742048b7d17be)) (q (w 0x166427d85170622 0x19043218b7f0f9a 0xa6c14c89350ee6 0x16cc32c89490f52) (w 0x229c45583690bda 0x1f5c4048835111a 0x180403f84e1019e 0x23bc03d849305ce))) (q (q (w 0x160a067c04d0082 0x161438c819d077e 0x1f3409783110d3a 0x294449a87730c86) (w 0x1eac3d485130a2a 0x227432b85b3174a 0x225c4448d2f1132 0x1ec06787cf105a)) (q (w 0x33e026804111de 0x832097cc370d71 0x16cc3ed883903b6 0x1e5c49184ee8373) (w 0x6e4130c641041b 0x1ec0978b8f0a1e 0x13402088ef0c02 0x1ec0678cb9019e)))) (q (q (q (w 0xa6c14c83888083 0x13652986ab094e 0x29fa03dc19d0b05 0x27a4429404b8096) (w 0x196c47089d4819f 0x119c20b412f8a1e 0x1af406f415d82ba 0x276c39e87450dd2)) (q (w 0x21a206fc28f0926 0x37c42b805902ba 0x210440a88b11616 0x1fc17a88790fc6) (w 0x9a02ccc750182 0x21dc41e88110fbe 0x31d402c850f0252 0x9e02088330182))) (q (q (w 0x58c0dcca33188d 0xcf41d883b906be 0xab633389c109f6 0x27bc2f4847f0cd5) (w 0x311c0dc87ab0ec6 0xd7c17782ed0926 0x270427d82ad0696 0x237c11980270cce)) (q (w 0x1fc33389c1131a 0x316434541b98082 0x6e4156c3a11132 0x6e6020807f004e) (w 0xee41bd897f0305 0x6e458882ed04c6 0x27044c788df0466 0x1fc333898d067a)))))) (q (q (q (q (q (w 0x19020dcc0270082 0x16428782639356 0x6e461880c118ea 0xd2c4e04027804e) (w 0x210406f885680b3 0x276c1af891a8373 0x124c16e88571192 0xd2e1af855a8603)) (q (w 0x21a418483898396 0x2c2c180815d105e 0x1fc19b82b3122a 0x9c0f58c7505c6) (w 0x48c199415d8082 0x190422086cd0576 0x170c3ce850f0c8a 0x25f43aa879d0c82))) (q (q (w 0x2754397892714a6 0xe1417a815d0a1e 0xcdc15980950542 0x31d406082e300fe) (w 0x9e020802703d6 0x21e43f1836d0371 0x6e663387aa82bb 0x20640ed43018cae)) (q (w 0x4bc32d801d013e 0x2ae40288ccd06be 0xc042ef83150502 0x27e28784930c02) (w 0x1d8c49389350869 0x20843fa86e70e7a 0xdb42c7809f025f 0x1fc17a815d0ce2)))) (q (q (q (w 0x27e01380411322 0x84c0d785cb0cf9 0x23c45c6878517ca 0x164417681a51a7a) (w 0xc564c886710506 0xafc2f8837704e5 0xb340e4878d03be 0xc544318c190352)) (q (w 0x1b4437a876b0eba 0x22ac14787250e76 0x124c04f88731012 0x2644300838500fe) (w 0x1c7204fc0270082 0x48c3c689fb14ca 0x27cc3af88f70f56 0xdb422286f50df2))) (q (q (w 0x227442f82cd051e 0x20041d0889710de 0x1fc04f87cf105a 0x27e01380411322) (w 0xee44fe8bbd0305 0x172c19c810f0a4e 0xef45f284f3009e 0x164417681a51a7a)) (q (w 0x6964c886710506 0x4bc18085ed019d 0x574287849306da 0xdb44ed8850819f) (w 0x21cc14787250e7a 0xbd41568493019e 0x104013899100fe 0x694417409f813e))))) (q (q (q (q (w 0x24541b682dd061a 0x33e17183370566 0xb72097c76d105d 0x33c097830d06da) (w 0x9c33886e3122a 0xb8c03f83370566 0x19ea013c09f0082 0x68432240418e1a)) (q (w 0x27e684838280ff 0x313a067c23906b9 0x3044447412f943e 0x29fc65e415d90ba) (w 0x256453f41a1988e 0xb2c4d141a58ac2 0xc066518876855b 0xc5616582d110b1))) (q (q (w 0x90219cc68d10c9 0x15f414786c10fe2 0x16bc65089df0afe 0x1eac3758a51154e) (w 0xda41c887ad1492 0xce400487b10d22 0xc5418381a10f52 0x312c4e4424182ba)) (q (w 0xc1c3b781a08673 0xd76642890e8343 0xe5e160894518e1 0xeee43d868d10b5) (w 0xa321decd2b1109 0xfde20284030896 0xa12209c5b310e9 0x105e311861904a6)))) (q (q (q (w 0x21e4449899310d1 0x1126673830c886b 0x11c3a444678216 0x224c4cf886888ff) (w 0x27d440b450f910e 0x199c02c45118a1e 0x145e0ea81f28a27 0x1c40ca8bcf0611)) (q (w 0x14c601f827503e6 0x154e43481cb1815 0x156e028804f0bb9 0x21a4585814f0f89) (w 0x32dc26e81808ad3 0x113c47e85750ade 0xe0c4e0834716b2 0xe0e332852513a6))) (q (q (w 0x9ae035806d04d5 0x43c54c821900c9 0xb2c03f426b84d6 0x43c459407f851e) (w 0x160e18386ec8aeb 0x318c10580490619 0x107c0248aba8b13 0x2152211c423171a)) (q (w 0x137407945998252 0x27a2dac2ef02fe 0x5fc19145b78cca 0xa3c392432385de) (w 0x9de13b8ce48b9b 0x522122c24510d5 0x29b40a6875b1726 0x944310414d8f12)))))))) (q (q (q (q (q (q (w 0x5840b989d08bd3 0x215a068ca9901a2 0x58644e88790a96 0x13ca0b9c0cf0611) (w 0x1dfc3bb463f96be 0x89c11883088cd7 0x3c335467b850a 0x3312335c3870f12)) (q (w 0x42c067467d846e 0x5ce5648172819f 0x196a341c2110bad 0x20bc656468b9506) (w 0xc2c184810b0222 0x1af650c87948d73 0x1b060e585e51351 0x2660db80990405))) (q (q (w 0x1b7a0dbc54f04d5 0x194c1a38b590916 0x1b9e26c86650a4a 0x524006800b0cd5) (w 0x27c4bf854d0a9e 0x7521c1c6650706 0xf14144809118e6 0x165401f844705e2)) (q (w 0x16b44bd4091804e 0x177c105823b0cb2 0x2af421184fb083e 0x1e640dd83e5171a) (w 0x66a0ddc4870a9a 0x6ec53e82130132 0x6dc398854d1532 0xa3c65040998516)))) (q (q (q (w 0x1eb462b86ab1492 0x30c41838c470f56 0x32c450b84930132 0xe0c63a809103a6) (w 0x148c2b94091804e 0x9c2a68b8d0846 0x8640678b668133 0x2a6404c879914fa)) (q (w 0x6dc398854d0842 0x26601380910dce 0x1b9c2a7810f01a1 0xf941f48c68819f) (w 0xda40b040d1890e 0x285c41341619126 0x15c427d830702c2 0x15c20cdc31113fe))) (q (q (w 0xc240958207083e 0x3443cc819b0616 0x1cc42a684871532 0x136404c8545019e) (w 0x24601380910dce 0x27c4bf82411859 0x2dd204cc0270cca 0x111c1788b710ada)) (q (w 0x27e26c8595007e 0x32c4627812918ad 0x9c04c809f019f 0x266048806b00de) (w 0x166450b854b1751 0x2a44095cc7502c2 0x26437380910422 0x6e42c14091804e))))) (q (q (q (q (w 0x1eaa0cdc89310f2 0x285c0638c470e7e 0x124c048819b0b32 0x9c04c86e718ea) (w 0x21e421b88688123 0x21da04cc8b11126 0x190c63c83291942 0x1ea43d689351492)) (q (w 0x30c418380990cb2 0xe04037809e8133 0x136401f82f11a42 0x282c21d8c828337) (w 0xc9c19286f5124e 0x21e442b816100be 0x5863f188411126 0x2ea20ddc1cb1351))) (q (q (w 0x5840958c790652 0x9c2ac84e10dce 0x21da095c09106be 0x16dc067416181ee) (w 0x9c048812b0336 0x2d6418188fe8433 0x199429286530c9e 0x4ac0cd82190132)) (q (w 0x246013809106be 0x27c6278a8510ad 0x331c0db8523192e 0xb9c31d86650926) (w 0x4d204cc59509b2 0x29443558773028e 0x1eac3d483e107c6 0x2644578c470672)))) (q (q (q (w 0x224c2498b0b06d2 0x13843f188151162 0x1654173863b0cca 0x285c345409989b2) (w 0xb7415983110257 0x22d427b809f0b5a 0x6dc291841d192e 0x199463a8099198e)) (q (w 0x13642ca82e70c76 0x106422b409f804e 0x1e6431a83d50916 0xc2c5ef81b50222) (w 0x190418884fb0b0a 0x311c3d48935073a 0x19942ea8c31142e 0x165426c82e70c76))) (q (q (w 0x199463a8099013e 0x13642ca82e70c76 0x2f9204cc091004e 0x318c1c0841f0a9e) (w 0x1624084409f982a 0xe042a7810f168a 0x6d420e85dc8213 0x96c12b81ed0b56)) (q (w 0x27c084825f04a2 0x31c02588ae8213 0x124c542404b90ae 0x4240258599188e) (w 0x31d404c835f0336 0x1654173863b0cca 0x12e048802709b2 0x22bc2c189f111ad)))))) (q (q (q (q (q (w 0x266458889310d2 0x2df466c81bf0f31 0x16b40954109883a 0x4262918cb10212) (w 0x1e5c491858318f1 0x2cec6588109073a 0x9c35c83110686 0x16aa084c04b0122)) (q (w 0x32dc3e8838104ae 0x19f2095c523083a 0x2cec2ee804f19fe 0x9c2db809f0256) (w 0x14941a18652813f 0x1a34433412b8cca 0x2641838c790252 0x12c084809f0256))) (q (q (w 0x1882025c0270122 0x25fc0f4814d0bee 0x148c65940918b1e 0x26633a80ed01c2) (w 0xb6c2a68b710122 0x18ec334848f036e 0x1364025858f0cde 0x17a41c04091804e)) (q (w 0xb6c2a7809f8fa2 0x163c337848f0122 0x5ca048c0270096 0x534310862304b2) (w 0x2642c7897f03d2 0xb6c2a6854f16e2 0x19bc31d8669091e 0x9c26c804b0b1e)))) (q (q (q (w 0x5442bb40918122 0xd8204cc09f0a9e 0x2440be84010a9a 0x163c247863b0132) (w 0x9c26c804b0cde 0x52c1e6877a8097 0x99c2cc40919162 0x24663a803d0122)) (q (w 0x13643398cef1999 0x215a04cc0270096 0x16d42fd809f8b32 0xc2418783110176) (w 0x1cc4108896f01aa 0x31d40db80990a9a 0x12c0138513053a 0x1e6406887308133))) (q (q (w 0x1c402a8199060a 0x18fc184810f0216 0x151454c8cef0676 0x136428980990baa) (w 0x1c602580270ce6 0xcec13b846700a9 0x147a068c48b0ace 0x19cc26c8119045e)) (q (w 0x15e467c85648213 0x1d3c19d852308ae 0x34408480250c62 0x1c42a6854f0e62) (w 0x46428980990baa 0x9c025867309b2 0x246048829c80e3 0x2442d68c631861))))) (q (q (q (q (w 0x15dc27d841f02fe 0x1cc42a684870ade 0xbd4038837b06f2 0x19cc37284d90232) (w 0xc32038c0270096 0xacc417817f05ba 0xb8c371850d0772 0x4640388915066e)) (q (w 0x9c025867309b2 0x17bc2a6871a80e3 0x12c038836d0b1e 0xdfc2d8404b804e) (w 0x9142a681eb031e 0x12c02e803b02a6 0x1644223403b804e 0xbc4527404b8cde))) (q (q (w 0x172c2d2405d8b2a 0x46401e40718416 0x8bc33984d9080a 0x26650f86568123) (w 0xa32068c9f30559 0x33c40c2412b889a 0x51e61d8778826b 0x1e9a0a5c20f1111)) (q (w 0x29d41e3414d93c2 0x5ce1738ce082a7 0x24d43b1883f1595 0x2a425d417d8f3a) (w 0x4cc09b84b8831f 0x25435d4199830a 0x6de52183f68337 0xc320f4c19916e9)))) (q (q (q (w 0x7ae1b9833f0452 0x7aa107c16b0719 0x2a6c32941eb815a 0x90653486d68433) (w 0x91613f81b503e9 0x96629585cf1279 0x333a133c51d0e49 0xea45ba427f80e2)) (q (w 0xf6c36e428b874a 0x1c5c1c9405180a2 0xc7c44242db877e 0x1bda181c8b110ee) (w 0x29dc458430585d6 0xf9c1fe4325915e 0x15412c81128673 0xed407283b08227))) (q (w 0xd864ea889681cb 0x90632982410c9d 0x9d40cac19503a9 0x78e0e581e286e7) (w 0x1dda1bfcc531959 0xe0e007800b001a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,144292685089085652270550895188233391587332),(2,1153060608667066549),(3,22951927833),(4,27985092627),(5,113261375897747),(6,113261375938718),(7,113262785314974),(11,1080970574069645424),(12,106663500726277),(13,684577933243072517),(17,14056711752231344865312),(18,129758010237125),(19,15034179796),(20,1531292598890307604),(21,23575750718061234219982854),(25,106663500726409),(26,106663500767381),(27,9334926305739763105938),(28,109414427410578),(29,1794260),(30,11275534473),(32,3394583760614417907737),(34,15089778950057228369924),(35,123157383282747),(36,15906611389),(37,132506252026009),(38,127254089643612146487050244),(40,990909029768659090),(42,13691617436),(44,1153060605781328059),(45,98966449619093),(46,96768366002329),(47,170428463489049),(48,959372836052836505),(49,23019012146),(50,106663500832914),(51,106664373272722),(52,113812473921682),(56,1085498367852109997),(61,195724143591492),(62,195720317820963),(63,4612100385331260858388),(64,2287666511907509387284),(67,837768494120058942),(70,45084339298329),(72,1044958822568345793),(75,11363464596172608577555),(76,68726859464764),(77,1711436585461309493),(79,138554572472344),(80,12544222866021097578525),(81,10182836931263069331474),(82,10182981046451145187346),(85,8892389109849510027427),(91,126037305911864474783621202),(92,954848893111279762),(93,116560313409685),(95,10920724722354997215240),(96,138554573062240),(97,193137990638882247014594314246),(98,112162870960284),(100,119988322720109106554781700),(103,1135039060379074728),(104,1896051181412065302),(105,711653413721637011),(106,10604437650),(108,8560118005452407849096),(110,1153054010254893209),(111,29319587333385205233876996),(112,1153054010859290784),(113,11474127033020337799176),(114,77378373754336014173937813),(117,1585320401322909727),(123,5503459381),(124,959366237707772040),(127,15121510078609214046209153087049875460),(128,1139531116745236628),(132,1044958822568411329),(137,5132031527738884601685400620327058),(140,140751985451177),(141,15532428756830967447572),(145,230905831235613),(147,120960977551519),(148,1024113),(149,1080987070704001230),(151,1080969472074547260),(154,8265006137317552038046),(161,3121211),(162,131952670105653),(163,623992510225375280778581688340),(164,927840490963058740),(165,1540347633679401024),(166,64079857656638373778096274),(167,138550948364351),(169,1153060607526371541),(174,128655746728000),(176,1080962874132283457),(178,1585320401322631193),(180,1585320401322614809),(183,1396148323836379161),(184,105563317280821),(185,102816485318825),(187,1441187618913452049),(190,209460723499033),(192,864779649745649816),(193,1008894837821505688),(194,1008911880453079196),(195,1008911880453062808),(197,1396146674367512598),(199,972894630654976147),(201,9298023808193998979221),(202,11678310565),(204,8265114239652265730206),(205,118761550749717),(207,1558296054712672282),(208,131957100380230),(210,58830382301216),(214,1541591888941272553707278082113540),(219,72544109475053029327151240),(220,25703366709),(221,495430047629721641),(222,98967590576290),(223,1062978719441445059),(225,170428664717347),(226,196819963682851),(227,1062978718233215141),(228,24025358377),(231,2619613315346441830404),(232,58337459986447837324140680),(233,11678318759),(234,11678310562),(237,115759259418575661149847556),(238,671823),(241,1333096279248805896),(244,554662427453287320824640118920),(245,64382827008333724781854867),(252,57491281263333675548262985215131041796),(253,106115490029716),(254,1342104578082299938),(255,6369414459848786694579663816376346),(256,792374714829109685930913316909),(257,9298023808193998921884),(262,25570394304),(263,96717644530288698296041501),(266,9445818460807668277424),(268,9445872497405590020283),(270,114859537981652103437107245),(272,122608164495519),(273,208915598319661),(279,127558449897625),(286,108202919490522583599808516),(287,22951796803),(288,633901773527696444696206721204),(289,6491123774564741343056225133461536),(290,72846340749793457857699976),(291,1400657970374770692),(292,59379131236388),(300,9335110967620284145837),(304,1053947874310455388),(305,1080992561818861660),(306,1081692322856198993077444607029363975877869572),(307,15386336485218885615620),(308,18776927656597554358921924727409786884),(309,76170997605355808047456415),(311,210022493020323),(312,22951878681),(313,277322145214811609954594832390),(314,8560158541697680441497),(315,77378779596215884843425952),(317,231459681370194),(319,72846562340428466443952315),(322,864788446912544936),(323,1080961229026328744),(324,594281343638898662748470952072),(325,77681453772978409536954504),(326,1080987069898670284),(329,1387139475112747028),(330,869297544567750809),(334,138554572701748),(335,119860593516741),(342,1396151622773940246),(348,8597169143777383063705),(349,188421),(361,98966247579705),(365,405370151186817093),(366,116558635663509),(368,106115020071065),(370,846776247090618516),(379,1612387633920327732),(380,1896066026362781716),(381,1044953873959755847),(382,1540359725622575186),(383,846777897163366547),(384,1080992565509857332),(385,9298239979326844829757),(386,7969862727490080022678),(387,16108044399),(394,98967321321529),(395,1008919577906888800),(397,14021128846211247677481),(398,8458611580495032300449579854422020),(400,986405430141468826),(401,1013416029634896008),(402,109417084915129651676676170),(409,2210970833029067331860461986643972),(410,1013427025690697876),(412,8560262142083779297474),(413,112163139592379),(421,12818694182),(423,139103993340097),(428,76171108344352201986490524),(429,633898146454972594341362909357),(430,210022828605626),(432,12544794892993701838868),(434,29319845709415372709863449),(435,92919000473623),(438,16174817433),(440,2292152470062705267505270049783812),(441,70124818773590147291472025),(446,12886466746),(447,8154415747066865418386),(449,1053955574180593770),(451,927837192025522216),(452,12818694185),(456,1441187619047669777),(459,11437846119086717026326),(460,170428664864793),(462,1711499815500619836),(464,954869236425367636),(465,93694629009482572821037060),(477,864793394311708730),(478,11438062295176090812528),(483,1139531116745236676),(489,1058468521871622306),(494,116561924366530),(499,13826056386),(501,8707854107422429339785),(502,1008926177526521949),(504,995415928467857573),(506,123709756711108),(507,72544109475053029327159432),(508,995401632870473885),(512,1153049063056646297),(517,1071986469458256035),(518,93090424349585941761245209),(519,131954281144384),(520,1711436584052072501),(521,1053941277240696884),(523,633898146602654634422681567400),(531,128656686538949),(533,11544002637),(534,1513271052884099147),(535,132506252263620),(538,11438116338371216605308),(540,196819964010575),(544,22951927830),(545,120410818715801),(546,93699573196309319809171506),(548,103366643802266),(558,1720568578212331599),(560,981897980142665818),(562,15827801855187573358662),(564,24025874499),(566,188570405347353),(575,67707446794746100534542494),(576,1513262256791076940),(577,1513271052884099148),(584,121510263562434),(587,210022425952367),(591,14647124667723489001476),(592,120960574496915),(594,15384967394231975297060),(596,102766516501106982958301189),(598,132506990682287),(600,1585320400852852761),(612,24092655638),(616,1013430326977274009),(618,117111143178393),(629,1062978717293699247),(631,25637503168),(634,626468692350852486741131436194),(636,72542633541849256358625416),(646,1080961229026295973),(647,11438116338371619258492),(648,1135012671697256572),(651,70124486732196820519501960),(652,92919471218836),(653,25569378366),(654,1751945887061426180),(659,1085497268340482223),(664,4705996930333228037881625826369689),(672,1135030266232520916),(680,15034212570),(681,138554169950332),(685,138554573168797),(689,972891881876037768),(692,1135039059976323196),(693,4612172439626495467540),(697,8670956115124821655739),(698,1013430877135790239),(701,1585320401255964752),(706,103366241099940),(716,131951596904472),(720,71637525768281353465749659),(728,138554572750906),(742,27985068085),(746,138554573168874),(747,1071985916682657962),(749,508965586127536169),(752,1053947874310463552),(753,62129655603248),(757,1153060607929000124),(760,2932815),(764,112161730027669),(772,202317723713553),(775,72846599242925462586622112),(783,1139534415280119956),(787,28991701042),(791,855786745685713044),(794,70730241040197231972810914),(804,8634062631925674623125),(806,195720653479981),(814,141299862118564),(815,1720513609006547054),(828,14351864145614343290884),(829,7084405511049885106344),(831,14499483139698522718212),(832,14647012050793696116740),(833,1071985916682657967),(834,14794631044877875544068),(835,15089787958356128956422),(836,60478642864169),(837,68726725001276),(838,7382507561),(839,5503410201),(840,3547457),(841,11363464597822077575204),(842,2547777),(843,7584178244),(844,14315015698961427202052),(845,1582216129875072045039775274549252),(846,14610163604140780027908),(847,2629694),(848,14942204997467551956996),(849,9298240007367009075354),(850,14351918195407746891782),(851,1603343596931948585),(852,14610172612439680614406),(853,28253503538),(854,28723265586),(855,72844901930781155104465056),(856,22951927878),(857,3252501),(859,1724947381122146345),(862,128655746236484),(863,3186971),(864,508940846511833129),(867,12544632748019657965653),(868,1013430327178862740),(869,3514711),(870,23624155153),(873,3449129),(874,3547433),(879,633893310309008307953239031960),(881,1153027620029767855),(884,3416373),(885,3449141),(887,1703910586891928834940339568640004),(888,3547445),(889,2924855),(893,20871528473),(894,3547447),(895,3025518258807913086996),(896,3416379),(897,15496328000625061617717),(898,436895897461628957),(899,1139539913106489500),(900,1153060604975882388),(901,106663500726289),(903,25636462654),(905,25636118587),(906,3383643),(909,1085491220154319041),(913,3416411),(914,27985068082),(917,3285329),(920,1135039061318549662),(921,414381199201837081),(922,128651249950725),(923,5503500338),(925,27716632626),(928,132505648242857),(929,901161),(931,981891382267494490),(934,1715922041670615114),(936,873790697559441448),(940,3514721),(941,927837191354384408),(943,3416421),(944,1711436583985127484),(945,3449175),(946,3129403),(948,24764071977),(953,3416427),(954,3137899),(956,50583239704596),(961,2810167),(963,1135013769598091388),(964,927847088032825408),(965,954869784503271508),(966,195721458720809),(967,567647814387152170782995185821301432434692),(968,130857655943341),(973,1387144423317872681),(978,1139543212782231701),(985,990912328102264981),(986,113261375897751),(987,8781708647608557986005),(988,115465181766875633651769426),(990,63478344985926690733771271677411377156),(991,1342130966160039973),(998,208915598417965),(1000,131404525985950),(1002,11363757331797856657449),(1004,14020088499304699224117),(1006,9298240007917838893258),(1008,132505648242872),(1010,1396161518982594598),(1012,37782916629923850497703956),(1013,972883634465087540),(1015,76171182144862936817508547),(1017,8301904129062719357064),(1019,119856968712215),(1021,92369177813049),(1023,1657386792662081613),(1025,7969952820925654655112),(1031,131957436186847),(1033,131957099831405),(1035,25637159098),(1037,959366237774938265),(1039,15704399983),(1041,116561924382917),(1043,563010432735363132),(1045,1139540462862295221),(1047,11476992165),(1049,139103993290945),(1051,1085495068042207385),(1053,3984766966688788135977),(1057,170428664815654),(1115,563003285439881257),(1118,21460130551753330342887428),(1120,986402131136774339),(1121,1711436585125814325),(1122,1711436585461358645),(1123,25636487227),(1125,139104127639708),(1127,3383607),(1129,1724175665335251888982071854546948),(1130,1062978719374139562),(1134,1139541013624758459),(1135,139103053766828),(1139,24025874467),(1140,132506252222648),(1141,1396149973103820841),(1142,1396149973103820825),(1144,999920078253678739),(1145,8117553784117240520858),(1146,548914),(1150,140754468577483),(1152,1080994217730908366),(1153,1630365194897940522),(1154,1071985917487964323),(1156,623988580810597178802244591769),(1157,139101912670389),(1158,3137917),(1159,210019607330926),(1160,1711436585125765173),(1161,11363757331797856657444),(1162,106115422920868),(1164,3137879),(1166,1387139475112869893),(1168,1711436584387829820),(1169,3383679),(1171,3416405),(1174,1080992565912993904),(1175,139101912703165),(1176,8892375584755768672392),(1177,563009331411722262),(1178,3416445),(1179,990910679573176515),(1181,22817710085),(1183,1139515171880214682),(1184,436893148682633241),(1185,27716632655),(1186,170428262187030),(1187,27649409060),(1189,120960776315085),(1190,123709555384525),(1192,24092983358),(1193,139104060186811),(1194,2629941),(1195,113262516822174),(1197,24025899046),(1198,24025899078),(1199,3121493),(1201,139104396091548),(1202,8744810636617775857818),(1204,25703579716),(1205,3129423),(1206,77380587588830130597200053),(1208,208915598811228),(1209,11585118262331840045082),(1210,869297544769216676),(1211,1585335794821455952),(1212,851281496790900884),(1215,17181253785),(1216,3129409),(1217,195720317935657),(1219,995403832497774773),(1220,68010047216050380687458440),(1226,1067481769648562348),(1227,1153060609002791125),(1229,208915598762076),(1232,846776247292018836),(1235,60477300711449),(1237,25570443498),(1238,8154307656826913833117),(1239,208915598762044),(1241,68725986992205),(1245,1957926),(1247,104466155413658),(1251,68726725025852),(1255,123709823819972),(1258,186923151433748),(1259,170428664791065),(1260,186923151433796),(1261,22951903257),(1262,414377900465627161),(1263,13577312605488510672937),(1265,436899746893275161),(1268,50583239565337),(1269,1540369625253904406),(1270,139103322218668),(1271,3449191),(1272,3137895),(1273,3449143),(1274,3137847),(1276,8154442768665032343698),(1277,24025874473),(1278,113261375971486),(1280,195728707903685),(1281,139103053717676),(1282,130857655181387),(1283,3440750),(1284,3129457),(1286,126038486647562444502089769),(1287,7583875134),(1288,20871528498),(1289,1558330689396105298),(1290,131405465313438),(1291,131954281259071),(1292,28253716548),(1294,68726859595868),(1296,8855500134100026220746),(1297,972885280779018311),(1298,3137905),(1299,1724940787072729168),(1301,1711436584052023349),(1302,37782326334113491792052260),(1303,1711436585461702748),(1304,3959881750),(1307,28253503513),(1308,23690100761),(1311,188570204045334),(1312,45084339224601),(1313,13826056389),(1314,71335294308875746953150634),(1315,563000535318700054),(1316,3481969),(1317,22952861778),(1318,2809966),(1320,3449189),(1321,3449173),(1322,8892375602351109095560),(1323,8560118009301034107033),(1324,12544222869319833788441),(1325,1044953874094424133),(1326,3383361),(1327,8560262144282265665672),(1328,68726725247041),(1329,8560262144282802536584),(1330,3129375),(1331,1153060607526346938),(1332,131957302050973),(1333,172627352576026),(1334,1135020367473262716),(1336,8892402627797767954608),(1337,119860995194963),(1341,22951649305),(1344,842268249215500451),(1347,8560118009301034106919),(1348,116558433779735),(1349,1711436585126076507),(1353,1044953869933224007),(1358,1085486271412338824),(1359,22951977030),(1361,1711436584387518493),(1362,45084674670614),(1363,131957100183664),(1364,1153060608599883932),(1365,132507057873052),(1368,15532428756830967447588),(1370,7969822195093433688212),(1372,8892402629446632571036),(1373,1062978718233223341),(1376,9445818463007429746864),(1377,9445818460807802511536),(1379,131403384914083),(1380,138554371817629),(1381,22951804953),(1382,959372835851509917),(1383,959370087072440473),(1385,1044957723593662600),(1386,1396149973305196582),(1387,22951976982),(1388,117110606307481),(1389,3394610783863395532820),(1392,3407931),(1394,860290344910356643),(1395,1153060606586699971),(1396,25703366706),(1398,1153060608600146113),(1399,1153060608600088769),(1401,756688304107593768),(1403,6107414578),(1404,1053963273782206618),(1406,25703366715),(1407,671803),(1408,745531),(1409,864793394311733306),(1412,9445602263833614090400),(1413,138554572243055),(1417,93089686452799196591702036),(1418,229254281846834),(1419,837761893560393765),(1422,1531292599292960836),(1423,14765695124),(1425,128657827389637),(1429,2531387),(1430,1153060608667197621),(1431,7859033635463355334792),(1432,563010433809350718),(1433,131953475838004),(1435,25637543998),(1437,112162871140533),(1439,508965587268288553),(1440,12483723315),(1443,22951903263),(1446,8043739782374401204373),(1447,126045163792461872479911940),(1448,1540347633276747834),(1449,1153060608600146101),(1450,1153060609002799291),(1452,139101912670395),(1453,8560226107788530876568),(1454,12416622729),(1455,995407680587128986),(1456,1067465274222354596),(1457,131954281152575),(1458,918837140670292132),(1460,1612417321942712378),(1461,1630365194897940554),(1462,1139515171880214698),(1463,77380144857966264442167465),(1464,1044953874766086280),(1465,990910679572979865),(1467,27917959193),(1469,369329258063347737),(1470,990912328102273171),(1471,1711436583582310429),(1472,1724931989771395097),(1473,1711436585126027349),(1476,208915598680141),(1480,1711436585125814331),(1482,11363757335096391540756),(1483,12819161250),(1484,2809921),(1485,68725651284027),(1487,563009333559517249),(1489,855786745148817573),(1491,60478642962482),(1494,170428262039574),(1496,101716705083529),(1499,1315079681447616549),(1500,120960977461407),(1502,8892159402627806052505),(1503,128654940954676),(1505,860289794953273506),(1506,7583809574),(1509,123709890928812),(1512,121510733455532),(1513,93091309752765234681323556),(1515,945890769034245209017639723090),(1516,65893504672012992762839186),(1518,1153060609002799285),(1519,103366241099939),(1520,139103993241793),(1521,3440702),(1522,8670969634721742938284),(1523,112163139592373),(1524,846777897163399321),(1525,77379406835057286410895529),(1527,1067459227311104173),(1528,633898146676441610717519790248),(1529,7527118359970660556956),(1531,1135019818724311220),(1532,102815747006615),(1536,986391134141128853),(1537,1139540462862434491),(1538,1135039063197188164),(1539,64080005230591513344573586),(1540,8117553799512148492474),(1542,783719804926460067),(1543,131957099724838),(1545,990912328102305951),(1546,129758144225455),(1549,131955623329875),(1550,8855500134099958923459),(1552,414377900465750066),(1553,9298240000217968967848),(1554,102265185853589),(1555,131953878605882),(1559,1540359729649106966),(1560,138554573144173),(1563,138554169589871),(1564,8634062623129246097582),(1566,837768498012176421),(1567,102264782405655),(1568,70730351792736861527752850),(1570,1396149973103747094),(1572,70730351792736861527957666),(1575,25637552320),(1576,11585118262331840045098),(1578,1013432526403297454),(1582,990909029164687507),(1586,11438116331772267429950),(1587,28253503541),(1589,210022828605504),(1590,9445782428162425848005),(1591,779216205366214819),(1592,105565599031354),(1594,138554572963924),(1595,120960574726297),(1596,131954281259072),(1597,138554572800064),(1598,846777897163530409),(1603,129758144315567),(1604,7583834153),(1607,1878133000236826683),(1608,5503500347),(1609,1387207645035118597),(1610,7084387462558729584693),(1611,1058469622255935695),(1612,8855513638851594379466),(1614,25637552314),(1615,9298167936026860560442),(1619,864793395117137981),(1620,14020390289414376366172),(1621,14094447511374476558460),(1624,1135039060378976380),(1629,2932743),(1632,25637552362),(1635,8670956115124821647541),(1637,1139540462862434485),(1638,8670956115125022998715),(1647,64080005230593712703373458),(1652,1058449279075852442),(1657,918833841128644764),(1659,76473229051235223052034201),(1665,70730278001244871293337749),(1666,70730278001255318868623512),(1670,114856217869528184902123612),(1671,25088088746338071961796612),(1672,92362533806097),(1673,21460130551749482052190212),(1675,1085496717511090332),(1677,9445872508402115551413),(1679,14020606465495427686492),(1680,7969853728537095381128),(1682,76171182144862937220243660),(1683,1071985918628978861),(1686,911196411547604246277756125242),(1687,128657088438356),(1688,116560715481151),(1690,1724912745901768726)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1473399 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f8a1c9c49913b5 0xe961b489d713e6 0xec640b890d1951 0x2d9405a823700a9) (w 0x2d1c45e43bf8566 0x189414d8299098e 0xfa629c890a878b 0x106633286510c9e)) (q (w 0x107e1a686670ca1 0xa1412682510611 0x11ac23b857684a3 0xacc1d4897e8847) (w 0xeba1d4c51905d6 0x1ac13c81f312ae 0x3521d7c51700de 0x9f41d74437814e))) (q (q (w 0xd41ea8be700aa 0xea621b83a8806b 0x124c3bc8c91193d 0x113c185865518ea) (w 0x154357848b089a 0x100c0da82af07be 0x5540ad803501b2 0x206c01f806d16e2)) (q (w 0x5d455a80af012a 0xd626f82eb0752 0x206c01a801514c5 0xfc1d4806d02ea) (w 0xd34603403589be 0x165401a41558362 0x2bc0bc8ab4806b 0x11542a1417985d6)))) (q (q (q (w 0x240422686548753 0x100c1ff8593090a 0x337c02a43af87aa 0xdc1a68989075e) (w 0x29c059817902aa 0xfc175803501ea 0xd3433380e4875f 0x5d41f2800f04f2)) (q (w 0x2cc0bc8155006e 0xfc17580f5014e 0x172072c035060a 0x3c13c80e512ae) (w 0xdc182817507ca 0x29c059817902aa 0xd401f82eb01ea 0x74400640e5875e))) (q (q (w 0x4a445141558362 0xeb45ef851683a3 0xfc2ca897f0516 0xd4182817505d6) (w 0x6940a3428b80de 0x12342d380c118ea 0x285412a8055089e 0x3640f9847b036a)) (q (w 0xf7c0b1809516e2 0xe41e4800f04f2 0x394145817502aa 0x29c4c481790166) (w 0xc1401f82eb01ea 0x152072c595006a 0x100c1fb844b048a 0xa2c072859516e2))))) (q (q (q (q (w 0xbac01f898902f2 0xdcc0f94035806a 0x157a072c2eb007e 0x51e44e88a509fa) (w 0x6f20aac4df0069 0x5d60f981f104fa 0x192c48583db097d 0x296a0bccad90166)) (q (w 0x12459641a587be 0x2020decacf16e6 0xd144f640818652 0x22720f8c6510c9e) (w 0xfb445288ab09fa 0x91650488a883e7 0x1f410f81d90359 0x5a203ec57f0c0a))) (q (q (w 0x36c15441698a02 0x1b54378818b03c2 0xa3c3ae8767119e 0x194c2e789ec81b7) (w 0x63e26b818e83b3 0x283a0f0c2d91625 0x87e42a884906de 0xdbc0f08a0f1121)) (q (w 0xd743d586eb1682 0x257444241e1843e 0x7845078876843f 0x1eac4f7821f06de) (w 0x13ec1d841e186ba 0x1eaa12ac0950972 0x3464c0836901a2 0x1914219811f0665)))) (q (q (q (w 0x139c27282798c82 0x1f2c41484ff0932 0xa2e3ce874b0eca 0xaa62a684870add) (w 0x64e4df81930615 0xbae2b58c950fd1 0x2222182cb0b0cad 0x29ca1a2c8930a0a)) (q (w 0xda444543738926 0x22942d988a0875b 0x2b5461f82c4875f 0xf261b78c708763) (w 0x1f421f6c35f0612 0xffe186830902ae 0x10de44689c71155 0x10ee27f83ad0d15))) (q (q (w 0x1d8c223ca7b13ad 0x112e4c087ab13e6 0x1ef413c444f9126 0x1e743d584e509ce) (w 0x113c42b44578e96 0x119e26786c8889f 0x24ba235c4510a8d 0x214392447788a6)) (q (w 0x28c1518724890b 0x10f434286b5090a 0x19042538225024a 0x24d449384950ec2) (w 0x19cc26c8118844b 0x121623a8404887b 0x15bc2bb81370301 0x6065b8806d15a6)))))) (q (q (q (q (q (w 0x1522243c9870975 0x4f4062448b827a 0x63c56c82b508a2 0x31617480b30942) (w 0xad459d81b10a21 0xf5c1ed878715b2 0x12ec06282e90166 0x6540fa40c58166)) (q (w 0x1ac5b88617177a 0x25fc17881e900da 0x10d20c7c4d7007e 0x63a0cac8930d2a) (w 0x25fc33b84358b2a 0x135c2ac80c5032a 0x1392062c8ab089e 0x18ea0caca8b140a))) (q (q (w 0x8bc339805b05c6 0x12862c78a54891b 0xda4165828f0101 0x1282263c149097f) (w 0x1e0c0c544a189b2 0x6a406d85808a23 0x134c201875b079a 0xcc0e5858f06da)) (q (w 0x34007800b0072 0x1cca289c387059a 0xdb418b875b09fa 0x1e2c01c80330942) (w 0x1184006800f0016 0x24c2230c5130076 0x134c0a645138b22 0xb8c338863b06da)))) (q (q (q (w 0xcc28984610292 0x27f4007800d0016 0x2974397414d8b1e 0xe92230c495094e) (w 0x2e6456b4513851e 0x10d44a0875a8a2f 0x134c202847b06d2 0xc5c2c7814d0f12)) (q (w 0x2c01c80330942 0x110228fc00d001e 0x1e24220c0c71732 0x2c28f878b029a) (w 0x101228fc00d001e 0x137c4bf805d0c2e 0xcc4fe851f0eb6 0x34007800b0072))) (q (q (w 0x163c52f405d8b1e 0x3c00580390066 0x11043ad451f801a 0x1e243c5851f09be) (w 0x34007800b029a 0x198c5aa847e8a3f 0x1d6c3c384fb01f2 0x1d641c989770aba)) (q (w 0x26043d587af0ec6 0x1e24202847b00ba 0x134c2508317029a 0x147c2c780330072) (w 0x176007800d0016 0x44c66384c714d9 0x12e40968095184a 0x1d6a07cc00b09e6))))) (q (q (q (q (w 0x1ed425a8b2f0896 0x3c006800b0066 0x44c07c8c408227 0xf6c02e87470332) (w 0x147c26984030702 0x163c0a687890aaa 0x2c01c80330942 0x131202ec00d001e)) (q (w 0x7743d58763047a 0x3c38580190cae 0x66234800d0016 0xfdc3988a01078d) (w 0x12643c5874709a6 0x2c01c80330926 0xe602e800d001e 0x294401c89ef0031))) (q (q (w 0x17942ac86570f56 0x2c007805d002e 0x6a406d4019801a 0xdc1c181490d4e) (w 0x1cc40e582d5069e 0xc8c3ad843d070e 0x3c02e80170066 0x6418b800d0016)) (q (w 0xe65268ad6806f 0xdc3c48369134d 0x3e44bf875a81f3 0x3c02e80170bca) (w 0x5a07cc00d0016 0x2c007805d0d82 0x1e241b48387001a 0xe1c16b828f006e)))) (q (q (q (w 0xdc3c480f90227 0xdc089878881f3 0xbc426e80f48227 0x12fc1d280950eb6) (w 0x19945368113051e 0x2c01987b501f2 0x6418b800f001a 0x1d4200cc0370f12)) (q (w 0x27f42f2868d09f2 0x1e2402e80170066 0x2c00c8149006e 0x762005c00f001a) (w 0x30c2af400d91ba 0x7c200bc45d001f 0x16e4545400d801a 0x1c8c49187b88033))) (q (q (w 0x13f4019c7550ea6 0x18e42034037892a 0x2541598b5d0c6e 0x17625384ab079a) (w 0x1cbc49187150f71 0xdc2ae847b00ba 0x222444584fd092a 0x1d8c1c940378076)) (q (w 0x198c635405d8f56 0x199c425805d0cce 0x2d4465815c80bb 0x14ac41586670202) (w 0x1994446803709a6 0x12da061c3430cce 0xefc22980f589a6 0x14ac41580c305ce))))))) (q (q (q (q (q (q (w 0x199c332888d006e 0x2f645b640378686 0x3e605a84b88187 0x199c01b805d1115) (w 0x195c17c87aa806f 0x222c27e8495081e 0xacc01d8889012a 0x223401b82e9159e)) (q (w 0x198c33386650686 0x137c01f8562806f 0x33dc02a8451089a 0x20bc0cb8229042e) (w 0x139c07d830d0892 0xba415980af0562 0x1763d487230686 0x17602e89d51129))) (q (q (w 0x2a061c3430185 0x196034806700ca 0x45422483810615 0xdcc04a805c80cf) (w 0x85c465882b09f6 0x8a4333806700d6 0x29c06182b1032e 0xacc0578acf0076)) (q (w 0x1eac529834305d2 0x106c2d185df0cae 0x19c03582171196 0x19411480550cce) (w 0xec05780c3032e 0xacc05382b1159e 0x194a02ec34305d2 0x15402e865108aa)))) (q (q (q (w 0x2bc05380c30452 0x2b3c15882b30076 0x268202ec34305d2 0x1541bf813b032e) (w 0x11544fc822d1406 0x19e1a186510ca6 0x1c22034c04f1359 0x2aa402a8965011e)) (q (w 0x194c22a801100d2 0xea057c3430ca2 0x2bc03380c38a56 0x2682033c3430ca6) (w 0x65c11480690172 0x8a432e40af86fe 0x30c4fc80af1406 0x2be033805d0686))) (q (q (w 0xd0c029862d077d 0x2e6057882b00ce 0x12dc25c84530bf1 0x4b605a88ca8227) (w 0x12da07cc0f91195 0x3e42ec814988a6 0x134c033882b0cc6 0x19a057c0b9015e)) (q (w 0xaf401c40b98c5a 0x21545e28af70bca 0xe207cc441109e 0x225444d8a890bca) (w 0xd7c01d80f981f2 0x2e415982dd0616 0x1741a180af006e 0x278a057c0670cc6))))) (q (q (q (q (w 0x2e642988a10932 0x24fc047862f1341 0x53605780110686 0x2df462e84f51645) (w 0x199c01d80c311e2 0x2bc009801100ce 0x198c02e80f882bb 0xd7c033803702ba)) (q (w 0x1bc1c04037829a 0x7ac08681b701f3 0x18dc31c80530976 0x2b415989a116ba) (w 0x2bc008814d006e 0x19c33286670cc6 0x45c06940118686 0x1940db803780da))) (q (q (w 0xf5c38481b30c6e 0x12ec5ae8a030a7e 0xacc15b81010972 0x243a033cad90022) (w 0x2be496881f144e 0x11ec3288aa90b5a 0x2d7420188030c6e 0xf5c00882e305ce)) (q (w 0x1944314840281a7 0xac463e8237007a 0xf9425b8a0301a6 0x19c05a8ad907ae) (w 0x1540a4865481a7 0x2a4c057410d9406 0x18dc2d685cf0342 0x2ba08bc6530caa)))) (q (q (q (w 0x16b42e781a11446 0x2bc3168650815f 0xac41718117096a 0x1945ef803d0366) (w 0x2b456c801101a6 0x2be03380b5021a 0xa345ae863116e1 0x19c05a810d00a6)) (q (w 0x19443148b7081a7 0xac463e8237007a 0x14c56c828d01a6 0x2bc03380b5021a) (w 0x222c3cd886080cf 0x194c29d8aa8815f 0x21544bf886681a7 0xb8c339863a821b))) (q (q (w 0x195c125865a822f 0xa9409286ee829b 0x60d180010526 0x2b5a0cccbd118ed) (w 0xa1a0d0c65b1232 0x2ba440b41d9844e 0x2fca0f5c373051e 0x8f616f8acd17ce)) (q (w 0x2f0c12b837b0015 0x95e1bd83088497 0xa3605a85370971 0xa2109c2130619) (w 0x31e2149cb8312be 0x4c402a42a58652 0xea15ec30b17de 0x199c4bf42df8a5a)))))) (q (q (q (q (q (w 0x2e9a17cc03b0a82 0x211c2f28317851e 0xee414182f910aa 0xd7c1768543026e) (w 0x254c22a833d17d6 0xec2a080110cce 0x28da17cc3a1092a 0x2fac1af8be3092a)) (q (w 0x199c4a98455067a 0xe8417c803b0a82 0x25fc4f4884e85f3 0xe8433382f910e2) (w 0xec2a0801109f6 0x21341b989e285f3 0xd0e44b84fb12fe 0x222c44f8365109d))) (q (q (w 0x2774428436590e2 0x29a4328437f90e6 0xa3c520884c8707 0xdcc437888912fe) (w 0xec2a0801105f2 0x21b44f4884a870f 0x32c3b1878e874b 0x3443d587a9079e)) (q (w 0x1fb44c084610e0a 0xa3c4f4801b109e 0x4416984fb05ea 0x211a00dc03b0a82) (w 0x1504008801b0882 0x150400883a50076 0xbe44bf84fb0076 0x25fc1bf401b870e)))) (q (q (q (w 0x13ec1b983870036 0x6e01d85410022 0x2234147836915ed 0xdcc2e64387913e) (w 0xdcc39243bf8076 0x13141b3855e87ef 0xefc39e875506cf 0x13ec17c8373070e)) (q (w 0x4ac5b843bf8076 0xc240ab83808257 0x1d641b34405861a 0x26043d587af0ec6) (w 0x13ec1df887310da 0xdcc2a082f90022 0xcc2af43678076 0x21c4436803382da))) (q (q (w 0xefe1b9884710e6 0xe9632d83690749 0x27640cf823f0639 0x1d8c391893b0142) (w 0xe943d587a914a6 0x2861b2838705ea 0x225c44a80331099 0xd9c1df80a11112)) (q (w 0xbe400884fb06e6 0xec2a0801b0c96 0x64414781ac8037 0x19342de807c8067) (w 0x234c019858080fb 0x644281850700fa 0x15f42dd84148067 0x7e40fe40a18d2e))))) (q (q (q (q (w 0x10542d785e31206 0x117c34086d90e3e 0x67c27286090112 0x1eb439187731492) (w 0x32ec32b81910f52 0x256c2f2895d0d56 0xf4401089ef092a 0x4f425c4089879e)) (q (w 0x114425d41918162 0x31421d8826835b 0x21e2062c35f086e 0xa5c14788870682) (w 0x19843d484990e4a 0x7cc41341f9914a 0x3161af80c503fb 0xe5431d84d303f9))) (q (q (w 0xc441af81f9018a 0x16b40248c130c1e 0x57c306860b0bbe 0xc341be40c582a2) (w 0x183c05a81f283f3 0x55c27d813f1826 0xd7c598815102be 0x36a09fc5df0b5a)) (q (w 0x216c42489830396 0x21ac17682ef162e 0x1bf447540db8592 0xc7c41d41fd8ee2) (w 0x21620fec1fd05ee 0x16b40fe85ad1222 0x146c16482ed0bbe 0xee409f8b4101b6)))) (q (q (q (w 0x177c2d6835f06f6 0x7e40a886110c1a 0x2c06281570b3e 0x2aac2ce85f70bea) (w 0x2c241be40db8b8e 0x1bcc475413f861a 0x21a20fec28f1306 0xee416481fd05da)) (q (w 0x7e443c815106be 0x54406280db027e 0x18442ce800b02ae 0x17dc2cf85f50c1a) (w 0x31655585c70b5a 0x3e206dc2cd03f9 0x31c0d040f980da 0x180a0a8c855027f))) (q (q (w 0x19020abc5e70872 0x17dc00541f98e9a 0x11c42d241fd8bea 0xb8c1fc423f853e) (w 0xc761748be885f3 0x31c16a8a3f13b5 0x2d4c1f480d28683 0x2bb417c8aa881a7)) (q (w 0xe0a17cc667069a 0xea4328435586aa 0x11c414f43658ca6 0x5fc26d857886cf) (w 0x115402482bc86fb 0xe0e2d98864857b 0x93e12e824f0c35 0x211c436808d10d5)))))))) (q (q (q (q (q (q (q (w 0x976610884c811b 0x9a1c3c68f10f9 0x2162013c663132e 0xe565a088eb054e) (w 0xa9c42389d710d9 0x1bac4f98395086a 0xb2404a86610f56 0x150c269863b0976)) (q (w 0x177c5a083c9004e 0x2912013c6630c36 0x93c0ea85ff002a 0x14941b98086849f) (w 0x186c2ef80270a6a 0x24bc5ac82310792 0x4f418880551216 0x9e331864f0ca2))) (q (q (w 0x4f420b801b06ad 0xf7c1b68b5a872b 0x1ea43308d310d62 0x2d0435687250d96) (w 0xdcc1ca89530506 0xe5633186190bbe 0x17fc03280ef006d 0xad40e381b103ce)) (q (w 0xd0c444403784a6 0x2b9c01b809513aa 0x131426180bd07be 0x23f4328813d09f6) (w 0x14f429783730a72 0xb9c008841f0c9e 0x19843d5876314a6 0x198c20f83c90bbe)))) (q (q (q (w 0x71c15a40378022 0x61c03680e70bfe 0xb9c31d8037026a 0xe5420f8011082e) (w 0x14f4226861904a6 0x23f410a85390a5e 0x194409e802700a6 0x150a013c6630c9e)) (q (w 0xde228803b091e 0x27cc59780bd072d 0x1ac3d582f3030a 0xfcc2ff866103de) (w 0x93c31d85a90592 0x12cc29a84b5053e 0x2b042ef8037132e 0x2d041e486230c36))) (q (q (w 0x2d6411582350462 0x142288055125e 0x193c328813d004e 0x17b461740058cc6) (w 0x1ab43d586cb0cc2 0x2d7c5a083c904f6 0x3c405e80d502b6 0x30841c3402785e6)) (q (w 0x92c1868b4104ba 0x23201bc3b506da 0x9c00d80dd03d6 0x5431d8069006e) (w 0xfbc24483f30026 0x12427d83cd0922 0x265409d81370262 0xb9c159402786e6))))) (q (q (q (q (w 0xdbc38782fc806f 0x1eac365806d96a2 0xdc5a086ab0d5a 0x205a046c01b12fe) (w 0x1eac365806d06da 0x1b65a086ab0d5a 0x166a06ac4970cc1 0x1dcc1478875177e)) (q (w 0x3543d587a90d56 0xd7c0fb800b06f6 0x1b4185830d0892 0xf9c20140e786e6) (w 0xacc00a803d0c66 0x2340738069063a 0x1242d686630912 0x26544b1813b0262))) (q (q (w 0x280c46f83730b8e 0x166a046c0050ba6 0x3be2f686610eea 0x232078cae901a9) (w 0x258c2e88663004e 0x174c50188df0b8e 0x2d040784027800a 0x18cc1ee83fc811b)) (q (w 0x3e410b83b9002a 0x1bc23a830b061a 0x17442d680e700da 0x258c09b81310092) (w 0x280c46f83730b8e 0x9c31080050ba6 0xf7454e40e78cc6 0xdc00a803d0c66)))) (q (q (q (w 0x39c034831d0566 0x280c02485d1004e 0x144b1813b0ba6 0x214c06f8898804f) (w 0x1f6c41c8875114e 0x7dc31d84df01de 0xc2c186835f0736 0x1a65a082f504a2)) (q (w 0x10a423c83df0e6d 0xdec10b800b002a 0x2d7c1288449061a 0x1a4036855106e6) (w 0x1bc5b8406986e6 0x2d741718633050a 0x16b433180690566 0x4ec09880490ba2))) (q (q (w 0x9c30a861112c6 0x174c4ca88df1406 0x232034c0050b8e 0x6c1e48373006e) (w 0x265402480690506 0x174c50188df0b8e 0x9c00289630276 0x9e04980648037)) (q (w 0xf2401d837301e1 0x25a406a40379682 0xf2401b84bd079a 0x2f745aa85c70b5a) (w 0x6c32987a506a2 0x1600289630cc6 0xe4a00dc49f0d39 0x163c00240378e7a)))))) (q (q (q (q (q (w 0x126023885a800b 0x1a6169817110d9 0x21da036c107061d 0x23643a886d0bb6) (w 0x21b442c8b330d19 0x217459f888e8127 0x37e12d81d281ab 0x356436828f01a9)) (q (w 0x3412073ca390ac1 0x3be0ae84d30a56 0x15f42d680511805 0x1466087ab14a2) (w 0x12dc08080a9079a 0x57429580ef09ae 0x1924315810080a3 0xd5a077c05114ce))) (q (q (w 0x3c609c8235055e 0xf1c028862b14cd 0x340a028c03b01de 0x3be23383f50a42) (w 0xc92083c2cf10a1 0x1dcc524815705b6 0x1eac3d487ad13de 0x22c44578a090d2e)) (q (w 0x4c602884a309c2 0x4d60288c310076 0xc4461889ab0c85 0x295a09ac13500a2) (w 0xf6c59d41378462 0x285c152868a8277 0x30c414e8c0502b7 0xfd40288673079a)))) (q (q (q (w 0xf64032415d8076 0x57463e8bdf0c6a 0x18ec3248af9011e 0x133c23383f50a42) (w 0x1920aec1350076 0x8f40568529126e 0x19dc5ef862b0566 0x4d4028803b02ba)) (q (w 0x4d4269863a826b 0x6bc0fa41358076 0x19413e803f02e3 0xf5c2fc808f00b6) (w 0x12dc25c83db15f2 0x1446188130830b 0x61427d82628263 0x30c4269863b0cee))) (q (q (w 0x57402881350262 0x24cc63d41358076 0xbb4618844f018e 0xb9c14e82f1013e) (w 0x4d62ca8051026a 0x2dcc17283f10569 0x57617384d70166 0x3ba0c2c4d30e81)) (q (w 0x18ec01d82f105ce 0x164401d84cf0cde 0xf6c2fc40ef826a 0x2f4425b84b915f2) (w 0x2f8c1948ab0830f 0xa3c0d48248835f 0x29940a6800e838f 0x248c4a187550246))))) (q (q (q (q (w 0x3e397892714a6 0x1c1a0d7c1a9035d 0x14429581010162 0x428e41e789ae) (w 0xa9c595888483d7 0x2541ed831116b2 0x228c08083c703ce 0xa3c26f8b6315ee)) (q (w 0x323a0f7c8910596 0x25fc1de86f5037a 0x17444282e909be 0x1ea40bc8c8e837b) (w 0x1740de88850e26 0x313a02ec89109be 0x21dc0f78c1b0372 0xea0bcc8b100ba))) (q (q (w 0xa3c0d741b98572 0x344c2c541af85a2 0xa6c4f989ef058a 0x196c57b87ab0532) (w 0x228c268803a837b 0x137c31d8677037a 0x1a342f981cb05a2 0x2d8c31e81af10ee)) (q (w 0x20f4448817910ce 0x6f445141ef8fbe 0x21dc17481ef0372 0x1f7c34685f3035e) (w 0x72c44882d1107a 0x6e65b1817910ce 0xe2c231816b04c9 0x1e344fd858b071a)))) (q (q (q (w 0x1e8c52889ef0d22 0x72c16886450f3a 0x12645b9816083df 0x224426f85051136) (w 0x12fa0fac17909f6 0x13443648877012a 0x7d4451803b042b 0x18f444884df0cee)) (q (w 0x7d60dc897f02f2 0x137c01d82150ced 0x25fc0bc863d1122 0x1b8412142158372) (w 0x1a4428c849f02c6 0x2540d581a30d56 0x1fc516879d0f46 0xca414782cb0822))) (q (q (w 0x75c44888110fbe 0x5e410a88a30372 0x75427c407f83ea 0x204c18884eb17be) (w 0x29840978c270b5a 0x21dc5b18af7052e 0x5e444881f500fe 0x85445181b9007e)) (q (w 0x2bfc24a889a80ff 0xa5415a88850166 0xc3412b811482f3 0x5e441782ff066e) (w 0x309c19b82e109c2 0x303c17c88b11602 0x21dc01a88670396 0xd603f82ef09be))))))) (q (q (q (q (q (q (w 0x25d4371850d0771 0xbe44b64179866e 0x72c16680be8357 0x14c41d387b8817f) (w 0xd7c3d4874b184e 0x2bdc39286ab15fe 0xa3c15085950932 0x22a427f82ef006a)) (q (w 0x1fc33388b10ce6 0x7244b582728373 0x1dac3d481df14ca 0x6a0efc1cb0da2) (w 0x1c94252831b0002 0x77c3af89350dd2 0x6a4516832f0662 0x1f7c0dc8867059a))) (q (q (w 0xa3c1c2883d1022 0x22a427f803501ae 0x1fc33388b10ce6 0x1bc45e981de8003) (w 0x12643138725038e 0x408682cd0352 0x35c4088035051e 0xaa000c07f070a)) (q (w 0x2fc0e4896b14ca 0x6e3d4876b0da2 0x9bc34181d502e9 0x195c64e835f0bbe) (w 0xfc2ca81350cb6 0x2044150801b10ce 0x445180d7107a 0x6e3d4807f05de)))) (q (q (q (w 0x66405983490565 0x6c43b402b85de 0x4451803b0056 0xb34506401b80fe) (w 0x10ac34e4035851e 0x68c13a868104fa 0x79429840bf833a 0x5d406c8b970606)) (q (w 0x1a0405281890556 0x35c40887df0d66 0x1a7206cc03f10ee 0x88c05f80d91712) (w 0x22c4551849b093a 0x10f42ca86671152 0x1c9401a8867021a 0xa3c00d89350dd2))) (q (q (w 0x35c41e88110fbe 0xac43b84a309be 0x228c01d844305de 0x12e2000c07f0002) (w 0x30e200dc0b10a5a 0x3192015c4490426 0x1a43d582eb13e6 0x1fe64e828f0792)) (q (w 0x32aa058c1511145 0x2c205fc50f13ea 0xb5442e40d98002 0xa7a086c7fb1096) (w 0x1414399415188de 0x319437d885682eb 0x442a418986e6 0x3ae27e80ea8373))))) (q (q (q (q (w 0x222a0e3cb0b0cbd 0x141442f41d5868a 0x1d8442b41e590c2 0x4520fac84d109e) (w 0x23c03240138026 0x4460888064811f 0x192053c0a700c9 0x2b403240a98152)) (q (w 0x2b6419805080cb 0x10d208ac29702dd 0x4a40ed416f8096 0x6ae00281aa83b7) (w 0x1f20c7c36d031d 0x89401440438086 0x47c56d407d924e 0x19042e18333024a))) (q (q (w 0xa843e388250c8a 0x4961c28505092a 0x1b12109ca4b085d 0x40c22c84830e56) (w 0x84c44080eb0aba 0x139c2728083023a 0xa425383cd07a2 0x294c3b187150eb2)) (q (w 0x18043ce87970f42 0x3ae43e8505092a 0x6ea08ec1391195 0x6ee16b828f06d2) (w 0x16c2109c15d0075 0x85626b80ad0e82 0x3c41ab8025026d 0x79c1e381011196)))) (q (q (q (w 0x135c00d82f100a2 0x21ec12a84be81e3 0x309a09bc86b110e 0x3c409b41e78096) (w 0xec10984d7042a 0x221c332897e826f 0x1bc14441e783ce 0x137c2ca8403036e)) (q (w 0x7040f382f1007e 0x221410f895b07be 0x141ae87ab13de 0x2d04344885a8427) (w 0x221c33381ab12fe 0xdb44428c270bca 0x85643f849505de 0x163c440866f0c75))) (q (q (w 0x1f1c4128c2703b6 0x84c581805c842f 0xba410b8887000a 0x12544c080f710d6) (w 0x21fc26f821510f6 0x205a02ec87d0076 0x856440887b1702 0x67c25881650205)) (q (w 0x1c8c00487590d86 0x1eac3d487af009a 0x10210bc4fd092a 0x49422b80419682) (w 0x221c3ab879d0246 0x32743548005009a 0x85c532896b029a 0x12543e388250ff2)))))) (q (q (q (q (q (w 0x220427e8215070a 0x106020886a824b 0x346a10ac2e311d1 0x1464e4217869e) (w 0x1aac28287ab110e 0x10624a8b410082 0x129c04e804311a5 0x256c47380330956)) (q (w 0x27bc35580091492 0x1ea43d68a5114a6 0x21ec4878c890f56 0x17944438665042e) (w 0x20943fc8885184e 0x212443e84950f8e 0x1343d588168087 0x2dfc3e685c30d3a))) (q (q (w 0x21ec28280eb0c82 0x10c0028215110e 0x1f1c41287f90082 0x21f44248125092a) (w 0x10601d887f00ba 0x1eac5298089094d 0x10e27e84951412 0x216c2de81c906e1)) (q (w 0x212413482130c0a 0x5b40b5816708fa 0x20943fc855f0aba 0x21ec2f287ff0f8e) (w 0x2b5c23480c8809b 0x16f430383710d3a 0x34b413681c9038a 0x20943fc821310b6)))) (q (q (q (w 0x21ec3ff87630f8e 0x1ebc3ac804d0a02 0x1eac4f787ad1492 0x309c44385e50cae) (w 0x111c424404d910a 0x1d8c4f9887b009a 0x22142f286570f56 0x134c08c8b68809b)) (q (w 0x27bc026866715de 0x179402086570f56 0x1366138887110a 0x12dc32984770c9d) (w 0x1763328535099e 0xe204ec1e70775 0x220402e809d187e 0x22142f28041009a))) (q (q (w 0x2122026cc27110e 0xeec09b809d8896 0x21fc2f280ad10f6 0x22146138887009a) (w 0x205c1688d34809b 0x3260e5887b0792 0x1d040c7809d10f5 0x2762c784d30ab2)) (q (w 0x30fc16a83c50585 0x72c3e388251092 0x32c45e858a81d7 0x21ec06481c3019a) (w 0x27bc0e480eb06da 0x1f1c41289f30ec6 0x88c0ef40c98396 0xb8c4358c3d006a))))) (q (q (q (q (w 0x260440b87e10592 0x18043fc879d0f56 0x216c2698005110e 0x324020804d013a) (w 0x134020809d10b6 0x2d04123818a813b 0x45c61f83df10d6 0x1f1c412836d0122)) (q (w 0x18ec164848f0396 0x205c048c66f0b1e 0x2744408041099e 0xba41d840c9809a) (w 0x1adc16489f310d6 0x18ec43d83c90f56 0x72c2c780910192 0x133c002888710b6))) (q (q (w 0x274440866f0082 0x144c4354091809a 0x18ec43d884905ce 0x2442c887410096) (w 0x27444084cf0cde 0x20da020c04d0082 0x17940dd404d89ae 0x21a416a88568123)) (q (w 0x3262d98852813b 0x27604e838305aa 0xe0c2d982d1111d 0x21a416888928197) (w 0xdb461840cb8196 0x226204ec0cb013a 0x16cc45340cb8b66 0x3ae282807c819b)))) (q (q (q (w 0x4961bd810f0615 0x4de0d4803503bd 0x1c6c30c8ad30bfd 0x163c24784ad09b2) (w 0x204c33885ad007a 0x5ae1b6881282cf 0x59e0b5843d02cd 0x294c35582a30051)) (q (w 0x141432b80990f56 0x296403e4099892a 0x25dc3ab875514a6 0x186441c847b0a0a) (w 0x16b404c85df0bda 0x32c40986710e6a 0x163c31e803b075e 0x104c4098167019a))) (q (q (w 0x26605b8b7680fb 0x1414409836d0192 0x32c01d83af092a 0x1f631e807d05c6) (w 0xb8c0b3c4d30fc1 0x1bd20b5c07d1026 0x5b60e5818b006a 0xe0c04e81bb818e)) (q (w 0xdb426980c90e82 0x104c31e807d1026 0x941fa407d82d6 0x8e0118644813b) (w 0x18ec0b5cbb10301 0x163c24784d90c46 0x1f422585e08387 0x196c0ed80cc83bf))))))))) (q (q (q (q (q (q (q (q (w 0x104c174863b0cde 0xebc24a836901ee 0x163c39a80cb0076 0x16cc41c84df1026) (w 0x178431e81df0192 0x13ec0f740cb80fa 0xe0c63b8311019a 0x18ec0b782b30cde)) (q (w 0x1cd42e180b305d2 0x203426f88130b1e 0x77c06485b31072 0x1f42f083690196) (w 0x6bc0b78382819b 0x204c1b480cd0826 0x77c064807d0bc2 0x133c31d40c98196))) (q (q (w 0x289432b40cb8cde 0xb3416a8846819b 0x211414b88ec835f 0x1a441de838b04da) (w 0xc643ce87a313e6 0xc7c184804083b7 0x7240de41df8622 0x45442541bd8396)) (q (w 0x4420f3c2c905d2 0x172429484f7037e 0x9bc1af8cc7083a 0x7be27788170cb6) (w 0x4341f680c71889 0x2f7c103884b10ba 0x84e59d805515b2 0x84c085802b0615)))) (q (q (q (w 0x2c7a015c3db1676 0x7b2109c0b50a5a 0x4340e08231004a 0x4545d682b116c2) (w 0xac0d9887b03ce 0xf5c02a84b900ca 0x212c06383db09a6 0xec63b821313e6)) (q (w 0xadc0ce85808057 0x1ea449a86450622 0x14ac4498c7b03de 0xf3401584fb096a) (w 0x1f92015ca510076 0x43642e810d0396 0x21ec1188a871759 0x16540da81730562))) (q (q (w 0x2b2c4ed810d05ce 0x13545e8884b018e 0x27cc3b1802b01ea 0x7bc627402b8076) (w 0xac3d540f58076 0x27c44ad402b81ea 0x43c47940f59412 0x13dc237800a821b)) (q (w 0x436086844909e6 0x224a0cec6650019 0xe4a0f3c88b09fe 0x228c43b81ed88da) (w 0x7b445141ef8372 0x114c48541ed8372 0x19944e785eb0832 0x86412042138a6a))))) (q (q (q (q (w 0x14d4332805d139e 0x12b433d8622842b 0x60210bc48f0cde 0x19bc2c784d9007a) (w 0x11d45f84181891e 0x16a210cca4300de 0xd6c2ff8611044e 0x87e5f88423084a)) (q (w 0x896037806b0aad 0x119c19a8577043e 0x86425080e901da 0x18ec24783d707b6) (w 0x19bc2c7818109b2 0x12ec0748a9c8433 0x19bc31d848f0432 0x3a60c084d90b1e))) (q (q (w 0x2d7a043c3c9010d 0x17fc04382170b92 0x57c0ac8bf10bbe 0xec1b9855700d6) (w 0x11cc2bc80e90802 0x60454e80ed0aee 0x123c26c858f0c76 0x21a0acc42f0cde)) (q (w 0x1ac1108bf10bbe 0x19ea043c3730aae 0xf4c0378ac301f2 0xf745648087002a) (w 0x5ec2bb804f082e 0x1401d848b0a92 0x19bc0c08401091e 0x56407484d90b1e)))) (q (q (q (w 0x3b441184a0802b 0x19bc31d801501c2 0x3a40c084d90b1e 0x114c20b401582b2) (w 0x123c0ac801500a6 0x2dc200ac58f0cde 0x76c5c8408789b2 0x2fe02080bf18f6)) (q (w 0x1ac04785a10025 0x10141868ae50f22 0xfb405f830907fe 0x8dc1168239056e) (w 0x16b42ea85dd009e 0x2fe0a9803a8027 0x17f2066c0cd0c0d 0xfec3f940e9958e))) (q (q (w 0x15409e81390af2 0xedc1d98bf70462 0x3b611782ef02fe 0x2d3400585210551) (w 0xc3412b817f05ba 0xcdc0bc882f03f6 0x136417189150dc6 0x2cc4bc8ace827b)) (q (w 0x54e174803b0332 0x2cc567813b0975 0x219c1a088548277 0x57e1bf889682b3) (w 0xf342ae82fb0d61 0x8fc2d4417993b2 0x2c65b180b082f7 0x6e444d81751145)))))) (q (q (q (q (q (w 0x60626c811682eb 0x98c45880431149 0x30c463a80c103e6 0xb8c33381aa8087) (w 0x66401d80428333 0x227400c88948087 0x1eac52984ab06c2 0x7cc1b987a9126a)) (q (w 0xd541b240199412 0x6661a6866705f2 0xf0c22f80850005 0x139c27287ff034e) (w 0x16042c381c5095e 0x1aac04487231492 0x1eb45288a5313de 0xc1424a87ab0f52))) (q (q (w 0x21a445888a51616 0x25ac34d40038fc6 0x1ea40b281690392 0x26cc05b87550ed6) (w 0x6e445188b7092a 0x20443ef883d10ce 0x10c2cb80030252 0x66463a80c103e6)) (q (w 0x562001c2e30076 0x2c2c5d340438002 0xa5c1b780430252 0x2160e888a48087) (w 0xdcc09e80430081 0xc339803b0356 0xdac4a8400385c6 0x2c2021c1c90be6)))) (q (q (q (w 0x67a000c03b0002 0x1a9433f850701fa 0x116c24087270e52 0x10c30385bb0b7a) (w 0x22942c3826d13be 0x1f8c40a884110d2 0x27bc3918a490252 0x195c3d587a90f5a)) (q (w 0x31ec63a80010bca 0x10e2ac80030076 0x31c01c803b1149 0xba415940b190ae) (w 0x4bc04a809f0622 0x465880190896 0x10c0f9800318f6 0x81455c40018076))) (q (q (w 0x15200cc5f70b4a 0x15d2021c2350272 0x155427840b78a42 0x107466640fd824e) (w 0x62a093c379190e 0x1bc09540e381c6 0x3962ca803f01ca 0x4ae029804f0a91)) (q (w 0x20c20acc3c10e49 0x28ac25185050076 0x138c3924165926a 0xdb4167881882d3) (w 0x20f449a809a8317 0x244c0c28d108333 0x20b437481990316 0x1a7c1c7416582ca))))) (q (q (q (q (w 0x1dc03a831f06c6 0x6e20b2c1651052 0x62e15382d9118a 0x6342dc881104cd) (w 0x128c05282d91226 0x1a7435986990106 0x1ba4628818b003a 0xa4410e8165063e)) (q (w 0x1c041b189730242 0x24d44618411087e 0x226c20681b8803b 0x1ba418f801d118a) (w 0x7d200ec9350522 0x18f4057889f0096 0xec3748935063e 0x128c3ec840d0ec2))) (q (q (w 0x1ba449a831f0522 0xb2c1534083870a 0xa4426984b9012a 0x104427d86e9063e) (w 0x5a444a40a5926a 0x7404180a50076 0xa441b1841112e6 0xfda00ec701126a)) (q (w 0x412041c03b0522 0x25c02bc7bf00ae 0xdbc1678c511226 0x1a1436d86c514d6) (w 0x1f7c49085150d42 0x88c4d788a90372 0x2444322843f0136 0x1c043748935063e)))) (q (q (q (w 0xb3c518409782ca 0x31440458056814b 0x1b140ff836f15fe 0x68c35086850db6) (w 0x5943808291003e 0x165c21f8aa31242 0x244418f86450446 0x25458f401f926a)) (q (w 0x1ba4148801f0556 0xc7c32284fb0106 0x7e49a89110192 0x15e0d4818510c5) (w 0x218c2c8804d020d 0x223402b8693059a 0x1ba418f8097003e 0x2bca00fc083003a))) (q (q (w 0x191a045c2a1035e 0x63407f85090b86 0xdbc58a8c510436 0x24d43f8886114d6) (w 0x244c48e81650e02 0x1ba418f82910116 0xa9c04a86c90faa 0xa443a0836d0116)) (q (w 0x20c26786e9063e 0x1b244454097803e 0x1a41538499012a 0x2be26782a10096) (w 0x2bc42e82cd0fa9 0x1ba418f82910e4a 0x7c041801d012e 0x24d404d8890812f))))))) (q (q (q (q (q (q (w 0xd9a00ec097003a 0x16a42d289cf013a 0x24441ce84fb0b5a 0x31440dc81f712e2) (w 0xb2431d836f059e 0x133c3808935063e 0x743398083012e 0x7dc0bd401d803e)) (q (w 0x191c62885ad0192 0x12e425d84fb06de 0x2543648701126a 0xc7c148801d054e) (w 0x7c04184cf0dd2 0x7e02d810c803b 0x25e25d819108d5 0x2cc5678b7302ba))) (q (q (w 0x5c402a409b85e2 0xbc400d803f0152 0x42c086401b8b2a 0x3fe266894c815f) (w 0x190419685c30d41 0x142435041058c8a 0x1a8a082c1050a16 0x1cc0f1410799d2)) (q (w 0x48638886d300ee 0xb4409083690721 0xec1b980e68243 0x1f8441a881909a6) (w 0x1e42c7818106da 0x48441482e300ea 0x31c0e580e282bb 0x1d41b68819059a)))) (q (q (q (w 0x20a40ae882100e6 0x4a441e40738242 0x332039c07301c7 0x1de03b80790bca) (w 0x20f42f287690c11 0x1ce0398841000a 0xcf40f882bd0ca5 0x39c41a40cd8cda)) (q (w 0x48603b883c81cf 0x112c414415d800a 0x5dc4aa8b9482cb 0x57442083290596) (w 0x5a40cd802282d3 0xca403a82cb06d2 0x482011c15d1082 0x135c039881d01ba))) (q (q (w 0x8e011882081bb 0x1d0433788290136 0x57406e8077107a 0x26e26b8073103a) (w 0xfc58e81a50d61 0x294c3b1859509be 0x207403c857b0eae 0x20b40ae884100e6)) (q (w 0x206404d803b1062 0x20d402580e28137 0x1cc40e88190136 0x20a204dc15d1082) (w 0x6844108369022e 0x37604d80c70e66 0x1cc40e85910241 0x20a417380228243))))) (q (q (q (q (w 0x20f4011c7410196 0x207406e882d00ee 0x207203bc12100e6 0x8e07180730046) (w 0x210403b8505105a 0x39c26c812102ba 0x26c03a80790932 0x20f40c2816480eb)) (q (w 0x1d4c49186570bca 0x26c039881d0d9a 0x1de03a88310076 0x1dc26785950045) (w 0x210403a88310076 0x8e039881d02ba 0x228a039c7210829 0x164c5b74075800a))) (q (q (w 0xc4264858a80ef 0x1b7a016c02f005a 0x38415481330212 0x148423384cf091e) (w 0x2fa017c66f0076 0xc601d84cf0cca 0x1e631d816b0c41 0xb40a68123002d)) (q (w 0x26e12681d8802f 0x5205fc5210075 0xc2206ec04b06da 0x7f2070c40515ca) (w 0x16ac55580c500da 0x96402a406d8b52 0xd1c06180ae818b 0x19e2698066815f)))) (q (q (q (w 0xd4c4858a031295 0x3262033c06709a6 0xdec0058d250842 0x23a061cccd06f2) (w 0x114c48284bd1182 0x288407e880f08e6 0x14c20e832117ca 0x2c7a061c03b0186)) (q (w 0x2ae4085810d0272 0xec13f80710f6e 0x39e21380fc81c7 0x6cc25b83d700c9) (w 0x287415982b109f6 0x112c63d82e317ce 0x61c0298153013e 0x14401d8c3109a6))) (q (q (w 0xe7c03d823a81fb 0xbbc103863b03be 0x941eb805b011e 0x12dc25c810d079a) (w 0x2874321833b09f6 0x3f414e8c2302b6 0xc1c269818700a6 0x29442ea8c31026a)) (q (w 0x33043d489350f56 0xec09880510076 0x1ee17187e0804b 0x113a07ec153089e) (w 0xd4434818f0e82 0x195c3d480fd10f2 0x14401d84d3186e 0x12e2028c0250b1e)))))) (q (q (q (q (q (w 0x13ec1888ca7003e 0x134c10686410c86 0x7e01d80510192 0x2c24484850c41) (w 0xcec092818304ee 0x1d0401e80470082 0x14c00f82810ce2 0xec2698187009e)) (q (w 0x2a0200fc0250b1e 0x11d4088861d046e 0x2a02027c48907ca 0xf5c08882071746) (w 0x19ec4df804f07fa 0x1bc24480f903a6 0x13e2c7803b09a6 0x12da037c0c904c1))) (q (q (w 0x13c03784fb01ce 0x63c1b680470082 0x163c2698187003e 0x7e01d8051004a) (w 0x2cec10381b301c1 0x2be41eb8649011e 0x61c02984b70972 0x1ba027c03b09a6)) (q (w 0x7c028804f09f6 0x134c012801f00f6 0x20bc2eb401f8076 0x195c1af89150bbe) (w 0x442012c65b193a 0xc3411b81b3183a 0x7ec4178bd1096a 0x2b419b89150186)))) (q (q (q (w 0xec26982e30fc2 0xb540948866809f 0x943d589f3022a 0x7c02780410ad2) (w 0xb8c3f08153013e 0x96056803b09a6 0x92027c5291295 0xec269804f047a)) (q (w 0x7401f8c64804b 0x1eac3d481b713e6 0x10464e842106de 0x12dc25c80c30f66) (w 0x134c01287eb0b2a 0x2b401d801f030a 0x349c3d58b36803b 0xde402f800b13e6))) (q (q (w 0xcec092857306be 0x27c06380a50082 0x745e8827d01ca 0x13c00f81850fd6) (w 0x94056803b09a6 0x2cc406d8868803b 0x2aec14e85df0b5a 0xb7c5e88d171a4e)) (q (w 0x2c210835f09f6 0xcec092857306f2 0x2b400e80470082 0xec269804f004a) (w 0x163c0264051803e 0x12e4061810d00b6 0x11c020833b00a2 0x7c0568025003a))))) (q (q (q (q (w 0x7601d84d3009e 0x7f40878bb90325 0x14023804101c6 0x134c25c801d003e) (w 0x12fc63d40258076 0x312026c29d1962 0x122028c03b015e 0x196c04987a9006a)) (q (w 0x9402680510792 0x13c00f84b9012a 0x9600e803b09a6 0x9c0548827089d) (w 0x80c1358a8106be 0x13b40e98bf90622 0x177c0fe83ff09d2 0x1c4036852711aa))) (q (q (w 0xb7c27d801d1556 0x14ac02380410416 0xec0128bd1003e 0xec012852b019e) (w 0x112c4234025803a 0x165414e886d031e 0x2a8c0f58698804f 0x24d42e185c501ee)) (q (w 0x1ea434587bb0dd6 0xa3c4c0844b0f56 0x8c016832906d2 0x144c42840358946) (w 0x9c46874035806a 0x27cc3b186ab0586 0x7f432b81410f56 0x23d402080e30bbe)))) (q (q (q (w 0x1f2c42580c7014a 0x63c2278069006a 0x9c1478595003e 0x8c01d801d004a) (w 0xd6225809e804f 0x9c33b8c7b12fe 0x73a013c025003a 0xafc0f081411926)) (q (w 0x1bac4f985550582 0x1a402d87ab09e6 0x1ecc078865b0842 0x14404a8b410792) (w 0x9c002852b0202 0x134c027801f004a 0x96011801d0076 0x14ac665812d0201))) (q (q (w 0x16342608afe804f 0x1eac4f989ef058e 0x177c0e08297118e 0x102c63780410792) (w 0x15455582090156 0x12e41eb80b500ca 0x13c0138677096e 0xb9c31d801d003e)) (q (w 0xec2698595004a 0x235425a8338808f 0xd6411582b50c26 0x2aac0b98c7d036a) (w 0x11c16f8bd11a2e 0x1654173863b0cee 0x13c0128027003a 0x11e01d84d3003e)))))))) (q (q (q (q (q (w 0x10201ac03518f5 0x1a345cd85df01c6 0x11c227844b108a 0x7c0278027006a) (w 0xac01d815309a6 0x3032015c01d004a 0x2aac10481b30032 0xf5c05a806500aa)) (q (w 0xac27d84b70972 0x54c0138047006a 0x7c027801d004a 0x128200cc03b09a6) (w 0x2fc64b8a43007a 0x7606e803b07ea 0x740258591005d 0x10c074808e803b))) (q (q (w 0x49c2d2841d0326 0x6fc5108c1509d6 0x84400e84670062 0x325c01d80b70016) (w 0x97c3ee401f817e 0x8e408385730b42 0x300400f845300aa 0x10405b800b0422)) (q (w 0x119c018829d028a 0x2fc64b803b07ea 0x4a005c019003a 0x8dc15882c905c6) (w 0x4e22980550472 0x1540d980e90815 0x6fc5108065083a 0x2c14684d10026)))) (q (q (q (w 0x133c1fa84670062 0x7405f8c970076 0x3a41ac400b8032 0x10740d88bdf16ca) (w 0x6fc510811700ca 0x325c2338031013a 0x133c146801d017e 0x2d82009c2e70076)) (q (w 0xb9c009845319e6 0xec26783f5051a 0x16c086807e8027 0x2fc3f7843d0036) (w 0xa742338095099e 0x8e42d6800b0026 0xfd422985dd0466 0x6400e80310076))) (q (q (w 0x97c2b98c088037 0x8e400d85fd0b3a 0xfd401884530bba 0x2fc64b803b099e) (w 0x46a00dc019003a 0x31ec16587030626 0x6c00f8041087a 0x2c009829d051e)) (q (w 0x119c04a8031003a 0x2862005c03b0032 0x13bc2a987ab0192 0xc404e848d01de) (w 0x2be41e684cf08ce 0x641fa80bf0016 0xde435e40138076 0x2a040888c4918aa))))) (q (q (q (w 0xfd41e680ef01be 0x8e411b822d0612 0x192400985ad0226 0xfd4267800b15f2) (w 0xec00c80bf08ce 0x4e01186988017 0x1a1200cc0230089 0x8c343401b8046)) (q (w 0xb433c401d805a 0x9601188bc803f 0xe8a013c02d169d 0x8c13c402b8046) (w 0xb40118032805f 0x3e016800e8063 0x6f2016c02d026d 0x8c07540338046))) (q (q (w 0x8e0118104806b 0xee26786730231 0x10e433812910d1 0x31b201dc05d0076) (w 0x7e427d84b702a2 0x72c4dd40458812 0xb409e829c808f 0xb5457f85c50082)) (q (w 0x2c2c2f281b9008a 0xe1426784990e86 0x2c02e81d70ce6 0x3fc02387dd010a) (w 0x19cc31d805d0016 0x2a9a01dc03b099e 0xec21e85530252 0x3b80ba)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1135039061721260200),(1,1080980471754956968),(2,2072817),(3,22951927833),(4,27985092627),(5,219),(6,1153060608600187067),(7,103065538245065311424872472),(8,16980074677),(9,1747438439814627332),(10,132506252214440),(11,8519557926113799857593408918110232),(12,1842014031989407748),(13,1805985234970443780),(14,224855362748446),(15,1751936541212688388),(17,122417759324477208761040900),(18,2619644842743326457860),(19,15386372533259505917956),(20,1531292598890307604),(21,11437332642759103127556),(22,534854476403537691436948750377),(23,7707625162205517257178473199525892),(24,4103821697397706810217235901774352328566128644),(25,13208278618430748565508),(26,15385147557460670873604),(27,27918032921),(28,7382720534),(29,1080987619922813112),(30,11275534473),(32,1523770),(33,138554572603432),(42,13691617436),(43,72846045732499259600052261),(44,1153060605781328059),(45,98966449619093),(46,139103322153153),(47,170428463489049),(48,959372836052836505),(49,23019012146),(51,1139542662154199221),(52,105565197107257),(57,15053020588593549762626),(58,139102851563610),(59,9445818464107209695401),(60,5192893617573409751572312208441496),(62,128655813484653),(64,37781330218940710731005972),(65,229262401953845),(66,138554573013082),(67,1044958822568411272),(68,15532667467404977807429),(69,92369177747509),(70,72544183117894335215337513),(72,62126769479721),(73,1080969475766157364),(75,5111721884059016084216891583963284),(76,55617265986628161555283993),(77,131953275003048),(79,138554572472344),(80,107606573305740288732987458),(81,10182836931263069331474),(83,873797844385079445),(88,1135023664531472494),(92,70730203912477368071716929),(93,116560313409685),(96,138554573062240),(100,15704498285),(101,1085495068646351032),(102,1139534413736427707),(104,4362510358),(105,1153060608600187061),(106,70729244807920410675527744),(108,131956025983038),(110,16175079577),(118,5192920848324674676250973262217369),(122,925734),(123,5503459381),(124,13893107903),(132,1044958822568411329),(139,1044958823105175733),(142,1139541013624758421),(148,1024113),(149,1135028616763703469),(151,1080969472074547260),(157,7969952809379842924697),(159,6107414553),(161,3121211),(163,106394770267001792309764128),(164,1067474072463122637),(165,1540347633679401024),(167,138550948364351),(170,106115020169369),(171,1657521483037900879),(172,229252805451826),(175,67707668128637988887035986),(176,1080962874132283457),(179,132505446916280),(182,7969952737353038897174),(183,1085484621070934169),(185,102816485318825),(186,8855419056655973613621),(188,871613163359315688313231999061),(190,209460723499033),(196,76170370370999862621601854),(202,7708172375834577044038550976946258),(205,118761550749717),(206,139103993340091),(208,6107414550),(214,995414279200546964),(215,98966247514153),(220,16107044888),(221,7969952737353038897177),(225,9445818463006959861912),(227,1720513612228329596),(232,131956026089562),(234,9298140914429498990656),(238,671823),(242,8043735271625733152808),(243,9298140903428007370816),(244,554662427453287320824640118920),(246,1080983764853047349),(247,1080983769416859710),(249,1135030266031145053),(253,106115490029716),(254,132507192090782),(256,792374714829109685930913316909),(263,96717644530288698296041501),(265,139103322153141),(266,9335133493865563726004),(273,208915598319661),(274,14967062703),(279,127558449897625),(290,210022828867680),(317,231459681370194),(323,1080961229026328744),(324,594281343638898662748470952072),(325,1039985092499605355591759298612),(329,563009333156814868),(334,138554572701748),(335,119860593516741),(342,1396151622773940246),(349,188421),(365,405370151186817093),(379,1612387633920327732),(384,1080992565509857332),(386,210023634305148),(387,16108044399),(394,98967321321529),(395,60478642962485),(398,103366241001625),(401,1013416029634896008),(421,12818694182),(423,139103993340097),(438,16174817433),(441,14631469139),(446,9445746396615688069273),(452,12818694185),(457,22951976985),(460,170428664864793),(464,954869236425367636),(470,119859653066815),(484,12886425663),(501,8707854107422429339785),(514,864794495098929322),(519,131954281144384),(520,1711436584052072501),(534,1513271052884099147),(542,15101075625),(546,93699573196309319809171506),(547,188037292630041),(548,103366643802266),(549,532505),(551,138551351246972),(562,15827801855187573358662),(579,66801121486520940615868564),(592,132506252263560),(596,102766516501106982958301189),(607,68723839246356),(629,1062978717293699247),(648,1544765462070738966),(649,4362510361),(651,6107439126),(672,1135030266232520916),(685,138554573168797),(706,103366241099940),(716,131951596904472),(760,2932815),(783,1139534415280119956),(787,28991701042),(791,855786745685713044),(840,3547457),(853,28253503538),(857,3252501),(863,3186971),(867,12544632748019657965653),(885,3449141),(888,3547445),(894,3547447),(895,3025518258807913086996),(913,3416411),(914,27985068082),(921,414381199201837081),(925,27716632626),(928,132505648242857),(940,3514721),(945,3449175),(946,3129403),(953,3416427),(988,115465181766875633651769426),(998,208915598417965),(1008,132505648242872),(1013,972883634465087540),(1017,8301904129062719357064),(1019,119856968712215),(1043,563010432735363132),(1047,11476992165),(1057,170428664815654),(1140,132506252222648),(1156,623988580810597178802244591769),(1159,210019607330926),(1178,3416445),(1186,170428262187030),(1187,27649409060),(1204,25703579716),(1211,1585335794821455952),(1215,17181253785),(1216,3129409),(1229,208915598762076),(1247,104466155413658),(1255,123709823819972),(1258,186923151433748),(1259,170428664791065),(1261,22951903257),(1268,50583239565337),(1269,1540369625253904406),(1271,3449191),(1273,3449143),(1283,3440750),(1284,3129457),(1287,7583875134),(1288,20871528498),(1289,1558330689396105298),(1303,1711436585461702748),(1315,563000535318700054),(1316,3481969),(1320,3449189),(1321,3449173),(1328,68726725247041),(1336,8892402627797767954608),(1348,116558433779735),(1359,22951977030),(1362,45084674670614),(1373,1062978718233223341),(1387,22951976982),(1388,117110606307481),(1392,3407931),(1396,25703366706),(1403,6107414578),(1406,25703366715),(1407,671803),(1413,138554572243055),(1432,563010433809350718),(1433,131953475838004),(1440,12483723315),(1461,1630365194897940554),(1465,990910679572979865),(1469,369329258063347737),(1485,68725651284027),(1487,563009333559517249),(1491,60478642962482),(1499,1315079681447616549),(1506,7583809574),(1509,123709890928812),(1515,945890769034245209017639723090),(1520,139103993241793),(1575,25637552320),(1587,28253503541),(1594,138554572963924),(1595,120960574726297),(1597,138554572800064),(1604,7583834153),(1614,25637552314),(1624,1135039060378976380),(1670,114856217869528184902123612),(1677,9445872508402115551413),(1679,14020606465495427686492),(1680,7969853728537095381128),(1687,128657088438356)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1473399 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xb2417781bb013d 0x174171829d099e 0xbb402e80430076 0x47410a403b8076) (w 0x84c29a864f0ca6 0x10e267861f0cca 0x1165e5814900a9 0xf34023c969189d)) (q (w 0x133c2d6803b096e 0x16145308cb08093 0x55c015404b98f6 0x17c01081590372) (w 0x12c14e8047051e 0x8dc11c804909f6 0x133c2d6855b008a 0x27cc3d48c7b06d2))) (q (q (w 0x1eb452487ab13de 0x11601d8043189e 0x1044023caf71149 0x1261b4829d051e) (w 0x32410584eb0809 0x5cc19f8cb114c2 0x2cc04f83990082 0x12ec27d8bcb0092)) (q (w 0x27cc63d84cf139e 0x313c3d489350f56 0x11401d80430016 0x3e414f8aba8097) (w 0x347c530862f0192 0x4ec484404d8016 0x13e29984cf05d2 0x10402681731961)))) (q (q (q (w 0x12d4027809f0732 0x27cc63d84fb1796 0x313c3d489350f56 0x12c022803b0086) (w 0x31dc223809e808b 0x1d8c4f98c7b008a 0xec0218c4f0f56 0x2540408046808b)) (q (w 0xa3c16584fb0972 0x24d4022829d0092 0x31ec62783690f52 0x133c005803b0086) (w 0x21e424c8c668077 0x3744234043914a 0x196c3d58043097e 0x1160638369000a))) (q (q (w 0x12641478a110559 0x1602023c8a510f2 0x1a41624049976e 0x8c367804901ba) (w 0x29444f989350f9a 0x1eac3d488710f86 0x114023865b01a2 0x8e1b48385000a)) (q (w 0x22c3fb816d10c1 0x222c438836d0e82 0x11601d84cf0016 0xc441af830b0081) (w 0x1bf415382c1128a 0x126313828f0de2 0x6a437f404b851e 0xa3c02580c7108a))))) (q (q (q (q (w 0x1282025c4990116 0x1363a284cb07be 0xddc1ba80251549 0xb0c16282990536) (w 0xb540e5804d0dfa 0x1f0c4238859018e 0x12643a0803d0096 0xf3404a8023008a)) (q (w 0x16c005803b096e 0x122012c4cf0972 0x1a4425828f018e 0x126402d802510da) (w 0x12e404a8023008a 0xec26784b7079a 0x8e01d80dd0016 0x961b48a47008d))) (q (q (w 0xa3c0128af70fed 0x4fc423402586d2 0x141b4802510e2 0x1d2c50989be804b) (w 0x2dec355835f0792 0x21b44258499051e 0xec0058025008a 0x1a40118bcb09f6)) (q (w 0x29c423a8086804b 0x1162c7848f0942 0x943a08281007a 0x8c5e5803b099e) (w 0xea011c03b01ba 0xb9c0654025802a 0x163c08b40478b22 0x8c02384cf004a)))) (q (q (q (w 0xa5c5d340238076 0x440698041060e 0x14005802306e6 0xc404440258cca) (w 0xc0404680f50afa 0x1aac004828f0f86 0x1eac52887a906e6 0x179432c87ad1492)) (q (w 0x24006827a8013 0xdcc2f286590f56 0x1994002800b0046 0x140128161004a) (w 0x26005802306e6 0xa7433780dd0385 0x2cc441385ad0652 0x123c06e8078801b))) (q (q (w 0x179406c866f0b1e 0x2c282800d0bbe 0x71a006c00909b2 0x62402180dd0f56) (w 0x24011800b001a 0xf3438f80a0801b 0x100c013803109ca 0xa6c52887231492)) (q (w 0xfc1ef83e107c6 0x1ea43d680b10b2a 0x2f145078af70f56 0x71c58580011912) (w 0x9e3f183731162 0x163c00a82e70c75 0x36200ac4d90cde 0x3400a80270252)))))) (q (q (q (q (q (w 0x1364011800b0012 0x3600a8c7a8013 0x1ccc42580dd18f5 0x360ea800d10da) (w 0x9e004800b0046 0x94207831710d9 0xdcc0048027000a 0x52a004c00b0046)) (q (w 0xa3c392897f0e7a 0x674448886d01aa 0xdcc00286650022 0xda41e4800d06d2) (w 0x26011800b0012 0x3dc438801503a1 0x222c0118373114a 0x2bf4487400d8016))) (q (q (w 0x8c1b980110082 0x2c00680750bca 0x275c4f98a06804f 0x244430897f109e) (w 0x17940138871051e 0x222c006866500ea 0x2a22004c00b0012 0x244068885f12fe)) (q (w 0x1994012889b10de 0x244448369000a 0x5463a400d8046 0x222400680f710de) (w 0x2c01183730012 0x10f447480008013 0x1d94017400d85c6 0x1e743d584e709ca)))) (q (q (q (w 0x3400440158e96 0x4a40ba400d8046 0x1ccc422836d004b 0x10f442c886903ca) (w 0x3400480230016 0x9c21e8860804f 0x2b82013c0090016 0x217c1d080410106)) (q (w 0x24011802710de 0xdb463a4027801a 0xbc5088444805f 0xdcc437828f059a) (w 0x3400580090046 0x15da017c02703ae 0x11408484730756 0x163c24788e90942))) (q (q (w 0x1a018c4d90ce6 0xa7404f80c70a22 0x2401e81af0062 0x9c0e581d7001a) (w 0x26c1874007805e 0x348405d80ed076e 0x19cc01183230fe6 0x136401381d7001a)) (q (w 0x1c1b6817f05de 0xd2c1db400d8012 0x15dc0958225050e 0x179400683fb06fa) (w 0x8bc0bf836d0372 0x136400380d705de 0x2c00486730046 0x1e01381cb03ae))))) (q (q (q (q (w 0x2d0442c83890199 0xc1a78307051e 0x140118009087a 0x3340204003800e) (w 0x1c004835f06de 0xd3c1838003174e 0xdcc0048007000a 0x102001c00b0046)) (q (w 0x199c1af836f00b2 0x2657f8040800f 0x4459985e503d9 0x140058ba70012) (w 0x1468d4009800e 0x21c2006c66717c2 0x17c416d40238932 0x22842d7857d16d6))) (q (q (w 0x7bc18384930932 0x1ea452889ef0ee6 0x3418386610f56 0x1c004837317c2) (w 0x83a003c0050016 0x10c42324009864e 0x11f400f80130aba 0x73426082010012)) (q (w 0xab4165802b0bca 0x222c1d688a31086 0x127424d889f0fa6 0x27cc37580230932) (w 0x1a443d787590f56 0x1eac3558c4f0f62 0x1c0058003189e 0xc0334009800a)))) (q (q (q (w 0x1aaa004c009000a 0x313c3d5800906e6 0x1e002800b000e 0x1ac07a81c10511) (w 0xfc17884df03d2 0x16544388393108e 0x195c3d587630126 0xc0028b3310ee)) (q (w 0x104008828f0016 0x5e2004c007052e 0x1654004886f09fa 0x1ebc3ac8a530126) (w 0x1d8c1c9884709be 0x1459986570f56 0xc439800b10e2 0xa5c0208011051e))) (q (q (w 0x1fac17b4009800e 0xe4c42384df0012 0x195c3d5876313de 0x1040088b3310e2) (w 0x14003828f052e 0x1e14e80058016 0x13944bb872d0859 0x1d5c2f98377003a)) (q (w 0xe40d081dd0e46 0x31c1c9873d0ec6 0x13fc24c836d108e 0x21e443980070c02) (w 0x652004c0050006 0x3627f89350e46 0x4603e82931a5d 0x225c426800d006d))))))) (q (q (q (q (q (q (w 0x134c1b684990006 0x1692006c2e30fc2 0xa4c2d68077105e 0xac404a8011001a) (w 0x1f84269867103f6 0x102006c5df05c6 0xc4419b86450286 0x1f8426981f3001a)) (q (w 0xc005800505c6 0x1eac19b87b8801b 0x1cf43b1814f0e46 0x215c06383930342) (w 0x134c0f9836d0932 0x2c00282e30fc2 0xd454440118006 0xe43d482bb018e))) (q (q (w 0x134c008800d0cae 0x36171836d0fc2 0x1ca008c9db0b31 0x47c1e1845f0032) (w 0x139c27285c10b7e 0x7cc51786410c8a 0x31da00cc723126a 0x2b6405984d7090e)) (q (w 0xaec0dc80110032 0x126401c89db153e 0x195c3d587630f52 0x2c0028003001a) (w 0x2cc0d689088023 0x137c0008b7300c2 0x441c9885702aa 0xb8c32b87ab0ec6)))) (q (q (q (w 0x6e2000c005001a 0xcdc5eb40118bca 0x1c8c3d58c9d048a 0x66001873d0ec6) (w 0x2c2c00c83930021 0x1264004800d0002 0x2c0424001800a 0x2644274009800a)) (q (w 0x2417188a506da 0x140f9837310e2 0xc0058001112a 0x21c4171800902ce) (w 0x88a000c00b0002 0x218401681cb02fa 0xdb43a0808b109e 0xe1426981291146))) (q (q (w 0x4002800b114a 0x213c1b681d08013 0x240f9889513d2 0x2c0028003114a) (w 0x9400040098002 0xe4c00b400d8016 0xddc39e87550f52 0x126457b87250d56)) (q (w 0x341b6815f0023 0x126414782a1070a 0x140f980010012 0x42006c0030016) (w 0x13fc0084017851e 0x18c2624019851e 0x7614780c70932 0x251a00fc0010012))))) (q (q (q (q (w 0xf34060873b00ae 0xc27d84ff096e 0x2424c828f000a 0x2142011c00d0002) (w 0x28240dc801106da 0x7c1c2802315d2 0x1264000828f0006 0x6442840118012)) (q (w 0x3400f801109ae 0x2400083850006 0xc1402187aa801b 0x2c00e885706da) (w 0x3400480010542 0x25c63b4001800a 0x222a004cad90166 0x145c446400d8896))) (q (q (w 0x1eac1454011818e 0x442258ad70ec6 0x400580c7001a 0x40a008c2a10006) (w 0x4c0fe86bf0282 0x170c14d832d0b46 0x2e6c32280b90b5a 0x1f344cd8b9f15ee)) (q (w 0x139c27285990812 0x13fc3d489350e46 0x1eec24c83691302 0x2c427884b10a2) (w 0xc0008005089e 0x13fc00b886c8027 0x223200ec44b0033 0x4400e88730a26)))) (q (q (q (w 0x113c0058013001a 0x360018001000a 0xdcc3d4829b0e49 0x8425440118016) (w 0x1b14359801b0146 0x50400881030d86 0x10cc18584490702 0x35c27384e501f6)) (q (w 0x1c8c3d58a53001a 0x1914188804106e6 0x2c3d4893503e6 0x4600180050002) (w 0x21c444a82e90d8d 0xc44195832d0022 0x2e6c53086450822 0xc002800b03e6))) (q (q (w 0x24d43d58a53001a 0x22008c9810f52 0x135c00280030016 0x66c25f4009801a) (w 0x135c00588710822 0xca009c009001a 0x1f0c0b78859062a 0x4c27f8411000e)) (q (w 0x27bc49a80110012 0xda44c087ab0f52 0x62003c00d0002 0x4003888b0012) (w 0x1d640bc40118016 0x191426f858f0f42 0x1d8c1598311025e 0x21b400a809505d2)))))) (q (q (q (w 0x222400780170052 0x222c0f384990022 0x400580070f96 0x1e00680d7000a) (w 0x1541ea83eb0795 0x8a40cb80a71a42 0xc3415982b10702 0xba418e830b0892)) (q (w 0x21cc18880fb0812 0x139c27284df0b5a 0x298407b8d0d0c8a 0x126400681f30a82) (w 0x1ea43918935113e 0x4003888d1302 0x3e0058003000a 0x3c00480f710e5))) (q (q (w 0x1c44f888d0932 0x1e00080030016 0x26043d580090085 0x1c00580011126) (w 0x18c40794009800a 0x5e405e8163012a 0x22744f5814713aa 0x1d6426f800903e6)) (q (w 0x1eac3d78a530ec6 0x1c45588931302 0xc0028001001a 0x16) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H4 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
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
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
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
  have u36 := (R u100 Z1799 100)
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
  have good : Claims4 f s1473399 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3957,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1028 u5 5),(R u100 Z1848 100),Z2859⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4082,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1204,(R Z2033 u36 36),Z3321⟩,⟨Z599,Z1456,Z2333,Z3591⟩,⟨Z786,(R (R Z1585 u91 91) u127 127),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3830⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3983,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1071 6),Z1892,Z2910⟩,⟨⟨Z440,Z4135,Z440,Z440⟩,Z1269,(R u57 Z2083 57),Z3378⟩,⟨(R u6 Z642 6),Z1490,Z2356,Z3670⟩,⟨(R u50 Z849 50),Z1623,Z2736,Z3878⟩⟩,⟨⟨⟨Z188,Z4011,Z188,Z188⟩,(R u7 Z1116 7),Z1926,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u43 Z478 43),(R (R u27 Z1345 27) u59 59),(R u43 Z2185 43),Z3443⟩,⟨Z686,Z1513,Z2376,Z3721⟩,⟨Z898,(R u1 Z1649 1),Z2768,Z3906⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4039,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1158,(R u7 Z1974 7),(R u63 (R (R (R Z3237 u47 47) u59 59) u61 61) 63)⟩,⟨(R Z551 u44 44),Z1413,Z2276,Z3547⟩,⟨Z735,(R u27 Z1535 27),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3778⟩,⟨(R Z975 u52 52),(R u51 (R u43 Z1760 43) 51),(R u51 Z2807 51),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3963,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1037,Z1852,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u1 Z385 1),Z4091,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1213,(R u100 Z2043 100),Z3331⟩,⟨Z610,(R (R Z1476 u89 89) u125 125),Z2337,Z3602⟩,⟨Z792,Z1590,(R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59),Z3839⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3989,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1089 70),(R Z1903 u69 69),(R u124 (R u123 Z3083 123) 124)⟩,⟨⟨Z451,Z4143,Z451,Z451⟩,(R Z1293 u58 58),(R Z2139 u44 44),Z3385⟩,⟨(R u6 Z653 6),Z1494,Z2360,Z3690⟩,⟨(R u50 Z860 50),Z1629,(R (R Z2751 u113 113) u125 125),Z3882⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4018,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1129 7),(R u70 Z1941 70),Z3198⟩,⟨(R u43 Z487 43),Z1375,(R (R (R (R u43 Z2195 43) u44 44) u47 47) u59 59),Z3472⟩,⟨(R u7 Z697 7),Z1518,Z2380,Z3735⟩,⟨(R u51 Z905 51),(R u65 Z1679 65),Z2782,Z3912⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4046,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1172,(R u71 Z1993 71),Z3304⟩,⟨Z567,(R u124 Z1417 124),Z2304,Z3564⟩,⟨Z752,(R u63 (R u27 Z1541 27) 63),Z2473,Z3784⟩,⟨Z994,(R u100 Z1828 100),(R u63 Z2814 63),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3971,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1045,Z1869,Z2889⟩,⟨⟨(R u65 Z405 65),Z4098,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1223 57),Z2061,Z3339⟩,⟨Z625,Z1481,Z2342,Z3616⟩,⟨(R u1 Z806 1),(R Z1612 u64 64),(R u124 Z2691 124),Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3997,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1097 70),(R u6 Z1914 6),(R u124 (R u123 Z3087 123) 124)⟩,⟨⟨Z460,Z4163,Z460,Z460⟩,(R (R Z1317 u89 89) u122 122),(R (R Z2143 u44 44) u58 58),Z3412⟩,⟨(R u70 Z668 70),Z1500,Z2365,Z3708⟩,⟨Z873,Z1635,Z2755,Z3886⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4024,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1144 71),(R u70 Z1949 70),(R (R Z3206 u122 122) u125 125)⟩,⟨(R (R Z524 u91 91) u107 107),(R u27 Z1380 27),Z2262,Z3509⟩,⟨(R u71 Z720 71),Z1523,(R (R Z2429 u107 107) u127 127),Z3756⟩,⟨Z925,(R u50 Z1710 50),Z2793,Z3918⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4054,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1186,(R u71 Z2000 71),(R u124 Z3308 124)⟩,⟨Z575,(R u124 Z1421 124),(R (R Z2323 u105 105) u125 125),Z3570⟩,⟨Z763,(R u63 Z1549 63),Z2483,Z3792⟩,⟨Z1001,(R u100 Z1837 100),(R u63 (R u51 Z2823 51) 63),Z3945⟩⟩⟩,⟨⟨⟨⟨Z35,Z3979,Z35,Z35⟩,(R u6 Z1060 6),Z1883,Z2906⟩,⟨⟨Z431,Z4118,Z431,Z431⟩,(R u57 (R u27 Z1231 27) 57),(R u57 (R u43 Z2076 43) 57),Z3372⟩,⟨Z633,Z1485,Z2348,Z3635⟩,⟨(R u65 Z830 65),Z1617,(R (R Z2721 u49 49) u61 61),Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4005,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1103 70),(R u6 Z1921 6),(R u124 Z3097 124)⟩,⟨Z469,(R Z1321 u122 122),(R (R Z2166 u105 105) u122 122),Z3433⟩,⟨(R u70 Z676 70),Z1509,Z2369,Z3715⟩,⟨(R Z894 u114 114),Z1639,(R u50 Z2764 50),Z3902⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4032,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1152 71),(R u7 Z1962 7),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨Z528,Z1387,(R u124 (R u100 Z2266 100) 124),Z3521⟩,⟨(R u71 Z727 71),Z1531,Z2435,Z3762⟩,⟨Z952,Z1724,(R Z2802 u114 114),Z3924⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4061,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1194,Z2005,Z3317⟩,⟨Z579,(R Z1450 u61 61),(R (R Z2328 u105 105) u125 125),Z3577⟩,⟨Z777,Z1562,Z2487,Z3826⟩,⟨Z1013,(R u100 Z1842 100),(R (R Z2853 u115 115) u127 127),Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3958,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1032,(R u100 Z1849 100),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u1 Z373 1),Z4085,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1207,(R Z2034 u36 36),Z3323⟩,⟨(R Z601 u5 5),Z1457,Z2334,Z3593⟩,⟨Z787,(R (R Z1586 u91 91) u127 127),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3833⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3984,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1074 6),Z1895,Z2911⟩,⟨⟨Z442,Z4136,Z442,Z442⟩,Z1275,Z2117,Z3380⟩,⟨(R u6 Z647 6),Z1491,Z2357,Z3672⟩,⟨(R u50 Z854 50),Z1625,(R (R Z2747 u113 113) u125 125),Z3879⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4012,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1118 7),(R u70 Z1935 70),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u27 Z480 27),(R (R u27 Z1346 27) u59 59),(R (R (R (R u43 Z2191 43) u44 44) u47 47) u59 59),Z3445⟩,⟨(R u7 Z688 7),Z1514,Z2377,Z3722⟩,⟨(R u27 Z900 27),(R u1 Z1653 1),(R u50 Z2770 50),Z3907⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4040,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1163,(R u7 Z1977 7),(R u124 Z3301 124)⟩,⟨(R Z552 u44 44),(R u124 Z1414 124),Z2283,Z3548⟩,⟨Z739,(R u63 Z1538 63),Z2462,Z3780⟩,⟨(R Z976 u52 52),(R u51 (R u43 Z1763 43) 51),(R u63 Z2808 63),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3964,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1039,Z1853,Z2886⟩,⟨⟨(R u1 Z386 1),Z4093,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1214,(R u100 Z2048 100),Z3333⟩,⟨Z616,(R (R Z1477 u89 89) u125 125),Z2339,Z3613⟩,⟨(R u1 Z795 1),(R Z1609 u64 64),(R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59),Z3840⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3990,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1091 70),Z1905,(R u124 (R u123 Z3084 123) 124)⟩,⟨⟨Z453,Z4145,Z453,Z453⟩,(R Z1294 u58 58),(R (R Z2140 u44 44) u58 58),Z3386⟩,⟨(R u70 Z661 70),Z1496,Z2361,Z3692⟩,⟨(R u50 Z863 50),Z1630,(R (R Z2752 u113 113) u125 125),Z3883⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4019,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1130 7),(R u70 Z1944 70),Z3200⟩,⟨(R u43 (R u27 Z490 27) 43),(R u27 Z1376 27),(R (R (R u43 Z2196 43) u47 47) u59 59),Z3486⟩,⟨(R u7 Z703 7),Z1519,Z2381,Z3737⟩,⟨(R u51 (R u27 Z907 27) 51),(R (R Z1687 u105 105) u113 113),Z2783,Z3913⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4049,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1178,(R u71 Z1994 71),Z3305⟩,⟨Z569,Z1418,Z2306,Z3566⟩,⟨Z755,(R u63 Z1543 63),Z2475,Z3786⟩,⟨Z998,(R u100 Z1829 100),(R u63 Z2815 63),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3972,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1048,(R Z1874 u5 5),Z2893⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4100,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u57 Z1225 57),(R u57 (R u43 Z2067 43) 57),Z3341⟩,⟨(R Z627 u69 69),Z1482,Z2343,Z3619⟩,⟨(R Z814 u49 49),(R Z1613 u64 64),(R u100 Z2692 100),Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3998,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1099 70),(R u6 Z1915 6),(R u124 (R u123 Z3088 123) 124)⟩,⟨Z463,(R (R Z1318 u89 89) u122 122),Z2154,Z3415⟩,⟨(R u70 Z670 70),Z1502,Z2366,Z3710⟩,⟨Z876,Z1636,(R u50 Z2758 50),Z3896⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4027,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1146 71),(R u70 Z1950 70),(R (R Z3207 u122 122) u125 125)⟩,⟨(R (R Z525 u91 91) u107 107),(R u27 Z1381 27),(R u124 (R u100 Z2263 100) 124),Z3510⟩,⟨(R u71 Z721 71),Z1525,(R (R Z2431 u107 107) u127 127),Z3758⟩,⟨(R (R Z949 u91 91) u115 115),(R Z1715 u36 36),Z2794,Z3921⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4055,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1187,(R u71 Z2002 71),(R u124 Z3309 124)⟩,⟨Z576,(R Z1422 u91 91),(R (R Z2325 u105 105) u125 125),Z3572⟩,⟨Z769,(R u63 Z1550 63),Z2484,Z3803⟩,⟨Z1002,(R u100 Z1838 100),(R u63 (R u51 Z2824 51) 63),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3980,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1063 6),Z1884,Z2907⟩,⟨⟨Z433,Z4119,Z433,Z433⟩,(R u57 (R u27 Z1232 27) 57),(R u57 (R u43 Z2078 43) 57),Z3373⟩,⟨(R u6 Z635 6),Z1486,Z2351,Z3639⟩,⟨(R (R Z840 u89 89) u113 113),Z1618,(R (R Z2722 u49 49) u61 61),Z3875⟩⟩,⟨⟨⟨Z141,Z4006,Z141,Z141⟩,Z1105,(R u6 Z1923 6),(R u124 (R Z3104 u122 122) 124)⟩,⟨Z472,(R u27 Z1328 27),(R (R Z2167 u105 105) u122 122),Z3437⟩,⟨(R u70 Z677 70),Z1510,Z2371,Z3716⟩,⟨(R Z895 u114 114),Z1640,(R u50 Z2765 50),Z3903⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4034,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1153 71),(R u7 Z1965 7),(R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64)⟩,⟨Z529,Z1389,(R u100 Z2267 100),Z3524⟩,⟨(R u71 Z729 71),Z1532,Z2450,Z3763⟩,⟨Z953,(R u100 Z1730 100),(R Z2804 u114 114),Z3929⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4077,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1198,Z2011,Z3318⟩,⟨Z580,(R Z1451 u61 61),Z2329,Z3578⟩,⟨Z778,Z1563,(R u50 Z2560 50),Z3827⟩,⟨Z1022,(R u100 Z1844 100),(R (R Z2854 u115 115) u127 127),Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3961,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1034,(R u100 Z1850 100),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u1 Z376 1),Z4086,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1210,(R u100 Z2038 100),Z3327⟩,⟨(R Z602 u5 5),Z1462,Z2335,Z3596⟩,⟨Z789,Z1587,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3835⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3987,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1077 6),(R Z1900 u69 69),(R u57 Z2928 57)⟩,⟨⟨Z443,Z4138,Z443,Z443⟩,(R Z1291 u58 58),Z2126,Z3382⟩,⟨(R u6 Z650 6),Z1492,Z2358,Z3686⟩,⟨Z856,Z1626,(R (R Z2748 u113 113) u125 125),Z3880⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4015,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1120 7),(R u70 Z1938 70),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u43 Z481 43),(R (R u27 Z1347 27) u59 59),(R (R (R (R u43 Z2193 43) u44 44) u47 47) u59 59),Z3446⟩,⟨(R u7 Z691 7),Z1516,Z2378,Z3724⟩,⟨(R u51 Z902 51),(R u65 Z1670 65),(R u50 Z2771 50),Z3908⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4043,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1168,(R Z1979 u47 47),(R u124 Z3302 124)⟩,⟨Z565,Z1415,(R (R Z2297 u47 47) u61 61),Z3550⟩,⟨Z746,(R u27 Z1539 27),Z2468,Z3782⟩,⟨Z978,(R u100 Z1773 100),(R u63 (R u51 Z2811 51) 63),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3969,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1041,Z1860,Z2887⟩,⟨⟨(R u65 Z396 65),Z4094,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1215,(R u100 Z2049 100),Z3335⟩,⟨Z618,(R (R Z1479 u89 89) u125 125),Z2340,Z3614⟩,⟨(R u1 Z798 1),(R Z1610 u64 64),(R (R u51 (R Z2620 u49 49) 51) u59 59),Z3841⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3993,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1093 70),(R u6 Z1909 6),(R u124 (R u123 Z3085 123) 124)⟩,⟨⟨Z457,Z4158,Z457,Z457⟩,Z1307,(R (R Z2141 u44 44) u58 58),Z3388⟩,⟨(R u70 Z664 70),Z1497,Z2362,Z3696⟩,⟨Z866,Z1633,Z2753,Z3884⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4021,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1139 71),(R u70 Z1946 70),Z3204⟩,⟨(R u43 (R u27 Z493 27) 43),(R u27 Z1377 27),(R u100 Z2260 100),Z3491⟩,⟨(R u71 Z714 71),Z1520,Z2410,Z3746⟩,⟨(R u51 (R u27 Z913 27) 51),Z1693,Z2787,Z3914⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4050,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1181,(R u71 Z1997 71),Z3306⟩,⟨Z570,(R u124 Z1419 124),Z2311,Z3568⟩,⟨Z758,(R u63 Z1544 63),Z2481,Z3787⟩,⟨Z999,(R u100 Z1832 100),(R u63 (R u51 Z2817 51) 63),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3975,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1051 u69 69),(R Z1875 u5 5),Z2901⟩,⟨⟨Z421,Z4114,Z421,Z421⟩,(R u57 Z1226 57),(R u57 Z2070 57),Z3351⟩,⟨(R Z628 u69 69),Z1483,Z2345,Z3620⟩,⟨(R u65 Z821 65),Z1614,(R u124 (R u100 Z2693 100) 124),Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3999,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1100 70),(R u6 Z1918 6),(R u124 Z3095 124)⟩,⟨Z466,(R (R Z1319 u89 89) u122 122),Z2161,Z3417⟩,⟨(R u70 Z673 70),Z1505,Z2367,Z3712⟩,⟨Z882,Z1637,(R u50 Z2759 50),Z3900⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4028,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1148 71),(R u70 Z1951 70),(R (R Z3209 u122 122) u125 125)⟩,⟨(R (R Z526 u91 91) u107 107),(R u27 Z1383 27),(R u100 Z2264 100),Z3515⟩,⟨(R u71 Z723 71),Z1526,(R (R Z2433 u107 107) u127 127),Z3759⟩,⟨(R (R Z950 u91 91) u115 115),(R u100 Z1720 100),(R Z2800 u114 114),Z3922⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4058,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1190,(R u71 Z2003 71),Z3310⟩,⟨Z577,Z1428,(R Z2326 u125 125),Z3574⟩,⟨Z771,(R u63 (R u27 Z1552 27) 63),Z2485,Z3806⟩,⟨Z1003,(R u100 Z1839 100),Z2835,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3981,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1067 6),Z1886,Z2908⟩,⟨⟨Z434,Z4121,Z434,Z434⟩,(R u57 Z1234 57),(R u57 (R u43 Z2080 43) 57),Z3375⟩,⟨(R u6 Z638 6),Z1487,Z2353,Z3661⟩,⟨Z845,Z1621,Z2729,Z3876⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4007,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1110,(R u6 Z1924 6),Z3158⟩,⟨Z474,(R u27 Z1336 27),(R (R Z2168 u105 105) u122 122),Z3439⟩,⟨(R u70 Z679 70),Z1511,Z2372,Z3718⟩,⟨(R Z896 u114 114),(R u1 Z1644 1),(R u50 Z2766 50),Z3904⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4035,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1155 71),(R u7 Z1968 7),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩,⟨(R Z549 u44 44),Z1392,(R u124 Z2268 124),Z3545⟩,⟨(R u71 Z730 71),Z1533,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3775⟩,⟨Z962,(R Z1744 u114 114),(R Z2805 u114 114),Z3930⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4079,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1200,Z2019,Z3319⟩,⟨Z584,(R Z1453 u61 61),Z2330,Z3579⟩,⟨Z781,(R (R Z1582 u91 91) u127 127),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3828⟩,⟨(R Z1025 u5 5),(R u100 Z1846 100),(R (R Z2857 u115 115) u127 127),Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3962,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1035,(R u100 Z1851 100),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u1 Z379 1),Z4088,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1212,(R u100 Z2042 100),Z3328⟩,⟨Z609,Z1468,Z2336,Z3598⟩,⟨Z791,Z1589,(R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59),Z3837⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3988,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1086 70),(R Z1901 u69 69),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z450,Z4142,Z450,Z450⟩,(R Z1292 u58 58),(R (R Z2138 u44 44) u58 58),Z3384⟩,⟨(R u6 Z651 6),Z1493,Z2359,Z3689⟩,⟨(R u50 Z858 50),Z1628,(R Z2750 u125 125),Z3881⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4016,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1124 7),(R u70 Z1940 70),(R (R Z3183 u58 58) u61 61)⟩,⟨(R u43 (R u27 Z484 27) 43),(R (R u27 Z1348 27) u59 59),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3470⟩,⟨(R u7 Z694 7),Z1517,Z2379,Z3733⟩,⟨(R u27 Z903 27),(R u65 Z1673 65),Z2781,Z3911⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4044,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1170,(R u71 Z1988 71),(R u124 Z3303 124)⟩,⟨Z566,(R u124 Z1416 124),(R (R Z2299 u47 47) u61 61),Z3563⟩,⟨Z749,(R u27 Z1540 27),Z2470,Z3783⟩,⟨Z989,(R (R Z1798 u107 107) u115 115),(R u51 Z2812 51),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3970,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1043,Z1864,Z2888⟩,⟨⟨(R u65 Z399 65),Z4097,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 (R u27 Z1220 27) 57),(R u100 Z2054 100),Z3337⟩,⟨Z622,(R (R Z1480 u89 89) u125 125),Z2341,Z3615⟩,⟨(R u1 Z804 1),(R Z1611 u64 64),(R u124 (R u100 Z2690 100) 124),Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3994,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1095 70),(R u6 Z1912 6),(R u124 (R u123 Z3086 123) 124)⟩,⟨⟨Z459,Z4160,Z459,Z459⟩,Z1312,(R Z2142 u58 58),Z3390⟩,⟨(R u70 Z667 70),Z1499,Z2363,Z3707⟩,⟨Z872,Z1634,(R u50 Z2754 50),Z3885⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4023,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1142 71),(R u70 Z1947 70),(R (R Z3205 u122 122) u125 125)⟩,⟨Z501,(R u27 Z1378 27),(R u124 Z2261 124),Z3495⟩,⟨(R u71 Z717 71),Z1522,Z2412,Z3749⟩,⟨(R u51 (R u27 Z916 27) 51),(R u50 Z1701 50),Z2788,Z3917⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4052,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1184,(R u71 Z1999 71),(R u124 Z3307 124)⟩,⟨Z574,(R u124 Z1420 124),Z2317,Z3569⟩,⟨Z760,(R u63 (R u27 Z1547 27) 63),Z2482,Z3789⟩,⟨Z1000,(R u100 Z1836 100),(R u63 Z2820 63),Z3944⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3976,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1053 u69 69),Z1880,Z2905⟩,⟨⟨Z424,Z4115,Z424,Z424⟩,(R u57 (R u27 Z1229 27) 57),(R u57 Z2074 57),Z3352⟩,⟨(R Z630 u69 69),Z1484,Z2346,Z3632⟩,⟨(R u65 Z824 65),Z1616,Z2700,Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4000,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1102 70),(R u6 Z1920 6),(R u124 Z3096 124)⟩,⟨Z468,(R (R Z1320 u89 89) u122 122),(R (R Z2164 u105 105) u122 122),Z3432⟩,⟨(R u70 Z674 70),Z1508,Z2368,Z3713⟩,⟨Z892,Z1638,(R u50 Z2760 50),Z3901⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4030,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1150 71),Z1952,(R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64)⟩,⟨Z527,Z1386,(R u124 Z2265 124),Z3517⟩,⟨(R u71 Z726 71),Z1528,(R (R Z2434 u107 107) u127 127),Z3760⟩,⟨Z951,(R u100 Z1721 100),(R Z2801 u114 114),Z3923⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4059,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1191,(R u71 Z2004 71),(R Z3314 u127 127)⟩,⟨Z578,Z1440,(R (R Z2327 u105 105) u125 125),Z3575⟩,⟨Z775,(R u63 (R u27 Z1553 27) 63),Z2486,Z3823⟩,⟨Z1004,(R u100 Z1841 100),Z2836,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3982,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1069 6),Z1889,Z2909⟩,⟨⟨Z437,Z4132,Z437,Z437⟩,(R u57 Z1235 57),(R u57 Z2081 57),Z3376⟩,⟨(R u6 Z641 6),Z1488,Z2354,Z3665⟩,⟨Z847,Z1622,Z2730,Z3877⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4008,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u7 Z1113 7),(R u6 Z1925 6),Z3178⟩,⟨(R u27 Z477 27),(R (R u27 Z1344 27) u59 59),(R Z2169 u122 122),Z3441⟩,⟨Z682,Z1512,Z2374,Z3719⟩,⟨(R Z897 u114 114),(R u1 Z1647 1),Z2767,Z3905⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4037,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1156 71),(R u7 Z1971 7),(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64)⟩,⟨(R Z550 u44 44),Z1412,(R u124 (R u100 Z2269 100) 124),Z3546⟩,⟨(R u71 Z732 71),Z1534,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3776⟩,⟨(R Z973 u52 52),Z1746,Z2806,Z3931⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4081,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1202,Z2025,Z3320⟩,⟨Z590,(R Z1454 u61 61),Z2332,Z3589⟩,⟨Z784,(R (R Z1583 u91 91) u127 127),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3829⟩,⟨(R Z1027 u5 5),(R u100 Z1847 100),(R (R Z2858 u115 115) u127 127),Z3954⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
