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
private def s2468198 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 15436128358) (lf 286725) (lf 286725)) (lf 1400875) (lf 128107132035271) (lf 132507192090855)) (node (node (lf 113260302041222) (lf 16644186232) (lf 113260302041222) (lf 113260302041222)) (lf 33538661834789) (lf 7583965261) (lf 140754603065566)) (node (node (lf 10404224882845128286226) (lf 136352327729216) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11584834534455804051482) (lf 6241869901) (lf 3309867)) (node (lf 1335331) (lf 35738356260897) (lf 136904835915945) (lf 3359079))) (node (node (node (lf 873787397950718084) (lf 12080701492) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315267629) (lf 120410416439491) (lf 1657386792662171696)) (node (node (lf 3422773267) (lf 98967321215016) (lf 3422773267) (lf 3422773267)) (lf 11437260579666835849238) (lf 46734814781461) (lf 3219847)) (node (node (lf 6241361947) (lf 128657491050586) (lf 6241361947) (lf 6241361947)) (lf 4094124077) (lf 69825364451407) (lf 3440955)) (node (lf 29140078370853) (lf 9445602263833815416992) (lf 13355938164705535279146) (lf 3441009))) (node (node (node (lf 1368199) (lf 15704580202) (lf 1368199) (lf 1368199)) (lf 7449485359) (lf 14832738507) (lf 9445818464107209818288)) (node (node (lf 99516339658901) (lf 116560312827956) (lf 99516339658901) (lf 99516339658901)) (lf 66524279136281) (lf 696393) (lf 3293453)) (node (lf 1302559) (lf 864795044787683484) (lf 6241787937) (lf 3293509)) (node (lf 56628540153895) (lf 5167980613) (lf 7315742765) (lf 3219847))) (node (node (node (lf 1417373) (lf 12483436602) (lf 1417373) (lf 1417373)) (lf 106114751766697) (lf 6375989319) (lf 141303956185273)) (node (node (lf 10671546515) (lf 139650191573046) (lf 10671546515) (lf 10671546515)) (lf 136901614297257) (lf 12765570287955624935450) (lf 3277089)) (node (lf 14966579355) (lf 96114251527134608856825886) (lf 1612349146651181126) (lf 3359067)) (node (lf 31338833174565) (lf 13490512067) (lf 62129856929895) (lf 11274616837)))) (node (node (node (node (lf 548883) (lf 16107217008) (lf 548883) (lf 548883)) (lf 102815948431523) (lf 936859236700815496) (lf 132507192058063)) (node (node (lf 401425) (lf 98966247473176) (lf 401425) (lf 401425)) (lf 11363464596172608782356) (lf 132505178595529) (lf 140203706269886)) (node (node (lf 120407194837147) (lf 126457259802696) (lf 120407194837147) (lf 120407194837147)) (lf 103916399583387) (lf 761885) (lf 3309873)) (node (lf 2886000675) (lf 11806208975238511067168) (lf 132506789159081) (lf 3539303))) (node (node (node (lf 303109) (lf 12483354682) (lf 303109) (lf 303109)) (lf 11879686315) (lf 981897982156300482) (lf 1657386792527724592)) (node (node (lf 10403094675) (lf 109962437656616) (lf 10403094675) (lf 10403094675)) (lf 101167352037526) (lf 12544200348022960848916) (lf 3449251)) (node (node (lf 6241361941) (lf 128658296356966) (lf 6241361941) (lf 6241361941)) (lf 4362575901) (lf 14967070879) (lf 3277119)) (node (lf 88253503491431971867082756) (lf 5570601027) (lf 130307900137643) (lf 3391859))) (node (node (node (lf 110512261243017) (lf 16644104312) (lf 110512261243017) (lf 110512261243017)) (lf 4228243495) (lf 15906513101) (lf 811059)) (node (node (lf 7822230220957683957892) (lf 131953475846196) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 31339638497305) (lf 5704851481) (lf 3244303)) (node (lf 2080595991) (lf 35738356244535) (lf 811075) (lf 3227975)) (node (lf 88859811084653856798556166) (lf 112713432342723) (lf 7584194605) (lf 3408255))) (node (node (node (lf 253969) (lf 13422960712) (lf 253969) (lf 253969)) (lf 864788446778294416) (lf 14027448519) (lf 884796)) (node (node (lf 1253401) (lf 119859250413626) (lf 1253401) (lf 1253401)) (lf 136902151184565) (lf 122610379350171) (lf 3195173)) (node (lf 8191210140627843104918) (lf 106115691372703) (lf 131407277777095) (lf 3318163)) (node (lf 10920724719606218145800) (lf 15503794375) (lf 62129856897071) (lf 12214902838)))) (node (node (node (node (lf 1335429) (lf 17046741118) (lf 1335429) (lf 1335429)) (lf 102266125508770) (lf 1663051) (lf 140203773485263)) (node (node (lf 1450129) (lf 109961363914776) (lf 1450129) (lf 1450129)) (lf 12148056213) (lf 6107603027) (lf 141303956250817)) (node (node (lf 120407194820755) (lf 139651399532616) (lf 120407194820755) (lf 120407194820755)) (lf 855787295844155546) (lf 121510666338508) (lf 3424565)) (node (lf 11208532131) (lf 141300197728441) (lf 1117020816129196200) (lf 3457387))) (node (node (node (lf 1351813) (lf 13422878792) (lf 1351813) (lf 1351813)) (lf 11879686309) (lf 7315497035) (lf 141303419363537)) (node (node (lf 29138736029715) (lf 128654135607336) (lf 29138736029715) (lf 29138736029715)) (lf 35737953558581) (lf 14295802005) (lf 3383707)) (node (node (lf 12684861595) (lf 131957099724906) (lf 12684861595) (lf 12684861595)) (lf 106115557187765) (lf 17114587295) (lf 3408193)) (node (lf 774711505958748292) (lf 6644392003) (lf 1071986469458493610) (lf 3375481))) (node (node (node (lf 630801) (lf 10201735192) (lf 630801) (lf 630801)) (lf 35737416622121) (lf 8707854109071898132676) (lf 2039989)) (node (node (lf 10256524826167014998022) (lf 105565330604086) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 66524816023577) (lf 991257) (lf 3522835)) (node (lf 6375596055) (lf 69823350956079) (lf 6913024035) (lf 3195211)) (node (lf 127005875314855) (lf 954873085387358340) (lf 892973) (lf 3539327))) (node (node (node (lf 385055) (lf 14630920282) (lf 385055) (lf 385055)) (lf 3557187619) (lf 14966972619) (lf 2089087)) (node (node (lf 84122774184073) (lf 136351925076026) (lf 84122774184073) (lf 84122774184073)) (lf 136901614182553) (lf 122060556427418) (lf 3227943)) (node (lf 4362346521) (lf 140200551866551) (lf 130857454854310) (lf 3490145)) (node (lf 128105521160359) (lf 15503843527) (lf 61030076833871) (lf 12885991488)))) (node (node (node (node (lf 1597575) (lf 10201653272) (lf 1597575) (lf 1597575)) (lf 4094009387) (lf 129206509478091) (lf 1144046262788374734)) (node (node (lf 1812111379) (lf 128653061865496) (lf 1812111379) (lf 1812111379)) (lf 34638307680295) (lf 6107586579) (lf 141303889133760)) (node (node (lf 981871590655615122) (lf 131955623329876) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738222026805) (lf 1826911) (lf 3424567)) (node (lf 1351717) (lf 9445602264933595545776) (lf 59930565173291) (lf 3309935))) (node (node (node (lf 319495) (lf 14630838362) (lf 319495) (lf 319495)) (lf 15906349229) (lf 7315497029) (lf 141303419314353)) (node (node (lf 86321931657363) (lf 100067638165556) (lf 86321931657363) (lf 86321931657363)) (lf 35737953558569) (lf 1818774) (lf 3178765)) (node (node (lf 12684861589) (lf 139654083887216) (lf 12684861589) (lf 12684861589)) (lf 103916399665309) (lf 6376103969) (lf 3547567)) (node (lf 1368103) (lf 111063963566275) (lf 7584194667) (lf 3473785))) (node (node (node (lf 1679505) (lf 12080783412) (lf 1679505) (lf 1679505)) (lf 91880723694654925561987088) (lf 7449747535) (lf 25233924152)) (node (node (lf 100615985504407) (lf 126456051843126) (lf 100615985504407) (lf 100615985504407)) (lf 106115288719529) (lf 51133398278219) (lf 3227927)) (node (lf 12819112095) (lf 69823216705567) (lf 195720318304292) (lf 3342673)) (node (lf 1035927981128999046) (lf 56629748359235) (lf 131957302050988) (lf 1089553))) (node (node (node (lf 1695889) (lf 15704662122) (lf 1695889) (lf 1695889)) (lf 3691405331) (lf 16040845519) (lf 210015244501054)) (node (node (lf 828746454143238280) (lf 119859653066816) (lf 828746454143238280) (lf 828746454143238280)) (lf 1531963) (lf 1810525) (lf 3457321)) (node (lf 106113677893785) (lf 1144019871287689374) (lf 136905372803303) (lf 3424613)) (node (lf 8560081976655523119240) (lf 4899528773) (lf 69826438291535) (lf 14228168788))))) (node (node (node (node (node (lf 155655) (lf 15704342533) (lf 155655) (lf 155655)) (lf 10994520702001000833058) (lf 128106595147913) (lf 140203907735787)) (node (node (lf 1187857) (lf 17046683665) (lf 1187857) (lf 1187857)) (lf 33538661834773) (lf 7583965257) (lf 140754603065534)) (node (node (lf 10404368998033204142098) (lf 139650862661696) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11584825526706189451290) (lf 6241869853) (lf 3326251)) (node (lf 2617548835) (lf 96716463925156082222497824) (lf 128108608430249) (lf 3408231))) (node (node (node (lf 1089541) (lf 12214255623) (lf 1089541) (lf 1089541)) (lf 4094009381) (lf 129206509461699) (lf 13577312605488510795824)) (node (node (lf 5570256915) (lf 100066832859176) (lf 5570256915) (lf 5570256915)) (lf 105015642742935) (lf 6241820741) (lf 3227907)) (node (node (lf 4093911069) (lf 131956025983066) (lf 4093911069) (lf 4093911069)) (lf 4094124061) (lf 69825364451359) (lf 3277117)) (node (lf 3020234789) (lf 1597507) (lf 13355929156955920744490) (lf 3457393))) (node (node (node (lf 1630343) (lf 16107044871) (lf 1630343) (lf 1630343)) (lf 3154468903) (lf 15906480331) (lf 9445818464106941382832)) (node (node (lf 117108525703317) (lf 119858847760436) (lf 117108525703317) (lf 117108525703317)) (lf 35737953542185) (lf 991317) (lf 3326221)) (node (lf 2214846491) (lf 851282596235411612) (lf 1585318752055590944) (lf 3342661)) (node (lf 56628540137507) (lf 5704851525) (lf 7315742797) (lf 3416479))) (node (node (node (lf 1679517) (lf 12885426193) (lf 1679517) (lf 1679517)) (lf 132503030833321) (lf 7449731143) (lf 140754200363192)) (node (node (lf 12282159251) (lf 105565599039546) (lf 12282159251) (lf 12282159251)) (lf 136901614297241) (lf 12765561280206010400794) (lf 3359011)) (node (lf 12819095703) (lf 106115691405495) (lf 1612349146651181094) (lf 3391835)) (node (lf 10920724719606218145828) (lf 127007083520195) (lf 69826572574827) (lf 11275378728)))) (node (node (node (node (lf 548899) (lf 16643981317) (lf 548899) (lf 548899)) (lf 129204227498147) (lf 1044945627757707400) (lf 140203907735759)) (node (node (lf 663569) (lf 100065759117336) (lf 663569) (lf 663569)) (lf 11363446580124630417428) (lf 132505178579145) (lf 141304358969585)) (node (node (lf 102814874558611) (lf 128656283091016) (lf 102814874558611) (lf 102814874558611)) (lf 105015911211163) (lf 6241820701) (lf 3195187)) (node (lf 3422871587) (lf 11806208974138999439392) (lf 136904835670185) (lf 3359083))) (node (node (node (lf 565253) (lf 12885426183) (lf 565253) (lf 565253)) (lf 11611234469) (lf 1053955576194228418) (lf 132507192107241)) (node (node (lf 10403111059) (lf 116559507521576) (lf 10403111059) (lf 10403111059)) (lf 855785096552431766) (lf 14832804037) (lf 3482023)) (node (node (lf 6241624093) (lf 131956831289446) (lf 6241624093) (lf 6241624093)) (lf 4094074925) (lf 140202699612367) (lf 3309887)) (node (lf 95119098552483) (lf 5033746499) (lf 131407411765419) (lf 3424627))) (node (node (node (lf 7379382255801213173892) (lf 17046683655) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7449468967) (lf 14832738501) (lf 679987)) (node (node (lf 1237015) (lf 136351522422836) (lf 1237015) (lf 1237015)) (lf 66524279119913) (lf 8120868889) (lf 3260687)) (node (lf 4228112411) (lf 69823350956091) (lf 811043) (lf 3342663)) (node (lf 88859811120685952352403462) (lf 117111478853827) (lf 7584194637) (lf 3441023))) (node (node (node (lf 385041) (lf 14227767313) (lf 385041) (lf 385041)) (lf 1080961228892078224) (lf 14966989007) (lf 753724)) (node (node (lf 18143619768341) (lf 126456320278586) (lf 18143619768341) (lf 18143619768341)) (lf 106115288604825) (lf 121510733373595) (lf 3227941)) (node (lf 1318945) (lf 140200686117047) (lf 128108608413863) (lf 3375457)) (node (lf 10920724719606218129416) (lf 13893165251) (lf 69826572574799) (lf 12482723845)))) (node (node (node (node (lf 1597573) (lf 1187847) (lf 1597573) (lf 1597573)) (lf 128654404575394) (lf 12175256455500821782594) (lf 140203773452495)) (node (node (lf 1712273) (lf 116558433779736) (lf 1712273) (lf 1712273)) (lf 846777897163456660) (lf 5704933443) (lf 141304291852528)) (node (node (lf 120409073901723) (lf 119860995244116) (lf 120409073901723) (lf 120409073901723)) (lf 103366643761306) (lf 121510666338460) (lf 3473717)) (node (lf 11476967587) (lf 141300197728417) (lf 1117024664621220008) (lf 3162479))) (node (node (node (lf 1613957) (lf 14227767303) (lf 1613957) (lf 1613957)) (lf 15906250925) (lf 5436448837) (lf 141303419347177)) (node (node (lf 46732801122323) (lf 131952670539816) (lf 46732801122323) (lf 46732801122323)) (lf 31339772813353) (lf 120960574849172) (lf 3178761)) (node (node (lf 14832345243) (lf 136355146301546) (lf 14832345243) (lf 14832345243)) (lf 106115557187757) (lf 1144036915530023070) (lf 3440961)) (node (lf 810740302977712260) (lf 13356277955) (lf 129758144315562) (lf 3408249))) (node (node (node (lf 9887797121271134814212) (lf 11274616849) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 62125695688745) (lf 1695823) (lf 1745077)) (node (node (lf 87421443301523) (lf 109963377180726) (lf 87421443301523) (lf 87421443301523)) (lf 66524279021593) (lf 8120770585) (lf 3227925)) (node (lf 6375858207) (lf 69823350956063) (lf 7315677221) (lf 3342667)) (node (lf 127005875298467) (lf 954875284410613892) (lf 132507057873101) (lf 1089543))) (node (node (node (lf 647199) (lf 15435874321) (lf 647199) (lf 647199)) (lf 3557187603) (lf 16040714443) (lf 69826438225983)) (node (node (lf 88520954929289) (lf 139650460008506) (lf 88520954929289) (lf 88520954929289)) (lf 9150449853405433594024) (lf 999920078253801626) (lf 3309863)) (node (lf 87045020344130017658339344) (lf 140200551866527) (lf 127558852591782) (lf 3514795)) (node (lf 128105521225897) (lf 8486430125394151096454) (lf 61030076833839) (lf 13422362629)))) (node (node (node (node (lf 1335443) (lf 11274616839) (lf 1335443) (lf 1335443)) (lf 7315234859) (lf 120410282221763) (lf 1144046262788341966)) (node (node (lf 5570207763) (lf 131951596797976) (lf 5570207763) (lf 5570207763)) (lf 11437260579666835947558) (lf 12470404363979179180050) (lf 3162371)) (node (node (lf 1286173) (lf 136353669906516) (lf 1286173) (lf 1286173)) (lf 4362575931) (lf 8523604059) (lf 3522871)) (node (lf 29139809902627) (lf 9445602264933595545760) (lf 61030076801067) (lf 3342703))) (node (node (node (lf 581639) (lf 15435874311) (lf 581639) (lf 581639)) (lf 8707709976289488486564) (lf 7315628109) (lf 9445818464107210014928)) (node (node (lf 99516071190675) (lf 102266661453876) (lf 99516071190675) (lf 99516071190675)) (lf 35737953558553) (lf 1622166) (lf 3195149)) (node (node (lf 14832345237) (lf 139654620758136) (lf 14832345237) (lf 14832345237)) (lf 106115557138605) (lf 778321) (lf 3178821)) (node (lf 30239321546787) (lf 1613893) (lf 7584194667) (lf 3506553))) (node (node (node (lf 1286277) (lf 12214255633) (lf 1286277) (lf 1286277)) (lf 91882494582086001678942224) (lf 5302214727) (lf 17249018089)) (node (node (lf 10671562903) (lf 128655075131446) (lf 10671562903) (lf 10671562903)) (lf 106115288719513) (lf 51133398278171) (lf 3162395)) (node (lf 14966595743) (lf 69823216672815) (lf 195719646969892) (lf 3227987)) (node (lf 1035927981061849222) (lf 56630151028807) (lf 130307833036972) (lf 1187973))) (node (node (node (lf 1302663) (lf 16107044881) (lf 1302663) (lf 1302663)) (lf 3959840787) (lf 8781650092566125297862) (lf 141304358887647)) (node (node (lf 828750302635278472) (lf 126456722931776) (lf 828750302635278472) (lf 828750302635278472)) (lf 34638710399027) (lf 6241869909) (lf 3522857)) (node (lf 725166411895472272) (lf 1144019871287656606) (lf 132506789404873) (lf 3457381)) (node (lf 8560118005452542083208) (lf 4899512329) (lf 69826438291503) (lf 14630469637))))) (node (node (node (node (node (lf 286727) (lf 15704563818) (lf 286727) (lf 286727)) (lf 10994736874783114616866) (lf 128107132035269) (lf 132507192090831)) (node (node (lf 139273) (lf 17046839422) (lf 139273) (lf 139273)) (lf 33538930286629) (lf 101553901283135817486237712) (lf 140754602934462)) (node (node (lf 87421711769747) (lf 116561655005256) (lf 87421711769747) (lf 87421711769747)) (lf 11584834533905444192282) (lf 761941) (lf 3178801)) (node (lf 2885984291) (lf 11806208975238779568176) (lf 136905372803273) (lf 3424615))) (node (node (node (lf 73733) (lf 12214919222) (lf 73733) (lf 73733)) (lf 7315234853) (lf 129207314800843) (lf 13577312605488510795824)) (node (node (lf 82814444134824463330082835) (lf 102265856147496) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 104465954168998) (lf 6241820693) (lf 3350935)) (node (node (lf 6241394717) (lf 136354072559706) (lf 6241394717) (lf 6241394717)) (lf 4362575925) (lf 14967070927) (lf 3309885)) (node (lf 3557105701) (lf 4765294659) (lf 13355938164155175485482) (lf 3482023))) (node (node (node (lf 40134926082057) (lf 16107233392) (lf 40134926082057) (lf 40134926082057)) (lf 4228243499) (lf 14027432133) (lf 9445818463007429755056)) (node (node (lf 117110136316053) (lf 126455917625396) (lf 117110136316053) (lf 117110136316053)) (lf 35737953542169) (lf 696345) (lf 3162383)) (node (lf 4228128799) (lf 864795044384964764) (lf 843875) (lf 3162439)) (node (lf 56628540203047) (lf 5704884293) (lf 7315742765) (lf 3359103))) (node (node (node (lf 1679533) (lf 12886089792) (lf 1679533) (lf 1679533)) (lf 132504104607917) (lf 7449862223) (lf 7315628093)) (node (node (lf 12282224791) (lf 109963645616186) (lf 12282224791) (lf 12282224791)) (lf 106115288703145) (lf 12765570287405265141786) (lf 3391779)) (node (lf 14966579351) (lf 106115691405471) (lf 1612345298024710182) (lf 3440987)) (node (lf 10920688686960707141640) (lf 13893181639) (lf 69826572574823) (lf 12080021509)))) (node (node (node (node (lf 9518817198302440767492) (lf 16644087928) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129205167038635) (lf 1044949476249747592) (lf 140203773485287)) (node (node (lf 1187977) (lf 102264782405656) (lf 1187977) (lf 1187977)) (lf 11363464594523139899412) (lf 941365585509941392) (lf 141304358969537)) (node (node (lf 120409073885339) (lf 131954818023496) (lf 120409073885339) (lf 120409073885339)) (lf 104466222637226) (lf 121510733455565) (lf 3375413)) (node (lf 6644129827) (lf 141300197744825) (lf 1117024664621465800) (lf 3391851))) (node (node (node (lf 1122437) (lf 12886007872) (lf 1122437) (lf 1122437)) (lf 12684992683) (lf 1679437) (lf 141303419363561)) (node (node (lf 84672462880915) (lf 119858042454056) (lf 84672462880915) (lf 84672462880915)) (lf 104465886920854) (lf 121510330671253) (lf 3514795)) (node (node (lf 10805813403) (lf 136354877866086) (lf 10805813403) (lf 10805813403)) (lf 4094074909) (lf 140202699612319) (lf 3350935)) (node (lf 99517145063587) (lf 5570617411) (lf 130857723322570) (lf 3506547))) (node (node (node (lf 237585) (lf 17046757502) (lf 237585) (lf 237585)) (lf 7449600047) (lf 15906480325) (lf 203416228479026)) (node (node (lf 30238247673875) (lf 139650057355316) (lf 30238247673875) (lf 30238247673875)) (lf 66524279119897) (lf 991305) (lf 3293455)) (node (lf 6375596059) (lf 35738356211759) (lf 7181492323) (lf 3490121)) (node (lf 100616656707747) (lf 117111747322053) (lf 7584194605) (lf 3473791))) (node (node (node (lf 647185) (lf 14228267092) (lf 647185) (lf 647185)) (lf 3691421747) (lf 16040730831) (lf 7248511036)) (node (node (lf 3825410069) (lf 128655343566906) (lf 3825410069) (lf 3825410069)) (lf 136902151184553) (lf 122610245001371) (lf 3309861)) (node (lf 4362346527) (lf 140200686117023) (lf 131407143297191) (lf 3408225)) (node (lf 101716168335525) (lf 127007486173379) (lf 69826572574767) (lf 12483338298)))) (node (node (node (node (lf 1204359) (lf 1187975) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 12175328513094859710530) (lf 1144046262788374758)) (node (node (lf 1204243) (lf 119856968712216) (lf 1204243) (lf 1204243)) (lf 1499191) (lf 5704933395) (lf 141304291852480)) (node (node (lf 120409073868947) (lf 126458065109076) (lf 120409073868947) (lf 120409073868947)) (lf 104466155389082) (lf 121510666272924) (lf 3359031)) (node (lf 11476983971) (lf 141300197630113) (lf 1925227) (lf 3211631))) (node (node (node (lf 73735) (lf 14228185172) (lf 73735) (lf 73735)) (lf 12684992677) (lf 6241787981) (lf 132507057856689)) (node (node (lf 46732801155093) (lf 136350717116456) (lf 46732801155093) (lf 46732801155093)) (lf 31339772813337) (lf 14966907031) (lf 3211529)) (node (node (lf 10805813397) (lf 139653681234026) (lf 10805813397) (lf 10805813397)) (lf 106115557187741) (lf 778333) (lf 3473729)) (node (lf 810742502000967812) (lf 13624713411) (lf 130857655943338) (lf 3424633))) (node (node (node (lf 1286289) (lf 11275477032) (lf 1286289) (lf 1286289)) (lf 62125695672361) (lf 5436465223) (lf 16644735156)) (node (node (lf 100615582834835) (lf 116560447045686) (lf 100615582834835) (lf 100615582834835)) (lf 106115288719541) (lf 1794139) (lf 3277077)) (node (lf 10805829787) (lf 69823216705591) (lf 7315431461) (lf 3178833)) (node (lf 819747502366670982) (lf 954875284611965060) (lf 132507057873069) (lf 1106053))) (node (node (node (lf 9961593105864873607174) (lf 15436226662) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3959873587) (lf 14966972615) (lf 210015244632158)) (node (node (lf 720660063086346376) (lf 109964048269376) (lf 720660063086346376) (lf 720660063086346376)) (lf 9150449853405433594008) (lf 120960977551514) (lf 3408169)) (node (lf 106113677910173) (lf 140200551833759) (lf 1071984270166769830) (lf 3375461)) (node (lf 6789194545579406164104) (lf 1646665) (lf 69826438324303) (lf 13422862408)))) (node (node (node (node (lf 1597587) (lf 11275395112) (lf 1597587) (lf 1597587)) (lf 3288703013) (lf 129206375243971) (lf 1974385)) (node (node (lf 1812127763) (lf 136349643374616) (lf 1812127763) (lf 1812127763)) (lf 11437260579666835947542) (lf 1744981) (lf 3187075)) (node (node (lf 2214830107) (lf 139652204838996) (lf 2214830107) (lf 2214830107)) (lf 33539064504365) (lf 8523604047) (lf 3359035)) (node (lf 2751766563) (lf 9445602264933595480224) (lf 13355938164705535475786) (lf 3375473))) (node (node (node (lf 1122439) (lf 15436144742) (lf 1122439) (lf 1122439)) (lf 3288719399) (lf 14027432139) (lf 9445818464107210014896)) (node (node (lf 117108257235091) (lf 105565196386356) (lf 117108257235091) (lf 117108257235091)) (lf 66524816023607) (lf 14899789974) (lf 3244301)) (node (lf 14832607389) (lf 106115557138589) (lf 761937) (lf 3195205)) (node (lf 56627600613411) (lf 4899512387) (lf 893035) (lf 3539321))) (node (node (node (lf 1417349) (lf 12215001142) (lf 1417349) (lf 1417349)) (lf 91882494649641645491191824) (lf 6375989323) (lf 17249018041)) (node (node (lf 12282175639) (lf 131953610063926) (lf 12282175639) (lf 12282175639)) (lf 136902151184567) (lf 12765570287955625001034) (lf 3244315)) (node (lf 10671579287) (lf 69823216672799) (lf 195720318058532) (lf 3277139)) (node (lf 1384489) (lf 12027628456416746422278) (lf 131957301805228) (lf 10200743941))) (node (node (node (lf 1695879) (lf 16107315312) (lf 1695879) (lf 1695879)) (lf 92484965266054652776169490) (lf 1712209) (lf 141304358887615)) (node (node (lf 828750302635262088) (lf 128655746220096) (lf 828750302635262088) (lf 828750302635262088)) (lf 34638576115755) (lf 761947) (lf 3162411)) (node (lf 864779649745649808) (lf 1144019321196298398) (lf 132506789404841) (lf 3506533)) (node (lf 8560118009301034123400) (lf 12101424440460528091144) (lf 110620845065368920025317422) (lf 14630821978))))) (node (node (node (node (node (lf 286739) (lf 16107044869) (lf 286739) (lf 286739)) (lf 10994736881380318609451) (lf 1044949476249747652) (lf 140203907735783)) (node (node (lf 270353) (lf 92369177608216) (lf 270353) (lf 270353)) (lf 11363464596172608782372) (lf 114912858317001) (lf 1153061708313116862)) (node (node (lf 102815008792731) (lf 119860189937736) (lf 102815008792731) (lf 102815008792731)) (lf 105016045559979) (lf 761933) (lf 3211569)) (node (lf 3422855203) (lf 11806208975238779568160) (lf 136905372803241) (lf 3457383))) (node (node (node (lf 172037) (lf 12482723847) (lf 172037) (lf 172037)) (lf 7315365933) (lf 129207314768067) (lf 1657386792661942320)) (node (node (lf 10134659219) (lf 105564391079976) (lf 10134659219) (lf 10134659219)) (lf 104465954168982) (lf 51132995510293) (lf 3416479)) (node (node (lf 4093878293) (lf 139652607492186) (lf 4093878293) (lf 4093878293)) (lf 4362575917) (lf 17114587355) (lf 3211583)) (node (lf 3557138469) (lf 5033730115) (lf 131407546245323) (lf 3359091))) (node (node (node (lf 79791760533807327459983364) (lf 16643981319) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7449468971) (lf 14832771277) (lf 811091)) (node (node (lf 6641530511650192507012) (lf 128654940913716) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 66524816023605) (lf 8120868937) (lf 3211535)) (node (lf 6375612447) (lf 1564735) (lf 876643) (lf 3211591)) (node (lf 88858040197222780681601030) (lf 97926090784102505085681668) (lf 925805) (lf 3383707))) (node (node (node (lf 918828892453732484) (lf 13422362641) (lf 918828892453732484) (lf 918828892453732484)) (lf 132504104607913) (lf 14027448523) (lf 884828)) (node (node (lf 6715326495144419672198) (lf 116560715481146) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106115288703129) (lf 122610379350219) (lf 3424547)) (node (lf 14966841503) (lf 140200686117051) (lf 1612349146650951718) (lf 3490139)) (node (lf 10920724715757726105608) (lf 127007486189767) (lf 62129856897103) (lf 12080685108)))) (node (node (node (node (lf 1204357) (lf 17046683653) (lf 1204357) (lf 1204357)) (lf 129205167022243) (lf 1044949476249731208) (lf 131407411994831)) (node (node (lf 1319057) (lf 105563317338136) (lf 1319057) (lf 1319057)) (lf 11363464596172608667668) (lf 1080978823360118928) (lf 141304358904001)) (node (node (lf 102815008776339) (lf 136352864600136) (lf 102815008776339) (lf 102815008776339)) (lf 104466222637210) (lf 121510733455517) (lf 3391797)) (node (lf 87650737709102135901454371) (lf 141300197744801) (lf 1117024664621465768) (lf 3441003))) (node (node (node (lf 1220741) (lf 13422362631) (lf 1220741) (lf 1220741)) (lf 15906218155) (lf 5167996997) (lf 132507192074417)) (node (node (lf 1220629) (lf 126455112319016) (lf 1220629) (lf 1220629)) (lf 1515577) (lf 14832803989) (lf 3547567)) (node (node (lf 10537361557) (lf 139653412798566) (lf 10537361557) (lf 10537361557)) (lf 95507501207548606221221916) (lf 17114587343) (lf 3375425)) (node (lf 99517413531813) (lf 5570650179) (lf 130857723322538) (lf 3252619))) (node (node (node (lf 368657) (lf 10200743953) (lf 368657) (lf 368657)) (lf 1450033) (lf 15906611405) (lf 2040021)) (node (node (lf 30238650343447) (lf 102266795671606) (lf 30238650343447) (lf 30238650343447)) (lf 66524816023593) (lf 598041) (lf 3326223)) (node (lf 4228112407) (lf 69823350956087) (lf 6913024067) (lf 3162443)) (node (lf 127004935774371) (lf 918844288368394372) (lf 893005) (lf 3506559))) (node (node (node (lf 253959) (lf 14630469649) (lf 253959) (lf 253959)) (lf 3959857203) (lf 13893198023) (lf 7248511036)) (node (node (lf 88520954929301) (lf 131953878499386) (lf 88520954929301) (lf 88520954929301)) (lf 136902151184537) (lf 122060556427466) (lf 3211559)) (node (lf 4362346525) (lf 105015911309471) (lf 130857454854342) (lf 3440993)) (node (lf 128104984289447) (lf 15503777987) (lf 69826438324327) (lf 12885426181)))) (node (node (node (node (lf 1335431) (lf 10200743943) (lf 1335431) (lf 1335431)) (lf 3020251173) (lf 120410416455883) (lf 1080995317913796814)) (node (node (lf 1543675923) (lf 126454038577176) (lf 1543675923) (lf 1543675923)) (lf 34638441930791) (lf 6107586627) (lf 141304291786944)) (node (node (lf 837756402579759250) (lf 128657088397396) (lf 837756402579759250) (lf 837756402579759250)) (lf 1548349) (lf 121510263619740) (lf 3408183)) (node (lf 93469629776035) (lf 7121298999747529801888) (lf 59930565173323) (lf 3285391))) (node (node (node (lf 188423) (lf 14630469639) (lf 188423) (lf 188423)) (lf 15906218149) (lf 6241755205) (lf 141303419314385)) (node (node (lf 83418980732527781374738436) (lf 139649252048936) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 66524279136309) (lf 1818822) (lf 3227913)) (node (node (lf 14832378013) (lf 136355548954736) (lf 14832378013) (lf 14832378013)) (lf 103916399665325) (lf 6376104017) (lf 3522881)) (node (lf 810742502202318980) (lf 13624729795) (lf 1941613) (lf 3449251))) (node (node (node (lf 1417361) (lf 12080021521) (lf 1417361) (lf 1417361)) (lf 62126769446953) (lf 6376005711) (lf 2039929)) (node (node (lf 10268893331) (lf 119858981978166) (lf 10268893331) (lf 10268893331)) (lf 101717107974297) (lf 52233044189259) (lf 3211543)) (node (lf 10805829783) (lf 69823216705583) (lf 195720318304324) (lf 3211601)) (node (lf 1035920284480454790) (lf 1630279) (lf 131957302051020) (lf 1187845))) (node (node (node (lf 1302673) (lf 15704342545) (lf 1302673) (lf 1302673)) (lf 3691405347) (lf 16040714439) (lf 210015244632126)) (node (node (lf 828750302635278484) (lf 116561118134336) (lf 828750302635278484) (lf 828750302635278484)) (lf 9150449853405299277976) (lf 122060489179290) (lf 3424553)) (node (lf 106113677910169) (lf 864796144299327646) (lf 130857387475110) (lf 3391845)) (node (lf 8560118009301034123428) (lf 44535120453701) (lf 69826438324271) (lf 14227767301)))) (node (node (node (node (lf 1597603) (lf 12080021511) (lf 1597603) (lf 1597603)) (lf 4094042157) (lf 129207314784459) (lf 1657386792662171728)) (node (node (lf 5570224147) (lf 139648178307096) (lf 5570224147) (lf 5570224147)) (lf 11437233557518980268054) (lf 51132995624981) (lf 3195139)) (node (node (lf 4093878299) (lf 126458467762266) (lf 4093878299) (lf 4093878299)) (lf 4094124085) (lf 8523603999) (lf 3391803)) (node (lf 3557072931) (lf 9445602264933327044768) (lf 13355938164705535475754) (lf 3408241))) (node (node (node (lf 1237127) (lf 15704342535) (lf 1237127) (lf 1237127)) (lf 4228259887) (lf 13758980293) (lf 8892402629997261095088)) (node (node (lf 99516339626131) (lf 109963242962996) (lf 99516339626131) (lf 99516339626131)) (lf 66524279136297) (lf 14899789974) (lf 3260685)) (node (lf 8117414157133615939732) (lf 864795044787683500) (lf 761889) (lf 3227973)) (node (lf 56628003282983) (lf 5704818755) (lf 7315742797) (lf 3187075))) (node (node (node (lf 1679493) (lf 12482723857) (lf 1679493) (lf 1679493)) (lf 91882494649641645356941328) (lf 7449731147) (lf 16712016057)) (node (node (lf 100615985488019) (lf 136351656640566) (lf 100615985488019) (lf 100615985488019)) (lf 101717107875993) (lf 12765570287955625000986) (lf 3277083)) (node (lf 12819095707) (lf 96111964126363120197550110) (lf 1892455) (lf 3424597)) (node (lf 26940786663461) (lf 113812943986883) (lf 1957999) (lf 10201636888))) (node (node (node (lf 1695903) (lf 16643981329) (lf 1695903) (lf 1695903)) (lf 1482805) (lf 7583965263) (lf 140203773386943)) (node (node (lf 1269787) (lf 131954281152576) (lf 1269787) (lf 1269787)) (lf 11584834534455804051498) (lf 6241869909) (lf 3195179)) (node (lf 864779649745617040) (lf 1581121) (lf 136904835915977) (lf 3539301)) (node (lf 8560118009301034107016) (lf 128106595147973) (lf 110621361578709332567638062) (lf 15435874309))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24f608b800f00cd 0x24fe15b82bd1179 0x24fc46882c71171 0x234416788a29283) (w 0x251616388d09287 0x3ea4a3c0dd0975 0xed42d6494985be 0x253636380749297)) (q (w 0x1d434f87c10d8d 0x10841dc494f801a 0x12da1efc3df12a3 0xc94334495387d2) (w 0x19da4abc5c712ab 0xcc4187495986aa 0x257629584ee92b7 0x1efc3aa495f884a))) (q (q (w 0x1f1c38a49618e9e 0x259614d87b112c7 0x14c34d87bf0d71 0x109c2d94967801a) (w 0x1a6e34d800c92d3 0x14c4b5c6a10d75 0x2024b7c6c712db 0x110c03349718c22)) (q (w 0x25ce2d785b50472 0x1dea4bac1c10535 0xd94187477b8d56 0x25e608a84f092ef) (w 0x25ee1b985310d11 0x1eca4bec7a50f0d 0x26063bb897f8f86 0x13d24c1c3730101)))) (q (q (q (w 0x151c2d249858886 0x44c2108080930f 0x19c20b80809313 0x44c4c480210412) (w 0x1a024c4c10d022a 0x1f1c3c5498b8d16 0x26362de89548f17 0x263e2a385bd0b39)) (q (w 0x2024c8c6010b69 0x16e42cf49938c12 0x83c2da49958a8e 0x266623b8080932f) (w 0x266e3a787bf0e75 0xa241c380eb0539 0x1aa4386872f0e32 0x9b43e287cb0d62))) (q (q (w 0x1a7c2a4800c81d7 0x15142ac46a18d42 0x267e1e1855a933b 0x1c344d0c7c70f01) (w 0x9bc18f82869347 0x269e2bf8572934b 0x1d224bfc97f0e1d 0xfa42b947498f5e)) (q (w 0x26ae3db87ca9353 0x12ea356c6ad0e99 0x1ac438e474d87d2 0x1bc24d6c2ff0e3b) (w 0x15142ad46f18f5e 0x1ecc3538777135f 0x26ce1ed85609363 0x12fa4dac4fd0cd5))))) (q (q (q (q (w 0x1edc3d049b78a4e 0x26843d849b98f6a 0x26f63e387c49377 0xa2a4dfc77b0e25) (w 0x27063d987c30e1e 0x15c24e1c42709ed 0x99c1d049c58bbe 0x272629484be938f)) (q (w 0x19e24e5c2d5054d 0x181c34149cd8a36 0x149421284f6939f 0x1c343e387a693a3) (w 0x1aac37c49d38c9a 0x275e18d866a93ab 0x276633a824d06bd 0x19da4edc5c71339))) (q (q (w 0x19624eec67908ca 0x277e39986a90f6a 0x27863da87b70e65 0x1ac44f1c7b10cb1) (w 0x19dc4f3c7c513cb 0x1b6e3df86da93d3 0x1ed24f5c9e70cf1 0x1f1c39749ed8d52)) (q (w 0x193c3fb472f8e2a 0x27c64d5867693df 0x19d24f9c7c30eed 0x1f0c38749f593ce) (w 0x27064e0865893ef 0x1daa22cc4590ce9 0x15ba4fcc675137a 0x184c34049fb87d2)))) (q (q (q (w 0x27fe0e8857093fb 0x158a500c363054d 0x1592501c5450bca 0x15142b04a058a8a) (w 0x272a504c5e5140f 0xa44d749cb86d6 0x26f43ba4a0b8056 0x1bde3db86f6941b)) (q (w 0x1bea507c5f90ce9 0x1e0450246fb8d5e 0xa2a4f1c9e30d62 0x171c3334a1184da) (w 0x285650587fe9427 0xc0250bc11509ed 0x1a943674a19863e 0xb944e346cf80ea))) (q (q (w 0x115e22b8458938f 0xc6c22cc5c70cd1 0x1b2c3cb87289437 0x287603a835f0e53) (w 0x19e250fc9a10ee9 0xc944da4a21869e 0x2896301898a9447 0x1a9c513c7b30cb1)) (q (w 0x28ae1a786769453 0x15da516c5bd1005 0x28a43874a2f8372 0x28c6304856e9453) (w 0xaa2519c3e50979 0xf9425d4a35839a 0x28e628c8a20946f 0x196251dc5df0ce9)))))) (q (q (q (q (q (w 0x1be43558a3d8f72 0x1be62bd85708d57 0x1a1251fc3e70add 0x12243214a4186d6) (w 0x119c3214a438c16 0x58c1ce4a4588e6 0x112c1e94a4782ae 0x28c61f88a309493)) (q (w 0x7f2525c2d90549 0xcfa526c2d903a2 0xf4a19fc34100c2 0x1d3a1a0c3b5087e) (w 0x1da43cc474f8f7e 0x293e03a85fd0d9a 0x19aa528c0b50511 0xdac1cf4a53864a))) (q (q (w 0x16f43334a5590ba 0x1a6e34e869a94af 0xe7234ec3c30aad 0x1ae40294a5986ce) (w 0x296e18688608d73 0xb1c15b8a5510c9 0xa7252ac091011e 0x1a943a94a5d84da)) (q (w 0x1d2352c7030826 0x25be0b7870392de 0x155a34fc7c10d3d 0x19a252fc5470b72) (w 0xf142ab4a618b7a 0x15922dfc5470b7e 0x14143334a638382 0x299e1a4829c94cb)))) (q (q (q (w 0x158a1e0c3c10aad 0x120c3144a698bde 0x29b6241861e94d7 0x1582537c1df0c41) (w 0x1dd42ac4a718bde 0x1cda539c7c50d62 0x10ac27b46af8d5e 0x29d62a385588e6f)) (q (w 0x1ecc35387770ab1 0x29de0e985728d4f 0x19d253cc1d30aed 0x177c2b04a7b8bc6) (w 0x29fe12b862094fb 0x19aa540c1a5135d 0x70442a4a83862e 0x1ac43d3864c950b))) (q (q (w 0x15140e185628f4f 0x16402a8516950f 0x2a2e06e80fa9513 0x16b443c4a8d90a2) (w 0xb345464a8f8bc6 0x2a46047808d055e 0x2a4e06e82db01f5 0x1e1254ac08f011a)) (q (w 0x2a663e58a978f6e 0x158a54dc7b70e31 0x2d41454a9d8382 0x2a8632c8880953f) (w 0x2341f4857f0819 0x16dc2ab4aa38126 0x1aa43e58674954b 0xc3c43046a98f0a))))) (q (q (q (q (w 0x2aa62668868954f 0x1452555c1a51339 0x2ab602a80590a4e 0xaf41688a8d10b9) (w 0x2a36047808d055e 0x29f2557c5df0d05 0x9b41434a7d87ae 0x2ace26888509563)) (q (w 0x102255ac3e90b1d 0x3ec07e84b5095a 0x2a24049808f011a 0x2ae60d28286956f) (w 0x2aee06e82e301f5 0x2a2255ec08f011a 0x13e45094abf8c9e 0x216418f8aa69583))) (q (q (w 0x14cc1cb84e905aa 0xc5c2db86410d2a 0x19ac33385df068e 0x1ac43e286750cf2) (w 0x23c03c80770f62 0x146427c80930122 0x21f45568abf110a 0x2a545594ac39582)) (q (w 0x2afc4408aad0d2a 0x2b0c55f8aa0952b 0x23c54183a09543 0x219454a8ac38122) (w 0x220455082af151a 0x3f254ac4f9157e 0xb0442c8851018a 0x23c04682af056e)))) (q (q (q (w 0xd1c18b83969543 0x214455b8868958b 0x2a9a55bc4d1099a 0x1ac43e2867906aa) (w 0xe341c886590f62 0x195c34a8aa1156e 0x21744428a890a32 0x1dc29984e9152a)) (q (w 0x16b21c6caad00f2 0x171c43e43918c36 0x2ade3e3879c954f 0x2b2630f8ac78f8a) (w 0xe34565c64f1101 0x1514531438d9512 0x177c2db864094c7 0x1ac43e286750cce))) (q (q (w 0x24c04886590f62 0x1ac4509887c8d63 0x2a2428c84f91542 0x2a5442e8aad110a) (w 0xe365448acb071a 0x1902358c1950425 0x19aa544c8790c06 0xb9c07e4a95863e)) (q (w 0x155a556c851018a 0x180c3444acb8b8e 0x7408a8736959b 0x2b4652b8878959f) (w 0x1dc2569c5bb0ccd 0x1e1c2b047718ee6 0x1b2403a4ad58f4a 0x29d62dc8a748d93))))))) (q (q (q (q (q (q (w 0x158a56bc34b0ced 0x1e943d14a85950a 0x2a84548885c95b3 0x2b6e0e785709523) (w 0x1eaa547c5df151d 0x26ae32686751356 0x2aa2542c5871509 0xc3a56ec4b707d2)) (q (w 0x1dc40a80e70156 0x2b861a3867695bf 0x145a571c38d0971 0x2b9602a80591542) (w 0x2b9e25c80dd1565 0x1a762a285c70d39 0x741f780e7097d 0x2bae2e3861e95d3))) (q (q (w 0x12e442880dd10b9 0x2bb632c84d11542 0x12e442c80cb14b9 0x21841b8865310ba) (w 0x1a3c43289d7151a 0x13e43448681068e 0x2bb43d887c70e2a 0x21f402a80590a2e)) (q (w 0x2b42576c38d1582 0x21f427c8aed0c06 0x1ce438d4ad19582 0x9b432988588e37) (w 0x1ec43e38715053a 0x16428b8aa10cb2 0x279438a405980aa 0x16602c885c8e2b)))) (q (q (q (w 0x16602c80cb15c5 0x215425f82eb15bd 0x158c2b081c107ae 0x244047839710ba) (w 0x150c266848493cb 0x1aec3aa80530246 0x1b1c36287c10f7e 0x27942fc867300ea)) (q (w 0x20c3eb85450b9e 0xd6c1ae83471026 0xd54430834f10ca 0x19ac113831710ba) (w 0x1edc3c3876f0cce 0x19643dc87b50f4a 0xe3427c887500b2 0x2b9456888851582))) (q (q (w 0xe3456e405990ba 0xe34573405980b2 0x2b543e6405980b2 0x16455f88808edf) (w 0x27963db877880b3 0x18a23afc7b70ebd 0xdc41564aa184ae 0x2b56137828695a3)) (q (w 0x1a623c9c7bf0f25 0x2b76344868106ce 0x10aa50fca1f0aad 0x26fc1434adf876a) (w 0x1b163df86c4937f 0x2b8e2a285471251 0x2aaa572c8490101 0x1a124dfc1a5137e))))) (q (q (q (q (w 0x2044c18ae78a62 0x287e50f85629307 0x2bb6137826d119d 0x239c577c4c111c9) (w 0x2bce020808095e3 0x193257ac1630971 0xd2414d47a98f52 0x2be615c8af784ea)) (q (w 0x2bee476831b11f9 0x2bf61b480d9054d 0x120c2f085bb0c3d 0x2c060b3837895ff) (w 0x1e12581c97f050d 0x74c15649f193e2 0x2c1e1a588d0960b 0x2c2613a83550601))) (q (q (w 0x158a585c1d11495 0xa92586c7b70f0a 0x15241e34b0f83a2 0x1562588c5590aba) (w 0x171c2a3862103be 0x70448a860d122e 0x1efc3a241df8bbe 0x9641ee87051627)) (q (w 0x18841d28455043a 0x15642ab85610c3e 0x160c48a85450b8e 0x21ac41981df1156) (w 0x1a3c48c85df120a 0x1942ec41df91ee 0x4c44b945d78bae 0x158a2ecc315061a)))) (q (q (q (w 0x122c31f4b158a8a 0xccc33480670b6e 0x1fe41cb8317066a 0x171c48c4b1790da) (w 0x11e40b280809633 0x2c7621183b89637 0x14bc58fc3eb096d 0x39407180810042)) (q (w 0x2c8e26888929643 0x2c9616c8a0101ba 0x24642f285c7143d 0x198c20386910776) (w 0x133c482858b0a8a 0x24741f584b708d6 0x2c8444980810042 0x1fe406e80e501c6))) (q (q (w 0x287e16c883510da 0x287a590c58b0cc5 0x74448a81cd0372 0x1e0250fc2d9054a) (w 0x1e06501861f156e 0x28045928a1f1235 0x4b40bd4a1f85b2 0xe941e34ab782aa)) (q (w 0x155c504861f0866 0x1e943bc87850f46 0x15143e587cd0f6e 0x11541ee4b258bca) (w 0x282430f8745074a 0x1e143d187bf0aae 0x1edc3d2873b0ef2 0x15143e587cd164a)))))) (q (q (q (q (q (w 0x14d450944558bca 0x17942e384550cea 0x1a443468919123a 0x1fdc419858b0cc6) (w 0x14bc040474587ea 0x7d2592c83510da 0x1a22593c24f0372 0x6645934b298a4e)) (q (w 0x1e1c2ac86210ac6 0x1f0c3d287770f46 0x2c9e2a287b30f72 0x1a241f289710c2d) (w 0x21b406d8b25096e 0x2cae347855f106a 0x2cb64bd8b250d11 0x8f40dc81df03ed))) (q (q (w 0x177c3108563049e 0x1e1c2ac8199165a 0x1f0c3d287770f46 0xb0432c87b30f72) (w 0x24642e38b2b1126 0x15141fa837f0d1e 0x287c46a87451236 0x1dde27e8a1283bf)) (q (w 0x260e342852f1305 0x77e41a886d03be 0x77c3a2861d0d25 0xa5c29d87809657) (w 0x2c9c33b86750cb2 0x76a29dc5e508aa 0x16240ff81fd0322 0x2cac48c82670f03)))) (q (q (q (w 0x287c2af88350092 0x2cae28c84b6964f 0x26242774b2d8cea 0x2626489830d061e) (w 0x7da596c3d71659 0x6e414c82870332 0xcc42b186771182 0x2c5c1cb85df062e)) (q (w 0x1e1c3d987c30e1e 0x1edc3e587b90f4a 0x287c46a86590f6a 0x2c8a387c58904ce) (w 0x1e1e3a2891b164e 0x1fdc41985c70a75 0x6d229dca1f11aa 0x7f419883330322))) (q (q (w 0x99c2c4839903fe 0x12429d8b179232 0x1d1448d83f50ff2 0x2c9e3c381df123a) (w 0x19a412783170731 0x1794597c5c70c42 0x55c19a817a9663 0x2464133870f0732)) (q (w 0x1ee43d287a31662 0x2c9c44982c10cb2 0x246c0ef891d0f0e 0x235443685450e8a) (w 0x2a41874157943e 0x12e20efc6510192 0x1a4c07d8177164a 0x3ec09a839303be))))) (q (q (q (q (w 0x1e043fc804901f2 0x287c2af8835072a 0x24720efc04901f6 0x20d4436853b1306) (w 0x77c590891b162e 0x55c1fa87f90092 0x115428c867483bf 0x24642f285c70972)) (q (w 0x20cc3468691123a 0x12ea1cac3f50fee 0x83c186445587c2 0x1c3e2f786748a77) (w 0x55c1ca8b231235 0x1e8c597415783be 0x179432c87b90f4a 0x224c50f88d50582))) (q (q (w 0x19a42db8644872b 0xcd419980670916 0x99c2c48399062e 0x260c48e83951232) (w 0x77c0ab8b211236 0x55e41a886d0ff2 0x17a403a872906c1 0x11ac04041df8bce)) (q (w 0x103425d84b701b6 0xe562c183e90092 0xfa42b78b1b096d 0x55c48a85e78b06) (w 0xfa425d886d106a 0x15ba0abc157122a 0x13f433347298bbe 0x1e0602480fa8e8b)))) (q (q (q (w 0x1cf23c3c1930369 0xbac591473d8f82 0x55c4c1c2ed1236 0x8fc11e829a82af) (w 0x2c5e3d7873e943f 0x2c6e02983c70d7a 0x964029896b0e0d 0x2c9627c84ee92d7)) (q (w 0x1c241e387690e81 0x188430f82590866 0x1a7e34f800c8867 0x2822219c3a50865) (w 0xeb42b04741965a 0xc3c18b8458964f 0x73c0408021021e 0x15bc2b883f107de))) (q (q (w 0x24642f289150b02 0x1fe43468691123a 0x2cbe2ef883510da 0x2454598c5810cc5) (w 0x1a0c48e82ed0bca 0x11240334b338bbe 0xe6432183350666 0x24642c382670c7a)) (q (w 0x1fe42ef8b2f1666 0x1d02224c2ed10da 0x1edc3e387850f8a 0x171c30f87a10f3a) (w 0x13f428c89888e83 0x199c33a831709f2 0x1e743e387c50cd2 0x21b43fc85c70c3e)))))))) (q (q (q (q (q (q (q (w 0x247448c8483106a 0x55c482868d0d22 0x160430b49898892 0x14c4297866312e2) (w 0x20d443686830d0a 0x25c630e898905da 0x160448a84830e81 0x25c448e82ed0cc6)) (q (w 0x55c48284491312 0x1d062c386628893 0xbb44c484491232 0x25c627e89128893) (w 0x19a24c4c4cd1209 0x55c4c44b2f8b76 0x9620abc4491236 0x11263348621043e))) (q (q (w 0x1b0602987690d81 0x196433b82971405 0x1f1c3c287b50f8a 0x1f163d0879d0f6e) (w 0xd74599c51f0cf1 0x934125829a966b 0xcac2838052966f 0x2ce63348667065a)) (q (w 0x142459dc32d0cd5 0x1b163628074967b 0x2cfe2e985d500cd 0x14a5a0c161061d) (w 0x1aec59c85c50b86 0x17d403a86c70f82 0x4b41cd45c3967a 0x179e2f3874c8b8b)))) (q (q (q (w 0x1c42363c7c30f19 0x1e3614387118f6e 0x1e4259cc04901f9 0x120c21947918f4a) (w 0x187c2ab86690446 0x171c4ce8a09038a 0x10ce2f28a030a8a 0x1e943bc87850f46)) (q (w 0x19dc3e587cd0f6e 0x1fdc34889190bca 0xd1c1bf81dd10d6 0xd8c46a8367123a) (w 0x1a4a5a1c91502ae 0x2d165a1815706ce 0x10325a3c42508f5 0x13441f288930092))) (q (q (w 0x262448d85890912 0xd940408b451693 0x2d0c48d883510da 0xa1450f4b4382ae) (w 0xcbc2248b1104da 0x1ebc39187070e7e 0x1aec35e87970f82 0x188410f80530d7e)) (q (w 0x171c33386690256 0x20d443685e68893 0x1aee1f887288bcf 0x120c35d8ac90ced) (w 0xd1c2e385e7120a 0x20d443683650102 0x1a4448c8b430b02 0x179e0ab8367123a))))) (q (q (q (q (w 0x196416083951125 0x19dc3e587b70f6a 0x21b41f385830e52 0x2c921cac91b106a) (w 0x183c2d646bb884a 0xe544c4473f884a 0x21b41b28081068e 0x23541b3891d106a)) (q (w 0x246c0ab8b4306c6 0x10d430f43958bce 0x1c643d186670892 0x1f343db87a50ef2) (w 0x160c39486770f96 0x21ac3fb83f507ce 0x187a224c5c703ba 0x155c50483f787ee))) (q (q (w 0x1e943bc87850f46 0x19dc3e587cd0f6e 0xd9c48e85e5068e 0x179e2e3854502ae) (w 0xbb42f38b211209 0x1e1421945e7872a 0x1f143e587b70ef2 0x77443587f70cee)) (q (w 0xd8c46a834706fe 0x55c1b3891d0bca 0x245448c85e71236 0x18f423686448867) (w 0x11e423586428bcf 0x13e427e891309de 0x29142f385b70cce 0x21b41b280810b0e)))) (q (q (q (w 0x10cc1338395106a 0x2d2448d45e782ae 0x21b41b280810bce 0x10ce2198157106a) (w 0x2cc22f3cac70ced 0x262238cc433072a 0xd1c1bf82f90892 0x20d443683650102)) (q (w 0x2474219836311aa 0x246448d815706ce 0xfc42bb44498e32 0x11264c184488e33) (w 0x15f432184690add 0x10cc22482671326 0x21b41b28081072a 0x13ba0abc157106a))) (q (q (w 0x1941a24395884a 0xe1a219c13d0a2e 0xd02224c171058a 0x10fc56f43418066) (w 0x1de60478ab68e53 0x6c20d9c0310365 0xc40da41b18062 0xf5601983d4836b)) (q (w 0xf4a1e7c033079d 0x1040eb43d38066 0x76e02081da83af 0x6da0bec08f02f9) (w 0x1040ea41b78062 0x76602081d883ab 0x2662073c03f01cd 0x23c0bd47858086)))))) (q (q (q (q (q (w 0x12e01e804a82f7 0x9a20bfc08f02fd 0x24413542698122 0x32601780c884d7) (w 0x123a063c02f018d 0x24c246448f8126 0xf4601983d0891b 0x29221f9c04307e5)) (q (w 0x8ac3c347a38066 0x121604584848f0f 0xf1a012c025008d 0xec1ee40478056) (w 0x72e01c81ca878f 0x7220e3c039038d 0xa40d441c98072 0x96604482588353))) (q (q (w 0x5ca05bc027016d 0x22412f4173810e 0x96e044825a84bf 0x34212ec08904b9) (w 0xabc52a40d1806e 0x1e9616d8afc87bb 0x2ba23dac2f11641 0x17940ef47c58032)) (q (w 0x3ae15a80ea83bf 0x14a006c6a30019 0x1af402946a38d7e 0x14e36180528d7b) (w 0x1d235fc6cb00e9 0x1b4405240758d9a 0x1b0e371818e814b 0x63a365c6e7031d)))) (q (q (q (w 0x1c2c13e418f8dca 0x1b363ad849a84fb 0x193224dc75d0935 0x1eb432646d18f56) (w 0x1b8e3b987668c9b 0x1d82052c7390149 0x1f1c36146e58f8e 0x1b9e3e1871e8d87)) (q (w 0x63a385c7c30ec5 0x1f0c3d4418f8f86 0x1b2e3db86ca8e3f 0x1bf2368c7b70da1) (w 0x1f0437446fd8f7e 0x1bfe3e086fe8dd3 0x9f239cc7c10ea1 0x1ebc35b427d8f82))) (q (q (w 0x1b4e3d786d28d6f 0x1baa36cc7af0db1 0x1ebc00646eb8f5e 0x1b363d786cc801b) (w 0x1afa351c7970d45 0x1da403a46bf8f2e 0x14e396805280eb 0x8201fc03f0041)) (q (w 0xf4010407d80fa 0x1060208020807b 0x82021c0430041 0x2054010407b80f6) (w 0x1d4641c80208e5b 0x823adc8290041 0x20f4010475d903a 0x1d8e40c80208ec3))))) (q (q (q (q (w 0x823b3c8210041 0x210401047699062 0x1e5e42680208ee7 0x823d4c8490041) (w 0x20b401047ab904a 0x1ebe41a80208f5b 0x202010c8450041 0x5c0404015802a)) (q (w 0x6600c8080802f 0x92040c7d50101 0x12a012c085006a 0xc43c3404b805a) (w 0xf6016803c8f0f 0x202396c7db0e59 0x1ff43a840818fb6 0x1d6e3f6875a8ea3))) (q (q (w 0x1d823aec7e30eb9 0x1f7c3b147619002 0x1d9e3f387668ec7 0x1dca3b4c7f50ed1) (w 0x20443cb4773900a 0x1ea640687a88f2f 0x1eb23d5c7e90f55 0x1fe43d747ad8fe2)) (q (w 0x8640480208f5f 0xe123dbc1a31339 0x8bc2da472f8e5e 0x109c1dc422f8b5a) (w 0x143c11780668f7f 0x6944d247c189ce 0x16b411785dc8f87 0x10c02085768f8f)))) (q (q (q (w 0x1f8e03181168fab 0x12ca22cc31f08b1 0x1d423fac02f0066 0x8a42d747fd89fa) (w 0x20661358233102b 0x1f0240ec0e3054d 0x243a1c6c38d0a1a 0x22423e0c89d099e)) (q (w 0x1f063e084cd09a2 0x22dc4978a6311c1 0x20961aa86789043 0x20a62e385bd1261) (w 0x1dcc416c5470aad 0x238c51088ce9063 0x20e62de8556906b 0x20b449a483d95c6))) (q (q (w 0x21160b081169083 0x2104424c5bd1269 0x19e44128b069083 0xd2c1aa88d0909b) (w 0x20d642688349307 0x29a2426c4fd1241 0xfc25d49938a9a 0x15ec2b749998086)) (q (w 0x16d41178210934b 0x2cfc2d64a0988e2 0x83c59f85ae948b 0xb4c02281ea9493) (w 0x298e26688a894ab 0x221a534c5bd11b5 0x222a55bc2c1057e 0x2ade55b88a305a6))))))) (q (q (q (q (q (q (w 0x11fe240847f0e05 0x1032240c20f0bb1 0x62563c46b08ea 0x2492564c52f0a62) (w 0x9d414d4adf89fa 0x228415b88a295d3 0xafc16588b895fb 0x2c1e32c8afd95fa)) (q (w 0x2c9645382cb1179 0x2c9416782c71141 0x2cc62a2871e964b 0x5ce0b986a30dc1) (w 0x2094370c71f0f91 0x1b6636c86c89687 0x6400a80170ea1 0x274272487190e2))) (q (q (w 0x2d1636986bc89cb 0x1962370c2750dc1 0xd5c3814b498596 0x11a42464b4b86b2) (w 0x15342f789aa969b 0x2d3e1aa829c9357 0x40c05b86d30db9 0xe1c08e80990286)) (q (w 0x47614483010892 0x1ae20a1c2510e05 0x2d4620a82518e9e 0xa1a5a9c1c11325) (w 0xa9a18ec31d0342 0x2d5e16d8b5581ba 0x27ec23c81650a65 0x27d25acc9530e9a)))) (q (q (q (w 0x6f44a74b5b8bde 0x125c38f494f837e 0x2d7e06e84b896bb 0x2d8623a87a50a65) (w 0x1c0a5b1c25d03d5 0x187a5b2c8731076 0x1d325b3c4830bc6 0x2c9432c4b6981ba)) (q (w 0x253421c896c96d7 0xb3c4f544398ab6 0x12640064b6d8696 0x2dc606584b896df) (w 0x125434d4b738a32 0x12842ad4b758926 0xc72250c28b0c8e 0x130c489431d84de))) (q (q (w 0x2de6261893a96ef 0x15ec5bdc6010add 0x11c43944b7d87d2 0xd2c18c811c96ff) (w 0x1b9c3e5871104de 0x4763e886af0f92 0x27cc5c0c1a50ab9 0x28a456a4b838f66)) (q (w 0x17ec21c4a29834a 0x10e60d285451556 0x2e1600c80150081 0x16ba5c3cb5f0f81) (w 0x94c23f4b898416 0x2142129c6210c3e 0x237a23fc85d157a 0x1b640684abd96be))))) (q (q (q (q (w 0x1c0a36cc29d166e 0x92c0f14b8b848e 0x72c0f14b8d8482 0x2e462a38932971f) (w 0x2e4e042808903d5 0x2e160e983f11709 0x2e56481834911c1 0x14942b5801703ad)) (q (w 0x37425c84bb0552 0x15ae17786630f4a 0x1f2414e8b730cf1 0x6541084b738e2e) (w 0x124c24a869e972f 0x1a7e2a586a0892b 0x27ea350c3e90aed 0x13144444b998af6))) (q (q (w 0x231c2f188c89737 0x2e7e2a388c6973b 0x1f0a5d0c5051529 0x166c1024ba38e22) (w 0x2e961658a288b37 0xc7410d89ad0e19 0xbfc5d18720935b 0x91e137831f048e)) (q (w 0x19e45d3cba30f95 0x1c4c4ea81e29753 0x68418e82210396 0x1afc351800b141e) (w 0x1b7436f86f10d9a 0xd541ac80a30206 0x2c24d41a186ae 0x1c0410286cd800e)))) (q (q (q (w 0xc0c10d86c10d46 0x14d433a85c30342 0x2cf41ab835904de 0x2a54283831f0cd2) (w 0x25b20d0c7cb0e42 0x1b7c08146dd8ba2 0xc7414486a30132 0x6945c7431d84de)) (q (w 0x17ac081825d000e 0x1c1c4a686df141e 0x17444b686a30dde 0xc7c18e871313aa) (w 0xd2c1ab835506b2 0x274c3e147138cea 0x1b043808205031a 0x170c38983030436))) (q (q (w 0x9bc0d085350cea 0x2cf41ab835909aa 0x2a54283831f0cd2 0x202a0d0c7cb0e42) (w 0x28a442347139452 0x68618f87130342 0x21fa389c02516c5 0x6824e9c31f1452)) (q (w 0x150a0d0c9d31746 0x37407c49d388ae 0x2e3e327883296c7 0x2eae46a8b5f1125) (w 0xc7c3348b3d0db9 0x198a36eca950a0e 0x245448c8bad8af2 0x25325d7ca0f0bd6)))))) (q (q (q (q (q (w 0x1b761ab83590dba 0x235447b82dd175d 0x16662cc8204975f 0x19d436e864f175d) (w 0x27bc1aa834b171e 0x2e8c3e58a950a6a 0x193c43546dd8342 0x1b760d086dd13df)) (q (w 0x2d525d1c51916bd 0xd5446f889d068e 0x2ec62f7892c975f 0x237a5d9c007016d) (w 0xabc5d74bb596aa 0x2e8436e82c90596 0x23dc2b58892975f 0xd544368bb791aa))) (q (q (w 0x193c36e82c90696 0x221a36ecba1175e 0xd1c26888a716ae 0x2ebe1aa88a30696) (w 0x2ebc5dcc64f1169 0x1b765d086dd1156 0x2eee18f8ba51235 0x26b25a2cb45016d)) (q (w 0xc7418049ad84de 0x1f2c3e487110dce 0x25b44a682470cee 0x2a543348507135a) (w 0x147428f826f063e 0x2e9c33c8b3d048f 0x20cc43587f709aa 0x1fdc26a8246935b)))) (q (q (q (w 0xc725d3c83310d6 0x2a5418081490a0e 0x1c4454d86e7053a 0x2e9c33c87cb0f92) (w 0x1fdc26a826f063e 0xb245db414990d6 0x2eec4d682b30586 0x14d454a431d90da)) (q (w 0x22725d3cba9135b 0x193c5d1c8df1746 0x2ede00b87a89753 0x6941468099016d) (w 0x202c43f86bd0da6 0x141c10d864f1777 0xc7c54a8b3d0cd2 0x1b9c18082ff04de))) (q (q (w 0x19e43e587c90e22 0xacc16582c91752 0x9bc18f831d174e 0x19dc1128b8a863b) (w 0x1b9c4de8ad505fe 0x9bc3d987b113ee 0x298403882049717 0x1a8c38086df0206)) (q (w 0x61404c85070d82 0x2a5418082ff042e 0x1c443738ad50512 0x26b433c87cb0f92) (w 0x214c137831f167a 0x5c3ae49ad8fc2 0x149400c80151753 0xb344438b5f0a52))))) (q (q (q (q (w 0x2ee45dec85515fa 0x1b7418e88ab135a 0x28a218ecba109aa 0x193c48e46dd863e) (w 0x28a6327893a935b 0xc7448e88b70dba 0xb2c5144bb99742 0xc7445b891d1772)) (q (w 0x13f454a431d9742 0x2ee65d089131453 0x193c51486dd1249 0x22b25dfc31d1772) (w 0xc745df8bc19452 0x2f0e56f8a94977f 0x2ee24b8c50512e1 0x28a44928bc58c9e))) (q (q (w 0x2f045df831d0596 0x1614464431d863a 0x130445f86631426 0x275c45e888905de) (w 0x5c3b34bbf8a0a 0x2f1e42c80150032 0x130c46584c5177d 0x2f2621e848c977f)) (q (w 0x19625e5c4c1117d 0x23144b2c1c112ca 0xd5426688bf12a6 0x2d7c45c8afd04ea) (w 0x2f3644488a10a32 0x19e445c834716ad 0x275c45e8bcd104a 0x19a25e6c8891196)))) (q (q (q (w 0x2f461908bcf8ba2 0xd1c1a58b571179 0x14d441286791172 0x2c1a5e6c889179a) (w 0x13445e64bd396be 0x2f3618e88cb119a 0x134457e8b5f1111 0x2f1a5eac5190cb2)) (q (w 0x2d545af83690a4a 0x196445e82af15fa 0x232c5ea88a116da 0x2f56268888896db) (w 0x2f343e589ed16da 0x2db618e88cd1196 0x1eda5a7c275169d 0x193c5b647b78ba2))) (q (q (w 0x2db618e8bbf1182 0x2f361ac83571299 0xbfa5ebc64f1181 0x2f6619086690436) (w 0x134445e8b571111 0xd1c41288b91196 0x230c28d86790696 0xda423a8bc697b7)) (q (w 0x2d545af80dd0976 0x13441578afd1112 0x275c45e8bdd8cb2 0x232c5ed87cb13da) (w 0x2db432788c309fa 0xc744668bbf1182 0x130c5af889c863b 0x2efe26188aa96db))))))))) (q (q (q (q (q (q (q (q (w 0x25b25edc4c311a9 0x130c4924bdf8876 0x147428f843897c3 0x4bc05480c697c7) (w 0x2f965af8896818f 0xe45f3c1a503cd 0x58427a4be9806a 0x1c5638a829c97d7)) (q (w 0xd2c18cc3190891 0x12740d08ba68893 0x19a42838b8a8343 0x196459e831f152a) (w 0x2ebc33c89dd0a3e 0x1b7440d87e110a6 0xb2c5de46dd93ce 0x1b7636e82cb1782))) (q (q (w 0x68645a81a11785 0x6845c5cba11235 0x2e9e1a38bb48343 0x2e8c44e82af0cf2) (w 0x22d40d082b30592 0xabc5d34baf8dba 0x68415982c9113a 0xc025d3c6dd116a)) (q (w 0x141c5d38bd91776 0x1c443738a95167a 0x9bc5d787cb0f92 0x684164849d063e) (w 0x1b745c586dd116a 0x1b765f584ee8343 0x2e2e1d983ff079d 0x123a5d3c64f0341)))) (q (q (q (w 0xd2c33c4baf88d2 0x2eee2a286d0976b 0xf1a5dec4c511ed 0x15fc4fd47478e8e) (w 0xf6c3b78a0e9783 0x141458c43db8bf2 0xc7c54a86690edf 0x2f66262886a9787)) (q (w 0x29425f5c6911785 0x2e8447b4bed8592 0x2fae1a58beb17df 0x28a43fb8833048d) (w 0x91e1648bd9167a 0x23dc123811d0cf1 0x91e5d082c91452 0x5245ecc5191755))) (q (q (w 0xb0c08e8b3d0cf2 0x91c51488f71226 0x2fac5e186911742 0x4760d0831d174e) (w 0x4745d38ba11155 0x5260c68598823b 0x24420c6c545125d 0x130c48e41a1899a)) (q (w 0x166618f8ba4848f 0x24ec54a85051359 0x2e9e08e88b70b32 0x2f0e1da843f079d) (w 0xd1c1aa8b571171 0x2fc6112866897d7 0x2fae4658beb17a9 0x27b45eecbdd1195))))) (q (q (q (q (w 0x2fce5f586790f96 0x12e41f280e5178d 0x254c4624bf5896e 0x22e457e8ae90382) (w 0x2f743d8896317ea 0x22fa5eec8cb1142 0x14645ee8bf5899a 0x232c34a8beb17e6)) (q (w 0x2f765d388cd063a 0x23045f5c5051425 0x29bc4ce4bf38c9e 0x19a2537ca030b8e) (w 0xc861908bf78b9a 0x23225fccb170d79 0x2fee5d38bdd17e6 0x14245fec3230cd5))) (q (q (w 0x141c2e5866697ff 0x1b141908bff0d72 0x2f5e2828bd69803 0x14fc1c34c0393ae) (w 0x1a4460188bc980b 0xc745d38bdd17f6 0xb2c1618900863b 0x2f7626388f6974f)) (q (w 0x7ac0f3823d04b9 0x2e4e0d28b9297f7 0xd5c601c5ed0ced 0x22c044862686af) (w 0x297c5068a7a980f 0x29ec2f289289813 0x69453a4c0b8cea 0x2942606c9e514eb)))) (q (q (q (w 0x140c5a54a51858a 0x85c1024c0f8a02 0x25fc1444217830a 0x3046132864092ff) (w 0x19d2609c49109bd 0x18042b84c158a42 0x5c00c803e982f 0x306e024840a9833)) (q (w 0x307623081531299 0x307260fc15d01cd 0xf5c5954c2192da 0x2b641fb85569657) (w 0x19d43e587cd13ca 0x17942a285c71656 0x9644aa81a887ef 0x25b436087070dda))) (q (q (w 0x60c21b823d0256 0x19a460386210446 0x282c5018a6f0cce 0x2a5c56c899d0aae) (w 0x171c3e587cd13ca 0xf1a376c5e50a8a 0x14dc3334a03874a 0x1bb433a85c70c3e)) (q (w 0xec6104a6f8bca 0x1cf425180469843 0x199c1d28747086e 0x29bc3d089e50aae) (w 0x15142e383f708c2 0xfde2f286ed0cea 0x2a5c3d085370c3d 0x19d41fb85611426)))))) (q (q (q (q (q (w 0x171c2a285e50dda 0x152c138871e87ef 0x1d1e1958bce8ddb 0x13dc09e844100cd) (w 0x10c45a84a6f89e2 0x138c1d885970a42 0xec6385871f09be 0xc322cbc42f008d)) (q (w 0x19241434b5186e2 0x27943888559179f 0x30964f9879e9847 0xc9416181a51845) (w 0x90c0c482029847 0xa6c0a781de8313 0x26844b18563053e 0x26fc0e08775064a))) (q (q (w 0x53e13685451556 0x77e187822d0629 0x5f2121c10d09e9 0x13143fc49a182b6) (w 0x30a623884f4984f 0x259a615c5c70041 0x1a121dfc3c5077e 0x103a1e2c3670d1a)) (q (w 0xb402f840b175e 0x15fc40049678066 0xbc0168b629003 0x14c42978080975f) (w 0x15242a5869a985b 0x30c626887a8985f 0x1d8a619c26703fd 0x1a9c32c4c358996)))) (q (q (q (w 0x30ca61bc1a50d4f 0xa6a619c02d0062 0x30845034c39869e 0x19dc33a876106b6) (w 0x8c00785df0c02 0x30863ec80130022 0x30ee1ad8b370ced 0x30f62f5851d0ce9)) (q (w 0x1ff2599c3591665 0x4400784f909de 0x11e45098c3f8026 0x3c305802108e6) (w 0x310604080130022 0x1ea2621c4c30ff1 0x1a345734c458986 0x16ac18a4c4786da))) (q (q (w 0x10ac61f8ad29893 0x2016009805f100a 0x13e428287f50f5d 0x4c008800f0feb) (w 0x44c62484f6987f 0x3c61f8a950eb6 0x284a624c0130022 0x844028c490ffa)) (q (w 0x1fc29886850d1e 0x440078c4106da 0x1c8c19748058026 0x194c62147238d46) (w 0x311c3d48c498fce 0x20140098011001e 0x13c43fe48059882 0x24f40108a1309f2))))) (q (q (q (q (w 0x1a041b3836d0d1e 0x17402d805f0d12 0x4400780130fb6 0x2a0c18747db900a) (w 0x20161d384128ffb 0x30b43ed493d88be 0x194c62187a88fb7 0x4c008800f0ca2)) (q (w 0x443fa8a94985b 0x30b43b3800f0026 0x1fb40098011001e 0x129425987ae8fdb) (w 0x4c008800f09f2 0x30ca252c033005e 0x3fc18747f585d6 0x146c33c84df068e))) (q (q (w 0x3c5098020985b 0x1fd2619c0130022 0x13443b487df0b12 0x4c008800f099a) (w 0xcac5fb47f59866 0x33405880a497ef 0x1c7c37685490d36 0x29613687d30046)) (q (w 0xa2a066cc3f0fe9 0x19643d989f7094a 0x129615b81a504da 0x16b418784eb0965) (w 0xec414e8751068e 0x1ebc05b809b012e 0x258c019802f0986 0x30842db83170516)))) (q (q (q (w 0x4400785bd0ee6 0x25f450988090026 0x1b4c3d889bd0f72 0x1f6433385cf0d7a) (w 0x9b44fb8287065a 0x19643d987470046 0x2640804097856e 0x1b6c25280970763)) (q (w 0xa1c196828b05f2 0x9b432c87b313ee 0x199a04bc2b7034a 0x173c5c084a5886e) (w 0xa740a886788feb 0x287c12e415186ba 0x171c1d4804714aa 0x2943238c370ab6))) (q (q (w 0x25c05a80b10202 0x1c1c36d8b1702a2 0x1fd44b686b90d7a 0x1d1c1458287065a) (w 0x27dc4ea89bd12c6 0x1ee43d887bd13e6 0x1f6401186590f66 0xadc13682f906fe)) (q (w 0x17d43624097834a 0x202627c866a814b 0x25c3ae4a1f862e 0x4c008800f019a) (w 0x1fb43f487db1022 0x3360ea8576812f 0x194c1738c350ff1 0x25c3f383310526))))))) (q (q (q (q (q (q (w 0x4c008800f0062 0x198a018c7ed005e 0x200204bc6910b0a 0x25c010896707ee) (w 0xbbc0098011001e 0x1fb426287628fdb 0x3c00884c10ed2 0x20343ed88110026)) (q (w 0x193c3d747638062 0x4c018880d0ec6 0x309a018c011001e 0x141452947638c9e) (w 0x3c3b18c308fb7 0x84a3b1c0130022 0xc4a040c0810c22 0xc941c247ed8426))) (q (q (w 0x9040a38702870b 0x2774112843b024a 0xe141c386790cee 0x1f2c4aa8a53050e) (w 0x1c5c54d89f70e66 0xc943ec87d30046 0xc3404086888047 0x3c1a383490eb6)) (q (w 0x1fa402e80130022 0x1fe2040c0310fe2 0xc43f8864f0fb6 0xd2438a87a88693) (w 0x4400780f50196 0xac4017802d0026 0x1d8c3ef87e904da 0xd1404080310fe2)))) (q (q (q (w 0x16c0be827f00ba 0x11842b0405d8062 0x17c28a84b28103 0xce02d8033005e) (w 0xcc3fc84fb14a5 0x4429387510fe2 0xc402e800f0026 0x32c011829c8067)) (q (w 0xac4017802d01ea 0x5f43b187df04da 0xcc408834f00b6 0x8e01887f10fd2) (w 0xb407a89a10971 0x36c016c05b005e 0xc43b187df0046 0xbe30186988047))) (q (q (w 0x3122018c4830c4d 0x194440640338046 0x8e01187e70066 0x2802019c4ff0cd5) (w 0x17616d805b81ba 0x17e344862d0d09 0x19e21a4c2a3097d 0x1a220a3c145028e)) (q (w 0x16b228ac6110a56 0x8a38ac4ef08f2 0xd4c3814751975e 0xef42a4855a8ec7) (w 0x1f662f786768fa7 0xe6c1cb86390d25 0x1fa61fb80208fcf 0x12fa3f8c0e50559))))) (q (q (q (q (w 0x14a425c47f987e6 0x20362be89fe9003 0x20462e883270cd1 0xb24b3c60d0d05) (w 0x1f7c3a880dd05b6 0x3c32787a909a2 0x1ebc01180130022 0xb60098011001e)) (q (w 0x13143ef82e30ea1 0xb4622802d0046 0x3e0098011001e 0xa2a008c2d90555) (w 0x1d6a009c19f04e2 0x9b413787ab15a2 0x8e0078041007e 0xb616c8363161d))) (q (q (w 0x1d460df8b8d0ac5 0x1eba3efc3250cdd 0x1f543b049a18986 0x19624ffc5df0bca) (w 0x2b4615b826d1606 0x2c6a4ffc00f13fd 0x2cf41d485070a0a 0x53a581c71f0cce)) (q (w 0x3c4b9414f8566 0x19e007806692e7 0x1762587c00f167d 0x3c3ea45d9801e) (w 0x10e00780428fab 0x1024ccc00f1331 0x3c03e4041801e 0xfe007803e80fb)))) (q (q (q (w 0xe3203dc00f00f5 0x3c522438d801e 0x12060078480948b 0x2e12524c00f1491) (w 0x3c60c4b3f801e 0x3e0078a6e970b 0xa6a537c5e1118d 0x13c25d7c26d0562)) (q (w 0x177c5174c199852 0x19644c08a5e945f 0xac014855c94bf 0x51c120894c9843) (w 0x19aa613c67713ba 0x643d54c298a6a 0x30c642e8017002a 0xf02619c36d0d09))) (q (q (w 0x125c5b743c18b9e 0x113c09e806696df 0x14a408884f0986b 0x31062a9871e987f) (w 0x19ac2e583230d71 0x8fc6014c438cce 0xcdc19c80669807 0x311610785b28673)) (q (w 0x23b2623c1d70551 0x2d4e46788f316a6 0x18f2624c5b90b39 0x19241454c4b84ce) (w 0xb5c07d4c4d8ab6 0x7f2627c08f011a 0x70442a82ed0b0e 0x3146048808d0372)))))) (q (q (q (q (q (w 0xd0e1cf83670685 0x2966048808f14b1 0x2a22629c60310f1 0x24c04885b70b7a) (w 0x2a164f88a849513 0xf0c30f8c250aad 0x14145694c258906 0x315e08a84f498ab)) (q (w 0x199a3abc7570909 0x16f42ac4c598b9e 0x317608a831298b7 0x13ba62fc9810ab5) (w 0xc6c3344c61884e 0xd442fd867698c7 0x319e1ad867698cb 0x16dc2d64c698bda))) (q (q (w 0x31b615e82a098d7 0x3f407d80a70191 0x31be047808d00aa 0xca4638c50b0cd5) (w 0x140c280896c98e7 0xa24062885898eb 0x4941c34c77815e 0x31ee262886c98f3)) (q (w 0x19446374c7d8c9e 0x193c63e885105e2 0x21d42c189fa98fb 0x220263fc5df0bca) (w 0x31fc5544c818986 0x1ec44de834f0cee 0x2aa644082bd0cb2 0x2aa2515ca2b10b9)))) (q (q (q (w 0x27a2554c85d18fa 0x21424f4c34f057a 0x7f40cc82f1153e 0x9b45d781b903f2) (w 0x1c44048808d0562 0x193c4364c7d9536 0x216263ecc7d18ff 0x1f2c63e8c838ca2)) (q (w 0x21f42c3885d069e 0x21741a786771552 0xaf44f38a2a98fb 0x279e42e8c7d1102) (w 0x15f4515c6950c85 0xdfc33880930122 0x24c0488a2a98fb 0x32161db83f29457))) (q (q (w 0x842643c51b1441 0x1cb602b872d022a 0x1cb400d820f022d 0x13c2396c07700aa) (w 0xca435c4a399472 0x28843628c29064e 0x162443483c1166a 0x15142fc85fb1456)) (q (w 0x20c3eb8c7d10ea 0x195c1bf86711026 0x1ec44de87b313e6 0x279c2ef82bd0cb2) (w 0x28ae42e8aa910fa 0x7fc0fe81910369 0x16dc4aa8c8298fb 0x22042c3863f1907))))) (q (q (q (q (w 0x21f44f385df1456 0x279e04980911552 0x1f2c2a281c11619 0x177c300867710ea) (w 0xc9c0a183889457 0x277409585070a72 0x199c3348b351442 0x1ec43de89bd0d5e)) (q (w 0x16dc64188810cb2 0xd3c40980830fae 0x21744f388550572 0x190432886948287) (w 0x19c404980911456 0x21640a1834f06fe 0x21744f3885512aa 0x179e2f38a7e90b3))) (q (q (w 0x199c55085410711 0x1f343e88ad90d5e 0x109c3968a3904ae 0x179c2ef8a8f0b5e) (w 0xd3c42c887d00b2 0x50c4f388550572 0x1e442e874510e2 0x178c2f3425780ee)) (q (w 0x21d42bc86948a83 0x177c2f7863f0c82 0x179e33880930122 0xc5c18d820114b5) (w 0x1f2436386690b3e 0x150443e85e70cee 0xdec12b88790a8e 0xd3c338807706fe)))) (q (q (q (w 0x50c4f3885510ba 0x15e4542887484af 0x214406786c88bcf 0x32c1ec80fb001a) (w 0xa842b2827704f2 0x1f5c54d8a971872 0x204c047808d0106 0x321425b4083869e)) (q (w 0x2884438851909de 0x17ec04187cb190e 0x15140e085e70bf2 0x19842c2887510d2) (w 0x190434a8abf0af2 0x21f443c8a2b0c7e 0x50c12b85c70b7a 0x24c048807700f2))) (q (q (w 0xae41a7837f0ce2 0x20e42e89e710aa 0x15140e089f10ac5 0xb3c32c40cf869e) (w 0x95e27e8a568287 0x11fa2f3ca8d0cb1 0xa54327886d098a 0x19861a9867888ff)) (q (w 0x87c12d472d8a3e 0x694192828e8faf 0x2bc16f8bc710aa 0x1e407a80fb189e) (w 0x27dc047808d00ee 0x179e06e85e70f66 0x22042688851151a 0x20e041847f0106)))))))) (q (q (q (q (q (q (q (w 0x1a4432085b714c9 0x2442ef85e510fa 0x11fe04188650126 0x314454f89a31629) (w 0x2154428826d034a 0xbb41778bc710ba 0x2b0c15782e905ba 0xfdc282887d0d22)) (q (w 0x20c432807700f2 0x2a8c434447f88fe 0x31fc23f88750982 0x2ab2409cc8108ff) (w 0x21b4047808d09a2 0x220404188651026 0x2a44436481388fe 0x216644084c30cb2))) (q (q (w 0x1dc4098bc708fe 0x2b1414e49a380f2 0x3ec07e80cb18ee 0x3f6048808f011a) (w 0x21d443e8b7d10f1 0x15744d785c70b7a 0xa2c05784b30776 0x3f41758855034a)) (q (w 0x2a4c548885d04da 0x133402c886d10d2 0x2194047808d0986 0x2f1c23f88810106) (w 0x27cc03c80771026 0x1ec44b187b313ee 0x92458a40839346 0x2aca046c5fb0cee)))) (q (q (q (w 0x20e23f88810106 0x156207ec6070df1 0xa7a23fc54b0306 0x7c1e946f984da) (w 0x218418b8a589027 0x193c268888090eb 0xd9c341487998f6 0x279e301868f1347)) (q (w 0xe1c1c5823f04b5 0x53e2e3814e84b7 0x22142e38a8910f9 0x7341524a2b8106) (w 0x1f0c43a86689473 0x27dc5158083110a 0x1541a183a090eb 0x156048808f00ae))) (q (q (w 0xbac42a8875144d 0xf7443c885100aa 0x221403c8077178e 0x1dec51e40558106) (w 0x1544aa886480af 0x28ac03b8079178e 0x130c329886c80ab 0x15644080550687)) (q (w 0x16dc2de8c530c7d 0x20c44280930122 0xd0c4aa8bc68127 0x2194440807700f2) (w 0x20c44280550d1e 0x83c2d740938126 0x2b442f3885c87bb 0x21a42c48855034a))))) (q (q (q (q (w 0xb1c43c8851099a 0x21f434788651102 0xc94041888500aa 0x221402a868f10ca) (w 0x2f1c43e80930106 0x22041a1807700f2 0xd0e1a188808127 0x21842f3c31f0cd1)) (q (w 0xd0c5e380930b8e 0x2f1a430c07900ee 0x1e403b834310b2 0xe5c18b866890b3) (w 0x244047886106ce 0x1a642e38083110a 0x23e02a80930c3a 0xeec05784b310d9))) (q (q (w 0x284c5c0828b0a0a 0x1ecc02c89f313ee 0x21740d2826d10b2 0xabc17582db10aa) (w 0x1a641a18bc7011e 0x1e4049861d0b8e 0x15443c885100ee 0x22143458aa680ab)) (q (w 0x16651580550106 0x2192041c65100a9 0x31bc28282ef0fbe 0x16443c885110da) (w 0x1e403b8083178e 0x15602a864f00aa 0xaa202cc51d141d 0x25ba03bc0dd05ae)))) (q (q (q (w 0xac4558407982da 0x2ba2047c3250107 0x154579409186aa 0x6400b87d48127) (w 0x28fc1a1c055002a 0x5400c87ac8fab 0x2462428c055002e 0x643b0485588b2)) (q (w 0x216602a8017002a 0x21762058469081d 0x3212430c0ab183d 0x86c0a4486588de) (w 0x86e1d385968293 0x30721d3c60d0aed 0x153453845978076 0x21b623c8a0890d3))) (q (q (w 0x2d9243ac5471891 0xb2c61b48798ffe 0x220601c894e90fb 0x472442c4c516d9) (w 0x19c418e411d8ce2 0x14440318512929f 0x15409780668a23 0x20f62ca883c8a27)) (q (w 0x253a08ec27f0239 0xfc156494f83ba 0x5c00a8c310082 0x25be02a85311592) (w 0x7f2504c0e50971 0x1240ff4a2b8092 0x1a2423b84b6947b 0x544cc4a3f8a5e)))))) (q (q (q (q (q (w 0x1541ba80170032 0x296e0b1878494b3 0x29c62db85ad1051 0x102c206844507a5) (w 0x2a261f284b6950b 0x18443404a8d8a5e 0x5940494a8f8a5e 0x182c29786809523)) (q (w 0x1f1c22685ac9547 0x11d42358471080e 0x2aa609c8344954f 0x12407c4aad841a) (w 0x2ac60be817f026a 0x145a559c0db0971 0x13dc27781330896 0x10f42474abf8682))) (q (q (w 0x111c28b4ac388ce 0x2b0c27b84ef0266 0x11dc00c8998958b 0x1544148a71188a) (w 0x284c532891894e3 0x45c2278a710c9e 0x2ac09984f90a2e 0x193c27b84ef02ba)) (q (w 0x1545c24a718972 0x232453788c495e7 0x2c36262889a94df 0x155a5b2c4c5112d) (w 0x545794b6d8a8a 0x2e1602a84b915e7 0x2bca60ecb651229 0x2ef44474af380aa)))) (q (q (q (w 0x232452988fe977b 0x2bca60fc6670b8e 0x307a61bc68902c6 0x193c4b886510d1a) (w 0x1a1452d8680983f 0x2ac08b4c4980aa 0x31462e388ee989f 0x171c4644c53952a)) (q (w 0x13e418a866718a6 0x57430b84f10b56 0x11bc328867d15e6 0x12e46248c1f14e2) (w 0x18428b4c53896e 0x11bc6298c3698df 0x12e46248c1f14e2 0x4cc08b4a71896e))) (q (q (w 0xdda60fc4f709de 0x6944524c3782c6 0x233c413814e98a7 0x23bc45288eb10be) (w 0x299e1588a6698ef 0x29c263dc52714e1 0x11042154a7192a6 0x22ec13a88b898ff)) (q (w 0x20e62a388389903 0x1374126845f149d 0x26f437286790cea 0x32162f780ce9907) (w 0x230a644c30f1175 0x230427c84ff09de 0x24a645c6510c9e 0x59c2b8856f08ea))))) (q (q (q (q (w 0x2fce3288bf2991b 0x2304647c50514ad 0x263a648c6510c9e 0x14c45e34c938822) (w 0x2f5e3288bd6992b 0x193c4608b991795 0x32662648888992f 0x326e25b83d710d1)) (q (w 0x327607081110159 0x326264fc1cf03f5 0x13e452b4c9981b6 0x328e100859e9943) (w 0x1a0c32d8aa71929 0x2a9e3288c91118e 0x59c328852f178d 0x23045e58aa7192b))) (q (q (w 0x2f1a553c6510c9e 0x324446385ad08e2 0x1a0a5e5c1670ca2 0x2a9e553868b192a) (w 0x199a64ac0a10201 0xc5c6444ca597ae 0x322645e866b13ae 0x23245e58bd70d22)) (q (w 0x11c45e381610b8e 0x231c65285b70b5a 0x1ff2653c6511922 0x2f1c0b08bcb17ae) (w 0x32942db85ad08e2 0x2f2e3288c91118e 0x161c62589d71179 0x2f5c5e588bb063a)))) (q (q (q (w 0x171c46485b7154e 0x2a9e6538651194a 0xa9a5e5c22904d1 0x2322652c16502ce) (w 0x329e46288cd07ee 0x5840b38bd71911 0x19445538479178e 0x32a618e88ba9913)) (q (w 0xc5c1ce830f04ce 0x2f5c30186910cd6 0x2f1c0b0815b02ce 0x2a9c23c8c91118e) (w 0x2322553cc890ca2 0x19445eb8aa71426 0x199c4328c8a954f 0x2f1a5ebcaa7096e))) (q (q (w 0x21942d686051932 0x2fcc46484b9096e 0x230464888c7154e 0x322632888bf0c9e) (w 0x2f22645c7c912b1 0x16dc644446788ce 0x1c7c5b94bc997ae 0x22ec5ba835504ea)) (q (w 0x22e44cc830f0302 0x3840b186b9001e 0x2f1c08d810901ca 0x122c114842900ce) (w 0xabc32e863b0c7a 0x1f9432788c1103e 0x2894466854510ae 0x12e45f988c90b0a))))))) (q (q (q (q (q (q (w 0x2a9c25b83e107ca 0x16dc2d785d10b9e 0x1543288c91118e 0xaec04b88bc8cbb) (w 0x1f2c54d829d055e 0x22ec1aa827512b2 0x58c44488b9062a 0x2f1c06d80e502ba)) (q (w 0x289446685df0b56 0x32444638bf31192 0xf9425c80cb0ca2 0x22ea5ebcaa7096e) (w 0x3844cc820f13ae 0x2a9c25c8c91118e 0x19444608505117a 0x197404b8bc70c9e))) (q (q (w 0x32444638bd70b5e 0xf943288bf31192 0x16dc55384b707c2 0x22ec37089588cbb) (w 0x2664461820f0922 0x57407088b909ee 0x16cc2ef8bc701ca 0x23042db865d0b5a)) (q (w 0x289446685450c9e 0x32444638bf31192 0xf841f284b90ca2 0x230a32ecaa7096e) (w 0x199c27c84ff09e2 0xf9432e8bc702ba 0x23045e484b9096e 0x194455388c50c9e)))) (q (q (q (w 0x19743008c968cbb 0x2fcc4648c91118e 0x58c056465d8ca2 0x2a9e070807a8dc3) (w 0x230a5e4c60b0d01 0x1aee3a286670d76 0x138c26e814d0761 0x36c1f28bc68763)) (q (w 0x12e444484b7117e 0x197446584d1099a 0x2f5c0b38bc697af 0x2f5e5eb852f17e7) (w 0x2312644c2c11171 0x16245154c9187ee 0x325e2f788c69457 0x222451bc0dd146d))) (q (q (w 0x19744658bf309a2 0x326632e88cb17ea 0x32ae32e84cd1195 0x16242c18c911191) (w 0x1241f284b7158e 0x326457e8cab117e 0x13444448bd7119a 0x196432e88cb17e6)) (q (w 0x1c0a648c65d1196 0x4341894c998a3e 0x32b60af84f09957 0xf0409582231931) (w 0x16f452b85f70ab2 0x32b264cc54714c2 0x326445f4cad82ce 0xfc425b49a5934a))))) (q (q (q (q (w 0x2fcc3ec88c5195f 0x26f41a386790a32 0x2f5c4668c910f62 0x32ce23784b69963) (w 0x2fcc65888c70b5a 0x19e428c86770bbe 0x32443d889bd068e 0x2fca658cbd7119a)) (q (w 0xd1c33c85190d76 0x32c42db87b1137a 0x1aee6488bd7119a 0x215c3f2881f1349) (w 0x2fcc22987b313e6 0x1f6446285df0cf2 0x1aec46385e31192 0x32443d889bd0cee))) (q (q (w 0xfc45eb88cd068e 0x1aec46387d9118a 0x26f45eb88cd068e 0x1aee5f98c910f62) (w 0xab24d2c15d189d 0x160c4d44c4f81c6 0x7c21182129353 0x11bc1db84289923)) (q (w 0xbb434887408853 0x1543018a448e83 0x5400c875a9963 0x16ca65ac055002e) (w 0x143427a4cb78422 0x32ee54c8b149973 0x26925a0c1671681 0x26dc2778cbd8266)))) (q (q (q (w 0x33062398cbf89ee 0xaa42b98a5b0ae1 0x645d44a5b80aa 0x15419c4ba980aa) (w 0x24e41a788fe8673 0x331604982ac9987 0x14bc00b8ac90f51 0x52663c0550a62)) (q (w 0x15466385310a5e 0x14ac2968ae4998f 0x645db4ae580aa 0xb7c5aa4bb780aa) (w 0x332e11a81b49993 0x19a62dc54718b5 0x333602a850f0a1a 0x15d2545c2df1515))) (q (q (w 0x5400c80170086 0x19a2bac0550126 0xc34187820d021a 0x89c3914ccf80aa) (w 0x25ce02a897299a3 0x1e12033c05500cd 0x154025478580aa 0x2c3e02a8b0e8097)) (q (w 0x2b222ecc0550bb1 0x15400c4ac980aa 0x5602a80148033 0x291200bc055002d) (w 0x1542404a4580aa 0x292602a8a488903 0x15aa59fc055167d 0x154007456b80aa)))))) (q (q (q (q (q (w 0x15602a8c34801f 0x30d62d686051751 0xc32669c6050029 0x6ec61c4cd58412) (w 0x293a66bc2b904ee 0xa92527c67713ba 0xccc0334cd986c6 0x31d46214cdb866a)) (q (w 0x277429186c5129a 0x26f41ab83210cf2 0x1b146214c758f62 0xc861ac8321181e) (w 0x31d419085eb1829 0xc863d889bd06ae 0x1aa62f786a91325 0x303e16882c111a1))) (q (q (w 0x303c44782bd1115 0x309c0928bde981f 0xe1c4aa8a530442 0xc9439987cb070a) (w 0x43420f80668443 0x19a1c2c4f109de 0xaa219dc33d0676 0x17dc052433d83a2)) (q (w 0x27e64fc8542814b 0x12fa5efc3710d11 0x1a643404c159592 0x310e3098af2984f) (w 0x1c6263ac31b1369 0x33760e980170c26 0xfbc1f880150085 0x328e651830c99bf)))) (q (q (q (w 0x1af2670c427196d 0x8cc13446eb8dd6 0x2bca119c6430c76 0x183c57946438c12) (w 0xb5457982a899c7 0x12fa672c3690126 0x59c00b4ce781c6 0x643cb4ce988f2)) (q (w 0x296c5854ceb802a 0x33b61b1830e94b7 0xab2677c3ef0aed 0x15ca678c0e506d2) (w 0xc941c34cf38126 0x1fc61ba87f099eb 0x10a621c0e51885 0x109c2d64cf787de))) (q (q (w 0x33ee06c82aa99f3 0x305600c83eb1829 0x96a67ecac916bd 0x5c60b8832512ae) (w 0xaaa67fc31f165d 0x2f92680c0dd05b6 0x1e1425e4d0389a2 0x1a1434083751886)) (q (w 0x305415185769a0b 0x337466f834300fa 0x12fa60ac3750cfa 0x1a246218b0519ee) (w 0x15b46274c15982a 0x337a621cce70d12 0x6c6738c4306ea 0x310c60a8d049887))))) (q (q (q (q (w 0x14bc33f896e982b 0x14bc2988343182a 0x8b4109496f982a 0x30560b083151682) (w 0x310e298852f0125 0xfc4627c0db15e5 0x12dc682c4b919bb 0x34260d782929a0f)) (q (w 0x13c2685c60d0d11 0x6b464f4d0d8226 0x343e21e83b8993f 0x344660c872909e9) (w 0xe641ce82db02f5 0x99c2be81fc82f7 0x33ae00b8cea9a27 0x26ee58a89bb0cb1))) (q (q (w 0x79e0d282c303cd 0x34560b1815d0629 0x2c3c68bc3391955 0x291268cc5af0ba6) (w 0x34760338d1b883e 0x30c268fc44f0b59 0x30c615782b70552 0x3486333850511ed)) (q (w 0x9b44b24d2392aa 0x349629284ee92cb 0x283633c8a0d0aad 0x349423784ed096d) (w 0x7043544c199832 0x212443e88cc9a4f 0x1902694c93b116e 0x24ca695c2690d2a)))) (q (q (q (w 0x317c32c4bb19762 0x34b64c0884098bf 0x24ca697c5bd10f9 0x69445848399072) (w 0x34c62ad883d118e 0xffc25b4d3395c6 0x34de2a685629a6b 0x3e407d81350191)) (q (w 0x4d61378a188193 0x45a69cc31d11e1 0xfdc4774d3b825e 0xc7469ec8f311d6) (w 0x350629284b69a7f 0x13ce0b3815f09e5 0x1ee433c86591275 0x350e3ba877b137a))) (q (w 0x24d26a2c679048d 0x28626a3c91d191e 0x50c4814d498dce 0x34b66968d4b916e) (w 0x13ba6a6c373002d 0x134444f4d4f8a4e 0x1aa3 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(6,14647012050793696116740),(7,999919526484476058),(8,7121298996997744017558),(9,1387139475112747028),(10,13825720467),(11,13825761438),(12,13826023582),(16,1080970574069645424),(17,9408713264989821378611),(18,145140366901257),(22,1040437629345521833),(23,9482775008147171795136),(24,1657386792661884976),(25,6107603004),(30,106663500726409),(31,106663500767378),(32,106663836401810),(33,109414427410578),(35,11953868503918762827842),(37,13423018121),(41,15089778950057228369924),(42,130306960498860),(43,23958855736),(44,210015244574799),(45,869297544769233049),(46,106115422937241),(47,1148550411768807614),(51,13691617436),(58,14942214005766452543494),(59,100617462005913),(60,1582216135617543538238702254866436),(61,106663500832914),(62,113812473921682),(64,13208364209366475989071),(65,11363487116369903132708),(70,1720571878760570927),(71,1387144423049437220),(72,11437553315291949621286),(73,13825794206),(75,1121528811856863416),(82,117572721930475793989894150),(91,10182981046451145187346),(99,98966449619093),(100,64079857652126527008161928),(102,8781690619463535493282),(103,4685968447310448222249),(104,1252017190694215698),(115,819742003801809042),(117,115757045584086491657052185),(126,1148550411634417830),(142,92367500042293),(154,1414164371814653978),(161,206716306726953),(163,210015244001311),(164,1342132618984276011),(167,279805580858421058498073853958),(168,115463853326510728799469599),(171,954869236425367636),(184,792373505903263048054102884377),(185,1541621599501957116888347532460036),(189,633883637795520631962732839068),(190,105563922088092),(191,105563922088088),(196,1342104577746755623),(198,139653412798563),(199,126034132481866612198375459),(208,139651399532665),(212,10773132750418941878306),(216,94569275629730),(217,98967322140834),(218,98967590576290),(219,98967590600869),(227,10846928735012546469922),(228,10847144907794660253730),(229,10847144912193109418018),(234,100066833784994),(235,126455112851618),(236,126456052383911),(237,126456052375714),(239,104466155413658),(243,10920765254751643549704),(267,1342130966160039973),(269,1459212463790161989),(272,8518926489951012281881251255730180),(279,130857655943341),(281,77380144857964063808290984),(289,990912328102273181),(291,139652204839033),(296,12212086874558538317828),(297,500914421684394344904658361086213282119684),(299,876635),(300,11215908654132681343016),(301,6491123774564741343056225133461536),(302,11216124835161333678124),(303,11216124835161333661736),(308,105564995944616),(309,131953275011240),(318,118779101842672837326028818),(396,11806208975238712434713),(398,139650057699387),(400,933445177185323512411352776708),(412,112162871140533),(413,112163139592373),(414,1040432681274646678),(415,105565801365684),(416,14228742341),(417,130857387540638),(420,999907981746692263),(427,1720444884227678255),(450,8670969634721742938284),(454,8781708647608557986005),(456,76775645045663053291045066),(458,1058467972988494031),(467,1148547113099509926),(472,7018411948854286449054533474811925),(479,1724175665335251888982071854546948),(480,195719647043657),(482,1148554809076883643),(483,1468216364308684866),(487,112163609419970),(488,116561655931074),(489,116561924366530),(490,116561924391109),(493,4685936919366223913033),(494,1071986469458370723),(495,986402131338100931),(505,1035941177416278210),(507,8523751527),(532,119860459299015),(537,995412078767874228),(540,32519827679035182930103067644340899849279394332676),(548,11806488200064876847129),(554,13490479254),(555,210015244394575),(556,7583785013),(563,14027415752),(575,195720317820963),(576,1071985916682657955),(578,12396716465226540220488),(582,114912791199944),(583,131955422773452),(586,14499523693536048365572),(589,14757800629119163580434),(592,881506398395621404264207106084),(594,7248388165),(626,104575551794423932041486355),(633,990912328102305951),(648,14832845012),(649,112161730027669),(650,1148547112294277310),(669,1058450378654703779),(672,38387564223372722646269993),(693,77380439920279408086417561),(698,1071984270166835358),(715,14462675234789779685392),(716,66524413337641),(717,90069069184355891866329122),(735,195720251088973),(737,2576140874693204735007548762013700),(738,77378373754336014710841499),(747,16108069098),(748,1071985916682657962),(755,7248240693),(801,1085498917339250839),(806,235302065684530),(814,2039860),(816,1720444882952658975),(845,14351864145614343290884),(846,1603343596663775305),(847,1769969080590188548),(848,130857387499686),(849,14794631044877875544068),(850,11031558322930829582402),(851,544994935116857380),(852,572015983461122086),(853,19932323896),(854,3514697),(855,3547457),(856,128654404575399),(859,3252489),(860,14315015698961427202052),(861,12819267636),(862,14610163604140780027908),(863,14794640053176776130566),(864,14942204997467551956996),(865,124825206662251983023669283),(866,14351918195407746891782),(867,3416427),(868,14610172612439680614406),(869,127243058301481241373081635),(870,1801489334609272867),(871,15089787958356128956422),(872,231453774987314),(873,3252501),(876,3456766604104390090580079209756419800803966982),(877,3186971),(878,120960977551519),(880,860274950338150547),(881,3514715),(882,3383643),(883,3416379),(884,3219749),(885,10810134324956612395012),(886,229253677752355),(888,3252519),(891,3449129),(892,11437233557519181594646),(893,3547433),(894,3186987),(895,3219755),(897,1582216129875072045039775274549252),(901,3416411),(903,1720444883825385566),(904,3449141),(905,3390116208365884777714713142341984926472372248),(906,8707921669664318021834),(908,130857387548838),(909,3547447),(910,3383611),(911,229254751731762),(913,1541621604640814286542195166150660),(916,128656686538949),(918,210015244263455),(919,11474167581912007639088),(923,70730351788226115544826010),(924,3219787),(926,3219781),(927,1062978720179642575),(928,136905372475561),(930,884827),(931,434221),(932,3252551),(934,15503794326),(935,3187019),(936,886454532439454422123831173156),(939,14462751801482010001480),(941,873800593164091450),(942,873790697559441448),(943,3449173),(944,1035934577795940454),(945,172876403910419723494068121908872589918212),(947,873797294629208116),(948,900826588974825544),(951,131955623305309),(952,3514721),(953,1053948976305422442),(955,925787),(956,10805797016),(957,3481957),(960,7416419872882147139734),(962,16040648862),(963,12080996517),(965,3383659),(966,15532428756830967447588),(968,3481963),(969,3187055),(971,1144020968852832382),(977,121510263562434),(978,106115154305177),(979,227055728476210),(980,1116999371088609400),(981,873798394140835894),(982,873803891698974784),(983,954869784503271508),(986,1153058407294771353),(987,195719982325801),(991,1058466322244468931),(992,16644636824),(993,1387141124581662761),(994,8523395668385687912600),(995,1080994768224878794),(1001,195717969240100),(1002,1071984270166794398),(1003,11216124833512066236456),(1004,1720444883825385534),(1005,5704785973),(1007,59379802447925),(1009,923340188796805266),(1011,628948501954841324200543060128),(1012,8855310942778535436391),(1014,8633923006041897058458),(1016,140200014823583),(1018,195718237560873),(1020,8486502186286791016598),(1022,104466155257948),(1024,14698143894),(1026,12175256455500821782597),(1028,1810492),(1030,1085498367583641769),(1032,532525),(1033,116561924366499),(1034,1071986469458288813),(1036,1080994768224657576),(1038,104465954168979),(1040,108208232837426736717086790),(1042,1720444882952609847),(1044,16108044397),(1046,195720318378052),(1048,107603031895715890569510980),(1050,14094177265709348806750),(1052,1603417822490198084),(1054,195728505659460),(1056,1603421121025130564),(1058,1004404981955256466),(1060,139653681234029),(1062,128657491050589),(1064,113262583857216),(1066,1080980464439091253),(1068,126457662914662),(1070,1044948926493917320),(1072,100065961246871),(1074,126457461932231),(1076,1612358492768493638),(1078,1058468521871622306),(1080,119860593147994),(1082,1630365194897940554),(1084,569483248557709473859642834972),(1086,544994935116832809),(1088,2089281327771039405301756061679620),(1090,136354341511253),(1182,12175351037690066329669),(1183,864790092622274615),(1184,864791196093849657),(1185,7084369471803746623542),(1186,7084369445960928378933),(1187,13289054361),(1188,6752269527285920612488),(1189,1071986469458452675),(1190,14462598659850004201478),(1191,98964569808937),(1192,986402131136774339),(1193,15503966409),(1194,7248289845),(1195,7583834165),(1196,1720444884026351671),(1197,869299194237984922),(1198,1148538865957069002),(1199,1148547112361484495),(1200,2761035),(1201,3383607),(1202,36573806351875683616464937),(1203,1153061708111863998),(1204,1062978719374139562),(1205,1541621601013594069809542570573828),(1206,14499483139698522718212),(1207,140203236188214),(1208,14631469149),(1209,1071985916615409820),(1210,93695551328666912121307177),(1211,869298094726176922),(1212,999920078253678739),(1213,140203705983135),(1214,3481959),(1215,13909115278344526905364),(1216,3088741),(1217,864791192536604731),(1218,1067474072664383642),(1219,1630363545428901930),(1220,116561655308372),(1221,1148554810352320734),(1222,7181180981),(1223,199018987479114),(1224,1085496718316355754),(1225,1612358492768493606),(1226,1630365194897940522),(1227,1071985917487964323),(1228,13020446866),(1229,2711877),(1230,195720318345252),(1231,1603335349118509092),(1232,954869784503271545),(1233,1153061708312879291),(1234,102265051635863),(1235,1121523314298765478),(1236,127007083274406),(1237,4685954936513512489010),(1238,139654687866964),(1239,195719982514212),(1240,207264854605860),(1241,13208364209366475857993),(1242,745532),(1243,140202431004822),(1244,3088753),(1245,544996034964029478),(1246,3383679),(1247,32644797429120939409686569),(1248,4464364296557258113044),(1249,1058467972921188506),(1250,127558852329583),(1251,77380144655277889508679840),(1252,120409812099222),(1253,1148524020133961878),(1254,210015244476478),(1255,1153061708514517182),(1256,129207314800794),(1257,115465402853033813605998624),(1258,3481897),(1259,6174548027),(1260,7748667836846786652718034187632670),(1261,195720653889572),(1262,210015244378174),(1263,21542936632),(1264,3088705),(1265,544992184458739750),(1266,3449189),(1267,1148550411902787771),(1268,572023680512041015),(1269,572023679438274616),(1270,3449209),(1271,16710795281),(1272,197370860912702),(1273,3416421),(1274,572023680512278584),(1275,3416373),(1276,4685968442364458041376),(1277,130857454854345),(1278,1153061707843354831),(1279,7158066364011812626543),(1280,869297544769233046),(1281,1468216364308684869),(1282,196819494158374),(1283,196819964190790),(1284,14899667103),(1285,23891599365),(1286,4685959437364360675390),(1287,1720444883556876367),(1288,11363446581224343371796),(1289,925788),(1290,23892639749),(1291,999919527357014163),(1292,11584834533905645584410),(1293,7583834171),(1294,1582186424452580546205703156662278),(1295,1810621),(1296,1720444882952658999),(1297,6107439157),(1298,1148554810352296158),(1299,27918278712),(1300,6107390005),(1301,72845197051658138817970329),(1302,15704367109),(1303,127006881472551),(1304,132506722296015),(1305,122059683864726),(1306,828762948092846230),(1307,113812943855769),(1308,855785096552456355),(1309,210022760964190),(1310,70125113957525223174865049),(1311,17114456254),(1312,1153061707239137463),(1313,77380661380308926490812592),(1314,1085498367852232860),(1315,9445602263833278406807),(1316,8892402629444485013660),(1317,869299193969451174),(1318,70126220802705891154796680),(1319,63473212942080005790860637184259653638),(1320,93090424349585941761245209),(1321,6174548021),(1322,89464975092337560468619289),(1323,876636),(1324,140201558532279),(1325,70126220802706441380372646),(1326,11437260579666835972118),(1327,544997684500004920),(1328,876604),(1329,109962438058024),(1330,884821),(1331,93694149362605961423241238),(1332,128655075156022),(1333,1657386792527667248),(1334,1657386792662171721),(1335,8855491124149307170868),(1336,1148554810285080777),(1337,210563725279268),(1338,1603343596931948585),(1339,1044962120432017571),(1340,1071983718196240547),(1341,1720444884228071518),(1342,1612420071593664610),(1343,13577312605488510672937),(1344,1603338096756564009),(1345,1548380),(1346,8560244123836442230920),(1347,1612349146650828835),(1348,14899863753),(1349,824251651280019592),(1350,17114456265),(1351,140754603040975),(1352,122609372291223),(1353,869295344135118984),(1354,6174498869),(1355,3449191),(1356,3137895),(1357,3449143),(1358,13208364209366475661353),(1359,93090424309049696622772249),(1360,13577312604387119996969),(1361,140754603090127),(1362,195728975347780),(1363,106663500832919),(1364,864795044384964757),(1365,1603340847884443689),(1366,71031476303366914473025685),(1367,140754602672239),(1368,60755606814114671471345814),(1369,14899470489),(1370,9150666052577101668520),(1371,819747501359702073),(1372,11363464596172608782377),(1373,1121496923267866760),(1374,1117014763647205430),(1375,122060489261253),(1376,1810545),(1377,16107839691),(1378,1080985971058180305),(1379,1044957722989633672),(1380,17114587331),(1381,195720653848644),(1382,1148550411903025342),(1383,70730351788226115544768659),(1384,544968543952085028),(1385,7584178268),(1386,11363464597822077575204),(1387,1720444884026400827),(1388,3481969),(1389,1071984270166532259),(1390,9408956502256828268731),(1391,136354072559709),(1392,210019539738734),(1393,15705358435),(1394,1148554259388391544),(1395,140754602672287),(1396,11437260581316170539046),(1397,202317723713616),(1398,102266795630643),(1399,109963645722682),(1400,116561655840826),(1401,13825720471),(1402,14899732639),(1403,11437274092115052650534),(1404,11437274092114985426982),(1405,1053947878404079677),(1406,819754099503210553),(1407,1657386792460804169),(1408,1144036913785069754),(1409,69288200023183945166093726968537284612),(1410,1040435979809480854),(1411,1693453527530406009),(1412,11585127268431583174682),(1413,1040437629546848425),(1414,131951596798037),(1415,132507057873052),(1416,881511234947454604767563907076),(1417,3187015),(1418,196819964190758),(1419,3252549),(1420,131955623305300),(1421,1703910595355922394420617379184644),(1422,1058459725174702275),(1423,14899863747),(1424,1153058407294894249),(1425,116558434082900),(1426,864790095776915513),(1427,13208364209366475890755),(1428,140203706245310),(1429,778311),(1430,210015244632135),(1431,7584178236),(1432,229255087276082),(1433,210015244214303),(1434,210015244181535),(1435,11437481256048577101871),(1436,7416419872882147139732),(1437,6174449693),(1438,434205),(1439,1040440927611838622),(1440,122608164495519),(1441,38387010757986372278476850),(1442,1703910586891928834940339568640004),(1443,71939757236704607144108230),(1444,206716306628649),(1445,21103076649220553042591711637287256068),(1446,114912656949447),(1447,11437553315291949621270),(1448,1148521271623344298),(1449,886441843551791801869598670889),(1450,104465954168985),(1451,106115624263833),(1452,1144041864204861641),(1453,4686017989107923009592),(1454,1878054926790713394),(1455,14899667097),(1456,76775017775279960181104793),(1457,828762947018981512),(1458,126454038577237),(1459,13577375657532561645641),(1460,127007083389081),(1461,1693459025088544889),(1462,195720318345284),(1463,14647124667723489001476),(1464,1818647),(1465,15348263060567642005554),(1466,14351949740946371952644),(1467,119860995498074),(1468,139654620758101),(1469,1085496718383702214),(1470,132506923622601),(1471,128657827389637),(1472,1603340845535633449),(1473,1697916437710413865),(1474,14899855518),(1475,136354341650615),(1476,1071986469458256035),(1477,128106796474565),(1478,10920972421984172711972),(1479,16710795271),(1480,136355146301539),(1481,1333096279584350225),(1482,9371810780636921716795),(1483,102266125508775),(1484,132507124949193),(1485,98966247743540),(1486,8855491096657959706676),(1487,128654940856372),(1488,5704736821),(1489,1116958684661334040),(1490,544968544220520489),(1491,1116998264529788969),(1492,927833892819451944),(1493,999915671146381336),(1494,1153058409979633848),(1495,11437274093764252966950),(1496,9150639029325103300719),(1497,10182981050299704344597),(1498,1720444882952659003),(1499,1117005967889940600),(1500,119860994990133),(1501,231454110531634),(1502,116561118691392),(1503,116559507824680),(1504,136905171460297),(1505,13624737989),(1506,136903827873845),(1507,113261778550836),(1508,1153061708514443471),(1509,105564995936424),(1510,118479416146543790858043398),(1511,11363640238757300838436),(1512,483373),(1513,13872951441514181107833),(1514,98966248038452),(1515,140200551809076),(1516,954815353442451480),(1517,116560447348790),(1518,954868682239582272),(1519,1148548761762881719),(1520,136354072313941),(1521,3969705527225974520862308460256260747385946116),(1522,1035949972367654936),(1523,10920724722354997215240),(1524,1333096279584350215),(1525,925781),(1526,93090424327064095132295193),(1527,954868678414262325),(1528,4026900517),(1529,113262516928564),(1530,109963243364404),(1531,7583735853),(1532,11990725945674023698436),(1533,6166585413865649138679527527186440),(1534,6174498845),(1535,483357),(1536,279798025108901410170443186180),(1537,1720444884227596335),(1538,11806335077677747634232),(1539,202317723713553),(1540,572019282264440900),(1541,14094366441079263076446),(1542,1896077572711030825),(1543,864791194214801465),(1544,77380144857966262831554733),(1545,12765570287955625025562),(1546,8634080633679129100447),(1547,1085496718383702182),(1548,14765744335),(1549,8560194582591139291289),(1550,126458065518694),(1551,8191340768108593004690),(1552,23891640325),(1553,1896074821113389097),(1554,4169459615997574684745),(1555,9408956502256828268736),(1556,778300),(1557,1080970574069645421),(1558,945890769034245210116815806546),(1559,1751954682080706564),(1560,62265804740837086685765685),(1561,1153061707239137439),(1562,596758434229790089760484769832),(1563,864796144299327639),(1564,93696436785893249061896230),(1565,115463853326510728799469615),(1566,210015244656719),(1567,120960977199251),(1568,1878060973500547109),(1569,17114587303),(1570,1062978718233223331),(1571,8486331036854419472534),(1572,1153061707239186583),(1573,77380144857966264442167465),(1574,107605761446326966176481300),(1575,13825679511),(1576,131953878474810),(1577,837761893560393765),(1578,7584178261),(1579,990912328102273171),(1580,753741),(1581,23891632164),(1582,986391685037899923),(1583,544989435545452580),(1584,1058467972988494019),(1585,7248289851),(1586,1720444883556638767),(1587,1720444884026318895),(1588,1720444884227645487),(1589,130857655943277),(1590,93696215424967663082061846),(1591,121510263619757),(1592,5704744989),(1593,5704785949),(1594,6107439163),(1595,72544035516921254399918133),(1596,96717496956336108619628573),(1597,1148554810285146331),(1598,70124486750212318741995656),(1599,1053963822665654466),(1600,837769598329061427),(1601,4605276765550311644441555680910001317462802438),(1602,4685954936511566110761),(1603,1720444882751332407),(1604,6715425557287482589209),(1605,1873567271356948535),(1606,1071984270166974655),(1607,876629),(1608,932356736383549611),(1609,199025228628075),(1610,10404224894390134603803),(1611,8633886944255435137076),(1612,59153221953303451098625062750415536132),(1613,1612410720913023079),(1614,120407194763411),(1615,70126220762172394527023240),(1616,1810539),(1617,896326019355865019238262333538),(1618,122607896027295),(1619,1144046262183952436),(1620,1144016572014460980),(1621,986391685037899933),(1622,120960977461407),(1623,15503966415),(1624,1148550411902861468),(1625,14899863755),(1626,113262181204026),(1627,8707921659766498492578),(1628,986405430141468826),(1629,210563859537958),(1630,121508518387863),(1631,9408839397119228428474),(1632,77077839544019370745839802),(1633,9372026958915654115383),(1634,927845989125177494),(1635,140204377366648),(1636,104465886945433),(1637,103915929772194),(1638,121510733455532),(1639,8670956115124821655739),(1640,2210970833029067331860461986643972),(1641,1085498917607686291),(1642,855787295844180131),(1643,11437553318590417281059),(1644,869297544769233062),(1645,112163139592379),(1646,127006948925591),(1647,127006948999326),(1648,71335294313373298058428578),(1649,1076489519061254295),(1650,927847638929694901),(1651,122059079737491),(1652,131406606360739),(1653,139651802447998),(1654,869298094726373530),(1655,130857387450534),(1656,106115154362527),(1657,1044962120969011358),(1658,11806208975238511108128),(1659,127006948999314),(1660,1071986469458632899),(1661,7010591510957521100953),(1662,140200820269209),(1663,62129588101173),(1664,869299193969426585),(1665,1035949972367810662),(1666,127008492806297),(1667,15503966361),(1668,6936804533563641110676),(1669,1148547113099706558),(1670,999920078253678751),(1671,941365035351441603),(1672,1053963273782206618),(1673,72846303896839356083912840),(1674,102815747006615),(1675,8080592741425252483229),(1676,72846562340426815028764842),(1677,8892402629446632841372),(1678,8892402629446632571036),(1679,1071985918763180234),(1680,116561118330944),(1681,116561118330933),(1682,120960977592522),(1683,4685954936513512267817),(1684,76775940184530792657961058),(1685,5152346130433572181223319469916328),(1686,76775423486538944552575044),(1687,544994385361018921),(1688,107603032057855374235811908),(1689,13135135749249923612740),(1690,128108004450501),(1691,1612349146919657510),(1692,9372062984418702459000),(1693,837756402512601234),(1694,1144046262184001594),(1695,9372026979811342057640),(1696,14698537158),(1697,13172119319279722545208),(1698,14094456503175803027518),(1699,139653681938558),(1700,15384863813089813217306),(1701,13873095563299326509177),(1702,1148531167496462499),(1703,140202498285770),(1704,139648178307193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2468198,get4 s2468198 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2468198 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x306660c8cad002d 0xece1ff83b307a1 0x22326a9c3f7126d 0x355e4738d55898a) (w 0x20a43344d59863a 0x2a60548d3a9ab7 0x34ee48e8beb1271 0x6400a87e307a5)) (q (w 0x13d26aec4f50fc7 0x34943f14d5f8682 0x1f8e1a084f31abe 0x1f2c4f686591071) (w 0x20e66a188410cf2 0x237a692cb791239 0x2a6c4f6865914ba 0x251649f89449537))) (q (q (w 0x251446f82b11201 0x350e2928018928b 0x26626afc5810199 0xd0427a8d61822a) (w 0x6ce0d9823a9ac7 0x13cc60c8d431ac5 0x1f8e3f1834109de 0x32ce2778cb30e51)) (q (w 0x194c35d80231431 0x151c2ab87750e3a 0x5465a87730b7a 0x57c659852b0032) (w 0xd1c1dd8d1101fe 0x20e238ec7e31832 0x10a41cc2a9055e 0x12dc57980e307d6)))) (q (q (q (w 0x358e65684b91967 0x337c6b2caf30975 0x544cc4d678a4a 0x35ae2928d698032) (w 0xdf46568c191ac6 0x283238ec71d195a 0x28363b985470b7a 0x358e47082b71199)) (q (w 0x232a64bcc971189 0x23c4499893719fe 0x35b6329831c99ff 0xc746b7cc531175) (w 0x35ce6568d6a9ae3 0x35d648884cd1275 0x35de39483b500f9 0x14940498af31071))) (q (q (w 0x193c1dd8519068e 0x33ac00c8a0c9073 0x20e61b88838941b 0x16f44aa8653178d) (w 0x257400c88510ee6 0x13bc656883906f6 0x306468881151aee 0x28323f1c7e30e3a)) (q (w 0x1f8c1b385190a4a 0x344408a8d7709de 0xd1c1dd8cad0e3a 0x1f6447d471d9832) (w 0x16ec47747e391fa 0x9bc180483991da 0x2332506c8f11196 0x18641a14b9d973a))))) (q (q (q (q (w 0x23ac5a988a49af3 0x247462a893896a7 0x358c32c4c55926a 0x11c462b4d7b9276) (w 0x35dc2774d7d802a 0x2a643ec4d7792f2 0x360626687a89aff 0x13ba6aec3411ab9)) (q (w 0xd042798d5d10da 0x24ec6a9892c90db 0x2bcc02189b69aa7 0x257c00c80151abb) (w 0x360e60c871d195a 0x4726b9cc191ae5 0x2bcc67582a905b2 0x13bc2128093196a))) (q (q (w 0x1aec6b9837d06f2 0x21b46568d830ca6 0x5235dcc190e3a 0x546c04395872a) (w 0x16142bf861a90db 0x35cc2618bb69ae7 0x641e887af00fa 0x13bc2d6867f08f2)) (q (w 0x30641a084f318ae 0x12f2279c6bb0e3a 0x318433fc043007e 0x360615e86589ae7) (w 0x1aec6b9c9791ae5 0x19fa6c1cc190e3a 0xc2c2d94d8592f2 0x26626c3cbc309ea)))) (q (q (q (w 0x30646c383cb1afa 0x32b435d8d830e3a 0x57c08b44f389e6 0x350a35dc4f70266) (w 0x284c49b471d82ce 0x57c39484f69833 0xc6c45e4cad80fe 0x1fc1be4d83863e)) (q (w 0x232456988c686fb 0x20e43334d87952a 0x131444f48399b0e 0xc744794d87923a) (w 0x362e26788929b13 0x1aee00e84270d75 0x36364788a951195 0x139c2d684790c35))) (q (q (w 0x364618584f69b1f 0x12da6c9c7a309e5 0x12ac6c94d958a4e 0x1e143404d9389e6) (w 0x35aa6cbc5271b2a 0x259446d4d99802e 0x32b26cdc9291162 0x14945794cad82ce)) (q (w 0x367e4a9874d1b3b 0x24e26d0c589079d 0x1c746c94acb9596 0x12ac279471d957e) (w 0x16141e744f38e3a 0x112c25583d28e3b 0x24ac2f789309b27 0x17942f189289b47)))))) (q (q (q (q (q (w 0x295c57d4da39b46 0x112c6a74afb8cd6 0x245a6a7cbc3079e 0xffc6ca4da58986) (w 0x45a6a7cd4f1b4f 0x112c2774da9802a 0x526d5cbc3079e 0x34d46d54dad8222)) (q (w 0x36c652b89349b5f 0x23c46d9c4cd11c9 0x251445c4db5863a 0x131448d493f927e) (w 0x194c1234db7913a 0x36d63298db49b73 0x15f429283f30975 0x18c65c89a51b6a))) (q (q (w 0x36d65e183cf07a2 0x14946b2c5291ac9 0x36bc6a78db507fe 0x36d657982a69a9f) (w 0x1ea576caed1901 0x1a3c3414c819712 0x164430085ac9b77 0x2c944fa4dbd9786)) (q (w 0x44464080669b7f 0x32046954dc18212 0x37042788165015a 0x16ca640c6dd083e) (w 0xc7c1814dc38416 0x371e23987289b8b 0x23fa1d9c3b31b29 0x23726e4c8fb07ee)))) (q (q (q (w 0x371c2774dcb87ee 0x359a6e6c5270d12 0x163403188450036 0x12ea422c161079e) (w 0x21141ff81611b3a 0x353c6d78d931a22 0x1b7400b8cb6908b 0x1e8c1e9834100ca)) (q (w 0xb2c02b4cb78e7e 0x35bc45d8c510aba 0x15e18e8d39114a 0x259c296867b0685) (w 0x194c02b467b8e7e 0x15c33d8d0a80af 0x13cc1dd858f196e 0x36a202bc8451a9e))) (q (q (w 0x36ac65c806302c2 0x1cfc65b8bc3079e 0x116446243cf8b06 0x163233dc8eb1256) (w 0x15c1e78d4f1b4e 0x2a544644967908a 0x5f265cc8ef196f 0x3d607a80f905d6)) (q (w 0x16326b3c1ab032d 0x15c1e78d939a6a 0x33aa6cecd4f108a 0x1fa642c80170fd2) (w 0x1fa20c6c18d1595 0x209446c47e9802a 0x20944774acb91d6 0x2b2e56585e511ba))))) (q (q (q (q (w 0x36744b385250fd1 0x353c4228057079e 0x222a02bcd9d0a52 0xfa1e7c2b7059a) (w 0x25fc32c40a7814e 0x259e13a88de908b 0x842375c6eb0351 0x16bc6d4897f80c2)) (q (w 0x171609885c49a9f 0x19a6cec32511c5 0x9141024da78212 0x7d2122c3030602) (w 0x40a0fac04b05ea 0x186c2d742f58296 0x32d45da8cea8603 0xb1c481461b90a2))) (q (q (w 0x1040084daf919a 0x109438a4011807e 0x1f9c0f9839c8e2b 0x1f9e565867483e7) (w 0x23ca565c50511cd 0x2ac01f4b95972a 0x23bc08e88c88157 0x374626189149b9f)) (q (w 0x374e472834b11e9 0x36766c18d9d1175 0x360c45d8a5311c5 0x70457c4dd58cd6) (w 0x375e282891495f3 0xeca63bcc771175 0xf421d9c0570c9e 0x376e2bf8dd98c9e)))) (q (q (q (w 0x15a6eec7150721 0x162c2bf8d3f0ca2 0xecc02b83d10b0a 0xecc32780568767) (w 0x1f403d87e880af 0xf463018d1c8767 0x2352696cd2d1275 0x22ac47b8917190a)) (q (w 0x2343814c85922a 0xfc4db83b29bbf 0x378e4d087a89bc3 0x1b746f2c525002d) (w 0x315c6f184ef1bcf 0x245a6f1c0570682 0x19446f14de98a0a 0x16f447e47a38f46))) (q (q (w 0x37ae4fa87969bc7 0xc523d1c6530f45 0x1b1c2cf4ded841e 0x37c628289189bdf) (w 0x37ce47d834f11b1 0x2e0a661ccc311b9 0x30243cb4b838b8e 0x35dc28c80210ee6)) (q (w 0x367c2c94c098776 0x15da2c9cd110226 0x5c6cfc47508f2 0x164c2c18dab039e) (w 0x44c08a8dcd1812 0x164e02b84f31a22 0x151c0d282cb18bd 0x1ea43b387730eba))))))) (q (q (q (q (q (q (w 0x15f462b8de50776 0x36ac5e186dd0f46 0x164e02b85930af6 0x3026279860d1651) (w 0x1d741658b830cb1 0x25e43d487670042 0x317e16589f49707 0x843cb875d13fe)) (q (w 0x2b24ffc7a90ece 0x35f41a081650962 0x14644ff811518ae 0x15c3d183bb1706) (w 0x27d2258c5931812 0xfc3cb85df1862 0x14643d487670082 0x36ac62b86dd0b5a))) (q (q (w 0x1e8c25885831786 0x164c60480570e7e 0x15ec2be8dbc8963 0x2e0e089831493ff) (w 0x27fc258820f002e 0x15c27985930e7e 0xadc15587aa8963 0xaae01f8041055e)) (q (w 0x164e46d834f11f9 0x13c421f810d00cd 0x149c6bb49ff89de 0x2d6c3cb4c0980ae) (w 0x1d843b982ab1812 0x2dfc62b87a90ece 0x1e8c2798d770a32 0x24ca5adc4b100ae)))) (q (q (q (w 0x368c33a4c0994c2 0x364c5bf8de69863 0x2402688c4b116b6 0x364e4658933131a) (w 0x2dac3d989f31a65 0x82418683331b26 0xeec6d589ff0b12 0x15c5ad87a309e6)) (q (w 0x2d6a688cd110962 0x34445bf86dd1bca 0x2dac0d289b096b7 0x1ea43b387610eba) (w 0x25e419980171363 0x12c427983bb061a 0x13c408984ef084a 0x2d6c02b8385041a))) (q (q (w 0x36541804d118f46 0x2e2c6888da1041a 0x13bc1c2843f084a 0x34465ad84b100ae) (w 0x2b2699c52d1af9 0xc242d94dbd82ca 0x177c62f45b389ea 0x30d43d487670f2e)) (q (w 0x30d662b86dd0b5a 0x1e5c15585e513e9 0x1ea43b387610042 0x317c6de8d7c98bf) (w 0xc5410680670272 0x16cc2768ded0a32 0x36f621f8cce98bf 0x26c261ac519186a))))) (q (q (q (q (w 0x30d43018d331b76 0x15c3d184f30776 0x30d62588d1116b6 0xf4468e8a3b19d5) (w 0x19643d889bd07a3 0x1ea43b3807d0556 0x19421f8c570dba 0x14ec61a8da100c6)) (q (w 0x2d6c02b87a309e6 0x35f251dcd110a32 0xcd409c89b11902 0xc5410685ab00ce) (w 0x19a09cc5b309da 0x16bc4d8820d066a 0x10fc09c86031a66 0x37b209cc3bb0b66))) (q (q (w 0x4e22d5cc4509da 0x12c43d18591080a 0x15c5ad8d110b56 0x37aa09cca3b09e6) (w 0xaac2d885df0c06 0x13d43d487670612 0x4e46d0843f18ae 0x16ac28c87a31476)) (q (w 0x13cc02b8b5b1a22 0xaae276830e8273 0x101627980571a22 0x16ac2028c571bc1) (w 0x13cc02b8b5b1a22 0x12c409c858d07fe 0x317c6998de0880b 0x10142d9843f0b56)))) (q (q (q (w 0x344409c858d07fe 0x12c402b87a309e6 0x18c1e8413996b6 0x146436e871d00ca) (w 0x1dd44de807d1b56 0x1e8c3b381a5135e 0x1d742bc87610776 0x16145e18c570b0e)) (q (w 0x1a0a1e8c13900ae 0xf421ffc68b0c06 0xf4627980570a76 0xaac62b8ddb0765) (w 0x13cc02b853b0272 0x13ba155c52707a2 0x15c27982ab1b7a 0xf462c28dd88557))) (q (q (w 0x193c1a044058272 0xaac02b85b30272 0xd0669387aa8557 0x2d9a258c70f1161) (w 0x15fc4f987690f3e 0x1e5c2dd83b31062 0x315c1dd87730042 0x1b741e88de516fe)) (q (w 0x27fa1e8c52716fe 0x13cc1e88d7719aa 0x4e6155813900ae 0xaac18b84051ab5) (w 0x1c5400c41398272 0x288446d42ab8dba 0x11e432043d191fa 0x1b746a1440588d6)))))) (q (q (q (q (q (w 0x229a276c139076a 0x16ae4a182bd057e 0x24022d9cc8f1265 0x330a2ddc8df069e) (w 0x1c7633c83d114f6 0x27d433c85ef1be5 0x1e8e32c87b1137a 0x20c648784c11235)) (q (w 0x250e46081a51155 0x23b24c4c4c31311 0x13b427749b18b7a 0xe5a09cc139076a) (w 0xf421dac26705b2 0x22c21e8c6750bde 0x231a276c82d1702 0x2794276c4ed105a))) (q (q (w 0x246251dc8290f96 0xc325adc90d0982 0x11e430c4b67862e 0x1494294801896ff) (w 0x317e1048314986b 0xf4c27481df1999 0x4e427980570896 0xc7c6044057986a)) (q (w 0xc421e9c8cb11e2 0x112c1ea44f399b6 0x99466d823a87ab 0x3206266890a9813) (w 0x23f266ac6031295 0x2352688c8c714a6 0x241268ec8ab0382 0x260c5ca4d278906)))) (q (q (q (w 0x240419288ca972b 0x22d454088ca9a87 0x2e2c25b4a81925a 0x15e09c844b00ae) (w 0x4e600c811309ed 0x2e2e49688691265 0x1ea43ae82bf12c9 0x1eae3b387ab0ec2)) (q (w 0x21dc41f88030441 0x20ec3ff822092cb 0x325c4b287d910e6 0x19a3f1c7e30cee) (w 0x26f43f149659822 0x2c945b587b113da 0x30460328c6e8fc7 0x1b0a637c4210031))) (q (q (w 0x66e0cd8271037a 0x1b0e362870504b9 0x19aa6adc5fb0d89 0x18142d64d778656) (w 0x2bcc3fc4da1884a 0xfcc25b47f98032 0x2ede00a8bb69b57 0xc3a1efc3df00f9)) (q (w 0xc326dec1df001e 0x110428b4dcd8402 0xc3c27b8ccd027a 0x376608a897903be) (w 0xc026edc3e10771 0xc06622820f084a 0xee42d684770721 0x366c4634de1884e))))) (q (q (q (q (w 0x1e8e59287a30b26 0x2f226cdc36f002d 0x35f44bc4de58a56 0x379e66684f09afb) (w 0x37ca2ddc5bb1275 0x19e433a8cc30bca 0x13d42d483129bd7 0x336c6764df599b6)) (q (w 0x229415f88ce9bef 0xb2c16988889bf3 0xc7c13782fe9bf7 0x230415b88d49bfb) (w 0x22fc15b88d29bff 0x13da701c4cd1c03 0x35401f4e058266 0x1e463c887cc9c0f))) (q (q (w 0x382616782d1110d 0x10a705cce5054d 0x383e0718e0d87c2 0x167c23086a50405) (w 0x10dc1118183131e 0x21a452b8a61074a 0x316c33985bd1326 0x164c6f98d31011a)) (q (w 0x1f8c57187a31306 0x25f43d986c713e6 0x2dac3d889bd0f72 0x13e464984ee8307) (w 0x263447d46a594ae 0x129c14747a3918a 0x34446988325034a 0x23f446388b1122e)))) (q (q (q (w 0x37417b44a795c6 0x1f8c1a382a5055a 0x264c0dc84d50306 0x129c3dc897d0f46) (w 0x2dac3d989f313ee 0x1b1c3524183964a 0x36fc253c51905ef 0x2dac3d987a30bde)) (q (w 0x1e8e05784b28d4b 0x13e41dd87e3851e 0x34446988325034a 0x1a9447e88c71162) (w 0x27cc5928ae30306 0x60e5b587b313ee 0x2bf42f784a713e9 0x316a253cb070f66))) (q (q (w 0x22bc46286a5834a 0x2c1c3d989f3094e 0x167c1b18dcc894f 0x29842de8d6f062e) (w 0x27cc363831d18b6 0x2cb443449838bde 0x260c596c7830f92 0x129e2538ae30bde)) (q (w 0x260e4578d2f1189 0x10e2253cae3094e 0x129c6d244398bf2 0x2c0e1408b02894f) (w 0x2012596c5ef1659 0x1d0c3a7805300da 0x88c095821b0e76 0x295c530898f086e)))))))) (q (q (q (q (q (q (q (w 0x1b1c6988c5b1416 0x13542f78b2d13e6 0x260c24e8ae307ea 0x2cac2b0473b95c6) (w 0x92595c9f51307 0x1adc12e81eb09a2 0x7ae36086bd0e12 0xdfc1fa861d167a)) (q (w 0x173c2e8880310ee 0x25f44ea875110fa 0x69416586590f72 0xe9439e8046965b) (w 0x27d42b086770b2e 0x1ec44de87b912fa 0x2cb445843a58cb2 0x129c39d8929118e))) (q (q (w 0x60e0c18ae30b22 0x16742d285c10311 0x2613e80090826 0x20f452b84370749) (w 0x1ecc4f985ef10d6 0x1bfc004427d8cb2 0xbec53040098e72 0xe424a871f0012)) (q (w 0x328c42f40098d8e 0xe2c56b85bd062e 0x2534043808910c6 0xe413f84d50012) (w 0x261a004c3470d8e 0x9ec17e88810756 0x1254395871f06be 0x6fc01c859700ea)))) (q (q (q (w 0x118436381bd0382 0xb54152427b82a6 0xdfc13d885b05f7 0x6e42f785bf0012) (w 0x282c0de81c1037e 0x54c1a3846113e6 0xeb41e340098fb2 0x194c13e427b88c2)) (q (w 0x26ec0df89f50012 0x1ecc3de86af0bde 0x26f43dc897d10d2 0x295a004c6590f62) (w 0x279462d427d8a6a 0x19d435487cb03c2 0xfd4004827d0bde 0x1e0c64d400995c6))) (q (q (w 0x78628c85ef05ee 0x4ac22d82511009 0x29844c784370446 0x279452b8c5b107a) (w 0x19d43e486c70f96 0x1f2c54b886904a3 0x214c0f0827d8cea 0x13542f780090fc2)) (q (w 0x2012004c1830b22 0x147c05241e188ba 0x1ae43a981e1131e 0x88c21b812b00a6) (w 0x316c41e8a5714c2 0x20ec43989f30d8e 0x2f9446c41e18ffe 0x146432c82bf05a6))))) (q (q (q (q (w 0xbf40f087b285fb 0x194c48a41e189aa 0x27cc41e8a570946 0x23645aa8896874b) (w 0xabc15f82d3068e 0x1ecc3e486590cf2 0x2445781e1074a 0xf1c2b240098306)) (q (w 0x150a0dec00b037a 0x25b4242850902de 0xeec552805682df 0xe962838c5883c3) (w 0x60c00486531b49 0x60e1968c708013 0x2e4a1d5c41f08a1 0x159222dc8570596))) (q (q (w 0x2db222ec03b0072 0x12564f985cf094a 0x1abc1948c790cd5 0x83403344a58f7a) (w 0x165e21d8556894f 0x2c522d2c339199d 0x19aa0dfc1bf0bf6 0x25b42dfc5090652)) (q (w 0x1cee28e851f129a 0x6fc2a2845d1416 0x1edc24a87b912fa 0x21aa3ecc7b313e6) (w 0x1f663ec88818986 0x38c4c3c0170cfd 0x12dc25c83e507c2 0x7a45af8d1c954b)))) (q (q (q (w 0x97426880251126 0x147c36286b30e0a 0x14641fa84c30a3a 0x6fc2a2845d13aa) (w 0x27cc3db87b912fa 0x18743ec88810f66 0x23445af888e8d67 0x130c5ec47058a32)) (q (w 0x1acc3ecc2bf05a6 0x1f6432c46b38b22 0x78a359cbbf0d66 0x2e3433b823f0492) (w 0x1ace3598dd0847f 0x1eba3ecc20d0b5d 0x4342534ad792d2 0x129e19d895b061a))) (q (q (w 0x5ba4b2cb0f12c9 0xd4c4a686c50eaa 0x204424a8a0f0cf2 0x282c22e81bf1102) (w 0x27cc4be89bd0ee2 0x1ecc3dc87b10f76 0x16441fa861d0286 0x2ff2596c5450d66)) (q (w 0x18c68d450b8a16 0x2f663aa8484971b 0x2d2a5f2c52519c9 0x2d5c4494bfd97fe) (w 0x10e41ae84d111aa 0xd1c25388c1167a 0x26f433c8bfd11ce 0x12544f987b70f62)))))) (q (q (q (q (q (w 0x27d42fc86590f66 0x177c5c688330fee 0x2d2c33c443993ea 0x26f43db8bff141e) (w 0x1ecc3d889f3092a 0x2d545f28b5e894f 0xb4c46a88c11126 0x10e415782bf0596)) (q (w 0x1acc00484c311ee 0x10e65df8881165a 0x1ace20f848b08a1 0x3742440c4eb0625) (w 0x22042d844398872 0x3332440cccd041a 0x8843b34b2d8fb2 0x31844bc83851712))) (q (q (w 0x19dc2ef8653165a 0x2cb600484390a32 0x2cb44c1c6731305 0x1ecc4f98a0b13da) (w 0x1ee44be854508ba 0xd1c6674b8d859e 0x116c1c4833917cb 0x245c680870112)) (q (w 0x1ef435787b913aa 0x2241c44b8d859e 0x88445d4c59810e 0x27b462c8653063a) (w 0x27cc50587bd0d5e 0x1ee44be845d0f66 0x2caa638c2cf0a8a 0xb3c5c68c710ce6)))) (q (q (q (w 0x1ee44be85450872 0x2e36268888e9657 0x25b459e86531179 0x125428e851f129a) (w 0x10e459588630f6e 0x11743d989f31416 0x1ee44be81bf0a8a 0x220666d88809657)) (q (w 0x9941068b890365 0x14643298881070a 0x2f9433b41b399b6 0x220666d81b30bbe) (w 0x213a5f2c4d11119 0x2cf45f14c7189a2 0xc7422d88bb0f6e 0x282c4ea86770ca6))) (q (q (w 0x25f422e87b313e6 0x22044c185450f72 0x10e43dc897d1656 0xe62440c5450012) (w 0x18b43178677068e 0x260e66d81b30bbe 0x1c144c186531951 0xabc15f82cb05a6)) (q (w 0x10e444081430cb2 0x2d7c6fd47058012 0x27b432c8653160e 0x10e428c87050f96) (w 0x2044046873a8e0b 0x1ec424a897d137a 0x2daa440c7b30f72 0x229c44089838ca6))))) (q (q (q (q (w 0x2cae429881b0fc2 0xd7c13d82990f4d 0x177c58a86770ac2 0x15141fa82f90366) (w 0x229213dc9bd06fe 0x1cac3a4827b1ada 0x26f404680750d92 0x206c3dc87b112fa)) (q (w 0x2cac28f851d10a6 0x221c3298bd284f7 0x1464382827b09a2 0x9ee2c880090872) (w 0xa664ce86531ae1 0x196415783a11305 0x4c414c877b0f72 0x33346f3812d070a))) (q (q (w 0x17543198635161e 0x10e428c827b0b6e 0x1434228427b8012 0x174c20f848b079a) (w 0x1fd419c88c48533 0xd1c1a8873b199e 0x1ffc41d8873165a 0x1ec44de89f313da)) (q (w 0x1ecc47d8811059e 0xa6413d88af05fa 0xbf62c880090872 0xbf4475831b1851) (w 0x10e414c827b11f6 0x12e217ec5910012 0x18bc3028859148e 0xa640d98cdb0c5a)))) (q (q (q (w 0x35b447541b38a32 0xa6413d82fd0366 0x6ce2c880090872 0x379c2898d350965) (w 0x14640d985d5199a 0x164400484390532 0x19ac1068b668367 0x5ba13dc4f9199a)) (q (w 0x1d544f984950f6e 0x19e41a9894d0d8a 0x1c2435b871282df 0x1fd43a381ea85fb) (w 0x5bc45e81a5167a 0x1dc4505845b08ba 0x27cc4ea897d137a 0x1ec43dd85f90bf6))) (q (q (w 0x2c946df87b30f72 0x15141fa865316d6 0x7ae59e870282df 0x88424a83531022) (w 0x1ecc4f685f90bf6 0x2dac5928dbf1142 0x206c42988a70ca6 0x2f920b7c16f0fc2)) (q (w 0x336c66744a7894e 0x1af231ac2990c5f 0x2cf407486c105fa 0x275424a87b7094e) (w 0x11743d989f31416 0x1ee44be81bf0a8a 0x18d46b788bb0596 0x26f422d8679068e))))))) (q (q (q (q (q (q (w 0xfd43dc87b113aa 0xc7430e816f06fe 0x116e02e88ba85fb 0x196458382cb1bf6) (w 0x5bc329831d05fa 0x164400484390366 0xd1c31a42fd8c3a 0xd8c66744a78cf2)) (q (w 0x129c3e589ed160e 0x194c18e88a519b6 0xa640d9816f05fa 0x18742c880090872) (w 0x18d6268889685fb 0x23ec13d83250fc5 0x26f433c84a7068e 0x19643d987b113ee))) (q (q (w 0x231447581a50596 0xbf44578653063a 0x1644004843900ae 0x4346fa427b8366) (w 0x22ec43e88a485fb 0x1c1417e816e8e0b 0xc7466685b70a8a 0x23ea0b7c5910ca6)) (q (w 0x2314475895505fa 0x3334329831d02de 0x9ec2db85d5161e 0x10e414c861d0366) (w 0x376a004c5910012 0x33341c2416f884e 0x9ee2e78a648367 0x145c5c489790f51)))) (q (q (q (w 0x25344b6811b00ce 0x211c40585df0bf6 0x6fc39d411b90fe 0x10e640887cb152e) (w 0x46e2d2811b15c1 0x46c382c9d711e1 0x147c0b7827b0872 0x211c40585050a3a)) (q (w 0x204448d805710fe 0x4543d4411b8a32 0x13dc3828439988a 0x122c22884f902de) (w 0x15c28c811b083e 0x12140b685428237 0xdbc5db416d929a 0x114c2fc80cf11be))) (q (q (w 0x14c4b6875902da 0x2a5c3b881bf18e6 0xd1c33c87cb0f9e 0x141443f88471016) (w 0x2edc08987fc819f 0x1942458d2b0c0a 0x141413d80cf0b4a 0x240440883f50c3a)) (q (w 0x14144eb40cf916a 0x46c06788f102db 0x33e48d88b51202 0x181424483e5168d) (w 0x11461b28bb68237 0x368400c47139b42 0x256c20f84390226 0x25b2389c7130b4a))))) (q (q (q (q (w 0x1744532475597fe 0x1d563aa894c8eb3 0x1d542fd89f1037d 0x211c4058bfc8eab) (w 0x12e23bdc51d10fe 0x1dec3aa47cf934a 0x211c405851d0a3e 0x1c4c478827b10fe)) (q (w 0x246c2c880cf0eb2 0x1d56004892d116a 0x2dd4368888512cd 0x2a5c423880b037a) (w 0x2a7467288de837b 0x1ae43a581bd0bf2 0x1f2c54b8bff00a6 0x21fc40583470cf2))) (q (q (w 0x209444288de8ef7 0x1ae43a581bc8fc3 0x1f843e58bff00a6 0x151413d887f1016) (w 0x6e417d41bd8eb2 0x2a5c54e8b1511be 0x6f42fc8a0f0f96 0x9ec1fa811b0ef6)) (q (w 0x2eda0dec7590a8a 0x6f417dc5290a4a 0x33c38988f10eaa 0x24b445a85911236) (w 0x882067c6530012 0x237c2dd80830e22 0x240443f88471016 0x1c4e2948014837b)))) (q (q (q (w 0x1d2e08a8dd913a2 0x19523aac16f0f52 0x3945524759819e 0x6f23f0c4b90ef7) (w 0x1d523f1c8cb1a86 0x1f8c66d84510a76 0x46c3f088df0566 0x22d428c831d11e2)) (q (w 0x46e14c88cb00ae 0x16c217dc2fb0fc1 0x2edc21286051b22 0x33e43d4445186de) (w 0x77c6f347558902 0x1d543028bb70226 0x6f2228c4511bb2 0x6946a18ba705f6))) (q (q (w 0x2406788b51196 0xd8c46f41bd8b22 0xea4368826d199e 0x1fd40298743008e) (w 0x279454087b7167a 0xfd466d84a70f96 0x24b42a2887f1016 0x1d6408d8299093a)) (q (w 0x33c45a88cb034a 0x34e40de85910012 0x2e2a067c009019e 0xbdc25b878307ae) (w 0x146449689330bde 0x19d454c8b8a8237 0x17bc43f880b04a2 0x46c0dec92d1266)))))) (q (q (q (q (q (w 0x24067811b89aa 0x946532891a819f 0x9420a2c1450a85 0x255448042518b6e) (w 0x333432988cb05fa 0x175458785d304a2 0x46c00480cf0b6e 0x194c48d411b8012)) (q (w 0x33c2db831d14ca 0x26004811b11e2 0x98c10681af0475 0x24fc4dd40cf866e) (w 0x46e2ef81b9039a 0x13da0d7cd1700cd 0x368409c4251821a 0x1b8400a4299884e))) (q (q (w 0x14143d742fb9bb2 0xcde2c4898885fb 0x2cf46ef44a78012 0x1d6626687688dc3) (w 0xdbc05e81db03e9 0x12343208cd305f6 0xccc11a84250d2a 0x4546ec8c5d09ee)) (q (w 0x83403282990eb2 0x14640d980cf04c6 0x359c604811a83eb 0x1940fa81ab1712) (w 0x14640d980cf041a 0x7d626689088237 0x242c484a70236 0x107c09d80668237)))) (q (q (q (w 0x1ede20f8c448eb3 0x46c2ea81b31311 0x46e28c80090b12 0x1f8e47589d711f5) (w 0x8ea3fec427045d 0x13c2442c1ab0416 0x27c603d8983822e 0x282e32c8b871c05)) (q (w 0x209c42f86e111d5 0x377a523c7eb1176 0x231442b87e5103e 0x147c5238a950646) (w 0x19ac33385cf0a3a 0x1ee43d8897d137a 0x162427c86531416 0x46c25382150012))) (q (q (w 0x7c40cb43238a32 0x2214316833f073e 0x57c0aa81ab0416 0x19408b89f11b82) (w 0x13c4630826300c2 0x7c4088839483e3 0x2419184f10ca6 0x7c628c811b094e)) (q (w 0x109c1dc8a7d1489 0xe7e00f8ce08647 0x1ae24f8cda1002d 0x144c2594a7d8e8e) (w 0x33346f384ef083e 0x7c402b8519094e 0x141c3a38a4683e3 0x144e45d851d0a3e))))) (q (q (q (q (w 0x179c6c18bf303e5 0x194c33486670a26 0x1ee43d8897d137a 0x4b421286531416) (w 0x33346f384ef0262 0x146400485891312 0x175431985b70236 0x10aa08dc1f1161e)) (q (w 0x2f7447a412d80fa 0x147428f81ea8263 0x20ec64c890883d7 0x30842f785f510e6) (w 0x27cc28c85bd05ee 0x231c3a381ea83e3 0x24a424a808d0ca6 0x7c443b883f1006))) (q (q (w 0x26f43dc897d0f66 0x282a0f5c5890f62 0x2428c85890ca6 0x129c08d800903d6) (w 0x7ae21c84f68237 0x83462e88850f51 0x1ae46ad867683e7 0x147428f8bff17fa)) (q (w 0x33e2ea80ce8873 0x242c4811b1061 0x2a6a442c6530a27 0x16ec4a2822116e2) (w 0xa640f983331202 0x6cc2ea826308a2 0x21fc423880b0a32 0x35243e444519196)))) (q (q (q (w 0x13c45fe843901fe 0x14646c684f90a0e 0x9bc43f88471016 0x85428e88cb11e2) (w 0x4245db45bb925a 0x13bc20f842500ce 0x11442dd8ccd1bce 0x14640048513110a)) (q (w 0x27941e044518236 0x167c196878f0d72 0x1c042de818914c2 0x9240a980750d8a) (w 0x2e2c4c9867708c2 0xbe40f887830f92 0x243c43f88471016 0x1d1c49685ef0a8a))) (q (q (w 0x194c46583d31266 0x46c22885b31236 0x2ff208dc0090b12 0x67c122415397a2) (w 0x1bfc0948121051a 0x2f4433c8bcd1696 0x1b9c24a89bd152a 0xc7c3d987b113ee)) (q (w 0x129c418412184de 0x2ab20f8c0090b12 0x12cc66785d919b6 0xb645aa87c087a7) (w 0xd4c46988f508a3 0x17ec1a386c506ba 0x20bc50786750cf2 0x129e3f988670d72))))))))) (q (q (q (q (q (q (q (q (w 0x380406e8a0111e9 0x19643e082af058e 0x2cf42534513917e 0x1ec424a89bd0e8e) (w 0x194c45f85130f66 0x162448481f10236 0x14a46da44a78012 0x234c50582d90a4a)) (q (w 0x209409083471ba6 0x1fcc2ca8a0f0cf2 0x23944848867105e 0x27c46b54121917e) (w 0x282c2f385290b6e 0x22fc09087cb13da 0x162425388e50ca6 0x4860f8811b0012))) (q (q (w 0x15c5e18243161d 0x4862668120894f 0xc8c086850f09e9 0x14a400b4513884e) (w 0x109403081b30b77 0x27c237fc9971492 0x18ae6f6862b0226 0x2c3c2138ccd0485)) (q (w 0x12043aa87a90baa 0x194c20f83d28487 0x77c66684a718ae 0x177c1a38243022a) (w 0x242c486750cf2 0xf4e09081f10236 0x1754131831703e5 0x7ce27c8ccd0cd6)))) (q (q (q (w 0x45461f89d110d9 0x162448786ff0f52 0x27940f0851303e6 0x24b42a287cb152e) (w 0x240f8812107a6 0x2edc0b38d0c84c7 0x144c0f982630c0a 0x1f2c54b89e503c2)) (q (w 0x4841e9892d0a8a 0x90a0f9c00903e2 0x7cc3a587a90c56 0x2a5c4f281e10a26) (w 0x24b42a283d30f96 0x54a0f9c1f10242 0x237a121c9f30782 0x20941a3890108a2))) (q (q (w 0x98e2c48679176a 0x126c038800b0409 0x37f436880a30206 0x81636f826f026a) (w 0x8141e9c6531195 0x2ffc36086a30e02 0x1b9c12183c117a2 0x98c3e587c913ca)) (q (w 0x7c424e859509aa 0xf6c43f88471016 0x243c08d892d0a8a 0x7cc47880090b12) (w 0x17bc64041218242 0x17bc13e41f18cea 0x7ce3f988671216 0x21a2092c12504b5))))) (q (q (q (q (w 0x2a5c640883d07f2 0x7cc0f887cb13ca 0x242c4811b0242 0x242c481f509aa) (w 0x135408d8121037a 0x28e440e80108013 0x128438f411b85b2 0xc4a090c9f313ee)) (q (w 0x44c1238de7041a 0x1e5c2128a16837b 0xa640de89f119d6 0x17540d98246837b) (w 0x131c48e41bd837a 0x16246d789110ca6 0x24ec4f68d4b0cb2 0x6f447941f18012))) (q (q (w 0x24ec27c8db113ae 0x2c3c4f841bd9206 0x14ec189815f021a 0x25e46308797041e) (w 0x7d62518d2c83e7 0x24740fa83371275 0x255446686531b62 0x7cc00488491206)) (q (w 0x24720fac009037a 0x23cc4eb82058a0a 0x912121c0091206 0x9bc42281711766) (w 0x194c4668daf174a 0x25b437e86d30e0e 0x3fc5ff86b90d7a 0x1744121849d09e2)))) (q (q (q (w 0xc6c6318a610b9e 0x220c0de81f511e6 0x24481893b101e 0x5c60f887330e42) (w 0x25e43cb8d0d13e1 0x298449a8c61037b 0x141433741f1862e 0x247450f81f10b6e)) (q (w 0x370c3cb41f1862e 0x6f20fac4eb022a 0x6cc2ea82991012 0xc5c530893503e2) (w 0x90c329833e837b 0x5c60048171037a 0x194c0dec0091a49 0x90e0048b7883e3))) (q (q (w 0x83414c81f50625 0x6820fac3330baa 0x7d469482638b12 0x24ec121891d199a) (w 0x240b8892f0a8a 0x174c3db41f583e2 0x318466d87970487 0x35d20f9c97903e6)) (q (w 0x7d40f98d290b12 0x5c4497854503e2 0x35b447941718012 0x98c00481bd02e2) (w 0x12ca0b8c0091276 0x33aa0deca5309f2 0x7ce29281f18a52 0x2da004c00902e2)))))) (q (q (q (q (q (w 0xfdc48c41718136 0x98e6e884c303eb 0x2d8a13ec0091aa6 0x1d8a19fc0c50092) (w 0x283c4088b3d011a 0x12544be89bd0442 0x1ee43d889ed1102 0x232416386590f66)) (q (w 0x201c42188ff0ca6 0x1cea228c3f710f6 0x14dc283861f0bda 0x1ee456c88110cce) (w 0x340c46c44a18b8e 0x21cc28c84a11b02 0x21e2250c7ff1076 0x141c28485ed06a6))) (q (q (w 0x199c33a8c3d0cf2 0x171c3d889bd1022 0x225c19f88c48947 0x134415782c711b2) (w 0x128425186591b02 0x9f4228892b11f6 0x246a9858d0b1e 0xcfe15b8a5c84fb)) (q (w 0x1146240874b0765 0x23ac2ef8c61068e 0x19d4605867909f2 0x1ec44de86670bce) (w 0x194c13144a19256 0x128e268889a84c7 0x1b82253c3f70c69 0x12544be89bd0e8e)))) (q (q (q (w 0x19643d987b90f62 0x147c5af88dd056e 0x201c43d85190a3a 0x114447745139086) (w 0x2d2c2ef816f068e 0x19d46188679141e 0x26f40f08747167a 0x1ecc3d889f3092a)) (q (w 0x1514421880710f6 0x5c02141e19256 0x149425d801507c2 0x2d7c06e8a9302b6) (w 0x78432c82b711ba 0x128c49580490a26 0x31a443c41e19192 0x141c28489bd0e8e))) (q (q (w 0xadc32c8a130f62 0x231446c851d0a3e 0x114628c8b5f07ee 0x144e292852910b1) (w 0x144c68144a18942 0x128432c82b711b2 0x11441fb85c7118a 0x354c13e826303c2)) (q (w 0x129c004858f0b1a 0x16342c7826303c2 0x786004827d1aa6 0x19a2131cdb91aa5) (w 0xd1c2ec427d9606 0x23846b185df0536 0x65c0dc81cd0ac6 0x8bc0d94451841e))))) (q (q (q (q (w 0x276c0d3827c8943 0xfd43d989f3031a 0x23342e3880f1106 0x24bc2a2858d04c6) (w 0x6360f080091272 0x6346bd81f316bd 0x35440f0800904c6 0x260048d5303c2)) (q (w 0x23da0c6c48f0811 0x2a5c4c941e18986 0x98e1078caa83e7 0x3172253c19503b5) (w 0xb344464513841a 0x130c59145639176 0x2c5411e86208c57 0x8f64be8ad90bd2))) (q (q (w 0x145c2f4c41f1961 0x35e06b803e8dc3 0xdcc00c80150f5d 0x4f46678da104c6) (w 0x275c47386e100c6 0x130c47b84f90012 0x1a1c274895a84c7 0xdb44f844e986ce)) (q (w 0xa4c1cd81b10dc3 0x84237fc68f138e 0x16b427386870dc2 0x304434784e90b5e) (w 0x846004860304c6 0x83428984c315ad 0x1acc03383391712 0x15c00486030b22)))) (q (q (q (w 0x107c2d642638422 0x98a273c60300ce 0x98e00484e7019e 0x83c6be84271341) (w 0x16940d783730b5a 0x180c131806300c2 0x1eb20d7c2110012 0x98e17e875b13ae)) (q (w 0x311c06a83230f5d 0x258c57c88d505ae 0x50c3dc87b112fa 0x23dc47388ab0a8a) (w 0x19c5c484c3122a 0x2430185910d66 0xcdc0d7821100ae 0x370427840d58c56))) (q (q (w 0x8444bf89f10a5a 0x16bc0d7839f00c6 0x35403080090c06 0x25942008d9481ab) (w 0x1acc004868f0c06 0x35402b82110b22 0x3040bc86fe8287 0x50c315806105ce)) (q (w 0x8442c886b30676 0x35600480d500ae 0x50e1b6852d0d0d 0x1a0206ac33701a9) (w 0x35431981af8a4e 0x35632980090c06 0x1f62108c0150f55 0x2ae217ec0090c06))))))) (q (q (q (q (q (q (w 0x35432a40238046 0xcde4f380088647 0x1a02155c4270555 0x18c2f4439f8c06) (w 0xe7c295848c8803 0x1d741928022873f 0x14b442889f10ece 0x27dc69982ab12be)) (q (w 0xbf43d98ccd070a 0x3540048b6b164a 0xdcc3fc40238646 0x8342d88acd084a) (w 0x162429386030366 0x8e00483230046 0x8c17ec4f91ba9 0x27c46a7448d81aa))) (q (q (w 0x257c27883ab1b82 0x24301848d18c2 0x149c011863700ae 0x2430181af0012) (w 0xd1c35d82108047 0xe340a18a410d0e 0x25941cf85890912 0x180c0a189f10a1e)) (q (w 0x846004868f0802 0x16441cf82670c81 0xe36004868f0c06 0x32d45e385991751) (w 0x257c1c68589002a 0xc8c06a84010422 0x180c011868f0286 0x8e01183370012)))) (q (q (q (w 0x6ba06acd830cd1 0x2401186330c06 0x2dac2c48a0a8047 0x84627c8afa8287) (w 0x4d4476898d11c5 0x3fc02f834717ae 0xd1c02f432389e2 0x1b9c1088322866f)) (q (w 0x2401181430f66 0x323c47b41438ca6 0x2b2c6f485bd18c6 0x8c0a1832395f6) (w 0x2bd20a1c0090a4e 0x17c6cb838d8a4e 0x6439b439f8a4e 0x71403c43ab9b52))) (q (q (w 0x236c67a83c1175e 0x20fc40188fd1216 0x2b8c49488c710ee 0x27cc4b186af14ae) (w 0x19643d987b10f7a 0x1fe42298215127e 0x2ca45ef83470ca6 0x333427c800912f6)) (q (w 0x262431681430046 0x1e643284b68047 0x8e011840189de 0x2bca246c6531311) (w 0x13a625c84e79512 0x18b40a1802312f6 0x24f42d140238012 0x1ae4100874f0b3e))))) (q (q (q (q (w 0xc5c0958223061a 0x16f462d802b086e 0x50e52b883d14c2 0xe7c00485270045) (w 0xb2c3e140238012 0x8c347839e8a27 0xcdc50640238012 0x2b94278865301fe)) (q (w 0xc6c37389d709f2 0x299a19bc8f11202 0x2d7c25c88df0196 0x1c5c18c826f113a) (w 0x2ca41a383d30e62 0x24301802311e2 0x24044998009066e 0xc6600485270046))) (q (q (w 0x23c4480831b14c1 0x2eda18cc3190046 0x2b9402f43379bca 0x23c40b68900873f) (w 0x5b601183191236 0xcda18ccb0f1b41 0x1a3c011833786da 0x241cf800902da)) (q (w 0xa640f5416d8046 0x328420041eb884a 0x2edc0f589331512 0x24011816d06e6) (w 0x109425041eb8c66 0xc64702895e873f 0x7ac6f243d3884a 0x240b68373176e)))) (q (q (q (w 0x1b1c0a140238046 0x8c02f414393e6 0x8e00485270012 0x1ea02fc44109ed) (w 0x13ba0b6c3731bb2 0x2a425941eb889e 0x8c544858c8943 0x18de1c68af28bd3)) (q (w 0x169c1308a830475 0x379c10581ab09f2 0x57433f84f109ee 0x18dc5948af301c2) (w 0x6ae25c8d3502de 0xe5a105cc510ccd 0x6ac34c463784c2 0x8c2c7858d0bd2))) (q (q (w 0x57c34441ab8012 0x143c28683aa8b1b 0x1a1c25084f08d0f 0x6ac2eb80570bd2) (w 0xdb434445d78046 0x8c34c80090bae 0x8c0d585e90c2e 0x175e20f8d1e8357)) (q (w 0x6b617281ad0525 0x1a1e00a80171855 0x18ac359cc4f0971 0x13c40ae84b88d77) (w 0x17a40d586ba8dc3 0x171c18d88fe8357 0xc6e333866b18a2 0x5660ac816301f5)))))) (q (q (q (q (q (w 0x12e43c28cc115e5 0x6ac3428681071a 0x10943e341ab8012 0x17a6212822e871b) (w 0x185a35dc3e51b29 0x151446246ff80fe 0x10de21b85968e43 0x23542cbc4c51115)) (q (w 0x12e43708af28e6f 0xdde03f83768eab 0x199a3adc4730855 0x2b0449b476389f2) (w 0x13c40af8bb68ecf 0x24344876712be 0x318a3b3c1ab0046 0x1e723d5c9330b72))) (q (q (w 0x1eac480479d8f16 0x6ac47889370ece 0x5541cb47ab8046 0xc5c14980a906da) (w 0x33fc597819905ca 0x263c3c789e513b6 0x13e427884ef0822 0x1e7c310824f1832)) (q (w 0x24cc2dc85e105ee 0x1eac49680a9926e 0x8c2c780090ece 0x286c49b41558356) (w 0x6ac480802311e2 0x13e40118c1885cb 0x18445db86e10356 0x2a400481ab02aa)))) (q (q (q (w 0x8c004858f05ca 0x13da054c1ab125a 0x232a0aac4ef197a 0x17bc48841ab8566) (w 0x325c46642e59216 0x12dc43281548bdf 0xc7457846e18972 0x2a42c286e08ecf)) (q (w 0x1ede26089108f57 0x1f0e48884c11239 0x7d23e3c6510151 0x24d23eccc5514ca) (w 0x632404cda30bc2 0x34fa0c6c04300fa 0x1772418c7c70f56 0x162c3704859889e))) (q (q (w 0x1f6641487d890cb 0x2432436cdcf1271 0x2fac48e48818982 0x2194418488587ee) (w 0x37c465b48318152 0xf94579486591de 0x24f63f086e09117 0x31dc43285c701a9)) (q (w 0x12e425b8c490d1a 0x20c449e86e10b16 0x193c3e387ab0152 0x5406440a98152) (w 0x1cbc5d740c995e6 0x15062dc85408e5f 0x22f23d5c31d11d5 0x223a3e3c8a114fe))))) (q (q (q (q (w 0xba43314831898a 0x111c32242e98152 0x4f409b83a090cb 0x24f60548662826f) (w 0x145a432c44f10c9 0x356209bc865026e 0x198c432c2ed05de 0xbf249fc6510152)) (q (w 0x24fe49f82fd8ca2 0xbf21bcc3791b69 0x197217ec93f0d22 0x1a44174493f94a6) (w 0x2194348893c85d3 0x295c47e42e985d2 0x1f2421c8bb490cb 0x179c37385cf0ba2))) (q (q (w 0xd2c27880ff1432 0x20cc47b88c104de 0x10e647387f710d6 0xbf421c85051ba9) (w 0x233217ec65105d2 0x247421cc9030fb6 0xbf632882e905fa 0x1f8a49ec2b116e5)) (q (w 0xba617482fd1bae 0x103a17ec6d10441 0x1f8e0248abf158a 0x32e24adc0a90dc2) (w 0xba40fa850507ee 0x2594442893892cb 0x2d924b2c2e90ca2 0x245432887ab12b6)))) (q (q (q (w 0x198a174c96505d2 0x11044c147ab8d2e 0x6460f875b00c6 0xedc4db495b802a) (w 0x13dc27884410eb6 0x1a144ad815f02c6 0x262c512868b1bca 0x29c4370475b85d2)) (q (w 0x2302174c75b05d2 0xbbc331475b90aa 0x7d60fa891c90ab 0x198a1bbc3770d11) (w 0xfcc4db496585e2 0x16e62dc8c2492ff 0x12da4c1c8fd11ea 0x24624d0c4b91c1e))) (q (q (w 0x16e448449b7961a 0x9124e3c92b1252 0x2241c540998132 0xbac51e4a0b810e) (w 0x15611c8054941b 0x2fca11cc42f1009 0x9fc4a2442f8ca6 0x251617c8b94900b)) (q (w 0x66a50bc26f1b89 0x157c404419b8aa2 0x20262938cbe8aa3 0x1a1a1e9c52b07a5) (w 0x9fc4a746878032 0x1fa600c87e8929f 0x632361c0890d85 0xac4397418d807a)))))))) (q (q (q (q (q (q (q (w 0x28666108b108e5f 0x1c7217dc11505f5 0x301c129471d8ce2 0x154630e855084a7) (w 0x35aa50dc1671829 0x12407a4a1f8a52 0x170e2fb85c281eb 0x267213ec02904f9)) (q (w 0x245a2e4c5c9034e 0x5c3d7499d8bc2 0x6400b87688f5f 0x127c1444769802a) (w 0x5400c87ae8513 0x28f617780968f5f 0x7ea4b2c58712c9 0xcdc3424a4783b6))) (q (q (w 0x2d0a19bcae50d1e 0x299e2a28a5d84ea 0x29c6213820f00f5 0x29c4215801f0425) (w 0x145c189813b05f6 0x13dc22084331822 0xc62538c11309e2 0xbf2128c42504a2)) (q (w 0xbf6136834f0562 0x19d41a385df0901 0x2aa40564a7f8cf2 0x2162540cb4103be) (w 0xc2c2d84a999822 0x257427b8c1110b2 0x14ac28a84250c22 0x2a6e213813892bb)))) (q (q (q (w 0x44c6f6852d02da 0x1a12556c37302db 0x77c1094ab986e6 0x37846c78abe9583) (w 0x2612562c4271bba 0x19a2eec5dd10b2 0x7d448a45d78bae 0x5c6a6816c83eb)) (q (w 0xc4c121833882db 0x346430280170226 0x9e40064243841e 0x22ac0a788d484f3) (w 0x20cc0ab88c11232 0x261617c891510d6 0x311a566c0930551 0xb8c5aa85251b36))) (q (q (w 0x2d7a56bcb5f01ba 0x30d46304a1f943e 0x28d2562cac51532 0x359425b4a3581ba) (w 0xecc08a89d107e6 0x12e45388af295c3 0x1c4c08a89d115cb 0x39a389c11513a2)) (q (w 0x2be625c8a8914e2 0x1004581c5250b75 0x2b1457083011532 0x44c21287f895c3) (w 0x2c1e54c84f109de 0x1f82586c0e515e5 0x313c57c47e19606 0x2c0c38984b91512))))) (q (q (q (q (w 0x1c4c56283b30fc2 0x13da389c65115c2 0x12dc25c83b710c2 0x260e4c188fe8fc3) (w 0x21a2562c4c11215 0x14a46cc4ae19afe 0x368c4e34af98a4a 0x7d45718d3b0fb2)) (q (w 0x271e4148a648fb3 0x13c2389c71303ea 0x2184581c4f718fe 0x14a429287e89623) (w 0x1c4e38982e91647 0x1ed2595c4c111a5 0x13046c546978d2e 0x24142628890965b))) (q (q (w 0xf945884891965a 0x241625b84b90fc2 0x224c460832501d5 0x13143ed888881d7) (w 0x3ae39b834f01d6 0xf461e88df30cf1 0x224e1708a35143d 0x287e33385bd1a21)) (q (w 0x287a432c50510c9 0x29c43fc4a1f8a0a 0x2be425c4b1184a2 0x224e4498890965b) (w 0x2d0e2828a5310a1 0x2d1e47d8dd714a5 0x14942948b430f5d 0x2d2e32e8b439622)))) (q (q (q (w 0x19aa5b1ca6914c9 0x2dcc4fb871f0512 0x9b4192834f0562 0x2b8c5b188650513) (w 0x23dc4c689168563 0x1c4c5a5865d0562 0x16f46f448659126 0x2192449c66b0cd2)) (q (w 0x36840f848658ca2 0x29942db8d471622 0x19443898865123a 0x165c0758a2083e3) (w 0x2664073845481d7 0x2be43bd8b2c88ab 0x149429480c88b2f 0x29c4064477b8092))) (q (q (w 0xbc4024877b1512 0x2a2457240c98ca2 0x1ebc07588508ef7 0x1dec28c85250a52) (w 0x7c432885970192 0x3ae2de88c68193 0x32448e86510871 0x32456b88908193)) (q (w 0x351c1588c8483e3 0x197432881f11686 0x32120f8c0c90e26 0x29c400b42b1943e) (w 0x2be432889a11512 0x1dec0f8443983e2 0x4843e441f18ca2 0x694159854514fe)))))) (q (q (q (q (q (w 0x234445387ad04da 0x2d1c2828a53002a 0x149428c8c350f5e 0x14a467582b10a52) (w 0x194421c81f10a4a 0xde2064c0c90cba 0xba4294852505c2 0xb8c56641f18192)) (q (w 0x7c46ac82b181ba 0x32417485290a4a 0x334c2d741f18ca2 0x25146fe82630402) (w 0x13e456589f10556 0x1b9c6918dd50b6e 0x98c3e4861a84c7 0x14a429287130646))) (q (q (w 0x146432881f10cba 0x1912064c0c905d2 0x185434882670b0e 0x112c227847b0f7e) (w 0x13bc0868517088e 0x4421083eb09ee 0xa9457c8a390126 0x28040728363103a)) (q (w 0x75a008c0c905ba 0x107c1c2844f188a 0x224a0f8c62f00ca 0x1f64348839b062e) (w 0xa940f88dbd0ef2 0x2d5450080e5154a 0x44064836305ba 0x442928db48023)))) (q (q (q (w 0xd8c16e8a0101ca 0x109c01f40118192 0x145c08684f70972 0xd944e887f883e3) (w 0xecc131c74b022a 0x3242008a991bc2 0x110427942ab957e 0x44c03d81390426)) (q (w 0x161c09b437980fe 0x1f6409bc69104ce 0x10e615a8a9e8767 0xaae1558b070601) (w 0x3241768401026e 0x36f41b287e8826f 0x25c25c87e310c2 0xbb4008858b1512))) (q (q (w 0x4dc1d943018192 0x32417683010802 0x3243a08b22826f 0x7c42004137826e) (w 0xaae59182aa83e3 0x174c25b82990085 0x9446d541f183e2 0x7c613181f1003e)) (q (w 0x94629485250029 0x3241558af903e1 0x19fc05382fa83e3 0x83c68a87e884c7) (w 0x12e41f283e104c6 0xa660f88b23096e 0x36f400d836501cd 0x2a243f0886104c6))))) (q (q (q (q (w 0xa6451e8af90972 0x39e00880c903e2 0x7c66a38ae11589 0x19fc25b83eb0031) (w 0x10046088dd906f2 0x3172131c0e70192 0x19fa007c115001e 0x1fe4109800f163e)) (q (w 0x39c064826306ca 0x1c0a007c4011822 0x98e401883f10ee 0xcac1ae835b191e) (w 0x2d8c44981f1065a 0x323c49441f19a8e 0x1e0c43441f183e2 0x21ac48e89170286))) (q (q (w 0x10b422981f1122a 0x12dc28b83d707e6 0x100426a8dbd021a 0x39c57180110cba) (w 0x13da0a1c00f003e 0x7640cb830b00f2 0x19440db800f0286 0x4dc00884011822)) (q (w 0x1dcc1a08760801f 0x30d400a87970eba 0x14642928529002e 0x39c09b8011001e) (w 0x12e406d888a801f 0x444828079896e 0x261209bc00f01ce 0x5c22a4143938e)))) (q (q (q (w 0x19440a18a3d04a2 0x3c09b85250a52 0x3e064801101ce 0x130448488851219) (w 0x1d043b3401183ea 0x194400780c90022 0x28f43a08d588023 0x14a432880110fd2)) (q (w 0x32400782e90a4a 0x4603f8a70801f 0x31ec008868b1b2d 0x149c17483c50ca2) (w 0x1fc54d400f801e 0x37646f6807a8023 0x2362064c0110226 0x226a073c8e11b96))) (q (q (w 0x20a09bc89707ee 0x20641cc40838e1a 0x65e11b81b48287 0x101a0dbc5bd0b25) (w 0xb9448441d988de 0x15c423b857283e3 0x11cc237856e84a3 0x23f42a389828533)) (q (w 0x6545c185748557 0x178c48b42e58ae2 0x5c0218cf285d3 0xc066ec80c90032) (w 0x261a1a0ccf7096d 0x3764064835d8032 0xf161f689508767 0x35e21f9c65b0731))))))) (q (q (q (w 0x3c1d98dbd0226 0xc421d9c00f195e 0x84c08986510866 0x3c2bc85730126) (w 0xedc021442d9822 0x13bc278811319e6 0x1040218572888f 0x10b41db81388083)) (q (w 0x15e41808041088e 0x36f2021cdd9001e 0x113e00b842d8226 0xde400c40438086) (w 0xc0402084471822 0x113c6ec800f0af2 0xecc2bc8a310086 0x1e4433b4043801e))) (q (q (w 0x1e142b843018b3a 0x19fa1bcccf30126 0x109c28b813b05f6 0x4ee27b84f10882) (w 0x19fc6308a9912d1 0x10c09d81150616 0x304421987ec8277 0xbee328813b09e2)) (w 0x4540498cf70aed 0x4ec30c82fb0226 0x2fb801e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,1144050660432199899),(6,14647012050793696116740),(7,136904634491092),(8,8670969634170376511647),(9,1387139475112747028),(10,13825720467),(11,13825761438),(12,13826023582),(16,1080970574069645424),(17,1117025214377279707),(18,145140366901257),(22,1040437629345521833),(23,9482775008147171795136),(24,1657386792661884976),(25,6107603004),(30,106663500726409),(31,106663500767378),(32,1044962120163410066),(33,76775977023997187978674363),(35,11953868503918762827842),(37,13423018121),(41,15089778950057228369924),(42,15906611389),(43,129758010237125),(44,210015244574799),(45,869297544769233049),(46,106115422937241),(47,999920628009640090),(51,13691617436),(58,14942214005766452543494),(59,100617462005913),(60,14899814553),(61,106663500832914),(62,113812473921682),(64,13208364209366475989071),(65,15200409883701489868836),(70,1720571878760570927),(71,1387144423049437220),(72,11437553315291949621286),(73,13825794206),(75,1121528811856863416),(76,52178243255081260601996605983754985491),(82,117572721930475793989894150),(83,106663500767381),(84,1049465171914481850),(85,106663500800151),(91,10182981046451145187346),(99,98966449619093),(100,8670969634170040967327),(102,8781690619463535493282),(103,8892389092256921264297),(104,1252017190694215698),(106,105565196746811),(107,106663500783767),(115,1144046262183968822),(117,128654940938292),(122,60754758146786543157821588),(126,1148550411634417830),(141,873804443334140073),(142,92367500042293),(144,126034132639500296744484900),(146,53175285961242823747539360430483111965),(150,8633995072433504403602),(152,954873085051215936),(154,1414164371814653978),(155,1080990364607701016),(156,8191340770308690305211),(157,42208039780444639670857102052558332066),(161,5192891141693441717146721598242984),(162,12986931216839401267231),(163,210015244001311),(164,1342132618984276011),(167,279805580858421058498073853958),(168,115463853326510728799469599),(169,314460346836157933510327320580),(170,999919527357005975),(171,954869236425367636),(172,860288694569083016),(182,9408897943914652590243),(183,1058466322445795523),(184,10182981076687983411221),(185,1541621599501957116888347532460036),(189,633883637795520631962732839068),(190,105563922088092),(191,105563922088088),(193,5704687645),(196,1342104577746755623),(198,72543076353791114240868498),(199,126034132481866612198375459),(203,130304208838818),(205,15237474504785585840163),(208,139651399532665),(212,10773132750418941878306),(213,9150395774467387613225),(214,7121289988698977624212),(215,140754603065563),(216,94569275629730),(217,8670969634171584471212),(218,98967590576290),(219,8633941017688607137855),(222,959374482702082101),(223,1612358492499599401),(227,10846928735012546469922),(228,10847144907794660253730),(229,10847144912193109418018),(234,100066833784994),(235,126455112851618),(236,8560226112736803233988),(237,126456052375714),(239,104466155413658),(240,116561118437440),(243,10920765254751643549704),(245,1067475172176011466),(248,9371999958214516793416),(249,1896085269292834854),(250,1144046262184214612),(258,139652204839005),(261,131953878335546),(264,128657693081786),(267,1342130966160039973),(269,1459212463790161989),(272,8518926489951012281881251255730180),(279,130857655943341),(281,77380144857964063808290984),(284,1486237360290619461),(286,1914091971288031279),(287,115463336817676664395079716),(289,8892389109849510027427),(290,6369414459848786694579663816376346),(291,139652204839033),(296,127558852665510),(297,61146779990770794055744428843531812868),(299,876635),(300,11215908654132681343016),(301,6491123774564741343056225133461536),(302,11216124835161333678124),(303,11216124835161333661736),(305,579387977797812130688010534940),(308,105564995944616),(309,131953275011240),(316,119988322814695694584037380),(317,696397),(318,8458032229392571431407925252628496),(324,4685914394219315126325),(332,127558852665547),(341,72544183153929732525563968),(344,1121509569195131033),(370,589329584920760822978772951203),(372,8634031059443645276244),(378,10404369016175146000402),(379,1878123105101922411),(381,42208039780440710551231361568617226402),(382,2576108680696839704931779102162948),(384,38387453542908282603651134),(396,1085496717511090332),(397,131954281758812),(398,139650057699387),(400,933445177185323512411352776708),(401,128657089102010),(411,9408956502805308776568),(412,112162871140533),(413,112163139592373),(414,1040432681274646678),(415,11437526295343385714710),(416,127008492503186),(417,130857387540638),(420,999907981746692263),(427,1720444884227678255),(430,122059616403602),(443,77077802650524625250238646),(444,127558852657310),(446,1144028117624897718),(450,8670969634721742938284),(454,8855509141299213754572),(456,76775645045663053291045066),(458,8670969634721742700691),(463,71939757236704607479652539),(466,77),(467,1148547113099509926),(469,579423041849148338542677835932),(472,7018411948854286449054533474811925),(474,72844901930781155238682784),(479,1724175665335251888982071854546948),(480,195719647043657),(482,1040451924338966723),(483,1468216364308684866),(487,819738703185780789),(488,115461049885357061880930398),(489,1148550411903000783),(490,121510263587013),(493,4685936919366223913033),(494,1071986469458370723),(495,8080606259921722556562),(505,75264229323048209081630896),(507,8523751527),(511,1148554810352296126),(512,1035949974851641544),(514,9445818463006825767088),(532,119860459299015),(534,999919526551707807),(535,117111814348852),(537,995412078767874228),(539,195719647174733),(540,93090424304546096995401753),(547,4706091023448837926448697735135378),(548,11806488200064876847129),(552,267915723542943004251753286296260564183308779549114418),(555,210015244394575),(556,7583785013),(557,7121267470150010355764),(558,196819494387719),(563,14027415752),(575,195720317820963),(576,1071985916682657955),(578,12396716465226540220488),(582,13423255673),(583,131955422773452),(586,27985240141),(589,14757800629119163580434),(592,8117526766917455691931),(593,131951596871792),(594,1697892797807788061),(595,126456052408487),(600,115461049606098145554186280),(626,104575551794423932041486355),(627,122059280859287),(628,14899814558),(630,13135135721761327120452),(633,7527140881267734954138),(645,5704736797),(648,14832845012),(649,1387175209643450409),(650,1148547112294277310),(669,1058450378654703779),(672,4685981960308353646633),(680,1144042955796766823),(689,6862999526923884249145),(693,77380439920279408086417561),(698,1071984270166835358),(710,1148548761762652315),(716,66524413337641),(717,90069069184355891866329122),(722,8670956115124821647541),(725,864791195288543289),(729,136355146301525),(732,4169459615447818870857),(733,122610245025955),(735,532509),(737,314470321617822834831818539012),(738,9445602264933326889115),(740,1603343596663513133),(747,8781708646508911755420),(748,1071985916682657962),(750,1080994217395060890),(755,7248240693),(756,1071985918628978861),(759,9371999958213174616116),(789,14228324473),(794,126454038732902),(795,58337681405931763935813792),(801,1085498917339250839),(806,235302065684530),(814,2039860),(816,1720444882952658975),(829,1080990366889836646),(831,122058811130002),(835,131955221053549),(843,76775977105052084324343961),(845,14351864145614343290884),(846,1603343596663775305),(847,1769969080590188548),(848,130857387499686),(849,14794631044877875544068),(850,195720250826793),(851,544994935116857380),(852,572015983461122086),(853,19932323896),(854,3514697),(855,3547457),(856,128654404575399),(857,14899855513),(859,3252489),(860,14315015698961427202052),(861,140202431078601),(862,14610163604140780027908),(863,14794640053176776130566),(864,14942204997467551956996),(865,277322145214811609954594832390),(866,14351918195407746891782),(867,3416427),(868,14610172612439680614406),(869,127243058301481241373081635),(870,1801489334609272867),(871,15089787958356128956422),(872,231453774987314),(873,3252501),(876,3456766604104390090580079209756419800803966982),(877,3186971),(878,120960977551519),(880,1035949974784377018),(881,3514715),(882,3383643),(883,3416379),(884,3219749),(885,1541591888941272553707278082113540),(886,229253677752355),(888,3252519),(891,3449129),(892,11437233557519181594646),(893,3547433),(894,3186987),(895,1080995317913796767),(898,1116994970223083585),(901,3416411),(903,1720444883825385566),(904,3449141),(906,1062978719441445071),(908,130857387548838),(909,3547447),(910,115461271264300344905031774),(911,229254751731762),(912,126455917600820),(913,1541621604640814286542195166150660),(916,128656686538949),(918,210015244263455),(919,19647332235249081842532390),(923,116560447602742),(924,3219787),(925,2576101251243215222690841496698884),(926,3219781),(927,1062978720179642575),(928,136905372475561),(930,884827),(931,434221),(932,3252551),(934,15503794326),(935,3187019),(936,886454532439454422123831173156),(938,122060556427470),(939,14462751801482010001480),(940,8670965130571285889173),(941,1080980470881747003),(943,3449173),(945,1810540),(948,113263120728136),(951,131955623305309),(952,3514721),(953,1053948976305422442),(955,925787),(956,10805797016),(960,7416419872882147139734),(962,16040648862),(963,12080996517),(965,3383659),(966,15532428756830967447588),(969,3187055),(974,3023211),(977,120960574849045),(978,106115154305177),(979,227055728476210),(980,1116999371088609400),(981,9372067517708633637048),(983,116562058264660),(986,1153058407294771353),(987,139651399532629),(991,1058466322244468931),(992,16644636824),(993,139652205445246),(994,8523395668385687912600),(995,911181903994965917928767979572),(999,122058274209947),(1001,195717969240100),(1002,1071984270166794398),(1003,11216124833512066236456),(1005,5704785973),(1007,59379802447925),(1011,115461271246282647860666462),(1016,140200014823583),(1018,195718237560873),(1022,1071985918628880557),(1024,14698143894),(1026,1116998272918429749),(1028,1148538315060330682),(1030,1085498367583641769),(1032,532525),(1033,116561924366499),(1034,1071986469458288813),(1036,1080994768224657576),(1038,104465954168979),(1040,108208232837426736717086790),(1042,1720444882952609847),(1044,16108044397),(1046,195720318378052),(1048,105563317510208),(1050,14094177265709348806750),(1052,1080992565913092188),(1054,195728505659460),(1056,1603421121025130564),(1058,4464382312605236477972),(1060,139653681234029),(1062,128657491050589),(1064,113262583857216),(1066,1153058409375342745),(1068,131957301944492),(1070,1044948926493917320),(1076,1612358492768493638),(1078,9372026955621683495024),(1080,119860593147994),(1082,1630365194897940554),(1084,569483248557709473859642834972),(1086,544994935116832809),(1088,131954818023509),(1093,110514274549911),(1096,14228717720),(1097,15705210940),(1154,8634076146023360020632),(1182,125732971005684220726517810),(1183,16710860865),(1184,864791196093849657),(1185,954862088324022309),(1187,13289054361),(1188,6752269527285920612488),(1189,1071986469458452675),(1190,14462598659850004201478),(1191,69822948220969),(1193,15503966409),(1194,7248289845),(1195,7583834165),(1196,1720444884026351671),(1197,72241951798120116884291742),(1198,77077876496054313656377531),(1199,1148547112361484495),(1200,2761035),(1201,3383607),(1202,1153058409979125913),(1203,1116992771199557683),(1204,1062978719374139562),(1205,1541621601013594069809542570573828),(1206,14499483139698522718212),(1207,140203236188214),(1208,14631469149),(1209,1071985916615409820),(1210,93695551328666912121307177),(1211,869298094726176922),(1212,999920078253678739),(1213,140203705983135),(1214,3481959),(1215,77077507489108097796423830),(1216,3088741),(1220,14228717689),(1221,1148554810352320734),(1223,199018987479114),(1224,1085496718316355754),(1225,1612358492768493606),(1226,1630365194897940522),(1227,1071985917487964323),(1228,13020446866),(1229,2711877),(1230,8634031051746929598548),(1231,1603335349118509092),(1233,1153061708312879291),(1234,102265051635863),(1235,1121523314298765478),(1236,127007083274406),(1237,4685954936513512489010),(1238,139654687866964),(1239,195719982514212),(1240,128655343591482),(1241,13208364209366475857993),(1242,745532),(1243,131955623657584),(1244,3088753),(1245,544996034964029478),(1246,3383679),(1247,32644797429120939409686569),(1248,4464364296557258113044),(1249,1058467972921188506),(1250,127558852329583),(1252,120409812099222),(1253,1148524020133961878),(1254,210015244476478),(1255,1153061708514517182),(1256,129207314800794),(1257,115465402853033813605998624),(1258,3481897),(1259,6174548027),(1260,7748667836846786652718034187632670),(1261,195720653889572),(1262,210015244378174),(1263,21542936632),(1264,3088705),(1265,544992184458739750),(1266,3449189),(1267,1148550411902787771),(1268,572023680512041015),(1269,572023679438274616),(1270,3449209),(1271,16710795281),(1273,3416421),(1274,572023680512278584),(1275,3416373),(1276,4685968442364458041376),(1277,130857454854345),(1278,1153061707843354831),(1279,8191345281054807646380),(1280,869297544769233046),(1281,1468216364308684869),(1282,196819494158374),(1283,196819964190790),(1284,14899667103),(1285,1441187618913452049),(1286,70125113998057619821199513),(1287,1720444883556876367),(1288,11363446581224343371796),(1289,925788),(1290,23892639749),(1291,1414162722144469018),(1292,107606351922296704683540516),(1293,1053964920901877919),(1294,1582186424452580546205703156662278),(1295,128655746826325),(1296,1720444882952658999),(1297,6107439157),(1298,1148554810352296158),(1299,27918278712),(1300,6107390005),(1301,72845197051658138817970329),(1302,15704367109),(1303,127006881472551),(1304,132506722296015),(1305,122059683864726),(1306,828762948092846233),(1307,113812943855769),(1308,855785096552456355),(1309,14131286953027026878532),(1310,1121528811856863385),(1311,17114456254),(1312,1153061707239137463),(1313,77380661380308926490812592),(1314,1085498367852232860),(1315,574473698252265855907775398024),(1316,8892402629444485013660),(1317,869299193969451174),(1318,70126220802705891154796680),(1319,63473212942080005790860637184259653638),(1320,93090424349585941761245209),(1321,6174548021),(1322,89464975092337560468619289),(1323,876636),(1324,140201558532279),(1325,70126220802706441380372646),(1326,4685914399168258334775),(1327,544997684500004920),(1328,876604),(1329,109962438058024),(1330,884821),(1331,4685936917166395187255),(1332,128655075156022),(1333,1657386792527667248),(1334,1657386792662171721),(1335,8855491124149307170868),(1336,549711573953680077344281624735),(1337,210563725279268),(1338,1603343596931948585),(1339,1044962120432017571),(1340,1071983718196240547),(1341,1720444884228071518),(1342,14315015703909229527044),(1343,14094370921041806483550),(1344,4523452768020284415279605908422803),(1345,1548380),(1346,8560244123836442230920),(1347,1612349146650828835),(1348,14899863753),(1349,824251651280019592),(1350,17114456265),(1351,140754603040975),(1352,122609372291223),(1353,869295344135118984),(1354,6174498869),(1355,3449191),(1356,131957301944532),(1358,13208364209366475661353),(1359,93090424309049696622772249),(1360,13577312604387119996969),(1361,140754603090127),(1363,106663500832919),(1364,864795044384964757),(1365,1603340847884443689),(1366,9408897943914652590239),(1367,140754602672239),(1368,60755606814114671471345814),(1369,14899470489),(1370,9150666052577101668520),(1371,819747501359702073),(1372,1153061707239088287),(1373,1121496923267866760),(1374,1117014763647205430),(1375,122060489261253),(1376,8633932013241084690586),(1377,16107839691),(1379,1044957722989633672),(1380,17114587331),(1381,116560715554874),(1383,70730351788226115544768659),(1384,544968543952085028),(1385,7584178268),(1386,11363464597822077575204),(1388,3481969),(1389,1071984270166532259),(1390,9408956502256828268731),(1391,136354072559709),(1393,15705358435),(1395,140754602672287),(1396,11437260581316170539046),(1397,202317723713616),(1398,102266796671027),(1399,109963645722682),(1400,116561655840826),(1401,13825720471),(1402,14899732639),(1403,11437274092115052650534),(1404,1827035),(1405,128655746875484),(1406,819754099503210553),(1407,1657386792460804169),(1408,1144036913785069754),(1409,8634076146023695663258),(1410,1040435979809480854),(1412,11585127268431583174682),(1413,1040437629546848425),(1414,13825925271),(1415,132507057873052),(1417,3187015),(1418,196819964190758),(1419,3252549),(1420,131955623305300),(1421,1703910595355922394420617379184644),(1422,1058459725174702275),(1424,1153058407294894249),(1426,864790095776915513),(1427,13208364209366475890755),(1428,140203706245310),(1429,109963377287222),(1431,7584178236),(1432,229255087276082),(1433,210015244214303),(1434,210015244181535),(1435,11437481256048577101871),(1436,7416419872882147139732),(1437,6174449693),(1438,434205),(1439,1040440927611838622),(1440,122608164495519),(1442,1703910586891928834940339568640004),(1444,206716306628649),(1446,114912656949447),(1447,11437553315291949621270),(1448,1148521271623344298),(1449,886441843551989962457528729658),(1450,104465954168985),(1451,106115624263833),(1452,1144041864204861641),(1453,131955624050800),(1454,1878054926790713394),(1455,14899667097),(1456,76775017775279960181104793),(1458,126454038577237),(1460,127007083389081),(1462,195720318345284),(1463,14647124667723489001476),(1467,119860995498074),(1469,1085496718383702214),(1470,132506923622601),(1471,1144046262788374751),(1472,1603340845535633449),(1474,14899855518),(1476,1071986469458256035),(1478,105563317805120),(1479,16710795271),(1480,136355146301539),(1481,1333096279584350225),(1483,102266125508775),(1484,132507124949193),(1485,98966247743540),(1486,9372026982009962094644),(1487,128654940856372),(1488,5704736821),(1489,1116958684661334040),(1491,1116998264529788969),(1493,999915671146381336),(1494,1153058409979633848),(1496,9150639029325103300719),(1498,1720444882952659003),(1499,136353267564664),(1500,119860994990133),(1501,231454110531634),(1502,116561118691392),(1503,116559507824680),(1504,136905171460297),(1505,13624737989),(1506,136903827873845),(1507,113261778550836),(1508,1153061708514443471),(1509,105564995936424),(1511,11363640238757300838436),(1512,483373),(1514,98966248038452),(1516,14315177848892333588552),(1517,116560447348790),(1519,1148548761762881719),(1520,136354072313941),(1522,102264782921786),(1523,10920724722354997215240),(1524,1333096279584350215),(1525,925781),(1526,93090424327064095132295193),(1527,954868678414262325),(1528,4026900517),(1530,109963243364404),(1531,7583735853),(1532,11990725945674023698436),(1533,6166585413865649138679527527186440),(1535,483357),(1536,279798025108901410170443186180),(1537,1720444884227596335),(1538,11806335077677747634232),(1542,1896077572711030825),(1543,864791194214801465),(1544,14832795821),(1545,12765570287955625025562),(1547,1085496718383702182),(1548,136355548954716),(1549,8560194582591139291289),(1550,126458065518694),(1551,8191340768108593004690),(1552,23891640325),(1553,1896074821113389097),(1555,9408956502256828268736),(1558,945890769034245210116815806546),(1559,1751954682080706564),(1560,14094393464882962882654),(1561,1153061707239137439),(1562,14967070915),(1563,864796144299327639),(1564,93696436785893249061896230),(1565,115463853326510728799469615),(1566,210015244656719),(1568,1878060973500547109),(1569,17114587303),(1570,1062978718233223331),(1571,8486331036854419472534),(1573,77380144857966264442167465),(1574,107605761446326966176481300),(1575,13825679511),(1576,131953878474810),(1577,837761893560393765),(1580,1441187619047669777),(1581,23891632164),(1582,986391685037899923),(1583,855786745148760218),(1584,1058467972988494019),(1585,7248289851),(1586,1720444883556638767),(1587,1720444884026318895),(1588,1720444884227645487),(1589,130857655943277),(1590,93696215424967663082061846),(1591,120410147938462),(1592,10201538577),(1593,5704785949),(1594,6107439163),(1598,70124486750212318741995656),(1600,128656283213930),(1601,4605276765550311644441555680910001317462802438),(1603,1720444882751332407),(1604,6715425557287482589209),(1605,1873567271356948535),(1606,1071984270166974655),(1608,932356736383549611),(1610,10404224894390134603803),(1614,120407194763411),(1615,70126220762172394527023240),(1618,122607896027295),(1619,1144046262183952436),(1620,1144016572014460980),(1622,1053962722549948575),(1623,15503966415),(1625,999899733463122071),(1626,113262181204026),(1628,1080966177230815324),(1629,210563859537958),(1633,9372026958920352137279),(1634,927845989125177494),(1635,140204377366648),(1636,104465886945433),(1637,103915929772194),(1638,121510733455532),(1640,2210970833029067331860461986643972),(1642,9408924974860211888323),(1643,11437553318590417281059),(1644,869297544769233062),(1645,112163139592379),(1646,127006948925591),(1647,127006948999326),(1649,1076489519061254295),(1650,927847638929694901),(1651,122059079737491),(1652,131406606360739),(1654,869298094726373530),(1655,130857387450534),(1656,106115154362527),(1657,1044962120969011358),(1659,127006948999314),(1661,7010591510957521100953),(1662,140200820269209),(1664,869299193969426585),(1666,127008492806297),(1667,15503966361),(1668,6936804533563641110676),(1669,1148547113099706558),(1671,941365035351441603),(1673,72846303896839356083912840),(1680,116561118330944),(1683,954873079749312593),(1691,1612349146919657510),(1693,139654084591742),(1694,1144046262184001594),(1695,9372026979811342057640),(1696,14698537158),(1698,14094456503175803027518),(1699,139653681938558),(1705,1144050660901961848),(1706,102264782626874),(1707,116560716038202),(1710,77077101602185081410273426),(1711,75264413970655471931408546),(1712,986394983572717723),(1713,9371765743541136859193),(1716,13825753246),(1719,837768498012176421),(1721,8670969634721742938274),(1723,6174449709),(1724,9372026982013385425054),(1725,13873095594086592053374),(1728,206716306726967),(1730,8191345281054606319778),(1731,139652205052030),(1732,1144016572014461054),(1734,1116994974249844828),(1737,1117021363334709368),(1741,927846539149631651),(1742,105565599989821),(1743,127008559980710),(1745,1080992568865448047),(1747,986400480124199067),(1748,927843788424183963),(1750,120410348937363),(1752,139653681234012),(1753,109963646017594),(1755,136353670168696),(1757,1148550412104114366),(1760,589330793994154389098380648603),(1763,131407344656581),(1764,1080990367292055616),(1768,126458065264742),(1770,105565599989852),(1772,999919526551707795),(1775,4259929638372363518329334689455885696635027460),(1777,128655746244672),(1778,1153061708514418895),(1779,999919528095088794),(1780,128657088397405),(1781,945862965659049147835735859294),(1782,1058450378587398298),(1783,15385080012813586153514),(1784,131955623329885),(1785,8486367065098930667583),(1787,918840439406518426),(1788,6863008542919232012345),(1789,810731503931039785),(1790,1414164371814653994),(1791,7822239241349198676025),(1792,7379517383580169338937),(1793,900819993112813625),(1795,873798943896707223),(1796,756688308402659385),(1797,7600927854263769931926),(1798,110514274582674)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2468198 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbec1b2813b1af1 0x29c209dc043001e 0xde41b282fb8ca2 0x4ec17d80168767) (w 0xbec1b2801685f7 0x2b3a09dc0430276 0xfb41dc405f80be 0x11cc2378a7885f7)) (q (w 0x113e30789968883 0x4ee09d8caf001d 0x3172227c425089d 0x304428b8213027a) (w 0x3c2bc83b28427 0x15e4518813b0086 0x25e2021c00f0276 0x242a02fc11500be))) (q (q (w 0x16ba09dc90d0bc6 0x22a21d9c20d0baa 0xba448c4455834a 0xf0c4aa88f485d3) (w 0x10a23dc8291476 0x2b0418a45938a4a 0x35e408981670b2f 0x167600785930086)) (q (w 0x18560b281671501 0x1b74219c433061d 0x59c30a8041084e 0x3c32880430226) (w 0x164c00783790b3a 0x18be67b8cf28c37 0x23dc481847b0e39 0x150223dc82912aa)))) (q (q (q (w 0x22e445e88a1069e 0x11ec46488cd118e 0x2f1c343895488f7 0x164c6bc454190a2) (w 0x15a43df4645801e 0x1b7454c85ad00ae 0x44c30a807b084e 0x10c30d859d0a82)) (q (w 0x15e00786510b26 0x59c6f6861905c9 0x15a172c0170226 0x11ea2a0c593002e) (w 0x44c0b38ca51bda 0x16042bf865f0a82 0x3c328805705ca 0x15e2c980430a32))) (q (q (w 0xb9623a84790add 0x15e4172801d0c5d 0x150600a804088f7 0x286c2bc82e508f6) (w 0x11ee007804300ae 0x11ec30085290ae9 0x10c02b857905ca 0x15e417285bb001e)) (q (w 0x15e021800f00ae 0xfca23dc2e506f1 0x17741b182dd0612 0x17a40ea85b51032) (w 0x367c23884790e7e 0x1a1c33343098b02 0x11ec18487af0a0a 0x3c02180570c8a))))) (q (q (q (q (w 0x15c227801680af 0x10c2948645001e 0x33cc1f7854080af 0x15c2bc804305ca) (w 0x15e41728017001e 0x14a4007804300ae 0xfb42b740438086 0x3c02080190c26)) (q (w 0xfc42b740418086 0x3c021861300af 0x84a020c041002e 0x5427b8425082e) (w 0x84e00d811512f2 0x3c03e8abf0789 0xc262a385b880fb 0x842ef860d0ee6))) (q (q (w 0x641a187af0ed2 0x84c007804300fa 0x27f203ec00f0afe 0x10403e80170cb6) (w 0x149c021800f0426 0x181c2ba40418086 0x15e43458de500fb 0x106021800f0082)) (q (w 0x10429683730859 0xedc67940418086 0x183c1c642138532 0x1a342968c328533) (w 0x1f62bc807c871b 0xf600a80190079 0xe7e2958611073d 0xbde17b879f15fd)))) (q (q (q (w 0x4b21e2c5b716d9 0x4b660f8c6f0882 0xdda1f6c6071315 0xedc6af43778c26) (w 0x57c58184f7003e 0xedc2b743f38d12 0x1a240af8b0309ee 0x2c0c03189a4885b)) (q (w 0x24ca220c1550856 0x20a4333444f8b7a 0x14ae53088ec88f7 0x13dc00f83b70199) (w 0x1fc0af83751606 0xe5c0f6823a819b 0x1fc21641ed84c2 0x13c40af83428477))) (q (q (w 0x14b6685860d12be 0x17a434c836d0685 0x1a04685864f199a 0x14b629685418c1a) (w 0x12da0afc15f0941 0x32bc1a145698ad2 0x6bc34c836d0aeb 0x15a432785271652)) (q (w 0x193c56e45698a4e 0x44c00b45938a4e 0x33ca223c4f1088e 0xd022cec6130f0a) (w 0x16741b9811318be 0x184c02f8447199a 0xd062b485270b26 0x32bc293823b06f1)))))) (q (q (q (q (q (w 0x12e2223c5690a4e 0x12dc220c3ef0882 0xd0422385270c26 0x4460888b028683) (w 0x181c293897b0ae9 0x2f0c0af44478682 0x2ca429384ef09e2 0x57e1a084470c0e)) (q (w 0x24c29384410aed 0xddc673812c8883 0x1104096c52707e2 0x57c28681af0d1e) (w 0x57e22383410c0e 0x57c11d857d0199 0x149c1a086071652 0x57e3ce861e819b))) (q (q (w 0x6be06685270a59 0x342c3068af50685 0x3340d783d30a4e 0x3342938400819b) (w 0x8ee3478684835f 0x295c640434186ce 0x10020d7c1af09f2 0x294c4654377819a)) (q (w 0x194c200c90107a7 0x6bc293837709f2 0x178417b43778c9e 0x24b41bb8337126e) (w 0x193c0d7890f1266 0x16320d7c527019a 0xdb411d42f78dfe 0xb5c153423b92b6)))) (q (q (q (w 0x16c4114863e86ef 0xbd617a83028883 0x2ab4579801912fd 0x6bc06685930c22) (w 0x14b62418aea888f 0x149c06684470dc1 0x149c06686e0888f 0x1a041b68698819b)) (q (w 0xecc0d945699652 0x6be0d785270c06 0x107c0848b0f1b81 0x42663084ef09e2) (w 0x33622381af0199 0x12ca0d7caad176d 0x1242c741b3817a 0x8e2223c4070812))) (q (q (w 0x10222bac21b1336 0xf63c28017007a 0x11cc6e38ac3019a 0x44c3278add09de) (w 0x12ca239c52709e2 0x11b422340c7818e 0x44c0ef444788ee 0x123c01e447786e6)) (q (w 0x111c30b403d8c26 0x2b746668477007a 0x11cc28684ab0c9e 0x149c48280cd0a4e) (w 0x8241ef4447819a 0x1a6466d8b510c2e 0x111c1b88dd90d0a 0x12ac56e8477007a))))) (q (q (q (q (w 0x193c2398ccd0a1a 0x63201ec527019a 0x1ec08b42098032 0x1e0208bc0630836) (w 0x254c06643df85d6 0xbdc250441b8a4e 0x149c278803d0836 0x149c0aa84b885ef)) (q (w 0xedc5814155807a 0x13ac203844788de 0x106c05481551586 0xbdc01e8527019a) (w 0x13bc5448728807b 0x33401e852702ab 0x222201ec03d0956 0x2db217bc3cf1912))) (q (q (w 0x250446543cf84fa 0x5b43e7441b900a 0x6cc259818d0186 0xf420f8c6112be) (w 0x31c06684f109de 0x636329852709e2 0xe7c0b68aad0411 0x19ea0b6c03d019a)) (q (w 0x6ce3dc897d140e 0x82603f8425183d 0x6cc6c682f70cb1 0x39406d85690bbe) (w 0x5bc33f84b9002e 0x824247840707ae 0x13e4066816d0152 0x149c0c685410a1a)))) (q (q (q (w 0x52054c64f007a 0x309c34485e906da 0x520b6c03d0c9e 0x2a40b68611193a) (w 0x149c0c68ccd095e 0x379a054c653007a 0xe7c104416d9b4e 0x5bc255875482df)) (q (w 0x5be054803d0a4e 0x12ac4af8dad09e1 0x2a401e816f0a4e 0x215c5c98852807b) (w 0x3d417980f68153 0x8e2bd802281eb 0x33207ac17d01e9 0x76207ac0f5120a))) (q (q (w 0xdcc344416f8912 0x334544835c82fb 0x5bc27b418d8a4e 0x101a0b7c05f022a) (w 0x13dc34284470c62 0x634089837302fa 0x33401e802302de 0x1f3a0b7c5270c9e)) (q (w 0x13c406384b30186 0x2bea063c16f0a4e 0x31e06384f902de 0x1a020c6ca890755) (w 0x8ea0d9c03d0d1e 0x31c0d9803d0c16 0x554063c52702de 0x3320aac527019a))))))) (q (q (q (q (q (q (w 0x12b40be80f509ce 0x149c5ef81550a1e 0x3d606680c70c9e 0x13dc02f811306b9) (w 0xf407a8dc70c16 0x63202fc0c70a4e 0x5542878689195a 0x33406383cd0a4e)) (q (w 0x84427740f580be 0x149c02f80f51b8e 0xd0401e405f818e 0x18ec13285da81eb) (w 0x371c39484891486 0x32b434241558d1e 0x33341328a431b52 0x55427784f70a1e))) (q (q (w 0xf3402f868f01ea 0x33401e8023018e 0x17e32985270c9e 0xe5463080171ab9) (w 0x149c01e86030212 0x1102063c05f12be 0x19fa07ac489084a 0x3d45c487fd002a)) (q (w 0x180c666850f161e 0xf40118527018e 0x33602f864f019a 0x33403d80e10971) (w 0x2c3c5c487fd0a4e 0xf402f86030a1e 0x246201ec0c7199a 0x2c4c1e3405f9a4e)))) (q (q (q (w 0x1dcc1848020818f 0x1ebc00c80170ed2 0x3361e1890e8043 0x168a070c1cf04a1) (w 0x3641bb40f58406 0x55622786668213 0x5be506819103b5 0x342c30683750685)) (q (w 0x6360ca81d482fb 0xbe344802f0d09 0x26220d9c29512dd 0x2acc31541d9807a) (w 0x8262938b85007a 0x76610486bb03b1 0x2022104cb0f12d1 0x1fc1f8812d082e))) (q (q (w 0xf42d9891a825b 0x8243d4421183b2 0x265c08681150616 0x10944e8851512ba) (w 0xf410881af0c22 0x275c480411583b2 0x141460c41af866e 0x6bc0ec803d1236)) (q (w 0x246c282811511e2 0x8208ac1d9007a 0x8600a8093134e 0x246402f815f10e9) (w 0x1e14010405f922e 0x1a2434585df0c26 0xf400785270d0a 0x45c2154021822a))))) (q (q (q (q (w 0x545818c1f002a 0x149c4fe8019002e 0x45401e8041001e 0x19f40968342802b) (w 0x3c01080150d1a 0x5601e81150082 0xf400783f30859 0x66344837500fe)) (q (w 0x17c155882918c5 0x13e456586dd0822 0x64303847a8043 0x4540078527002a) (w 0xe340208021007a 0x181c41485df12a6 0x3c29380150032 0xa6200ac03d022a))) (q (q (w 0x5f4212873f03d6 0x863ad88e68033 0x10400c8c370971 0x1a043468d0b07da) (w 0xf400780150c1a 0x223a00ac1150a4e 0x1a1200cc8a705a6 0x40c122403d86e2)) (q (w 0x175440a863c80bf 0x45e15d889c822b 0x3d2066c0cd1235 0x133448640f58472) (w 0x57e2f18874825b 0x5f647885e71195 0x6be47485e71185 0x7661bf827f1ba9)))) (q (q (q (w 0xa2a0f5c491124d 0x82616682730162 0x111419d8d0900cd 0x2ce4206840b02f2) (w 0x76a108c2eb0092 0x8ee0fe83970546 0x19a145c9710cd5 0x102c222833b0c6e)) (q (w 0x2ce41f180c1081a 0x34c0b1817700f6 0x160c1758049193e 0x103423689fa80f7) (w 0x160c03d8af307ce 0x98411d407b8092 0x29c1e4833b00ce 0x5c1f28a8481a7))) (q (q (w 0xf84205423b803e 0x3bc11d80a701a6 0xbac02480c50182 0x222c10840a780f6) (w 0x22053c0db014e 0x130c6a94009802a 0x2bcc54680d383ea 0x162c03d80db0b12)) (q (w 0x2ce203dc653014e 0x1ec25d40a782f2 0x3e405d80171c1a 0xf7c0bb804905d6) (w 0x130c0fa421180f6 0x162c29780d28477 0x84456385890b06 0x12417580f9018a)))))) (q (q (q (q (q (w 0x1ec51940c580f6 0xf8433f40d3818a 0x3140698017097a 0x3e41ef80bb02ee) (w 0x1ee03d82eb0092 0xbac024816f03f9 0x28340e781b4818b 0x1ec13382eb1a26)) (q (w 0x5640f640d38092 0x34c11b822b046a 0x344c506809302ee 0x34e02482eb04ce) (w 0x7f40fd82610369 0x5be0e889a882b3 0x6d655d838f16a9 0x7b60ef8aa9061d))) (q (q (w 0x220a108c5bd1241 0x190a11ac86f002a 0x9863a68b9901b6 0xb9467981650975) (w 0xa661f4857f096e 0x59625a816519e5 0x159a151c0171ad1 0xaae50785f908c2)) (q (w 0xaee151836d15cd 0x30b2179c68d151e 0x24e2184c9bd0dca 0x267448c430b985a) (w 0x226c3da88b2866f 0x93433c4341921a 0x1be441143438cea 0xa8a01bc0370072)))) (q (q (q (w 0x1d321aec5310a5e 0x59c559437781b6 0x2a2c0ad8ab0871b 0xe560248b5f01ba) (w 0x4c14381271689 0x23d2009c19f000e 0xb5c5aa4127899a 0xeae114826a873f)) (q (w 0x7521f1c5310545 0x10d455043e78afa 0x8bc18c885887e7 0x13bc099860f0e7e) (w 0x8be4e884250a4a 0x2bf418cc1c113c5 0x6ba205c8b91142 0x6be414883909fa))) (q (q (w 0x12e220bc6090545 0x10ae06e84bb16c2 0x10b60e8857d182d 0x174c31f843d1489) (w 0x15ba21ac60100c6 0x99c0fb443d8b4e 0x178c49b41f78afa 0x11161b282a28883)) (q (w 0x10f2223c60f0545 0xc3a21ec4430852 0xa8c1988365021e 0x33ca221ccf707e2) (w 0x18ac6db42e585ca 0x12ec0b284b688c3 0x11ce382890088db 0xa8a23bc3cb080d))))) (q (q (q (q (w 0x153c5ae436d86da 0x123e107831288f7 0x10e2250c51f1801 0x336c187443984da) (w 0xdce1b982a28957 0x241a256c4c51129 0xfdc48444af8982 0x2fac49144bd921a)) (q (w 0x13ae27d892689cf 0xa8a28ac2d91401 0x149e340868302ce 0x7222a0c60f0e31) (w 0xa8a2a7c5450a96 0xb7c67d45678c0a 0x9ae13583a08ad3 0x18fa05fc0bf1331))) (q (q (w 0x474452458d84d2 0x2d541b58363116e 0x228416688871142 0x163e1578afd164a) (w 0x268a2c9c5bd1161 0x11e4236459d8d1a 0x15fc236c3e912a6 0x7ae0f5891c8b4f)) (q (w 0x266201fc0df007d 0x132448940ad815a 0x2dfa06fc907112a 0x1fc3e244c99886) (w 0x2472264c4c90c32 0x184415144eb89d6 0x16e61368bba8b67 0xdca2ddc137113d)))) (q (q (q (w 0x15ba2eac68513fa 0x18642b845db87de 0x3c2c080e1039e 0x1322070c999002a) (w 0x33dc2ed857303a2 0x3c070801f0b02 0x1fc088401f802a 0x3502070c529003a)) (q (w 0x3c07082a319be 0xc8a00fc01f0036 0x7c3a080150086 0x3862d389fa803f) (w 0x20a433385e71595 0x54021865d0e82 0x44600a87aa8087 0x7c191c0db1001))) (q (q (w 0xa8c51881108993 0x7c17880430992 0x38200fc00f0b02 0x193c00f40438b02) (w 0x22f41a788cc8223 0x15ce26289188993 0xc8c088822f0545 0x332c5234323801e)) (q (w 0x23bc3718a7f185a 0x297432689310f92 0x9b42a289ab0e3e 0x6d407088dd1256) (w 0x162c34b8b210092 0x146c27d849116b6 0x24e417883231246 0x6d64db827f1232)))))))) (q (q (q (q (q (q (q (w 0x169e67b84b51609 0xfc45af81670561 0x20742d342b1928e 0xb8c5af89470562) (w 0x884192878c8563 0x17763278b5a8b4f 0x1e9c04145e98532 0x169a041c26d034a)) (q (w 0x1cc2fe45a7834a 0x193c007461180e2 0x288c30ac9230c27 0x194446488ff0bd2) (w 0xae413685a68c2f 0x193c34681b48573 0x34fa2d3c6170f6a 0x185c17780dd1402))) (q (q (w 0x169e2f485a704fe 0x1a0c3d284790125 0x1a341b582a50d0a 0x169c32e461985de) (w 0x2f9a2d3c6170c32 0xc2a30dc1c10566 0x9430d83410d1a 0x32e418b86bd0d6e)) (q (w 0x173c2e880330306 0x199c37a87c90eca 0x124427f871f0da2 0x201c32789190a8a) (w 0x9b413f83f510f6 0x6fc15586c28617 0x1e0c3e481e302a2 0xaae0e086f50e2e)))) (q (q (q (w 0x169c46e830b0cb9 0x185c2f4892b01d2 0x246444085e90c2a 0x28e44cc430b8c9e) (w 0x318c6904341903a 0x17a61a3839a8b4f 0x23da2d3c5a71595 0x185648988e718ea)) (q (w 0x185e1ae8ab90545 0x23da30dcac9096d 0x22e2315c8f90922 0xc2c44d44c98992) (w 0x18c602489488c5f 0x46200dc01b0231 0x2544cc401d803a 0x2ee05d8998812b))) (q (q (w 0x266205ec0bd1331 0x38c4cc40b98172 0x43e087899881c7 0x2662082c1051331) (w 0x18342d6410b8216 0x183608785968233 0xfe01f81050159 0x23c2082c2df0729)) (q (w 0x18de47383958986 0xf8e51b83e316bd 0x190e6d98a370545 0x194c32187a51ba9) (w 0x239c46784d1111a 0x2be45af46438986 0x13f447488cf111a 0x14ca321c4d10c86))))) (q (q (q (q (w 0x12ec5af847502ce 0xac406e8b55001e 0x3554322c64f05c6 0x23c432788e7119e) (w 0x3746ab464d8c86 0x12e42988cc48cf7 0x19ee3278a3f0cf6 0x29642978b5f1aad)) (q (w 0x233c326864f0cf6 0x19da321c64311e2 0x377a326c5ed06a2 0xdb4342467b892a) (w 0x130432788e68cfb 0x19fe47284cd11e2 0x7644778a3d11c5 0x1314446865d0eee))) (q (q (w 0x3c4748af109fe 0x19fa0ecc64f11ce 0x1a160ec857901c2 0x239c0ec829915dd) (w 0x4ac5fc41d98c9e 0x314410586691432 0x35bc3fa87eb10be 0x22ec3a389f3114a)) (q (w 0x22ec03d888c8417 0x23c415b82c11bf2 0x27ea343c29503b2 0x76431b446d88da) (w 0xaf434388e28c6f 0x32d2343c1d911e2 0x3674347836d15ce 0x194c509866b11de)))) (q (q (q (w 0x5447484fd0c6e 0x194c473436d951a 0x1ade45d86978986 0x1aee0ec88f10e8e) (w 0x1aec4b68b3d0d6d 0x23459a8059129a 0x1fac42f8827092a 0x1ee44be87b30c86)) (q (w 0x23c432c87b1137a 0x23cc321868703b2 0x11b4475836d86da 0x276c14086688c87) (w 0x1a1e2a289f30e3e 0x2232291c5230cc1 0x19646fc82d316d2 0x160c45281d911e2))) (q (q (w 0x1986321836d11d6 0x82a1cac1d90729 0x1ecc1ca88e70ca6 0x23ac2c1857b0cc2) (w 0x36cc1fa864306da 0x2e5a105c1d911e2 0x5421b6cc17022a 0x156a1cac2b704da)) (q (w 0x17e40404643833e 0x57400e4081941e 0x57400d401d8156 0x19640aa401d803a) (w 0x268a055c7cb13da 0x19a0aac68f0c0e 0x16f444c466184ca 0x1aee328844e8d6f)))))) (q (q (q (q (q (w 0xb4c361c65d089d 0xb4e35b85930592 0x23f416782c30d85 0xe7a361c5930b7a) (w 0xda415146e199ca 0x15ac30c842a8dc7 0x15ae2de890a8857 0x29a230cc5bd122d)) (q (w 0x113c34882b30856 0x20a42c980eb0596 0x1944215c2d30d86 0x21dc33d89288dff) (w 0x2622381c5bd0ba2 0xb4c3708653146e 0x113c15f8a690d86 0xb4e21585930dfe))) (q (q (w 0x10ae2de85d104c5 0xb92361c4170c7d 0x1bfe25d84b701b6 0xfc4072801701c5) (w 0x176c071470587de 0xc740ec4713882e 0x543288041003e 0xdd4235807c803f)) (q (w 0x181c1f689cf0c76 0x186203ec5790d16 0x133c35b4375898a 0x1c66327861887db) (w 0x44651481110421 0xc7238ec5bd1251 0x446088827f002a 0xc7c08889b50421)))) (q (q (q (w 0x1ca6266856a8223 0x29dc3a680e50e25 0x15ac414857b07d2 0xab42b684ba8e27) (w 0x3ac08881d906de 0x20a420b80e50ca2 0x113c26687128adb 0x134c227456d8ada)) (q (w 0x38c35b85db0af2 0x1c4c41484bb01ba 0x3aa2b6c56d14f2 0x44632886850222) (w 0xfc415181671411 0x1c1415646858ada 0x1c16342856d167e 0xc944a7860d0a55))) (q (q (w 0xe7c3d280eb1bc6 0x134e22784d30d6e 0x1c4c26982b107d9 0xab40e88593160a) (w 0xfbc342870501ca 0x133422742b18ada 0xac4424807d07db 0x1f638988290b6e)) (q (w 0xac623a846f09dd 0x15aa269c1a5047d 0x105c41484cd1732 0xddc2b5452b9052) (w 0x14ac26884cd0d6e 0x1754235852686ef 0x1a2c31d81110d16 0xddc22785790b6e))))) (q (q (q (q (w 0x194407541119052 0xddc14c844e8a57 0x15b4267856a8adb 0xc94397456d8d6e) (w 0x198c1778de3036e 0x194407585710372 0x16dc31e824f0ada 0x20a41bb844f0af2)) (q (w 0x1f453481111092 0x18643288a1e8223 0x113c41481110d22 0xddc227864f06ee) (w 0x6de1bb86ba8223 0x3ac19280330e31 0x6de1bb844f036e 0x6dc6f1869110a9))) (q (q (w 0x113c41485790422 0x155425441b786ee 0x2d427f8491153e 0x29a415a826d0c32) (w 0x113c32880eb00fa 0x193c388875f06ee 0x186205ac377089e 0xd6c215864f0306)) (q (w 0x1f2c33a86770a42 0x3ac0db86b7016a 0x113c2e782110ca2 0x105c0a085df06ee) (w 0x20a408886071092 0x10203ec07d14d2 0x193c00f40b58c9e 0x7e1bb844f00fa)))) (q (q (q (w 0x1c7203ecaa30575 0x140c59d4111803e 0x20a4347867c836f 0x20a4347835d1792) (w 0x26c402e8a688577 0x2cf43818b33166a 0x1adc30c865301d6 0x7c51684d10986)) (q (w 0xaec424811100b2 0x1ec44be89bd08ba 0x7c57187b30f72 0x56c15142bb8222) (w 0x2d7c5498ac702b7 0x12407582b714d2 0x18642c486b70ca6 0x196426182d309a2))) (q (q (w 0x306a15dc8290576 0x3e2169c3e10796 0xaec3944377817a 0x198c17786b68577) (w 0x18644148691098a 0x15aa177c2bb089e 0x20a417785850982 0xbbe30c82bb089e)) (q (w 0xbba254c4c10c31 0xaee15d844f0c9e 0x185a177c64f0951 0xfb2254c68b1546) (w 0x194c07542ef85de 0xaec6f18659058e 0xfb61f0847681d7 0x3ae07584c30c31))))))) (q (q (q (q (q (q (w 0x16439685bf0855 0x1ec44de8c650b9e 0x44415d8de301d6 0x4461ae807881d7) (w 0xbbc2b584d10d6e 0x113a075c0eb1092 0xdd61ba80eb0c9e 0xb8c192808314d1)) (q (w 0x186432e84910b26 0x193c10889650cc6 0x378c57180150d16 0x7c41485850576) (w 0xbbc2b583750d6e 0x29a2041c0eb089e 0x20c1ba86b70c8a 0x14aa171c0eb089e))) (q (q (w 0x84424882e305fa 0x2b8c5168619001e 0x113c2de8877107e 0x20c424801f01d6) (w 0x113c32782bb1bc6 0x170a15dc0eb0107 0x762171c7cb166a 0xbbe18b831f061a)) (q (w 0x76217ec4c50c5d 0x232a1bac31d0082 0x1a02215c65d17aa 0x13f46bb444f86ba) (w 0x17ac29089f488ef 0x2dc00380988a57 0x874120896a8133 0x2f3a10ec61f0c52)))) (q (q (q (w 0x16ba120c32b17e2 0x11c42da45558c02 0x83c6cd8a3319d2 0x15ae06e8b55188e) (w 0x1ffc46c8df30571 0xae647d883b10e6 0x15b632780151a75 0x113a2c9c64f1a75)) (q (w 0x368c2c985df0cb6 0x154449745938afe 0x175632988f68aa3 0x177230bc4fd11f1) (w 0x193c48945dd8bc6 0x18bc3bb8beb0bc7 0x1ddc4834619899e 0x18662c98619121a))) (q (q (w 0x242c32784c1122d 0x164c2ee461f8b26 0x15b630c856d0c3e 0x23ea19bc3371229) (w 0x164e47f88fd0bc2 0x177c5e084c10275 0x4ee32782e91b46 0x95612a85cd14d5)) (q (w 0xba6317864f0ae5 0x213427e85e1123d 0x19445298a6e8ae7 0x16742c980150ae6) (w 0x177c09d82e90aa2 0x15465d0865c85d3 0xba4327833703b2 0xcde327891485d3))))) (q (q (q (q (w 0x12e4344816306f1 0x177c1ae856f07e2 0x2f043e1856d05d2 0xba4327813b0bbe) (w 0x38607088908277 0xba63418c8d0d01 0x23e21bcc9570cb9 0x1edc4d6456d92ae)) (q (w 0x361a2b9c2990adf 0x240c3bb8939147a 0x3c275892714a6 0x194446685730ade) (w 0x13142dd44eb8c9e 0x1b8c15884be8adf 0xac616c82a715f2 0x23322b9c4cd008d))) (q (q (w 0x2474481865312ae 0x164e49c893b0986 0x5a22ddc9b90c51 0x35c05645dd9682) (w 0x1240ad8a8a8bc3 0x2d7c4a388b707ca 0x194c4668d7b0596 0x1344488891d113e)) (q (w 0x24ec32c84cd0986 0x17242a283ce82b7 0x220c3a6892f13b6 0x171c46683f513e6) (w 0x6642288158879f 0x157c4ed85450012 0x160c0b240099276 0x24497822f12a6)))) (q (q (q (w 0x141c29e821c8013 0x24d43338b3d18b6 0x32c37c81b90012 0x23846b1826d079e) (w 0x227c02482eb00b6 0xdfc441880f09a2 0x1d1449389f31276 0x171c46685e711e6)) (q (w 0x1424337400983ba 0x1fd458d421d865a 0x21f416585490482 0x87400488b71702) (w 0x24ec441880f119a 0x1ecc4fb89f30b8e 0x258c3dc897d15b2 0x24e42c9815b0f62))) (q (q (w 0x68432983f5093a 0x81433340099276 0x2649c85c70012 0x13aa0adc11312ed) (w 0x75c03b4205802a 0x8be2be8c4a843b 0x216a120c4db0e3d 0x3fc4d28b090562)) (q (w 0x2be40b684f100c2 0xc7c36e841f05f2 0x21bc11a87150546 0x144c42986e709fa) (w 0x13e407585b713ee 0x21ac2f3831f0cd6 0x277c1c5416d9742 0xc7c0b68863058e)))))) (q (q (q (q (q (w 0x220a0b6c089010e 0x193c43f42b187ee 0x5b65d0886b02da 0x255c48c8a510c5d) (w 0x9bc4fb831f0c9e 0x151412089128717 0x15543278915001e 0x8041c582bb1742)) (q (w 0x294c2db8dfd026a 0x1b9c13789550696 0x2fb4459424197de 0xd2e2bc85810c5e) (w 0x15e41b6c36d0b5d 0x224c48c86010d22 0xbe42f385b708b2 0x9045dc800f063e))) (q (q (w 0x16dc300836c8717 0xc7c17c85e71126 0x3c1c584590696 0x9bc18f89f71772) (w 0xdb66f88a948697 0xdb434884590696 0x40a120c24108b2 0x193c120434b80e2)) (q (w 0x193c102cbb9040a 0x2dbc0c28a168483 0x85c6fe436d89b6 0x9bc1b68c40842f) (w 0xc7c33585e70dce 0x4d41a5814886db 0x1c7c081814b1bfa 0x1b9c137849f0166)))) (q (q (q (w 0x60c18f866b0bce 0x1c0404c824509fe 0x1a8c36086df0daa 0x1b9c13787470dda) (w 0x179c21d802702da 0xa3418f866b0252 0xaec2ca89f7063e 0x29f204cc26f0bce)) (q (w 0xb340588847185e 0x9040b6871f0132 0x179c21d802715aa 0xc7c146866b0252) (w 0x1a8a04cc9f704de 0x10ec0b686d50e8e 0x2ce18f866b0bce 0x26c05980ed016d))) (q (q (w 0x9c56a8099093e 0xc7c146866b0252 0x2b204cc9f704de 0xdb435e409b81c6) (w 0x10ec014816d0a06 0x179c112831f0cd6 0x134444a40b38132 0x26d4530805e816f)) (q (w 0xe001806f000a 0x40c038814b042d 0x9bc53082450146 0x1c0435186df0dce) (w 0x10ec0b680290d82 0x179c112831f0cd6 0xd6408140058132 0x1c0c282ff0606))))) (q (q (q (q (w 0x1c7c00180b3000a 0x1b0436f87010aa6 0x5b4373826f0d46 0x10ec04c82250052) (w 0x14242f3831f0cd6 0x12001c31f0cd6 0x37f409a818509b6 0xc7c33580990dce)) (q (w 0x1c0c282f480bf 0x1b7c38f805f000a 0x89421d86a30aa6 0x9bc4da85e70cd6) (w 0xa40b686e7063e 0x1b02002cbff0132 0x19ac33383290b9e 0x140c28086c080bf))) (q (q (w 0x300c12c405f80be 0x1c6329886a80df 0x28e42b80998986 0xf5c51740b38596) (w 0x1e7c1fe81e50c46 0x1dfc4f986ad0df6 0x171c1e18b810efa 0x69443d886710d6)) (q (w 0x19742bc857f0c9e 0x3b604480850116 0x21fc16586ab1725 0x219a09ac0ed0207) (w 0x21ac076887f098e 0x52609a88570ca6 0x19645b482bf10b5 0x18a43d0846113da)))) (q (q (q (w 0x5242bd887b0b8e 0x22c09a88570ca6 0x3b6076887f0112 0x305a09ac1b9182d) (w 0x2140f2414981da 0x10f20c1c1a50112 0x26442d78b0f021a 0x1bd40b6885f0626)) (q (w 0x215c0a481b90306 0xe0a0a4c0ed0c02 0xd1c19a88630586 0x1cd442f85d912e6) (w 0x21c37a89d502da 0x60a10bc3170112 0x3b40a48217026a 0x27ba09ac60110ae))) (q (q (w 0x21fc05a886f0066 0x60c4ea87b91692 0x3b418b8c170372 0x8b40768c17172e) (w 0x282a0a4c13510ae 0x85e4ea87350586 0x2804112c5c50039 0x21fc05a82dd0d22)) (q (w 0x1ee41b18ced1692 0x1bd40b6885f13aa 0x3b460b81b90306 0x218c1928216816b) (w 0x6540ea8183016a 0x3b40ee8c170372 0x2d60a4813510ae 0x216c12886e30549))))))))) (q (q (q (q (q (q (q (q (w 0x218c15782b30372 0x1bdc6118b9303ca 0x3b404480850f42 0x2d443d81a50b8e) (w 0x21ec2e3862910ae 0x2d6044808b016a 0x3b6328809910fd 0xaec33340b5816a)) (q (w 0x189460687a0826b 0x224045887b0276 0x1ac026806904c6 0x2d4027806d00a2) (w 0x193c14c88908293 0x5242bc869110aa 0x98c2de895510c6 0x144035804d00d2))) (q (q (w 0x3b442b804f00da 0x3b442b8103016a 0x1ccc37b80a8816b 0x9fc16183251416) (w 0x216a076c65d03ba 0x27dc04b843905ba 0x213c16480a90dea 0x6942608867147a)) (q (w 0x1974328864f10d6 0x3b60ee80ed10c6 0x218c081c3251415 0x19c43bb82348293) (w 0x21e415880ed10f6 0x1b40268051016a 0x21ec034806b009e 0x52442b40ed81da)))) (q (q (q (w 0x1abc1a380771a02 0x70442d81b90f7a 0x19643dc89d503d2 0x22404280ed10fe) (w 0x13402880b510f2 0x1a4035804f00da 0x215c2cc885e8293 0x218c16d807700b6)) (q (w 0x1abc04381490712 0x70442d81b90f7a 0x19643dc89d503d2 0x22404280ed10fe) (w 0x13402880b510f2 0x1a4035804f00da 0x215c265807080b7 0x336442f859900e3))) (q (q (w 0x7a40e0885b0372 0x21fc32c87b913aa 0x21e4044808501da 0x1b40268051016a) (w 0x213c034806b009e 0xb54054414980b6 0x70442d81dd0292 0x19643dc89d503d2)) (q (w 0x22404280ed10fe 0x13402880b510f2 0x1a4035804f00da 0x218c0818070810b) (w 0x1abc02d884f010a 0x3b443f86590f7a 0x16e076887f0166 0x251c02483e106ed))))) (q (q (q (q (w 0x219c43580dd146a 0x213c42d84cd0986 0x26442b82cd056e 0x1c6157805b10a6) (w 0x22c32c85c70b75 0x1b8a042c0710112 0x12ec5af809988ea 0x31c4054c0dd1992)) (q (w 0x219a059c05b10a6 0x1344266884f020a 0x2ce059805b10a6 0x19a05ac0710cb1) (w 0x278462c40ed8216 0x133443341039b02 0x5b61758a2a8293 0x13342688867109e))) (q (q (w 0x60e02d885304ce 0x2cc42d80710205 0x1ecc00280a28207 0x99c0b640a3816a) (w 0x146427e8542816b 0x220c11a83670d12 0x1dc431385df0bca 0x19643dc87bb15b2)) (q (w 0x28c42f818310f6 0x1c404480870116 0x216c1a781028117 0x44442740a38166) (w 0x218c051888309a2 0x26a4439408b8116 0x52402d88530116 0x21c1a783888117)))) (q (q (q (w 0x2cc42d80710112 0x22c62186888147 0x218c1b3885e8293 0x5241a3838915d2) (w 0x216c0388089010e 0x21e04581b90166 0xd940ba8aa70bb9 0x19c2ed8cdf0216)) (q (w 0x22c0e783b319b6 0x99c21a8b7b0c02 0x22602d88530afa 0x220c1a3868f139d) (w 0x22442f809115d2 0x6e4059885b00e2 0x21c44140898116 0x180404488630146))) (q (q (w 0x1ef435787b112c6 0x21443d80710cb2 0xc5c1a3830c8113 0x2bdc505810310be) (w 0x1abc3d8896310b6 0x2cc25386590f7a 0x1c404581b90112 0x2cc24081da8217)) (q (w 0x22443c89bb0bbe 0x134038808b0372 0x144034806b00da 0x4bc0d64149809e) (w 0x9b419a88570626 0xd1c0ed829b1492 0x216c02d88530292 0x21ec32c87b112c6)))))) (q (q (q (q (q (w 0x177c05984a7010a 0x6e404488791376 0x1b402680710116 0x13c028806900d6) (w 0x36ea097c10b10c6 0x2445748883068e 0x42c431812f10be 0x22443c89bb0bbe)) (q (w 0x22c0dc80b310b6 0x13432c87b112c6 0x144034806b00da 0x21443d8071009e) (w 0x24412b82348113 0x2cc42d807110be 0x134131808b0372 0x144034806b00da))) (q (q (w 0x2abc4dd410b809e 0x1a3c0aa836710f2 0x13404581b900e2 0x144034806b00da) (w 0xc32097c883009e 0x282c18b80b3094e 0x21a0a4c08b00e2 0x40c1a381490c0e)) (q (w 0x1abc441812f10c6 0x21ec044810b0f7a 0x19643d88963010a 0x2be46c2408780e2) (w 0x73c12b886f0bb6 0x16c429857d0116 0x21ba081ca5709f2 0x146420884d70272)))) (q (q (q (w 0x105c33a898f0c1a 0x295c08185df0c12 0x21ec08589bd0d8e 0x1ecc3d88963010a) (w 0x21c4c98873039e 0x1ee44be808904c6 0x1ac036804d0cb2 0x1c4027805100d2)) (q (w 0x22c02d88530372 0x215c22184be810b 0x19e413680cb0a32 0x2141a3829b0542) (w 0x42c4de80b310b6 0x28c43187b112c6 0x21cc0e787bd0d5e 0x22413180871326))) (q (q (w 0x13432c87b912fa 0x144034806b00da 0x214c0dc8071009e 0x21aa038c08b00b6) (w 0x181c17440858982 0x11b42608866810f 0x214c2c0864f10d6 0x226038887f00b6)) (q (w 0x14404483f710f1 0x1ac027806d009a 0x1d0443d404d80d2 0x214c038887f009a) (w 0x193c042404d80b6 0x220c3468b2110ce 0x16c42982ed009a 0x218a026c07110fe))))) (q (q (q (q (w 0x21bc27d804d127e 0x1c443f8089001e 0x1c443f864f10d6 0x1e1c0cb85ae809b) (w 0x193c2c080e0809f 0x193c0da865c80a3 0x2d0418f81d880b7 0x36c25c866b062e)) (q (w 0xc8c1f889710546 0x19742c080510dfe 0x107403340518c9e 0x83c106810f020e) (w 0x1ae13b827880d3 0x206c0d2899f171d 0x15142c28587105e 0x206c2e38aaa80db))) (q (q (w 0x210a036c06d1086 0xb1c40f407187ee 0x22601b881e810b 0x1a2c41b87771085) (w 0x1914411408b802a 0x20cc2628289102e 0x1514348882b0c9e 0x1c432e808b1096)) (q (w 0x278a038c08b1096 0x211c01c803b058e 0xec4f1408b80e2 0x1c4423803b8072) (w 0x208c054881a8147 0xb3415b82cb102e 0x211c045882b0146 0x194c419408b80e2)))) (q (q (q (w 0x133441740a38986 0x1c405188468153 0x205a038c08b103e 0x1dc042408b89a2) (w 0x59c37180931056 0x2d7c4a383e516aa 0x2a4045803b055e 0x206c03d80a880ef)) (q (w 0xaf415f881f1056 0x1dc411803b056e 0x205c160803a810b 0xee03b8823010a) (w 0x211a03bc35d1481 0x21632e803b8076 0xde15782e1006d 0x198c34e85871085))) (q (q (w 0x193c5908833105e 0x27cc01d8071006e 0x11743c4871b0f06 0x215440b4037810a) (w 0x2fa40f382c91056 0x21401b881b00da 0x1e0c3c489f30df6 0x1c401c803508ba)) (q (w 0x2e3a01ac5450076 0x20ec14c882f0982 0xfa437f4037806a 0x133442340398b06) (w 0x130c423403b806e 0x2622036c833006e 0x105c3ea407196d2 0x133401c882e810b))))))) (q (q (q (q (q (q (w 0xdc42380351076 0x28e07587448117 0x211a01dc03b105d 0x222054c0370cb2) (w 0x134440b865316d2 0x20ec05487b112c6 0xdc423806d006a 0x2da457e40898076)) (q (w 0x134440b86530116 0xdc42380351076 0xd603680890076 0xde03d8653177d) (w 0x194c01b82bf17b5 0xee3298bda806f 0x12da036c3e50545 0x2260bb806d15f2))) (q (q (w 0x12ea045c0ef0975 0x8642cd40a981e6 0x1c0438f8b09060a 0x1b6403a809f013a) (w 0x2d3c61d815108ca 0x9d44ac882506aa 0x27602680350dce 0x2ce47583191149)) (q (w 0x54423280070db1 0x25644128355013a 0x258c41080b304ea 0x1ee43d8897d137a) (w 0x13401a86590f66 0x103407884ba800f 0x54074800707ae 0x2ce24586570046)))) (q (q (q (w 0x269421f844b09e9 0xf5c00340e180c6 0x2cc07b80e1080e 0xdc03d82e701d2) (w 0x195c01180150076 0x27fa059c2610916 0x1b457c84070896 0x122c059833102b6)) (q (w 0x8e03286570046 0x2ce05d80d701ed 0x12dc1eb83e9000d 0x1a4c57c826b0662) (w 0xb9c07480650046 0x5401d803700f6 0x1b2011c0890cae 0xf5c1f4800702b6))) (q (q (w 0xec01b807b01d2 0x2746a34089802a 0x1ee44be87b316a6 0x19643d88963137a) (w 0x38606d89c8813b 0x2240708d410545 0x19e2011c0230676 0x195c00486930bd2)) (q (w 0xe6c31c83968113 0x3841a38d4481c3 0xb9c28c835d0112 0x19643d889bd096e) (w 0x3ea044c653006e 0x2241f28403189e 0x7425d408985ce 0x22c14940eb8622))))) (q (q (q (q (w 0x20940f5871e8117 0x3ac5a940ef84ea 0x8ac2d88ae301de 0x146429984710116) (w 0xe3c316806d096e 0xec03d82e70c66 0x1ecc011817702f2 0x1ec44de87b912fa)) (q (w 0x15ec01b86530cb2 0x22c11b840481d7 0x3ac15183e5096e 0x3ae0bb82e704ca) (w 0xe62077cab5096d 0xf941a3808b0462 0x3bc28c85330cf2 0x26f407580090d26))) (q (q (w 0xb9c32b86590f62 0x5dc011803700f6 0x3ac1ae84e881d7 0x2240bc817700ce) (w 0x3ae40981b08113 0xe5c06086610d25 0x5dc0b380f70736 0x1acc1738533096a)) (q (w 0x8c088865707ca 0xdf2077c4b70183 0x8ac00e83970626 0xa4c01180610462) (w 0x101c14980eb05ce 0x14cc563846b01e2 0x194c03d82e701b6 0x30401180890222)))) (q (q (q (w 0x18606084bb01de 0x5dc29980a9158d 0x44406080ef00c2 0x272030c0230112) (w 0x11c423c8d9f0b6a 0x60400d83130a66 0x1a3c55182a28037 0x5dc06d80f68113)) (q (w 0x2741ae801a813b 0xdc03d82e701d2 0x18c01186530076 0x64403c829100c2) (w 0x19403d81b10326 0x343c204401b80c2 0x121c15140638792 0x9ac1ae869280f3))) (q (q (w 0x36c405586788153 0xd1c67485ad06ba 0x113421f80a901c2 0x2cc54280790812) (w 0x146406d80f100c6 0x195c04584b70976 0x8c4b8803700f6 0xa4c03080650ca6)) (q (w 0xa8a030c2e70036 0x18e62780fb02ee 0xa8c5a08531000d 0xf9403180f10972) (w 0xa4c03083d707d2 0x1ec17380e90036 0xa2a003c03b006e 0x194c0118007062e)))))) (q (q (q (q (q (w 0x24b453388de800f 0x23c200dc93b11e2 0x7c333402392ce 0xde2d38666803f) (w 0xee46282b9115d 0x18602680350b85 0x25b2031c04d0d71 0x13435e4079809a)) (q (w 0x14e02680528117 0x1a8a054c04d0d81 0x13403a40ab809a 0x13435f4075806a) (w 0x13436740b3806a 0xd436240c1806a 0x13436440e1809a 0x1344a640eb806a))) (q (q (w 0xd434d40ef806a 0x3601a800c81e3 0x1a7a079c03504a5 0x1340a740f7806a) (w 0xd45b740fb806a 0xd40268c828207 0x42e0268cd0820f 0x4be02680350641)) (q (w 0x29601a804d0149 0x88209cc035185d 0x293a0a4c04d006a 0x1cea0a7c04d006a) (w 0x9f20aac04d006a 0x134391415b809a 0x13401a815282db 0x5d6026896a82a7)))) (q (q (q (w 0xefa0c0c04d0dd5 0x12820c1c035009a 0x4a0c9c035009a 0xd433d4013809a) (w 0x13450e4197809a 0xd415541ad806a 0xd402682e28363 0x5ce0268172836b)) (q (w 0x1aa026c04d00bd 0x3840314035806a 0x22d40d588de80bf 0x1104499406b95fa) (w 0x24ec4dd892e8357 0x231c15b88da83cb 0x4ec0d541e79266 0x7a6305858c8357))) (q (q (w 0x30e41a383ff09d5 0x5920f5c1c112ea 0x254c3a6857b0c12 0xfac1c841659732) (w 0x32ec33b4217876e 0x88601c84ae8433 0x1972115c4c5112a 0x13ac34688f90fbe)) (q (w 0x171c115891f07ee 0x41414488d68457 0x131444a865d11f2 0x1a2c27585450d22) (w 0x8ae257822b1246 0x22541158221123d 0x1ed42574221898a 0x178c26288950442))))) (q (q (q (q (w 0x12b2110c64f12e2 0x215406f422b8c8a 0x37e34882990af2 0x247c2a281210361) (w 0xcac273861d01be 0xacc529866b11f2 0x22b432e826d034a 0x25c427588d70442)) (q (w 0x178c06fc22b093a 0x8ae2f580ee8243 0x230a116c6531225 0x8444aa42358ca6) (w 0xd8c1128cec8423 0x6c2112c2dd1402 0xa1c4df89f70ba2 0x9060d2826d0566))) (q (q (w 0x1f6090868b00f9 0x1c3448f896303d5 0x8cc136808f0af2 0x149c1b8846b11ae) (w 0x28943418bc503b2 0x694090868b0c06 0x230c03e88f90586 0x84411088ad0ca2)) (q (w 0x1944461807d11f2 0x8041b382ee80fb 0x1e2c4ca81af165e 0x9fc53a856d0eea) (w 0x248c0908221115a 0x197403e813b1242 0x1f41bc8922811f 0x48404782f311f2)))) (q (q (q (w 0xf34243840e80fb 0x7ec11881fc811f 0x73470383768243 0x19c42e83cb0242) (w 0x23e02482df011e 0xa8a06cc0d90c61 0xeec0de408f811e 0xa3c5e780af0ab6)) (q (w 0x6944e04121864a 0x6be05487088277 0x6f632c89810ab9 0x4ea053c2eb014d) (w 0x74452d413b8596 0x14a417241cd85b2 0x29a0f5c95307d2 0x35c07c40a78186))) (q (q (w 0xfac58e40f9817a 0xaa40b3809283f7 0x11c2ad409388ea 0x115c0708bd883fb) (w 0x846087830e8403 0x336450084791521 0x167434682dd007a 0x13ac14c87e6807b)) (q (w 0x8843a088348443 0xa64007422189d6 0x1f24110851b01be 0x13ac24e81d9040a) (w 0x1d041e840df8cba 0x1f6c41842059862 0x1240278a468443 0x162c3a0822105e2)))))))) (q (q (q (q (q (q (w 0x81433a85df04fe 0x3072118c4eb0a36 0x13c2f28a470092 0x8c46f582ed00b6) (w 0x19d42ef820514fe 0x146c32e827f0b16 0x127406f804100fa 0x562027c04309d6)) (q (w 0x3724178804903b6 0x234202dc58b026e 0x16c3a088fb0b72 0x13742db8411188a) (w 0x13145298667026a 0x13c3e587c90e16 0x197413f85050086 0x10403e851b0922))) (q (q (w 0x10e275849d01be 0x1f42b787770615 0xdea027c49d001e 0x137c07f830f071a) (w 0x19d418b87c90e16 0x3ba02dc51b0cd6 0xc3c03c837b0282 0x89c18b80ff023e)) (q (w 0x199c01983a509be 0x124428287c90e16 0x1c7c0d840df8a36 0x229c13682b3034a) (w 0x1514192832b11a2 0x37c33c84c90066 0x141428d8dd50922 0x1fbc52987e481bf)))) (q (q (q (w 0x16c2fd85f901be 0x28f4328803b1baa 0x3c03e84910a0a 0x13c30e84eb093a) (w 0x16e1108b9a8077 0x174444381a50361 0x9b438f8667098a 0xabc39b85450a0a)) (q (w 0x16c1bf80970cba 0x1274007807d0922 0xa64027861d09d6 0xa6401d86510086) (w 0xa6401d8b650086 0x8042a1403b8086 0x23d4192865c8087 0xec282866b0982))) (q (q (w 0x14424e8374809f 0x16e328849d001e 0x16c204bc7771101 0x18ec23381d5032a) (w 0x16dc0288601182e 0x1a442bc8667026a 0x13c01d8505012e 0x7c204bc05b00fa)) (q (w 0x9b432e40df8982 0x130448485450da2 0x104463541598922 0x5643b284dd0cce) (w 0x177c248850501be 0x37e275851b0cea 0x1b4452e826d065d 0x242405485450e4a))))) (q (q (q (q (w 0x47c11384c10fe6 0x19ac26e84df0862 0x1f2c3e4870b0cce 0x12441bf850501be) (w 0x25c59584eb0a36 0xec027805b00fa 0x13e5f582fc8077 0x1a4411283170065)) (q (w 0x12740ec804100fa 0x137c0a581ac80b7 0x1b9433c834300b2 0x2ef204bc51b137a) (w 0x16c3ed849d0c8a 0x13c01d865d0aa2 0xaec301844e8077 0x76418f866d0d16))) (q (q (w 0x197401d85050952 0x1ac418a403b809e 0xa941998335003a 0xb741b18225054e) (w 0x746f681d6809f 0x89415382a5066a 0x24f200ec2dd06c6 0x3a02dc26d069e)) (q (w 0x2f2c320400f80a2 0x25c452940518b5e 0x3e327800f01bf 0x35ca0acc4b1115d) (w 0x141419b41ad8486 0xeec259891483b7 0x156c05781290306 0x2f3c147827104e6)))) (q (q (q (w 0x1ffc19285d1050e 0x27dc4f981a509f2 0x255416186590f66 0x2bc0ed892c815f) (w 0x225c0828908815f 0x30120c1c4d1099a 0x28820edc7d10d5e 0xaf41a781db0a6a)) (q (w 0x7c62e583f283b7 0x8160e2834d0535 0x235200cce090031 0x155a110c64f0076) (w 0x180431f4225877a 0x8c603e8be0844f 0x1f449284cd120d 0x5d41e0815a8467))) (q (q (w 0x56a0bac9f310fa 0x2b6411e817514d6 0xa1432c87b30f72 0x1514195832d0ff6) (w 0x235a0bac07d124a 0x134415b889500ba 0xc7c47481750d4e 0x23e42a2807d124a)) (q (w 0x2494261822c82eb 0x5d4116c8c300fa 0x5d4192822c82eb 0x11fc13b829a82eb) (w 0x8c61188912845b 0x8f62ac82850cd1 0x23a06cc17701b1 0x36404742458b12)))))) (q (q (q (q (q (w 0x444493408f814e 0x23c2c1891f07ee 0x29c06c82451246 0x8c446b88f90466) (w 0xadc16688ad112a 0x249446182c70596 0x2040cb408f80fa 0x1de41da40a78a8a)) (q (w 0x2ddc329808e81b3 0x2492047c07d124a 0x2492122c07d09a2 0x1e2128c07d0cb2) (w 0x172c02f42538b9e 0x946047825084b3 0xa8c20c8c9101d9 0x942034c20d00d2))) (q (q (w 0x3b647480050f66 0x2492106c26d1875 0x482131c07d13d6 0x6e43f84265834a) (w 0x13344a9890684d7 0x19a2137c07d124a 0x5d62e38b6d02ea 0x19d213cc5350ccd)) (q (w 0x2f7a13ec921014a 0x251c44a428586ba 0x1b82144c8d7048a 0x91444a8b5f08ea) (w 0x2da122c8d70512 0x1f44928233000e 0x22205bc245052a 0x2261ae868f1866)))) (q (q (q (w 0x19643d989f302e9 0x5d603e8925011e 0x5d60ba80891245 0x2494268805d1129) (w 0x8ce59a88d700fa 0x2cf402c8747032e 0x1ee43d8897d137a 0x5d449382510f66)) (q (w 0x3b405b88c30ff6 0x21c2076c0b71186 0x43e29d830f021e 0x7442a086e31615) (w 0x1e411980ee82eb 0x1d1c1d28b3d11d2 0x1ec41268005137a 0x94413189f50f66))) (q (q (w 0x249405b88c30ff6 0x114c119c07d011e 0x14641ae89270a66 0x176c66d810e848b) (w 0x248c133857d086a 0x18c2ef85eb04fa 0x1d1c59e86750466 0x3b448f87fb074a)) (q (w 0x59c0a0807f0a32 0x23a43d889bd048a 0x230c12887b3000a 0x14c4493427d816e) (w 0x9f612288ad04fa 0x6e418b8cef021d 0x9741af81e315a2 0x177c2f587090e56))))) (q (q (q (q (w 0x2cf433a82330152 0xe94131823f0e8e 0x694490835d124e 0x26f4474827d0d4a) (w 0x1ec44f9800513aa 0x1fec12887b30f72 0x2dc461837f124a 0x1f404780ed123e)) (q (w 0x59c0a0807f0a32 0x18433a408f848a 0x342a030c7b1137a 0x184433a40b786ce) (w 0x1474077410f8a3e 0x23c137406180c2 0x992047c0ed123e 0x249404788f9058e))) (q (q (w 0x9cc00640ed80fa 0x3b429f825a8467 0x1abc4fb89f3064a 0x1c2416389570f7a) (w 0x294c28387470152 0x9443d98b3d0ff6 0x249404788f90462 0x24945bb823500fa)) (q (w 0x1e43ab407d80fa 0x80c11c85a0811f 0x227a076c6fd0e9e 0x133426889110072) (w 0x8d6275893a8463 0x197211cc1d911e1 0xec0ab88f7001e 0x1a4400e804e801f)))) (q (q (w 0x3c020803d03ea 0x37c32e400f8076 0xf647b801d8082 0x31aa007c03b001e) (w 0x7c3a28ce30846 0x39407187af12e2 0x33640e9803b00fa 0x23dc00782dd1402)) (w 0x3e020803b003a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,229256697700405),(2,27984879669),(3,7416460412427028340857),(4,139654621692030),(6,1787965338231652356),(7,136903426269367),(8,8670969634170376511647),(9,51176981748309780735544665969199874052),(10,2089179),(11,13825761438),(12,864783497633407033),(13,628948501844129330158283505746),(16,1080980471285186644),(17,1116994974384062515),(18,145140366901257),(22,1040437629345521833),(23,9408956499506975211710),(24,1657386792661884976),(25,6107603004),(26,1787965339641208836),(27,116561118969964),(28,127007083274393),(29,2039893),(30,1121512868334231636),(31,7158160948402228273300),(32,136903896236219),(33,520009945263151855116157540855777828536350),(35,11953868503918762827842),(37,13423018121),(38,1824007881226551300),(40,633898146676459639960510136488),(41,1842014031989407748),(42,15906611389),(43,130857454854351),(44,210015244574799),(45,1873567268337016885),(46,106115422937241),(47,23576857594774246886965252),(48,970658936744191723343129591812),(49,1747438439814627332),(51,13691617436),(52,8670884048183659610267),(53,1116992775226982457),(54,13490512030),(55,945878073062303178507988336680),(56,1040448074437304441),(58,222656339492894),(59,140754602696887),(60,1769956437951479812),(61,905329640121639065),(62,1785946),(64,14094924830806597451855),(65,15704457325),(66,1085495069048905886),(67,1153061708514525415),(68,17114734785),(69,1783467236833591300),(70,1720571878760570927),(71,277323052425806766473933455364),(72,11437553315291949621286),(73,8228144178216016732310),(74,13020446739),(75,8376949634211352837538953327755318),(76,1004412131264159927),(77,873798943896715412),(78,869295893823824020),(81,15704465499),(82,1751970081485447198),(83,8458710699116307389715012967956484),(84,1823999633479925764),(85,1805985234970443780),(86,873787398487720084),(87,8485961692200038735913),(89,220457316237342),(90,8892235973167320187033),(91,9408897950512796147899),(92,873787398689071253),(93,873797844385079445),(94,959373384130699413),(95,873797844385112213),(96,224855362748446),(98,574473698879504701157432172697),(99,1751943140833026114),(100,8670969634170040967327),(102,1117009269243183173),(103,8892389092256921264297),(104,1252017190694215698),(105,596757225156414555084433989785),(106,105565196746811),(107,106663500783767),(108,596745436616959223715289325720),(112,213860246470686),(113,106664910143639),(115,1144046262183968822),(117,217708537167902),(118,4337987688260583427149951919310364642023669794),(119,215509513912350),(120,1751936541212688388),(121,7464206541842137946257864849063940),(122,33070154573203964195338958588485237834499903291426),(123,216060678782980),(124,7859186774893921509512),(125,4169428063309506453545),(126,1148550411634417830),(129,1787979085415464964),(130,905329090500042905),(131,68623971425746554798507030023783464990),(132,855784546662342809),(133,269893900516243570783747801092),(135,115465919361877774017806367),(136,17114407065),(138,9445818464107142906029),(139,9150269673678358126647),(140,1148547663124029642),(141,873804443334140073),(142,92367500042293),(144,107605762099353860148994084),(146,53175285961242823747539360430483111965),(147,109964048670784),(150,131954818097264),(151,13909417050858192330756),(152,954873085051215936),(154,1917020),(155,1080990364607701016),(156,213861655527428),(157,544964695325745172),(161,5192891141693441717146721598242984),(162,12986931216839401267231),(163,210015244001311),(164,126941896825298849968332804),(167,945824577541351404649922805790),(168,115463853326510728799469599),(169,4685824317278831206404),(170,38386899996447790007156740),(171,954869236425367636),(172,115461049885343864050139176),(173,1032474637377022879810537750565),(175,1630372891680661578),(178,16175128777),(182,188186231035255650212670308356),(183,127007083389097),(184,10182981076687983411221),(185,188186230407953749620159610884),(186,1058472918978584745),(189,633883637795520631962732839068),(190,1116994974249844844),(191,105563922088088),(192,188182603630526434778720468996),(193,8486367065651505209446),(196,1342104577746755623),(198,100067035119783),(199,126034132481866612198375459),(201,38387564164809984169066500),(203,69293758047160790136698516317545922564),(205,15237474504785585840163),(208,139651399532665),(212,10773132750418941878306),(213,1080992561953177711),(214,72846451601416129518985397),(215,1373639670742876164),(216,566250962322759599344496967418058132234276),(217,17114652855),(218,126941897032489171771891716),(219,6107340829),(222,544994933103591460),(223,1612358492499599401),(227,10846928735012546469922),(228,10847144907794660253730),(229,10847144912193109418018),(230,1044962120096473257),(234,100066833784994),(235,126455112851618),(236,16711630906),(237,4686017981408791199799),(239,104466155413658),(240,116561118437440),(242,76775940166486703441641510),(243,9150639002940380889145),(244,5172611207365295094774907828273320),(245,127558852763849),(246,7084405511050086269077),(248,13577312596140581462057),(249,1896085269292834854),(250,1144046262184214612),(251,72846303896839356083912868),(253,129206509404355),(254,881511234578519723293373120548),(256,945824577541238800366258470942),(258,93695551342177711003418671),(260,11363739314099469885459),(261,1523770),(262,115463853326510728799494191),(264,7158192487895150117023),(265,1044962120767660190),(267,76775645045663053290987715),(268,572017632728301606),(269,1459212463790161989),(270,8486326532155280474265),(272,16711598134),(274,1603340847549063235),(275,72846488553457669969150128),(277,14462819373070820950046),(278,107605835413450544845873187),(279,77380144857966264375058601),(280,1144041310287544441),(281,14647012061241271402500),(282,17046683768),(284,12483231802),(285,1144046262184214649),(286,1603340847548932149),(287,115463336817676664395079716),(288,314470623701753341990628925481),(289,8892389109849510027427),(291,139652204839033),(297,1769974579893338116),(298,1657386790178627625),(299,876635),(300,279807394984979706045031219204),(302,11216124835161333678124),(303,11216124835161333661736),(304,132506654941337),(308,105564995944616),(309,140200014766119),(316,884831),(317,696397),(322,140203705983159),(337,1687710),(349,1917037),(361,8560248627435868070041),(375,1121500772228898869),(377,140204444573889),(379,819754098429468729),(381,1040445326933655747),(384,38387453542908282603651134),(388,124828527693225132561227858),(397,131954281758812),(398,139650057699387),(412,112162871140533),(414,1040432681274646678),(415,11437526295343385714710),(416,873802793664045225),(417,210015244501039),(420,999907981746692263),(427,1720444884227678255),(430,2089183),(441,140201558532283),(450,8670969634721742938284),(458,115463853326546462927396895),(463,104465887043737),(466,77),(467,1148547113099509926),(469,131953275003048),(472,7018411948854286449054533474811925),(473,1085498367852109997),(474,72844901930781155238682784),(482,195728975388740),(483,1468216364308684866),(489,1116991671688200257),(490,121510263587013),(493,4685936919366223913033),(494,1071986469458370723),(495,7416460405278793474198),(497,140201222922393),(499,8892380109246989394082),(502,1044952225498603715),(507,8523751527),(512,1116998272784728156),(517,55012766377003427652223028),(523,132507192058014),(525,1116998272919437369),(532,119860459299015),(533,12080840756),(534,1085496718316200105),(535,117111814348852),(537,66800973817991109363007642),(538,8892389116999288594608),(539,195719647174733),(546,113262651236539),(547,131407411994782),(548,11806488200064876847129),(554,900812289283104805),(555,210015244394575),(556,7583785013),(557,7121267470150010355764),(560,16644735128),(563,14027415752),(569,1116998273187381340),(571,6107340845),(573,1878057675569782834),(576,1071985916682657955),(578,12396716465226540220488),(582,13423255673),(583,1058449279075770522),(586,27985240141),(589,14757800629119163580434),(593,131951596871792),(594,1697892797807788061),(597,918840439607877786),(606,1080990367828926536),(612,9371810780640545595444),(617,115463336817676664797782057),(626,104575551794423932041486355),(629,17047691390),(630,13135135721761327120452),(633,7527140881267734954138),(645,5704736797),(648,14832845012),(650,869297544702009494),(657,1720444882751332383),(661,4686017992405652463672),(662,202317723713609),(669,1058450378654703779),(672,129208120107174),(679,1324112719359836199),(689,6862999526923884249145),(691,132507192090782),(692,7010586999661312336025),(693,581901339115189962309044076697),(697,11954035141503290482754),(698,3320792278522405650501),(711,810740300024061992),(713,1144050660901650558),(715,1053946778960019610),(716,66524413337641),(722,8670956115124821647541),(725,864791195288543289),(729,140203773485214),(735,532509),(746,105565263659072),(747,8781708646508911755420),(749,130857454854339),(752,873787398487744660),(755,7248240693),(759,9371999958213174616116),(774,8633950029289935356063),(776,13503521126143666995231),(777,16711991515),(778,981901279885738068),(779,119859653091392),(781,17114382531),(789,981901279884894272),(794,126454038732902),(795,14228602938),(801,1603335347977494563),(806,1720444884227727407),(831,13423296570),(835,15385093523612199698485),(843,102266729078842),(848,130857387499686),(850,195720250826793),(851,544994935116857380),(852,572015983461122086),(855,3547457),(865,72846488539946319787458718),(867,3416427),(869,127243058301481241373081635),(870,1801489334609272867),(872,231453774987314),(873,3252501),(877,3186971),(880,927847638392807577),(881,113262651236535),(884,3219749),(888,3252519),(893,3547433),(894,3186987),(895,127558852591769),(901,3416411),(903,1720444883825385566),(911,229254751731762),(912,126455917600820),(918,210015244263455),(924,3219787),(926,3219781),(928,136905372475561),(930,884827),(931,434221),(932,3252551),(934,15503794326),(935,3187019),(936,886454532439454422123831173156),(940,8670965130571285889173),(945,1810540),(951,131955623305309),(952,3514721),(955,925787),(956,10805797016),(965,3383659),(969,3187055),(977,120960574849045),(979,227055728476210),(992,16644636824),(995,911181903994965917928767979572),(1001,195717969240100),(1002,1071984270166794398),(1003,11216124833512066236456),(1005,5704785973),(1018,195718237560873),(1022,1071985918628880557),(1026,1116998272918429749),(1030,1085498367583641769),(1032,532525),(1042,1720444882952609847),(1044,16108044397),(1046,195720318378052),(1054,195728505659460),(1056,1603421121025130564),(1058,4464382312605236477972),(1060,139653681234029),(1076,1612358492768493638),(1078,9372026955621683495024),(1084,569483248557709473859642834972),(1086,544994935116832809),(1185,954862088324022309),(1187,13289054361),(1189,1071986469458452675),(1194,7248289845),(1195,7583834165),(1200,2761035),(1201,3383607),(1208,14631469149),(1213,140203705983135),(1214,3481959),(1220,14228717689),(1223,199018987479114),(1239,195719982514212),(1241,13208364209366475857993),(1242,745532),(1245,544996034964029478),(1246,3383679),(1249,1058467972921188506),(1250,127558852329583),(1253,1148524020133961878),(1254,210015244476478),(1256,129207314800794),(1257,115465402853033813605998624),(1258,3481897),(1259,6174548027),(1260,7748667836846786652718034187632670),(1262,210015244378174),(1265,544992184458739750),(1266,3449189),(1267,1148550411902787771),(1268,572023680512041015),(1270,3449209),(1273,3416421),(1274,572023680512278584),(1275,3416373),(1276,4685968442364458041376),(1281,1468216364308684869),(1282,196819494158374),(1283,196819964190790),(1288,11363446581224343371796),(1289,925788),(1290,23892639749),(1292,107606351922296704683540516),(1296,1720444882952658999),(1297,6107439157),(1299,27918278712),(1300,6107390005),(1304,132506722296015),(1307,113812943855769),(1308,855785096552456355),(1314,1085498367852232860),(1316,8892402629444485013660),(1317,869299193969451174),(1318,70126220802705891154796680),(1321,6174548021),(1322,89464975092337560468619289),(1323,876636),(1324,140201558532279),(1327,544997684500004920),(1328,876604),(1329,109962438058024),(1330,884821),(1334,1657386792662171721),(1337,210563725279268),(1338,1603343596931948585),(1341,1720444884228071518),(1343,14094370921041806483550),(1345,1548380),(1347,1612349146650828835),(1348,14899863753),(1350,17114456265),(1351,140754603040975),(1354,6174498869),(1355,3449191),(1358,13208364209366475661353),(1360,13577312604387119996969),(1371,819747501359702073),(1374,1117014763647205430),(1384,544968543952085028),(1385,7584178268),(1388,3481969),(1389,1071984270166532259),(1391,136354072559709),(1393,15705358435),(1397,202317723713616),(1398,102266796671027),(1402,14899732639),(1408,1144036913785069754),(1413,1040437629546848425),(1414,13825925271),(1415,132507057873052),(1418,196819964190758),(1419,3252549),(1420,131955623305300),(1426,864790095776915513),(1427,13208364209366475890755),(1432,229255087276082),(1433,210015244214303),(1434,210015244181535),(1435,11437481256048577101871),(1438,434205),(1440,122608164495519),(1446,114912656949447),(1450,104465954168985),(1451,106115624263833),(1452,1144041864204861641),(1455,14899667097),(1460,127007083389081),(1462,195720318345284),(1469,1085496718383702214),(1470,132506923622601),(1472,1603340845535633449),(1478,105563317805120),(1480,136355146301539),(1483,102266125508775),(1486,9372026982009962094644),(1487,128654940856372),(1489,1116958684661334040),(1491,1116998264529788969),(1493,999915671146381336),(1494,1153058409979633848),(1496,9150639029325103300719),(1498,1720444882952659003),(1512,483373),(1514,98966248038452),(1517,116560447348790),(1519,1148548761762881719),(1522,102264782921786),(1525,925781),(1530,109963243364404),(1531,7583735853),(1533,6166585413865649138679527527186440),(1535,483357),(1543,864791194214801465),(1544,14832795821),(1545,12765570287955625025562),(1547,1085496718383702182),(1552,23891640325),(1562,14967070915),(1565,115463853326510728799469615),(1566,210015244656719),(1574,107605761446326966176481300),(1577,837761893560393765),(1581,23891632164),(1587,1720444884026318895),(1588,1720444884227645487),(1590,93696215424967663082061846),(1593,5704785949),(1598,70124486750212318741995656),(1603,1720444882751332407),(1605,1873567271356948535),(1610,10404224894390134603803),(1618,122607896027295),(1619,1144046262183952436),(1620,1144016572014460980),(1625,999899733463122071),(1628,1080966177230815324),(1633,9372026958920352137279),(1635,140204377366648),(1642,9408924974860211888323),(1643,11437553318590417281059),(1645,112163139592379),(1646,127006948925591),(1647,127006948999326),(1654,869298094726373530),(1655,130857387450534),(1656,106115154362527),(1662,140200820269209),(1666,127008492806297),(1667,15503966361),(1691,1612349146919657510),(1694,1144046262184001594),(1705,1144050660901961848),(1712,986394983572717723),(1713,9371765743541136859193),(1721,8670969634721742938274),(1732,1144016572014461054),(1737,1117021363334709368),(1741,927846539149631651),(1742,105565599989821),(1764,1080990367292055616),(1768,126458065264742),(1780,128657088397405),(1782,1058450378587398298),(1783,15385080012813586153514),(1784,131955623329885),(1787,918840439406518426),(1789,810731503931039785),(1791,7822239241349198676025),(1792,7379517383580169338937),(1793,900819993112813625),(1797,7600927854263769931926)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2468198 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a00ec13d0689 0x193c01e400f8c9e 0x7542a0401f8076 0x7c0ab800f088a) (w 0x1d1201ec03b0c9e 0x50a027c6011632 0x15c432d865f0af2 0xc5c01e82ef031a)) (q (w 0x194446081570cd6 0x245400f804f12e2 0x193c020807d0076 0x16dc3a2403d801e) (w 0x1f4027803d07ba 0x193c020803b122a 0x4c2678046807b 0x18c02980f10e86))) (q (q (w 0x1c7c4d783a50932 0x6c44f989f708f6 0x13ac120832d0656 0xacc07d891913ce) (w 0x1514460894304da 0x55c455803d0ca2 0xec3fb801f06fe 0x1f4007822105f2)) (q (w 0x1d12007c64f0082 0x3e007801f8576 0x1f201ec74500f9 0x3e3278041001e) (w 0x1852020c51d07b5 0x1f2027c03b001e 0x16c5d540df802a 0x1f242248bb50a32)))) (q (q (q (w 0x230447b80050e62 0x3c0ec86510c9e 0x26d202dc4eb0076 0x5402740fb9b3a) (w 0x472027c05b0c9e 0x14740c9405b85da 0x3c01d8020827b 0xc7c15d866c8043)) (q (w 0xc720a1c00f03b2 0x50c17981f50e82 0xec460800f03b2 0x184c327804f12e2) (w 0x3c02d81d88287 0x23042758bad009e 0xec0a1804f0d22 0x1a442bc80870c9e))) (q (q (w 0x82007c143009e 0x3e328800f0c9e 0x58c27b87590159 0x1ff42eb402182ce) (w 0x13e060879a8077 0x16b202dc0b90159 0x364a043c5af00d2 0x5401e40c1801e)) (q (w 0x50e1ae8b5e807b 0x108c23780d7097d 0x25ec1ee82a306ba 0x237c08b890082af) (w 0x106a08bc00f181e 0x58e00782950ca6 0x18ac33586531b39 0x58c47b41678c2e))))) (q (q (q (q (w 0x1c7c3d984c30cb2 0x238c00a827502ce 0x50c5c641638a8a 0x1145fd414391a2) (w 0x50e0b1814282cf 0x23ec2668b7d11e9 0x17520a1c0890286 0x58e04488bd0986)) (q (w 0x64e0448165024d 0x28142318b370bfd 0x1e4c08181c3150e 0x22c38f897d12c6) (w 0x1ecc3dc87b100c6 0x1964196832b0b9e 0x2014136866b0cce 0x5403e867111a2))) (q (q (w 0x6c600785450fde 0x6c40e9c6030509 0x185c0b1819311f6 0x165430e81430112) (w 0x2244804143802a 0xa8a0a1c00f0286 0x40427041639462 0x6c64bd82a28327)) (q (w 0xf20ecc00f08c1 0x123407d41f58b6e 0x8861bf801500fa 0x9064788adf13ad) (w 0x50c00a80fd0442 0xd2434440fd801e 0x2dec2be81d506ba 0x2e5c0ca80650852)))) (q (q (q (w 0x180c2d7801501fa 0xe9a032c1f50232 0x337c0b18bdf07ce 0x1941ee897b06ba) (w 0x12da032c1f50c06 0x8a40f440fd86ba 0x11a42c885b10c7e 0xdfc30183e508de)) (q (w 0x3c03281f50286 0x46457a82a28233 0x180c1ae868901fa 0x1304544890e81fb) (w 0xdcc00786531236 0x466301835d0d12 0x50c08c800f0481 0x3c1e94119802a))) (q (q (w 0x50c00a8adf0232 0x3ec03e4119801e 0x262207dc37f002a 0x58e0078461020a) (w 0x1f427e89d70d2d 0x3ec0a18119002a 0x118c2ff40fb8286 0x40c0e18a8713c6)) (q (w 0x1ee44be871f040a 0x65632c87b112c6 0x1f4c1b98a8d117d 0xd41ae81810d12) (w 0x22c3cc819504ee 0x1f9439085cf009a 0x16541928329064e 0x27cc00a807d0ce2)))))) (q (q (q (q (q (w 0x5403e8745136a 0x65651188b8806b 0x65401a8a231189 0xdfc20d801500fa) (w 0x187420d8a27001e 0x774032814306fe 0x3ec0e9811901fa 0x4fa01ac00f0c06)) (q (w 0x55c033817f017e 0x16b404383070832 0x1a244bd83dd0b5e 0x33c00a85110a5e) (w 0x7d407d803501fa 0x56301814306fe 0x6c400a8cd503f5 0x194c30181f501f6))) (q (q (w 0x53464a4015806a 0x38201ac4dd09c6 0x82032c72d0686 0x4606481130022) (w 0x27444e180210545 0x43401d8d608043 0x107c01085a48077 0x90c608803b09ee)) (q (w 0x304401040bf835a 0xe12010cd730076 0xecc086831300aa 0x1561ee8a49041e) (w 0x35cc01d80210865 0x42010c0bf00aa 0x840d685671822 0x2ec2f040118486)))) (q (q (q (w 0x90c0088c351ac2 0x3c48d85050802 0x4040a0837a8023 0x1b4436d80a116be) (w 0x151407f830f00c6 0x137c18b8327074a 0x1f24385866b18e6 0x1414405837f0f96)) (q (w 0x8d428d849105f2 0x321c55e4021801e 0x8600782350042 0xd1c1cf87db1195) (w 0x146c643867911be 0x251a01dc00f00fa 0x2d04299837b08ea 0x137c18b80ff061e))) (q (q (w 0xec3e4870b0cd6 0x1f4248851b0042 0x141411a837f0022 0x2df4496801508c2) (w 0x3c48d84c1121e 0xdfc48d850508e6 0xbac0254011801e 0x3c496402183f2)) (q (w 0x156007889c8077 0x246a050c00f1195 0x3c48740bb801e 0x3260078698817f) (w 0x1a52067c00f0ca9 0x3c34940fb801e 0x3fe007893681fb 0x24ca080c00f11bd))))) (q (q (q (q (w 0x3c4804119801e 0x536007880a8287 0x1f020abc00f1169 0x3c5d1417f801e) (w 0x6b60078ba6832b 0xba0d8c00f1aa5 0x3c066402f801e 0x5f6007817c819b)) (q (w 0x6a0e9c00f1721 0x3c011401b801e 0x2600780088047 0x331a0f4c00f0b25) (w 0x3c0f241f5801e 0x1ae007806a83cb 0x79a0fcc00f0835 0x3c5d841e7801e))) (q (q (w 0x209400187c8801f 0x16e06b805a8007 0x2c940fc810517e9 0x81645e82d11112) (w 0x7e2110c4f700f9 0xb344478b25020a 0xb1c0938205058e 0x37419e4105840a)) (q (w 0x81620b880c824f 0x55a114c58f02ad 0x358c11a424194c6 0x9166ff80ba8487) (w 0x8e2128ce01017d 0x83c034425b8ac6 0x49e16f812680d3 0x1da107c2d51c15)))) (q (q (q (w 0x160c0e640778d1e 0x6060148180839b 0x282069c58301a5 0x7ac5ac42638816) (w 0x54e1d2815283d7 0x4a106c2b70419 0x107c03e40018002 0x996213807c8027)) (q (w 0x1f2137c52500f9 0x14a403e4273884a 0x44e089807c84ef 0x1f2086c10d00f9) (w 0x143403e427d8a1e 0xa2e210807c8513 0x1f2146cd6100f9 0x13bc03e428f89e2))) (q (q (w 0x1f627a807c8523 0x21a149c4d50a65 0xfbc10b408787ba 0xd63258034842f) (w 0x97a000c2710001 0x5400f406f80de 0x1412d425f81be 0x394659429984fe)) (q (w 0x44421542a186ba 0xa9605084cd117e 0x26ca154c94b03f5 0x22a155c54d0be2) (w 0x1b8c0bd42b18206 0xace26080be82f7 0xae602a812702ad 0xafe13b826f0545))))))) (q (q (q (q (q (q (w 0x7642608261017d 0x277407742c1893a 0xb1e33b85f70e5a 0xa3a168c4110521) (w 0x840fb42d5857e 0x58425f402184ce 0x18342cb83ef02ba 0x5860fa8b5e82bb)) (q (w 0xa3a0fac2b500a9 0x2c3415341f7851a 0x9fc1658228856b 0xb76086807c8597) (w 0x446080811105ed 0x99c24486c30189 0xb4c07c42df8b12 0x12408084c311aa))) (q (q (w 0x12413381ff0322 0xbdc1578589016a 0x2d60fc806b0202 0xbdc035803901cd) (w 0x380c05a81110202 0x130412240b58202 0x44613985ac81f3 0x1f20c8c0db07bd)) (q (w 0x123c09f80b904ca 0xe465340b9821a 0xadc152813f9c06 0x8f2122c0b500d6) (w 0xe40d8423d93e6 0x1ddc06f42d380d6 0x1ddc07f42e181fe 0xb9612282e085c7)))) (q (q (q (w 0x6c43bb82bf1a0d 0x916172824501fe 0x2d417b81f50141 0x19d40e789c483eb) (w 0x12e404e8519017a 0x28c41f78cdd0546 0x21a401d857d0dfe 0x90c11e87830f92)) (q (w 0x16dc03581f9055e 0x9140e981e70142 0x3341fc808903ea 0x7d412281f9017e) (w 0x31f411b81fe813b 0x12ca024c0490b12 0x27458780c30ec6 0x99c02480cd0b6e))) (q (q (w 0xeec157806b03f2 0x1bfa04ec1f5048a 0x9e433a40c39a0a 0x1dd44f289bd036a) (w 0x16dc05a81e7105a 0x90c04e80a1029a 0x1d1413e80b8813b 0x19a418b831f0472)) (q (w 0x16dc04e8b0f02f2 0x7e40fa82450142 0x99c02480bf01f2 0x1ac0fa8245055e) (w 0xf62db803d03f2 0xabc13380491c05 0x1ac0fc81f5048a 0x984062403d807a))))) (q (q (q (q (w 0x7d426682510b12 0x4fc03581f904ce 0x2d415b82a503ea 0x4c033404980d6) (w 0x19da04ec5ad0766 0xb7a05ccd37052e 0x44203fc0d300fe 0x93c01840cd8c1e)) (q (w 0xc5c3e683a115b2 0xc62f2866b0cea 0xfc42a081ef0dfd 0xe6c1d08239088a) (w 0xec3358317063e 0x14fc56981190062 0x3f405f80ff02d6 0x172c2e681728063))) (q (q (w 0xc429c851f0cce 0x3fc0a680e906fe 0x2cd412c4031967a 0x17ac4de8bf70cce) (w 0x150c4fc876b0bda 0x8ac33a40d3967a 0x8aa074cc69166a 0x444151413f8bda)) (q (w 0x177c0d5813f0282 0x3a43e68ad915d6 0x44607f80bf0906 0x4440b5cbf700f1) (w 0x2cf4069850709fa 0x3fc05f8483029a 0x17342f3823881a7 0x141c1478079010e)))) (q (q (q (w 0x4460a684f90a12 0x8e404384450955 0x9cc0098111152a 0x177c0d5813f0b5a) (w 0x147c28d851901fe 0xa8c66d82108223 0x9cc1328013088a 0x5a20bcc3dd0b5a)) (q (w 0x2cf403c41ef8226 0x199c2e585cd03ff 0x12405080ff029a 0x1424283816a8457) (w 0x28407f814d0456 0x14b405f416b8092 0x31a43e68ad901fe 0x1474088816b01de))) (q (q (w 0xabc01880d30a3e 0xf40fa81f900d6 0x12407f80b50142 0x116407f40318486) (w 0x44602482e081a7 0xb4c0fa40318062 0xc602486710062 0x12401881110469)) (q (w 0x4460bb81908063 0x3120b5c0051915 0xf40fa807f0b12 0x1ac0fc803104ce) (w 0x1e0c3e480b880ff 0x28405a854d047a 0x3c01d808303ce 0x5f205cc2430092)))))) (q (q (q (q (q (w 0x30a062c0490106 0xa3418741918afa 0x64423580170526 0x18fc2ed8393071e) (w 0x99c0bb8417045e 0x2b6c0ae40178afa 0x15f402b84450546 0x1ac01880b9018a)) (q (w 0xafc0f7405783f2 0x105c3a280db06ca 0x2e4062801700ae 0x7d403581f90106) (w 0x5e0188049007a 0x2dec21a8b4d044d 0x2e6133857d00af 0x44a062c9b504ed))) (q (q (w 0xc5c0628169136a 0x36c11c8445072e 0x159c302816b02ee 0x2a1c15840c58bbe) (w 0x2a5c2a285cf0da2 0x146c3a286750f96 0x67c0e186ca82bb 0x1c0408185fb040e)) (q (w 0x28a4054808b02ba 0x57613685450da2 0x5742e881a70ab1 0x5762a283a513ca) (w 0x11dc59a834300bd 0xe94020815d0f96 0x5340db851b0a8a 0x17ec0e2821880bf)))) (q (q (q (w 0x252c1dc415d86b6 0xf64078809504ca 0x5a65038a8707ae 0x3e20b5c2650b59) (w 0x35c14680ad017a 0x1f24002823907ba 0x1fc05f80a103ea 0x2b601e816b0092)) (q (w 0x2cd4077874700f1 0x17c59e815d015a 0x3142a28041074a 0x99c050814d016a) (w 0xec2ca8243017e 0xc403f80170172 0x7e403581f5007a 0xc40448049055e))) (q (q (w 0x2924146401783f2 0xa32018c10d02d6 0x17d4209403d85f6 0xa42024c5a30b3e) (w 0x2644a3407f84e6 0x27d2044cb5f16aa 0x21244aa40998a36 0x22f44f488b8815b)) (q (w 0x44c2b340b5973a 0x4c03e80318062 0x2e626683c680fb 0x17f205ec2710465) (w 0x62c0e3404f809e 0xe243eb8386818b 0x3e62be805081af 0x26220bbcc3b029d))))) (q (q (q (q (w 0x31343f241918072 0x9e01580270052 0x151c2e081a30ab1 0x23dc64388d48053) (w 0xaf40f0402b8986 0x258424241a397b6 0x57c28c82d0834f 0x9b459841e794f6)) (q (w 0x7be46e88c91256 0x7aa0facdfb0451 0x85c1dc41eb8b06 0x44c151421784ca) (w 0xafc10cc07f051e 0x146c26685748457 0x29ec0af8a5f187a 0x26f43d986c71162))) (q (q (w 0xc220afc6590f62 0x5fa117c49109f6 0x444036416f82de 0x1b8c15a406d928e) (w 0x8ce15980ba8223 0x37416d809316ad 0x24e0ec8b5f128e 0x8de0ec82611311)) (q (w 0x8f628e85f513e9 0x764121c0071311 0x99c2be8a4c848b 0x83426988a2849f) (w 0x966587803084a3 0x4a44224261821a 0x8e2094c32d0cd6 0x18040bc427186c6)))) (q (q (q (w 0x8141b4856884f3 0x12e127804b03a2 0x2ea06cc0d919d9 0x115c57542058582) (w 0x15209fc0ef027e 0x2a0c676416182c2 0x18040bc808709fa 0x231a127c5b70576)) (q (w 0xc3c014810d04b2 0x1d14284831702da 0xd8c12786670cd2 0x228418e8ca9074a) (w 0x27cc1bf88c90fca 0x12a127c6590f66 0x2324127804b839a 0x13c1c089d2839b))) (q (q (w 0x273412b866b0686 0x1dc427e851b0132 0x1ec44de872d0f76 0x5ac01f404f8cb2) (w 0xa8c6f681ed013a 0x3340188601085e 0xc606785b70576 0xb1c052835101d9)) (q (w 0x27cc46384ed047a 0x1ec44de872d0d8e 0x199c284806300f2 0x1ecc40883a50fca) (w 0x2d0410c403f8cb2 0x67401f86010faa 0x27cc1fa857b1432 0x19a418b84f91142)))))))) (q (q (q (q (q (q (q (w 0x199c284808b162e 0x1ecc1d287e51022 0x13c0188bf50cb2 0x33c24e831d1952) (w 0x22f446488cd0abe 0x13642d14031839a 0x61c0c287a70092 0x18c0c0874f0016)) (q (w 0x316c53084370256 0x231c5cf82bb026a 0x204401881dd085a 0x1ecc3d889f30d8e) (w 0x232446687e50cb2 0xf2018c1cd117a 0x5e429d8069089a 0x231c223806702f6))) (q (q (w 0x44c08683ab042a 0x33b4186816d03ce 0xc74654850706c6 0x13e430e837f01fa) (w 0xc5c3d889bd0d8e 0x19643d986690256 0xc43bb8a130b8e 0x19201ec7e5119a)) (q (w 0x7c42f580630a6e 0x22f43e388111542 0x23343f288a1007a 0x1ec44de87b915b2) (w 0x171c32c86690256 0x4fa01ec0311426 0x2044326852300f2 0x140445d802d117a)))) (q (q (q (w 0x1ee456c87e5025e 0x19e2032c7b1137a 0xd5c09e8c3d02a6 0x1a63f2802d1176) (w 0x36740f3822b118d 0x4ac01e806500d2 0x1ec436389bd0cd2 0x284c32c84f90f66)) (q (w 0xc646680310b8e 0x48c1a184cd0085 0xc74085851b166a 0x1f942e784fd0cd6) (w 0x26f401888b9119a 0x19643dd87710f62 0x22f201ec74506fe 0x23342af803d009e))) (q (q (w 0xd540a88176807b 0x18040bc88bb15da 0x157c2db82bb0b7a 0x23244b189bd1172) (w 0xb742d483108087 0xd1c0bc8b0f021a 0x8fc463814f0c02 0x2cd40b682230052)) (q (w 0x4ac18e88bb0a0e 0x199c33484f9062e 0x1f942af837f0086 0x27cc01888b9119a) (w 0x26f43dc89d50f66 0x232445086590f62 0x9f410c4029807a 0x17f461d8aed013a))))) (q (q (q (q (w 0x16f42e780630f26 0x26f42af85b70576 0x13e2ef80cf12c6 0x1965cf8b0f010d) (w 0x13e46ce822b007d 0x13c333866901aa 0x19dc4ee84a50a32 0x13244088a2119ae)) (q (w 0x232401e8029117a 0xc445c88cd0fca 0x19643d88963137a 0x95450c40299142) (w 0x3ac0b68b170446 0x141c61e8b35063a 0x31a43dc8ad913e6 0x1f9446687b1137a))) (q (q (w 0x1ecc2e386690256 0xf650988a10cb2 0xf455085371441 0x26f401485c71426) (w 0x19643dc87b115b2 0x2334067849d1142 0x42a014c0311172 0x1dc441285430246)) (q (w 0x19ac3d887bb137a 0x11f427e851b0cb2 0x16dc15d85cf044e 0xc445c88cd0fca) (w 0xa4133837f0afa 0x30ec11681c8807b 0x1bbc13a83550122 0x1ecc4f9807902da)))) (q (q (q (w 0x19643d88963137a 0xf601e8744807f 0xa74125818b0391 0x1bcc25c80cb18da) (w 0x288433b804d0a32 0x1ec44de89631022 0x23343f2855f0cb2 0xf426488bd1172)) (q (w 0x232401481dd0062 0xd1c2d484f2807b 0x19c0a7810d05ba 0x180421a8c3b02f2) (w 0x156445d88c70c92 0x8541118bd118b6 0x4ac2838b35007e 0x10c333866909f2))) (q (q (w 0x1ec44f989bd12c6 0x1f942af86590f66 0x99c1bf88c91172 0x10e464857d03ba) (w 0x19421b81810ab1 0x13e445d828f021a 0x13c333822d01aa 0x19dc4ee85190bbe)) (q (w 0x26f44b188111442 0x1ecc3d884a513e6 0x232445c87e50cb2 0xf402184c9117a) (w 0xa40ee8031119a 0xa7c33984e4807b 0x1bc420a854f0536 0x4fc075873901ee)))))) (q (q (q (q (q (w 0x191c324854902a2 0x87c62d86a70c42 0x1c2c4f985c70446 0x258c3dc8ad90f66) (w 0x19643d889bd18d2 0x4fa021ca130a02 0x10c03c803f0a46 0x1ee456c852b0a02)) (q (w 0x4ac3d889bd18d2 0x284c2e386590cd2 0x88c39e8a188087 0x141c59a803f027e) (w 0x1ee456c89f3099a 0x4ac3d889bd18d2 0x171c32c87b30cd2 0x146410c403f9426))) (q (q (w 0xdfc51080b51b3a 0x26f43348043007e 0x284c32c84f90f62 0x77401e861d0b8e) (w 0x233401888b90052 0x157c067849d0fca 0x152c52a81fc8053 0x78c0e5800b0002)) (q (w 0x2e0d2823f04ba 0x146c4e6810f13b1 0x14054872b0f32 0x6dc2de85d10b9e) (w 0x27cc4fb89bd004e 0x157c32c87b30f62 0xc614a837f0052 0x3bc0818521020d)))) (q (q (q (w 0x2b441ca81bb0cca 0x27cc0d2800b03c6 0x26f43dc89d513ee 0x1e42de87b112c6) (w 0x9740458b170de6 0x6dc2e780a90e12 0xf62e886590f66 0x13f42a184d102e5)) (q (w 0xe5407784570a42 0x94403c803d1146 0x9c2e885cf036e 0x27544de89630ee2) (w 0x1ec43dd89f313ee 0x196401887b30f72 0x157c067849d06fe 0x83401e40318052))) (q (q (w 0x27dc4f988a70016 0x258c4de87b913aa 0x2a438486f30f62 0x1ecc0db808b162e) (w 0x288c2e885cf0cb2 0x1ecc4f989f7004e 0x1274018855f0cb2 0x9e3a28029019e)) (q (w 0xa1c08186650761 0x11405e80010276 0x27dc2cc81a50fa6 0x2ac36f808b0e16) (w 0x27cc3fa8747036e 0x2442000c6590f66 0xdfc5fd800116fa 0x1ee44ea81a5093a))))) (q (q (q (q (w 0x203c0db80a90e12 0x16b420887f50e8e 0x24d449c86010b6e 0x19643d989f30d4a) (w 0x4844814001916e 0x27cc4fb81a50002 0x645b86590f66 0x13e41dd87a30275)) (q (w 0x21f433381bd0c92 0x9c45b81a50002 0xaea000c029019e 0x1d14013c5b700ae) (w 0xc6133857d02ca 0x401881eb0259 0x114c58682ac8063 0x330c03c80ef03a2))) (q (q (w 0x148c2e7834706a2 0x201c47f89550292 0x16b201ec747036e 0x18ec0b2803f88ce) (w 0x1d1400f85b70c02 0xc401e857d01f6 0xa43d889ed137a 0xe425140318002)) (q (w 0x8c40188658807b 0x9e433f40018002 0xc62db82bb16fa 0x2862021c4551431) (w 0x22c0d284cd162e 0x5941d2832d0482 0x27cc61087470cd2 0x11624e86590f66)))) (q (q (q (w 0x33c00080290062 0xfec50c4031863a 0x177c0bc85b71702 0x2fec070851d0cea) (w 0x1e4c3848b17021e 0x24c403180a90116 0x1d1c1d28b3d047e 0x27cc4ea89bd0d4a)) (q (w 0x6943d987b90f62 0x201c43688b30cb2 0x157c067849d0062 0xc61bf80010052) (w 0x1362db82790575 0x5940bf82bf0185 0x14744fa404f8afa 0x8340bc80e10bbe))) (q (q (w 0x258c03188ef166a 0x1ec40948005137a 0x237432c826d0f66 0xaec2e885cf02ea) (w 0x24c202bc8070b6e 0x2cd410680610456 0x1e427c802d11ba 0xe9459e866711de)) (q (w 0x144de89630e8e 0x196440387b30f62 0x4014804f00ae 0x9a431e40318062) (w 0x119c0284057822a 0x18042d680570af6 0x114028c5b70576 0xc4067802901f6))))))) (q (q (q (q (q (q (w 0x27cc4fb8120808b 0x23fc32c81a50f66 0xa406780451166 0x3ec02840318062) (w 0xfe01f863a808b 0x13e0188001009d 0x4b2028c0cd0545 0xc6018804f007a)) (q (w 0x2c5c50c804d0089 0x1d1c59e87f50116 0x69432c87b313e6 0x33c24e88b71b12) (w 0x203c49c80010052 0xc41fa82310062 0x1ddc000c0310342 0x6942668a188063))) (q (q (w 0x19643d989f302be 0x2cf4283808b162e 0x127441481351842 0x2fdc4f9861d019e) (w 0xa400086590f66 0x28641158c52807b 0xe94067849d07ea 0x11632c87b313e6)) (q (w 0x2c5c02284cd0085 0x19a427c832d0116 0x171c50983a51842 0x47401880cf093a) (w 0x19643d98bf713e6 0xc601e80290002 0x234c314853701d1 0x23d4384802d00de)))) (q (q (q (w 0x1334054807911ca 0x19a419681eb074a 0x2b644de8c2117ee 0x1ee43d889f3000a) (w 0x171c50986590f66 0x401881dd12ae 0x187400440298052 0x2da000c0010052)) (q (w 0x294c09a88ff06ba 0x1412f88ef09fa 0xa9406f86590f66 0x406f87770002) (w 0x19a411185588003 0x49433540298ba2 0x29c03a83290e12 0xc62a28081011a))) (q (q (w 0xd4c25281af01ad 0x1ef43578031028e 0x12542a289f30052 0x1ee44be808d0f66) (w 0xc632c87b1137a 0xf60f785c70d0d 0x7ec1dd83c51295 0x11626881708087)) (q (w 0x4e405884cd0049 0x2fec508826d0e3e 0x27dc4f981a50016 0x1ec44de87b913aa) (w 0x1c1c37786b500c6 0x2cf40458b1700f2 0x19643d983a50e8e 0x13f408781068017))))) (q (q (q (q (w 0x964de851b04ae 0xe8c16c83630681 0x1ffc13680bd11b2 0x99415f8220809b) (w 0x2362027ca7f012a 0x21e4009820d1bee 0x13c28c851d0442 0x151c09c8261021e)) (q (w 0x94026871f15c6 0x22c3ca800b115e 0x1d1c475807900c6 0x26f44b183a5167a) (w 0x19643d987b1000a 0x23143ff837f0c3a 0x2e067849d0002 0x9632580450275))) (q (q (w 0x17f422f86110325 0x95c24c84fd0686 0x1ec44de851b0132 0x134406840458cb2) (w 0x53c1af829f013e 0x1c9c36b864b00c2 0x19643d88963137a 0x22c36980250392)) (q (w 0x1b6c02286cd0dde 0x1403c879500c6 0xe9459e80ab0e16 0x56a012c7470ffe) (w 0x20f462d8049044a 0x80c012810f0b7a 0x1bf436389f30c8e 0x19643d889bd0e9e)))) (q (q (q (w 0x18c36d80450d9a 0x1c2c00280790f2a 0x1ffc1d28b3d0156 0x17431a40258e8e) (w 0x258c012820d11b2 0x187432c87b1137a 0x231400288eb06fe 0x2c067849d0002)) (q (w 0x2e000892f144e 0x9627c84fd0455 0x17bc24a816d0cd6 0x147c59989f51176) (w 0x26f43dc897d014e 0x1ecc4f980290f62 0x11646685450cb2 0x111415f82730441))) (q (q (w 0x136130830f0093 0x4d433583170612 0x1145ff85091176 0x27cc50a87b106fe) (w 0x2c00086590f66 0x13340d3404f919a 0x125c2708543082a 0x126a02bc5090a36)) (q (w 0x70414f83ad013e 0x22e432588a104c6 0x156c1d4857280c3 0x1cf436681dd0352) (w 0x3bc05980610dd2 0x98467688b902a2 0xc5c08f812300ae 0x22ec52b81350cd6)))))) (q (q (q (q (q (w 0x192c0228bff0a12 0x1254040808d009e 0x1874067849d119a 0x1ee44be870b06fe) (w 0x1dc43d88963137a 0xa40008a150f76 0x151432c87b313e6 0xea407840458016)) (q (w 0x6940cd89af0412 0xd0402182a2809f 0x2d5c5f2404385b2 0x13f404b405795da) (w 0xaec43e815880c3 0xa242e9807c80cb 0x194033c2610956 0x33c33c834700ae))) (q (q (w 0xaec033820a80af 0x278c1ec8a0316da 0x18402b81dd018a 0x1bc41bf871f017a) (w 0x19e41a3808b0e92 0x2cf4053851f166a 0x1ee44be8081011a 0x1424a87b1137a)) (q (w 0x27cc50a85450052 0x33c32c80010f66 0x4ec027817080af 0x1054270404f8c96) (w 0x2e2032c49709fa 0x1b340e389e3075a 0x52c02b804f00ca 0x1d4c33c870f040e)))) (q (q (q (w 0x1b4c37887490e02 0x2ac031851f166a 0x29c04580a900a6 0x1254040808d167a) (w 0x1c2c4fb80cf093a 0x1ec44de87b912fa 0x27cc0148001142a 0x19643d980050a8a)) (q (w 0x134402e889e80af 0x10a034c26d11c2 0xd8c28a80e50ace 0x99413e82dc8087) (w 0x3c40b48095161e 0x2a1c1d683c70206 0x159c2ff84810ac2 0x151430e814100e6))) (q (q (w 0x19a037c5950e92 0xd8414d81c30206 0x32037c37f00de 0x70c04f85ff164e) (w 0x111414d833f08a6 0x10c470806f068e 0x1654103804f116e 0x27dc4f9861d093a)) (q (w 0x1ec44b187b912fa 0x1ecc38f86d311e6 0x3d2006c5450cb2 0xea4023819f0556) (w 0x24d442085590e8a 0x1b1c24e800d1092 0x18c00287b912fa 0x1cac380808b162e))))) (q (q (q (q (w 0x14c3a980a90f32 0x27cc0148b3d074a 0x151432c87b30e3e 0x15140d28750801b) (w 0x2cdc0e281e4809f 0x6e42f989ba80df 0xd8c0218a4b126a 0x13c45b806f11c2)) (q (w 0x25f44ea8069001a 0x28543d889630f72 0x1ecc00288f313e6 0x2c02280570cb2) (w 0x26a005c001019e 0x2f413083a303da 0x238c468871f00c2 0x74115400d800a))) (q (q (w 0x194130830f03be 0xd1c0a58a7f001a 0x19e438788fd11c6 0x204385851f0e5a) (w 0x25f40538395000a 0x1ec44b189bd0f72 0x125402987530116 0x1ecc2a289f30052)) (q (w 0x29a006cb3d0cb2 0x22f4014872d0b7e 0x1ecc4f98545001a 0x1ec44de87b912fa) (w 0x98416a400d8cb2 0x2b447984f909fa 0x2334481800514a6 0x1ecc4f98a15001a)))) (q (q (q (w 0x3600580010cb2 0x76c457818311b1 0x23ec192866b015e 0x2c00688c5125e) (w 0x174251400b8002 0x34f4053839501ce 0x143a38b3d07ee 0x1ecc4f98a1512c6)) (q (w 0x1ec44de87b912fa 0x465380090cb2 0x2cf40cb400d8016 0x346e4872d0e8e) (w 0x329c00485450102 0x1ec44de87b912fa 0x19643d989f3142a 0x24a2006c0010016))) (q (q (w 0x34f427c81e70456 0x24ac0028a130eee 0x1ec436389bd001a 0x2465386590f66) (w 0x37a005c0010016 0x97c005400d8146 0x16cc1358b14803b 0x81a021c2850bbe)) (q (w 0x2a1c14d818f049a 0x192c081819f0386 0x1c04021803d11ba 0x1ddc65c808b0152) (w 0x1ee44be84fd074a 0xa400287b112c6 0x1ecc0db854513e6 0x165415280df0cb2))))))))) (q (q (q (q (q (q (q (w 0x285400580df003e 0x7432c87b313e6 0x5409a401d8002 0x7427e8a131256) (w 0x2e000800b01be 0x2cf400ec5d104a5 0x23459980ef0cd2 0xc7c3c187c90102)) (q (w 0x2840a68239000a 0x98402440298a8a 0x86c626403d80ce 0x27cc01a82830502) (w 0x40a01ac70b13ee 0x11ec38f80470c86 0x2c5c2a289f3006a 0x23c0a280ee806b))) (q (q (w 0x1f24040808d0cf2 0x151401a876d0f06 0x2ac36f808b0a36 0x159c15482a2806b) (w 0x75c1568cf101c6 0x33b429d8779076a 0x17c080836300ba 0x19ac00e8317006a)) (q (w 0x157c30e814d167a 0x13f417c8595046a 0x1d142e785d10b6e 0x28424e8029007a) (w 0x6246f7401d846a 0xd638786a90f92 0x263c12481f30f1d 0xa4407784110602)))) (q (q (q (w 0xd428c851d0a3e 0x13e405480790e02 0x15141d28a57167a 0x3c2f387450e8e) (w 0x157c00e80830232 0x3e11a80a1029a 0x76133857d004d 0x305c08081b90121)) (q (w 0x1c5c18e857d0096 0x8d40508239000a 0x2c067800f0076 0x337c2228210804f) (w 0x7542bb854119de 0xf740438a8319da 0x18045be85b7003a 0x9c01e874509fa))) (q (q (w 0x2c067800f0076 0x9e005817c803b 0xa440fb81130425 0x840e782bf051e) (w 0x6940ab857d02ca 0x59c02a40218332 0x2c025805d02ae 0x104a01ac61d06fe)) (q (w 0x19d44c7851d075e 0x40413681b50f4e 0x1bec0b280bf006a 0x1dfc4f289bd0f16) (w 0x1d4c0108c5b0eea 0x2a402984f90e12 0xe9452b8b3d0e8a 0x2c0508747029a))))) (q (q (q (q (w 0x20c08c81d3004e 0x33c007803b003a 0x1452007c00b046a 0x46c080401d961a) (w 0x1f2433c8003068e 0x12241f64021800a 0x382013c01d0236 0x8aa01ac0a518ce)) (q (w 0xf6333874509f2 0x29b40ad40438b8e 0x29cc4f28ad9105a 0x171c3e587c90f9a) (w 0xcb403140458e8e 0x147401a83a50cd2 0x1d1c0228b3514f6 0x10c08c81d30356))) (q (q (w 0x8d40a6802d0202 0x34c11c80ff0b8e 0xeac1ce402d8362 0x174676830d0ef2) (w 0xf411c403586c6 0xf607f85c701a6 0x1e7c0808b3501e5 0x29d453989f3006a)) (q (w 0xf408c81d30356 0x19a418b832b065a 0x8e40168157034a 0x8d4050814d01a6) (w 0xb607f85c701fa 0x402007c00b001e 0x284001831d0096 0xe940ff4003846a)))) (q (q (q (w 0x294a01ac0ef0e8e 0x3040a180a1004a 0x2c11a803b0052 0xfc23380f8804b) (w 0x2552014c6010b5a 0x50c5be80290b6e 0xa404189548053 0x3ec01281430142)) (q (w 0x3fa012c00b001e 0x940a180a112ae 0x97c007c00b001e 0xdcc1ae802e804b) (w 0x941714029951e 0x3e005800f01be 0x961b1805d01b1 0x41400b82af0111))) (q (q (w 0x2ccc01a402f801e 0x1f240468059006b 0x1f7412d82990f06 0xd8c013403d859a) (w 0x7d400b8589007a 0x227c44b817f001e 0xbc0078105059a 0x2ccc0534027819e)) (q (w 0x9c5ea403d97fe 0x3941494027805e 0xf94371811a805f 0xafc5af403f87c2) (w 0x10c65282928087 0xabc5af894708ea 0xfc15f84b68087 0x1f240468034808b)))))) (q (q (q (q (q (w 0x151402080050f06 0x336c1448290800b 0x9408d826f0516 0x1411c8363003a) (w 0x53400b8045017e 0xb140a182c902ae 0x16050800f00aa 0x7608d802104e1)) (q (w 0x12ec25b8489005d 0x5fc2c4803f07da 0x50c002851b003a 0x15416482c502ae) (w 0x3c00b80cf0086 0x9c01d82350142 0x3c00b8077000b 0x861628160803b))) (q (q (w 0x5c00e81050286 0x1600282a5001e 0xb2c0fa831d08b5 0x3c00280170096) (w 0x5c02582cb054a 0x8e200ec005001e 0xa540ca800300ba 0x8a405082c900aa)) (q (w 0x3c00280170096 0x152001c25f003a 0xb1415c401d824e 0x4140a180a10586) (w 0x1400780170006 0x133403684bc8007 0x46a002c0030012 0x16002836b19fa)))) (q (q (q (w 0x1600280170015 0xc7400582cb08b5 0xb2c0054025800a 0x960028025054a) (w 0x14012806b0015 0x2c1668136800b 0x260018009000a 0x329a012c1f50015)) (q (w 0x186a004c0030012 0x1408d817f007e 0x14012800906d6 0x2417b800a8013) (w 0x49c0b74005800a 0x26002800b002e 0x5c165845b03e9 0x26004831d0016))) (q (q (w 0xb2a000c0170001 0xa941b5800b1616 0x1400080050012 0x1600181b10003) (w 0x14000800305c1 0x4001802c800b 0x3c0d980168003 0x2a000c0050002)) (q (w 0x6c4002c001020a 0x8400740038006 0x140a18003054a 0x7e400740038002) (w 0x72001c0030002 0x55c00b8143058a 0x14050800f035a 0x9fc000c0010006))))) (q (q (q (q (w 0x1632980008007 0x26f43dc897d0079 0x19643d98bd10f62 0x1ecc4f98a151ba2) (w 0x91c00286370cb2 0x141224009800a 0x5400680088017 0x144c4400d8012)) (q (w 0x5e27e831a801f 0x3c00083e3000d 0x3400480df002e 0x3600281d88013) (w 0x1411b80098012 0x265b48008802f 0x1a00ec26f16bd 0x2600680010012))) (q (q (w 0x2418d876f006d 0x144c48005002e 0x432980928013 0x5c0058000802f) (w 0x4586820e8017 0x1fc0998a44802f 0x8613782730442 0x2c012c00502c5)) (q (w 0xe7c5808b5e804f 0x9c00080090032 0xb3c45540278016 0xbe0d18008805b) (w 0x2e0058027000a 0x40038a370dc1 0x23da003c0051312 0x3744e54027805a)))) (q (q (q (w 0x3a016c0010016 0x36006800100f6 0x4002802d0485 0xabc5468110805b) (w 0x34016800b156e 0xb40bf400d8012 0x96012800d801a 0x94329800d005d)) (q (w 0xb3c45440258002 0x9c26383e30262 0x2401285ab000a 0xa9a012c00d0016) (w 0x2a3452c8a390542 0x45c00c82af0016 0x5fc004800d004a 0xcc40264009804a))) (q (q (w 0x194c0b1400b8002 0x2452006c001000e 0x235415e80310072 0x194c0ee88f70fee) (w 0x18742618001000e 0x4329800d048e 0x746cd400d801e 0x1411b8b55043a)) (q (w 0x6600082d70012 0x76042836f0211 0x20441d281bf02a9 0x1ee44be88ab122a) (w 0x19643d989f3142a 0x7845ed8a210986 0x16ac32c87b1137a 0x340028019046e))))))) (q (q (q (q (q (w 0x15ac09a4019800e 0x13f400082d70012 0x942bd801c804b 0xaa00ec0010012) (w 0x16ac32c87b1137a 0x6400e8005000e 0x14123400d801a 0x3612f800f001a)) (q (w 0x200cc3310001 0xc0b6401d8672 0x9603d80008007 0x8ea000c6e10001) (w 0x9e002800d01be 0x7a015c00d0475 0x14013802b0052 0x1c00680c90012))) (q (q (w 0x16dc0288828803f 0x7c0028070804f 0x145c247805a8057 0x88410b8013003a) (w 0x9dc06d874d07aa 0x20a401381130456 0x24002801f0b6e 0x7a009c00d01be)) (q (w 0x37a200ec0050322 0x1b1c4de81e70456 0x16ac32c87b30f62 0x7a4004802b003a) (w 0x37c427c800701be 0x4c3338005001a 0x16bc0c686a08027 0xe42d580990bbe)))) (q (q (q (w 0x20a401481e9001e 0x3406480090b6e 0x4c015801f000e 0x140ec80130e8a) (w 0x82004c14d000f 0x141409a80170c0a 0x3600380050176 0x242858bd100c5)) (q (w 0x2ccc02c80e1001f 0x3a009c27b02ba 0x940ec400f874a 0x760038232802f) (w 0x124c00785f9018d 0x2a5c3688a9d0aca 0x55c0e080130f96 0x2ec00e83f5002e))) (q (q (w 0x340808023000a 0xec2a282350472 0x2c09a400d800e 0x3400280bb0a0a) (w 0x28dc000400b800e 0x6c26080bf03b2 0x146c00280bb0922 0x6003800b046a)) (q (w 0x5743e48b350401 0x304c02e870b0202 0x48c08f81d90a86 0xe9401985d10006) (w 0x1304117876b14ca 0xbe400c80050176 0x187427e851b0002 0x2c1bf82350076))))) (q (q (w 0x2992000c009000e 0x1405d80110106 0x600380010286 0x20c0028a650175) (w 0x60038001002a 0x1c00080050409 0x400380fe8003 0x1c5f580ba8003)) (w 0x50002 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u190 := negOk (f:=f) (i:=190) (fun eq => h190 ((endpointIff z 61 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2468198 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3928,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1004,Z1831,Z2833⟩,⟨⟨(R (R u71 (R Z314 u69 69) 71) u87 87),Z4010,(R (R u71 (R Z314 u69 69) 71) u87 87),(R (R u71 (R Z314 u69 69) 71) u87 87)⟩,Z1274,(R u48 Z2025 48),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R Z601 u5 5),Z4099,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1451 u61 61),(R u62 Z2337 62),Z3524⟩,⟨Z792,Z1590,Z2682,Z3784⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3948,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1073 6),Z1889,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u1 Z385 1),Z4032,(R u1 Z385 1),(R u1 Z385 1)⟩,(R Z1347 u59 59),Z2126,Z3320⟩,⟨⟨(R u6 Z642 6),Z4135,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u62 Z1490 62),Z2396,Z3593⟩,⟨Z856,Z1639,(R Z2724 u61 61),Z3828⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3970,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1120 7),(R u70 Z1940 70),Z2909⟩,⟨⟨Z459,Z4052,Z459,Z459⟩,Z1385,(R u48 (R u44 Z2234 44) 48),Z3378⟩,⟨Z686,(R Z1530 u126 126),(R u48 Z2450 48),Z3639⟩,⟨Z907,(R u50 Z1705 50),(R u50 Z2760 50),Z3868⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3988,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1200,(R u7 Z1976 7),Z3096⟩,⟨⟨(R u107 Z513 107),Z4076,(R u107 Z513 107),(R u107 Z513 107)⟩,Z1410,(R Z2300 u61 61),Z3472⟩,⟨(R u71 Z727 71),Z1558,(R (R Z2615 u52 52) u59 59),Z3733⟩,⟨Z953,(R u107 Z1774 107),Z2807,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3932,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1035,(R Z1847 u108 108),Z2838⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4016,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1292 u58 58),Z2043,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z610,Z4107,Z610,Z610⟩,Z1462,(R u62 (R u48 Z2345 48) 62),Z3550⟩,⟨(R u1 Z804 1),(R Z1612 u64 64),Z2692,Z3792⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3952,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1086 70),(R Z1900 u69 69),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u65 Z399 65),Z4036,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1372 u89 89) u123 123),(R Z2142 u58 58),Z3333⟩,⟨⟨(R u6 Z651 6),Z4153,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u62 Z1497 62),(R u107 Z2421 107),Z3610⟩,⟨Z866,(R u1 Z1649 1),Z2736,Z3835⟩⟩,⟨⟨⟨Z187,Z3974,Z187,Z187⟩,(R u7 Z1127 7),(R u70 Z1947 70),(R u57 Z2927 57)⟩,⟨⟨Z472,Z4059,Z472,Z472⟩,Z1389,(R u44 Z2238 44),Z3385⟩,⟨(R u7 Z697 7),Z1535,(R u57 (R u50 Z2496 50) 57),Z3645⟩,⟨Z921,Z1720,(R u50 Z2766 50),Z3882⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3992,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1210 u87 87),(R u71 Z1991 71),(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨⟨Z527,Z4081,Z527,Z527⟩,Z1414,Z2306,Z3489⟩,⟨Z735,Z1566,Z2626,Z3756⟩,⟨(R Z976 u52 52),(R u107 Z1780 107),Z2813,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3938,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1051 u69 69) u87 87),Z1852,Z2846⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4020,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u122 Z1315 122),(R u57 Z2070 57),Z3308⟩,⟨⟨Z619,Z4112,Z619,Z619⟩,(R Z1478 u125 125),(R (R Z2376 u112 112) u126 126),Z3566⟩,⟨(R u65 Z821 65),Z1626,(R Z2697 u114 114),Z3806⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3956,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1095 70),(R u6 Z1915 6),Z2893⟩,⟨⟨Z424,Z4043,Z424,Z424⟩,Z1376,(R u122 Z2163 122),Z3341⟩,⟨⟨(R u70 Z667 70),Z4158,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1508,(R u107 Z2427 107),Z3615⟩,⟨(R Z894 u114 114),(R u1 Z1659 1),(R Z2750 u125 125),Z3858⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3980,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1168,Z1952,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R Z496 u43 43),Z4064,(R Z496 u43 43),(R Z496 u43 43)⟩,Z1394,(R u48 (R u44 Z2242 44) 48),Z3410⟩,⟨(R u7 Z704 7),Z1543,(R u57 Z2503 57),Z3663⟩,⟨Z933,(R Z1743 u114 114),(R u62 (R u50 Z2771 50) 62),Z3886⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3998,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u57 Z1225 57),(R u71 Z1999 71),Z3211⟩,⟨⟨Z555,Z4087,Z555,Z555⟩,Z1421,(R (R Z2325 u105 105) u125 125),Z3501⟩,⟨(R u48 Z758 48),Z1573,(R (R Z2642 u113 113) u123 123),Z3762⟩,⟨Z986,(R u107 Z1789 107),Z2818,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3944,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1065 6),Z1881,(R Z2856 u87 87)⟩,⟨⟨(R u1 Z373 1),Z4027,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1333,(R u57 Z2083 57),(R (R Z3316 u112 112) u126 126)⟩,⟨⟨(R Z628 u69 69),Z4119,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1482,Z2382,Z3575⟩,⟨Z845,Z1635,Z2707,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3962,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1103 70),(R u6 Z1924 6),Z2903⟩,⟨⟨Z448,Z4048,Z448,Z448⟩,Z1380,(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),Z3372⟩,⟨⟨(R u70 Z676 70),Z4164,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1513,(R u48 Z2439 48),Z3620⟩,⟨Z898,(R (R Z1687 u105 105) u113 113),(R u50 Z2754 50),Z3862⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3984,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1184,(R u7 Z1968 7),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z506,Z4071,Z506,Z506⟩,Z1406,Z2281,Z3425⟩,⟨(R u71 Z720 71),Z1550,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3696⟩,⟨(R Z949 u87 87),Z1749,(R (R Z2801 u114 114) u126 126),Z3901⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4006,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u57 Z1232 57),(R u71 Z2004 71),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z577 u108 108),Z4093,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1428,Z2329,Z3512⟩,⟨Z777,(R Z1584 u87 87),Z2678,Z3778⟩,⟨Z1000,(R u44 Z1801 44),Z2823,Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3929,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1025 u5 5),Z1835,Z2834⟩,⟨⟨Z315,Z4013,Z315,Z315⟩,Z1275,(R u48 Z2028 48),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R Z602 u5 5),Z4101,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1453 u61 61),(R u62 Z2339 62),Z3525⟩,⟨(R u1 Z795 1),Z1608,Z2683,Z3786⟩⟩,⟨⟨⟨Z35,Z3949,Z35,Z35⟩,(R u6 Z1074 6),Z1890,(R Z2882 u52 52)⟩,⟨⟨(R u1 Z386 1),Z4033,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1365,(R u44 Z2128 44),Z3321⟩,⟨⟨(R u6 Z647 6),Z4136,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u62 Z1491 62),Z2398,Z3602⟩,⟨(R u50 Z858 50),Z1640,(R Z2725 u61 61),Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3971,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1122 7),(R u70 Z1941 70),Z2910⟩,⟨⟨Z460,Z4054,Z460,Z460⟩,Z1386,(R u48 (R u44 Z2235 44) 48),Z3380⟩,⟨(R u7 Z688 7),(R Z1532 u126 126),(R (R u48 Z2459 48) u64 64),Z3641⟩,⟨Z913,(R u50 Z1707 50),(R u62 Z2761 62),Z3875⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3989,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1202,(R u7 Z1977 7),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u107 Z516 107),Z4077,(R u107 Z516 107),(R u107 Z516 107)⟩,Z1411,(R Z2301 u61 61),Z3477⟩,⟨(R u71 Z729 71),Z1561,(R (R Z2616 u52 52) u59 59),Z3735⟩,⟨(R Z973 u52 52),Z1775,Z2808,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3933,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1037,(R Z1849 u108 108),Z2840⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4017,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1293 u58 58),Z2049,Z3295⟩,⟨⟨Z612,Z4108,Z612,Z612⟩,Z1468,(R u62 Z2348 62),Z3555⟩,⟨(R u1 Z806 1),(R Z1613 u64 64),Z2693,Z3801⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3953,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1089 70),(R Z1901 u69 69),Z2886⟩,⟨⟨(R u65 Z405 65),Z4037,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1373 u123 123),(R u122 Z2160 122),Z3335⟩,⟨⟨(R u6 Z653 6),Z4154,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u62 Z1499 62),Z2422,Z3611⟩,⟨Z872,(R u1 Z1653 1),Z2742,Z3837⟩⟩,⟨⟨⟨Z189,Z3977,Z189,Z189⟩,(R u7 Z1129 7),(R u70 Z1949 70),(R u57 Z2928 57)⟩,⟨⟨Z474,Z4060,Z474,Z474⟩,Z1390,(R u44 Z2239 44),Z3386⟩,⟨(R u7 Z700 7),Z1538,(R u57 (R u50 Z2497 50) 57),Z3651⟩,⟨Z924,Z1721,(R u62 Z2767 62),Z3883⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3993,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1212 u87 87),(R u71 Z1993 71),(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨⟨Z528,Z4084,Z528,Z528⟩,Z1418,Z2311,Z3491⟩,⟨Z739,Z1567,Z2630,Z3758⟩,⟨(R Z977 u52 52),(R u107 Z1783 107),Z2814,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3940,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1053 u69 69) u87 87),(R Z1874 u5 5),Z2849⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4021,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1316 u89 89),(R u57 Z2072 57),(R (R Z3311 u112 112) u126 126)⟩,⟨⟨Z622,Z4114,Z622,Z622⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2378 u112 112) u126 126),Z3568⟩,⟨(R u65 Z824 65),Z1629,(R Z2699 u114 114),Z3818⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3957,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1099 70),(R u6 Z1918 6),Z2896⟩,⟨⟨Z431,Z4044,Z431,Z431⟩,Z1377,(R (R Z2165 u105 105) u108 108),Z3351⟩,⟨⟨(R u70 Z668 70),Z4159,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1509,(R Z2432 u112 112),Z3616⟩,⟨(R Z895 u114 114),(R u65 Z1670 65),(R (R Z2751 u113 113) u125 125),Z3859⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3981,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1170,Z1958,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z501,Z4065,Z501,Z501⟩,Z1395,(R u44 Z2243 44),Z3415⟩,⟨(R u7 Z706 7),Z1544,(R u50 Z2548 50),Z3670⟩,⟨Z939,(R Z1744 u114 114),Z2782,Z3897⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4003,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u57 Z1226 57),(R u71 Z2000 71),Z3231⟩,⟨⟨Z558,Z4089,Z558,Z558⟩,Z1423,(R Z2326 u125 125),Z3505⟩,⟨Z760,Z1576,(R (R Z2644 u113 113) u123 123),Z3763⟩,⟨Z995,Z1795,Z2819,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3945,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1067 6),Z1883,(R Z2857 u87 87)⟩,⟨⟨(R u1 Z377 1),Z4028,(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1344 u59 59),(R Z2086 u43 43),Z3317⟩,⟨⟨Z633,Z4120,Z633,Z633⟩,(R u62 Z1485 62),(R u48 Z2385 48),Z3579⟩,⟨Z847,Z1636,Z2713,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3967,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1105,(R u6 Z1925 6),Z2906⟩,⟨⟨Z450,Z4049,Z450,Z450⟩,Z1381,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z3373⟩,⟨⟨(R u70 Z677 70),Z4166,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1518,(R u48 (R u44 Z2440 44) 48),Z3632⟩,⟨Z900,Z1693,(R u62 Z2755 62),Z3863⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3985,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1186,(R u7 Z1971 7),(R u122 Z3089 122)⟩,⟨⟨(R u107 Z507 107),Z4072,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1407,Z2283,Z3441⟩,⟨(R u71 Z721 71),Z1552,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3701⟩,⟨(R Z950 u87 87),Z1752,(R (R Z2804 u114 114) u126 126),Z3902⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4007,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u57 Z1235 57),Z2005,Z3245⟩,⟨⟨(R Z578 u108 108),Z4096,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1429,(R u48 Z2330 48),Z3515⟩,⟨(R Z787 u112 112),(R Z1585 u87 87),Z2679,Z3780⟩,⟨Z1001,(R u44 Z1814 44),Z2824,Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3930,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1027 u5 5),Z1837,Z2835⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4014,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1280,Z2034,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z607,Z4102,Z607,Z607⟩,(R Z1454 u61 61),(R u62 (R u48 Z2341 48) 62),Z3545⟩,⟨(R u1 Z798 1),(R Z1609 u64 64),Z2690,Z3787⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3950,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1076 6),Z1892,(R Z2883 u64 64)⟩,⟨⟨Z391,Z4034,Z391,Z391⟩,(R (R Z1370 u89 89) u123 123),(R u44 Z2130 44),Z3328⟩,⟨⟨(R u6 Z648 6),Z4137,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u62 Z1494 62),(R u107 Z2419 107),Z3603⟩,⟨(R u50 Z860 50),(R u1 Z1644 1),(R Z2726 u61 61),Z3830⟩⟩,⟨⟨⟨Z161,Z3972,Z161,Z161⟩,(R u7 Z1124 7),(R u70 Z1944 70),Z2911⟩,⟨⟨Z463,Z4057,Z463,Z463⟩,Z1387,(R u48 (R u44 Z2236 44) 48),Z3382⟩,⟨(R u7 Z694 7),(R Z1533 u126 126),(R u57 (R u50 Z2490 50) 57),Z3642⟩,⟨Z916,(R u50 Z1710 50),(R u62 Z2762 62),Z3880⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3990,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1204,(R u7 Z1978 7),(R u62 Z3178 62)⟩,⟨⟨(R u107 Z519 107),Z4078,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1412,(R Z2302 u61 61),Z3479⟩,⟨(R u71 Z730 71),Z1563,(R (R Z2618 u52 52) u59 59),Z3737⟩,⟨(R Z974 u52 52),(R u107 Z1777 107),Z2811,Z3907⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3934,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1039,(R Z1850 u108 108),Z2843⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4018,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1294 u58 58),(R Z2059 u112 112),Z3297⟩,⟨⟨Z616,Z4109,Z616,Z616⟩,(R (R Z1476 u89 89) u125 125),Z2360,Z3563⟩,⟨(R u1 Z811 1),Z1620,(R Z2694 u114 114),Z3803⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3954,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1091 70),Z1905,Z2890⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4039,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R (R Z1374 u89 89) u123 123),Z2161,Z3337⟩,⟨⟨(R u70 Z661 70),Z4155,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u62 Z1500 62),Z2424,Z3613⟩,⟨Z873,(R u1 Z1655 1),(R (R Z2747 u113 113) u125 125),Z3840⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3978,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1130 7),(R u70 Z1950 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z477,Z4062,Z477,Z477⟩,Z1391,(R u48 (R u44 Z2240 44) 48),Z3388⟩,⟨(R u7 Z701 7),Z1539,(R u57 Z2499 57),Z3658⟩,⟨Z926,Z1730,(R u62 Z2768 62),Z3884⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3994,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u57 Z1220 57),(R u71 Z1994 71),(R (R u62 (R (R Z3183 u58 58) u61 61) 62) u190 190)⟩,⟨⟨(R u44 Z543 44),Z4085,(R u44 Z543 44),(R u44 Z543 44)⟩,Z1419,Z2317,Z3495⟩,⟨(R u48 Z749 48),Z1570,Z2639,Z3759⟩,⟨Z979,Z1784,Z2815,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3942,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1057,(R Z1875 u5 5),(R Z2854 u87 87)⟩,⟨⟨Z368,Z4023,Z368,Z368⟩,Z1322,(R u57 Z2074 57),(R (R Z3313 u112 112) u126 126)⟩,⟨⟨Z625,Z4117,Z625,Z625⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2379 u112 112) u126 126),Z3572⟩,⟨(R u65 Z830 65),Z1633,Z2700,Z3820⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3958,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1100 70),(R u6 Z1920 6),Z2898⟩,⟨⟨Z437,Z4045,Z437,Z437⟩,Z1378,(R u107 Z2214 107),Z3352⟩,⟨⟨(R u70 Z670 70),Z4161,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1510,(R u48 (R u44 Z2436 44) 48),Z3617⟩,⟨(R Z896 u114 114),(R u65 Z1673 65),(R (R Z2752 u113 113) u125 125),Z3860⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3982,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1176,(R u7 Z1965 7),(R (R u122 (R Z2998 u114 114) 122) u126 126)⟩,⟨⟨Z503,Z4066,Z503,Z503⟩,Z1402,Z2276,Z3417⟩,⟨(R u71 Z714 71),Z1547,(R u50 Z2560 50),Z3689⟩,⟨(R Z945 u87 87),(R Z1745 u114 114),Z2783,Z3898⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4004,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u57 Z1229 57),(R u71 Z2002 71),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z575 u108 108),Z4090,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1424,(R (R Z2327 u105 105) u125 125),Z3509⟩,⟨Z768,Z1579,(R Z2645 u123 123),Z3775⟩,⟨Z998,Z1799,Z2820,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3946,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1069 6),Z1884,Z2859⟩,⟨⟨(R u1 Z379 1),Z4029,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1345 u59 59),Z2117,Z3318⟩,⟨⟨(R u6 Z635 6),Z4122,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1486,(R u48 Z2390 48),Z3589⟩,⟨(R u50 Z849 50),Z1637,(R Z2721 u61 61),Z3826⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3968,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1116 7),(R u70 Z1935 70),Z2907⟩,⟨⟨Z451,Z4050,Z451,Z451⟩,Z1382,(R (R (R u107 Z2221 107) u108 108) u123 123),Z3375⟩,⟨(R u70 Z679 70),Z1519,(R u48 (R u44 Z2446 44) 48),Z3633⟩,⟨Z902,(R u50 Z1696 50),(R u62 (R u50 Z2758 50) 62),Z3864⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3986,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1187,(R u7 Z1973 7),(R u122 Z3091 122)⟩,⟨⟨(R u107 Z510 107),Z4073,(R u107 Z510 107),(R u107 Z510 107)⟩,Z1408,(R Z2297 u61 61),Z3445⟩,⟨(R u71 Z723 71),Z1553,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3703⟩,⟨Z951,(R Z1768 u43 43),(R (R Z2805 u114 114) u126 126),Z3903⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4008,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1237,Z2011,Z3246⟩,⟨⟨(R Z579 u108 108),Z4097,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1439,(R u62 (R u48 Z2332 48) 62),Z3517⟩,⟨(R Z789 u112 112),(R Z1586 u87 87),Z2680,Z3782⟩,⟨Z1002,(R Z1822 u52 52),Z2829,Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3931,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1028 u5 5),(R Z1846 u108 108),Z2837⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4015,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1291 u58 58),Z2038,(R Z3262 u123 123)⟩,⟨⟨Z609,Z4104,Z609,Z609⟩,Z1456,(R u62 (R u48 Z2343 48) 62),Z3546⟩,⟨(R u1 Z800 1),(R Z1610 u64 64),Z2691,Z3789⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3951,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1077 6),Z1895,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u65 Z396 65),Z4035,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1371 u89 89) u123 123),Z2135,Z3331⟩,⟨⟨(R u6 Z650 6),Z4139,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u62 Z1496 62),(R u107 Z2420 107),Z3608⟩,⟨(R u50 Z863 50),(R u1 Z1647 1),Z2729,Z3833⟩⟩,⟨⟨⟨Z163,Z3973,Z163,Z163⟩,(R u7 Z1126 7),(R u70 Z1946 70),(R u57 Z2926 57)⟩,⟨⟨Z468,Z4058,Z468,Z468⟩,Z1388,(R u44 Z2237 44),Z3384⟩,⟨(R u7 Z695 7),Z1534,(R u57 (R u50 Z2493 50) 57),Z3644⟩,⟨Z919,Z1715,(R u62 (R u50 Z2764 50) 62),Z3881⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3991,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1207,(R u71 Z1988 71),(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨⟨Z521,Z4079,Z521,Z521⟩,Z1413,Z2304,Z3481⟩,⟨(R u71 Z732 71),Z1564,(R (R Z2619 u52 52) u59 59),Z3739⟩,⟨(R Z975 u52 52),Z1778,Z2812,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3937,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1048,(R Z1851 u108 108),Z2844⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4019,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1295 u58 58),(R Z2061 u112 112),Z3299⟩,⟨⟨Z618,Z4110,Z618,Z618⟩,(R (R Z1477 u89 89) u125 125),Z2362,Z3564⟩,⟨Z814,Z1623,(R Z2695 u114 114),Z3805⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3955,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1093 70),(R u6 Z1912 6),Z2892⟩,⟨⟨Z421,Z4042,Z421,Z421⟩,Z1375,(R u122 Z2162 122),Z3339⟩,⟨⟨(R u70 Z664 70),Z4157,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1502,(R u107 Z2425 107),Z3614⟩,⟨Z882,(R u1 Z1658 1),(R (R Z2748 u113 113) u125 125),Z3854⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3979,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1163,(R u70 Z1951 70),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z480,Z4063,Z480,Z480⟩,Z1393,(R u48 (R u44 Z2241 44) 48),Z3390⟩,⟨(R u7 Z703 7),Z1541,(R u57 Z2502 57),Z3661⟩,⟨Z928,(R Z1742 u114 114),(R u62 (R u50 Z2770 50) 62),Z3885⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3997,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u57 Z1223 57),(R u71 Z1997 71),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨⟨Z554,Z4086,Z554,Z554⟩,Z1420,(R (R Z2323 u105 105) u125 125),Z3500⟩,⟨(R u48 Z755 48),Z1572,(R (R Z2641 u113 113) u123 123),Z3760⟩,⟨Z984,(R u107 Z1786 107),Z2817,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3943,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1063 6),Z1880,(R Z2855 u87 87)⟩,⟨⟨(R u1 Z370 1),Z4026,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1327,(R u57 Z2081 57),(R (R Z3314 u112 112) u126 126)⟩,⟨⟨(R Z627 u69 69),Z4118,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1481,(R (R Z2381 u112 112) u126 126),Z3574⟩,⟨(R (R Z840 u89 89) u113 113),Z1634,Z2706,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3961,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1102 70),(R u6 Z1923 6),Z2902⟩,⟨⟨Z443,Z4047,Z443,Z443⟩,Z1379,(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),Z3353⟩,⟨⟨(R u70 Z674 70),Z4162,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1512,(R u48 Z2437 48),Z3619⟩,⟨(R Z897 u114 114),(R u65 Z1679 65),Z2753,Z3861⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3983,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1181,(R u7 Z1967 7),Z3052⟩,⟨⟨(R u107 Z504 107),Z4068,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1404,Z2278,Z3424⟩,⟨(R u71 Z717 71),Z1549,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3690⟩,⟨(R Z947 u87 87),Z1746,(R (R Z2800 u114 114) u126 126),Z3900⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4005,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u57 Z1231 57),(R u71 Z2003 71),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z576 u108 108),Z4091,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1427,(R (R Z2328 u105 105) u125 125),Z3510⟩,⟨Z771,(R Z1581 u87 87),(R (R Z2646 u113 113) u123 123),Z3776⟩,⟨Z999,Z1800,Z2821,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3947,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1071 6),Z1886,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u1 Z383 1),Z4031,(R u1 Z383 1),(R u1 Z383 1)⟩,(R Z1346 u59 59),Z2124,Z3319⟩,⟨⟨(R u6 Z641 6),Z4134,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u62 Z1488 62),(R u48 Z2392 48),Z3591⟩,⟨(R u50 Z854 50),Z1638,(R Z2722 u61 61),Z3827⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3969,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1118 7),(R u70 Z1938 70),Z2908⟩,⟨⟨Z453,Z4051,Z453,Z453⟩,Z1384,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3376⟩,⟨Z682,(R Z1529 u126 126),(R u48 (R u44 Z2448 44) 48),Z3635⟩,⟨Z905,(R u50 Z1701 50),(R u50 Z2759 50),Z3866⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3987,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1189,(R u7 Z1974 7),(R u122 Z3093 122)⟩,⟨⟨Z512,Z4074,Z512,Z512⟩,Z1409,(R Z2299 u61 61),Z3446⟩,⟨(R u71 Z726 71),Z1555,Z2594,Z3710⟩,⟨Z952,Z1773,Z2806,Z3904⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4009,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1269,(R u48 Z2019 48),Z3257⟩,⟨⟨Z580,Z4098,Z580,Z580⟩,(R Z1450 u61 61),(R u62 Z2335 62),Z3519⟩,⟨(R Z790 u112 112),Z1587,Z2681,Z3783⟩,⟨Z1003,Z1828,Z2830,Z3927⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
