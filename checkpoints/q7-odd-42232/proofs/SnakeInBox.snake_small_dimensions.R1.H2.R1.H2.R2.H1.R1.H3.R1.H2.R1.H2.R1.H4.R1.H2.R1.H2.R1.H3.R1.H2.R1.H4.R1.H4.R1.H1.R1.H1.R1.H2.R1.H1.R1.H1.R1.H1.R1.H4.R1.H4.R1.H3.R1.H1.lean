import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s2471589 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14630469637) (lf 155653) (lf 155653)) (lf 8486285992611741450374) (lf 127007486189767) (lf 495454789460115498)) (node (node (lf 253959) (lf 15436226662) (lf 253959) (lf 253959)) (lf 3154468903) (lf 15906480325) (lf 131407411994831)) (node (node (lf 252219172996694036) (lf 139650460008506) (lf 252219172996694036) (lf 252219172996694036)) (lf 101717107974313) (lf 16711950553) (lf 8523726942)) (node (lf 10805829783) (lf 17114325151) (lf 53332622835744) (lf 3309861))) (node (node (node (lf 73733) (lf 139271) (lf 73733) (lf 73733)) (lf 97318121808009) (lf 119311039013063) (lf 68726792478797)) (node (node (lf 139273) (lf 119856968712216) (lf 139273) (lf 139273)) (lf 8781505959783715651750) (lf 13893198023) (lf 62129789599792)) (node (node (lf 7969822190145161576584) (lf 126458870415456) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 34638576115755) (lf 423388398255423514) (lf 17249067249)) (node (lf 15100813469) (lf 17248542881) (lf 811043) (lf 3309887))) (node (node (node (lf 1630343) (lf 14630838362) (lf 1630343) (lf 1630343)) (lf 129204227498147) (lf 12175256455500821782594) (lf 1135039063399416012)) (node (node (lf 10403094675) (lf 136350717116456) (lf 10403094675) (lf 10403094675)) (lf 3691405347) (lf 123709085573321) (lf 8892402629997261095088)) (node (node (lf 120409073868947) (lf 138554572243056) (lf 120409073868947) (lf 120409073868947)) (lf 1423205656064114732) (lf 6510321741) (lf 3326211)) (node (lf 3020234789) (lf 5033730115) (lf 60480052543526) (lf 3342685))) (node (node (node (lf 630813) (lf 10201735192) (lf 630813) (lf 630813)) (lf 7315234853) (lf 5167996997) (lf 69826438324303)) (node (node (lf 30238650343447) (lf 119858981978166) (lf 30238650343447) (lf 30238650343447)) (lf 279253966913847318) (lf 6241804357) (lf 16711884985)) (node (lf 14832345243) (lf 1564735) (lf 1135028616763637916) (lf 3326223)) (node (lf 56628540137507) (lf 5167980613) (lf 136904835915945) (lf 139269)))) (node (node (node (node (lf 9518817198302440767492) (lf 15435874309) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26940786663461) (lf 15503777987) (lf 131407411765419)) (node (node (lf 9961593105864873607174) (lf 16107315312) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449468967) (lf 5436465227) (lf 140203773452495)) (node (node (lf 88520954929301) (lf 128656283091016) (lf 88520954929301) (lf 88520954929301)) (lf 101717107875993) (lf 16711884953) (lf 141304358887615)) (node (lf 12819095703) (lf 140200551866543) (lf 141302345474257) (lf 3162411))) (node (node (node (lf 1122437) (lf 10200743943) (lf 1122437) (lf 1122437)) (lf 8560118009301034123428) (lf 128107132035269) (lf 68727060930637)) (node (node (lf 1187977) (lf 131951596797976) (lf 1187977) (lf 1187977)) (lf 11216124826914795126800) (lf 1712209) (lf 132507192107217)) (node (node (lf 50031738740763) (lf 138553498501216) (lf 50031738740763) (lf 50031738740763)) (lf 270248416591036442) (lf 120960977551514) (lf 17249050865)) (node (lf 2617548835) (lf 17248526513) (lf 7181459491) (lf 3227975))) (node (node (node (lf 79791760533807327459983364) (lf 15436144742) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 129205167055019) (lf 129206509478091) (lf 1135039063399170220)) (node (node (lf 1677893651) (lf 12483723322) (lf 1677893651) (lf 1677893651)) (lf 12416622757) (lf 132505178579145) (lf 811091)) (node (node (lf 1286173) (lf 139654889193596) (lf 1286173) (lf 1286173)) (lf 12685107357) (lf 68725987057693) (lf 3293449)) (node (lf 99517413499043) (lf 5570617411) (lf 131407277777063) (lf 3342701))) (node (node (node (lf 1417361) (lf 1474705) (lf 1417361) (lf 1417361)) (lf 12684992683) (lf 7315529805) (lf 110620845065368920025317422)) (node (node (lf 87421443301523) (lf 131953610063926) (lf 87421443301523) (lf 87421443301523)) (lf 104465954168998) (lf 6174687300) (lf 8389492828)) (node (lf 14832607389) (lf 69823216705567) (lf 53332690034719) (lf 3211543)) (node (lf 88859811120685952352403462) (lf 918844288368394372) (lf 136904835670185) (lf 10200743941)))) (node (node (node (node (lf 1204359) (lf 16107044869) (lf 1204359) (lf 1204359)) (lf 252224121671548936) (lf 44535120453701) (lf 129758144315562)) (node (node (lf 1302663) (lf 16912621692) (lf 1302663) (lf 1302663)) (lf 12819243183) (lf 6375989323) (lf 8855513644349823500462)) (node (node (lf 88520954929289) (lf 139651399532616) (lf 88520954929289) (lf 88520954929289)) (lf 101716973658265) (lf 52233044189259) (lf 140754603065534)) (node (lf 53328528777241) (lf 9371806279240076607646) (lf 1013430876934635680) (lf 3211569))) (node (node (node (lf 1105927) (lf 1474567) (lf 1105927) (lf 1105927)) (lf 8560118009301034107016) (lf 7969930299079227113608) (lf 110016824881924623630434348)) (node (node (lf 1204243) (lf 12080971816) (lf 1204243) (lf 1204243)) (lf 132503030849705) (lf 62127843418185) (lf 141303419347177)) (node (node (lf 102815008792731) (lf 136354877866086) (lf 102815008792731) (lf 102815008792731)) (lf 104466222637210) (lf 6510321755) (lf 17249018081)) (node (lf 3422871587) (lf 855787295642878112) (lf 7248560196) (lf 3195211))) (node (node (node (lf 7379382255801213173892) (lf 16107233392) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1417261) (lf 120410416439491) (lf 62129856929871)) (node (node (lf 86321931657363) (lf 15436513382) (lf 86321931657363) (lf 86321931657363)) (lf 1499191) (lf 8855378520966094717072) (lf 2072825)) (node (lf 4093911069) (lf 139100906021037) (lf 123709890977997) (lf 3260685)) (node (lf 810742502202318980) (lf 13624729795) (lf 130857454854310) (lf 3342703))) (node (node (node (lf 1679493) (lf 12483436602) (lf 1679493) (lf 1679493)) (lf 15906250925) (lf 14027432139) (lf 132507192090831)) (node (node (lf 12282175639) (lf 109963645616186) (lf 12282175639) (lf 12282175639)) (lf 104465886920854) (lf 6174572564) (lf 17249050845)) (node (lf 6375612447) (lf 12819325111) (lf 69825364451359) (lf 3244315)) (node (lf 100617059377319) (lf 1630279) (lf 1117024664621220008) (lf 1474565)))) (node (node (node (node (lf 1597587) (lf 16912449541) (lf 1597587) (lf 1597587)) (lf 101716168335525) (lf 40136872591368) (lf 68727060930667)) (node (node (lf 1695903) (lf 12080840728) (lf 1695903) (lf 1695903)) (lf 16040452267) (lf 7449862223) (lf 1974385)) (node (node (lf 88520954912905) (lf 131956025983066) (lf 88520954912905) (lf 88520954912905)) (lf 1531963) (lf 423388948615282762) (lf 17249067261)) (node (lf 123705863954589) (lf 12819308721) (lf 9445746396616225063072) (lf 3178813))) (node (node (node (lf 581639) (lf 12482723847) (lf 581639) (lf 581639)) (lf 10994736874783114616866) (lf 8560262142083443753096) (lf 139104127639757)) (node (node (lf 5570207763) (lf 123156577386536) (lf 5570207763) (lf 5570207763)) (lf 16174686381) (lf 101553901283135817486237712) (lf 141303419314353)) (node (node (lf 120409073885339) (lf 136355146301546) (lf 120409073885339) (lf 120409073885339)) (lf 1548349) (lf 8389369947) (lf 3187075)) (node (lf 11476983971) (lf 1153025970560958624) (lf 7248314404) (lf 3178833))) (node (node (node (lf 630801) (lf 16912539772) (lf 630801) (lf 630801)) (lf 3288703013) (lf 981897982156300482) (lf 69826572574799)) (node (node (lf 702645114753925252) (lf 16912908412) (lf 702645114753925252) (lf 702645114753925252)) (lf 34638307581975) (lf 680003) (lf 2039929)) (node (lf 6241624093) (lf 16980091061) (lf 139103053766813) (lf 3211535)) (node (lf 30239724216359) (lf 4899512387) (lf 136905372803303) (lf 57349))) (node (node (node (lf 918828892453732484) (lf 14630920282) (lf 918828892453732484) (lf 918828892453732484)) (lf 8707709976289488486564) (lf 14027432133) (lf 132507192058031)) (node (node (lf 12282224791) (lf 128655343566906) (lf 12282224791) (lf 12282224791)) (lf 66524279136281) (lf 14497136790) (lf 16980353213)) (node (lf 4228112407) (lf 12819292335) (lf 53332690051105) (lf 3277089)) (node (lf 127005338427555) (lf 12027736546106338197510) (lf 61030076801067) (lf 12482723845))))) (node (node (node (node (node (lf 286739) (lf 14630821978) (lf 286739) (lf 286739)) (lf 8486322021408760414342) (lf 15503794375) (lf 131407546245323)) (node (node (lf 647175) (lf 15704342545) (lf 647175) (lf 647175)) (lf 4228243499) (lf 15906611405) (lf 131407411994799)) (node (node (lf 252215324504653832) (lf 119860189937736) (lf 252215324504653832) (lf 252215324504653832)) (lf 101717107974297) (lf 15101272217) (lf 8523726910)) (node (lf 12819112095) (lf 105015911309487) (lf 53332488618016) (lf 3211559))) (node (node (node (lf 172037) (lf 1187847) (lf 172037) (lf 172037)) (lf 128104984289445) (lf 114912455614601) (lf 8389533805)) (node (node (lf 270353) (lf 123155503644696) (lf 270353) (lf 270353)) (lf 1450033) (lf 16040714443) (lf 62129655382064)) (node (node (lf 7969822190145161560200) (lf 128657893703776) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 34638576115739) (lf 121510733373595) (lf 17249067233)) (node (lf 15100813465) (lf 12685090977) (lf 7181492323) (lf 3350935))) (node (node (node (lf 1122313) (lf 15033171975) (lf 1122313) (lf 1122313)) (lf 129205167038635) (lf 12175328513094859710530) (lf 1135039063399415980)) (node (node (lf 10403111059) (lf 138549740404776) (lf 10403111059) (lf 10403111059)) (lf 3691405331) (lf 132505178595529) (lf 9445818464107209818288)) (node (node (lf 837756402579759250) (lf 139654083887216) (lf 837756402579759250) (lf 837756402579759250)) (lf 1423205656064000028) (lf 8389402717) (lf 3350935)) (node (lf 10773096719422698307588) (lf 5570601027) (lf 56631426072614) (lf 3277151))) (node (node (node (lf 630829) (lf 11274616849) (lf 630829) (lf 630829)) (lf 7315365933) (lf 7315497035) (lf 69826438324271)) (node (node (lf 30238650327059) (lf 123157516910646) (lf 30238650327059) (lf 30238650327059)) (lf 279253416822489110) (lf 6241804309) (lf 1153058409375531192)) (node (lf 12684894365) (lf 34638576148527) (lf 1135030266232406172) (lf 3227925)) (node (lf 56628540203047) (lf 598085) (lf 128108608430249) (lf 1187845)))) (node (node (node (node (lf 1204357) (lf 15436128358) (lf 1204357) (lf 1204357)) (lf 26940786647049) (lf 15503843527) (lf 130857723322570)) (node (node (lf 1302673) (lf 16643981329) (lf 1302673) (lf 1302673)) (lf 7449600047) (lf 5436465223) (lf 140203773452463)) (node (node (lf 84122774184073) (lf 131954818023496) (lf 84122774184073) (lf 84122774184073)) (lf 136901614297257) (lf 123709622395033) (lf 17181958382)) (node (lf 855771900802187414) (lf 140200551866527) (lf 123709890896033) (lf 3195179))) (node (node (node (lf 1220741) (lf 10201653272) (lf 1220741) (lf 1220741)) (lf 8560081976655523119240) (lf 128107668906181) (lf 68727060930605)) (node (node (lf 1319057) (lf 136349643374616) (lf 1319057) (lf 1319057)) (lf 11216124826914660876304) (lf 53331750412361) (lf 141303419363561)) (node (node (lf 50031738707987) (lf 139653010145376) (lf 50031738707987) (lf 50031738707987)) (lf 279255615845777434) (lf 120960977551514) (lf 17249050849)) (node (lf 2885984291) (lf 12416589985) (lf 7315677253) (lf 3260743))) (node (node (node (lf 79791760605864921497911300) (lf 15704342535) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 129205167022243) (lf 120410282221763) (lf 1957999)) (node (node (lf 1946329107) (lf 13423247432) (lf 1946329107) (lf 1946329107)) (lf 103915996881045) (lf 132506252353741) (lf 811059)) (node (lf 1946378261) (lf 16980091067) (lf 8389369933) (lf 3178765)) (node (lf 99517413531813) (lf 5570650179) (lf 128108608413863) (lf 3211631))) (node (node (node (lf 1679505) (lf 12214255633) (lf 1679505) (lf 1679505)) (lf 15906218155) (lf 6241755205) (lf 110621361578709332567638062)) (node (node (lf 10268893331) (lf 136351656640566) (lf 10268893331) (lf 10268893331)) (lf 104465954168982) (lf 6174687252) (lf 8389492796)) (node (lf 8117414157133615939732) (lf 69823216672815) (lf 69825498701903) (lf 3227927)) (node (lf 96218610196643) (lf 109964384813188) (lf 1117024664621465800) (lf 10201636888)))) (node (node (node (node (lf 1335431) (lf 16107217008) (lf 1335431) (lf 1335431)) (lf 252227970163589128) (lf 44535120453641) (lf 130857655943338)) (node (node (lf 1433735) (lf 17046683665) (lf 1433735) (lf 1433735)) (lf 16040468655) (lf 7449731147) (lf 9372026984762365821102)) (node (node (lf 101715631349911) (lf 123159932829786) (lf 101715631349911) (lf 101715631349911)) (lf 12416524441) (lf 52233044189211) (lf 140754603065534)) (node (lf 10625473221738958618640) (lf 12819341489) (lf 1153045214430691488) (lf 3260721))) (node (node (node (lf 73735) (lf 1474695) (lf 73735) (lf 73735)) (lf 1400875) (lf 8560226109437932765320) (lf 139104396091627)) (node (node (lf 1543675923) (lf 100066832859176) (lf 1543675923) (lf 1543675923)) (lf 16174686383) (lf 62128917192781) (lf 132507057856721)) (node (node (lf 120407194837147) (lf 138553901154406) (lf 120407194837147) (lf 120407194837147)) (lf 855787295844155546) (lf 68725987057755) (lf 17248952545)) (node (lf 3615787041520735256611) (lf 1153025970829459632) (lf 7248560164) (lf 3244363))) (node (node (node (lf 7379454313395251101828) (lf 16643981319) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3020251173) (lf 129206509461699) (lf 62129856929839)) (node (node (lf 99516071190675) (lf 15704948842) (lf 99516071190675) (lf 99516071190675)) (lf 34638441930803) (lf 8855446076609906966672) (lf 2039989)) (node (lf 6241394717) (lf 139100906021021) (lf 139103322218715) (lf 3293453)) (node (lf 1368103) (lf 111063963566275) (lf 127558852591782) (lf 3252619))) (node (node (node (lf 1417373) (lf 13422362641) (lf 1417373) (lf 1417373)) (lf 12684992677) (lf 13758980293) (lf 132507192090799)) (node (node (lf 100615985488019) (lf 119859250413626) (lf 100615985488019) (lf 100615985488019)) (lf 1515577) (lf 14564253847) (lf 141304224653533)) (node (lf 2080595991) (lf 12819325103) (lf 12913153249393756454942) (lf 3277083)) (node (lf 127005338443943) (lf 56629748359235) (lf 1925227) (lf 1474693)))) (node (node (node (node (lf 1597603) (lf 16912523388) (lf 1597603) (lf 1597603)) (lf 128104447402149) (lf 43985364631560) (lf 8389501035)) (node (node (lf 1695919) (lf 100065759117336) (lf 1695919) (lf 1695919)) (lf 12819226791) (lf 14027448523) (lf 62129856946257)) (node (node (lf 6789122479188201341064) (lf 136354072559706) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 34638710399027) (lf 423388948615282714) (lf 141304358969585)) (node (lf 10805829785) (lf 17248542905) (lf 843875) (lf 3277117))) (node (node (node (lf 1122439) (lf 13422362631) (lf 1122439) (lf 1122439)) (lf 102816082665643) (lf 1663051) (lf 139104127639725)) (node (node (lf 1812127763) (lf 126455112319016) (lf 1812127763) (lf 1812127763)) (lf 16174686377) (lf 101553901350691461298487312) (lf 132506789224625)) (node (node (lf 102815008776339) (lf 138554169589866) (lf 102815008776339) (lf 102815008776339)) (lf 68723570860077) (lf 6241869853) (lf 3195139)) (node (lf 93469629776035) (lf 1153024871049330848) (lf 1892455) (lf 3211601))) (node (node (node (lf 237573) (lf 17046683655) (lf 237573) (lf 237573)) (lf 4094042157) (lf 1053955576194228418) (lf 69826572574767)) (node (node (lf 810733704834072708) (lf 17047126142) (lf 810733704834072708) (lf 810733704834072708)) (lf 279253966913945638) (lf 679955) (lf 17249018073)) (node (lf 10805813403) (lf 16980091053) (lf 139103322218701) (lf 3244303)) (node (lf 56628003282983) (lf 5167947843) (lf 132506789404873) (lf 1105925))) (node (node (node (lf 253969) (lf 15033171985) (lf 253969) (lf 253969)) (lf 1433647) (lf 14832771277) (lf 140203907735759)) (node (node (lf 6715326495144419672198) (lf 131953878499386) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 66524279021593) (lf 14497136790) (lf 1153060608667254972)) (node (lf 6375596055) (lf 12819292319) (lf 53332622934096) (lf 3178789)) (node (lf 127005875298467) (lf 13490512067) (lf 495455339820105802) (lf 12483338298))))) (node (node (node (node (node (lf 548883) (lf 15033171973) (lf 548883) (lf 548883)) (lf 8486322024707295297670) (lf 13893165251) (lf 131407546245291)) (node (node (lf 647199) (lf 15704662122) (lf 647199) (lf 647199)) (lf 7449468971) (lf 8707854109071898132676) (lf 140203773485263)) (node (node (lf 252219172996694024) (lf 123158724870216) (lf 252219172996694024) (lf 252219172996694024)) (lf 12416639145) (lf 16711885001) (lf 8523595838)) (node (lf 10671579287) (lf 105015911309471) (lf 123709890961617) (lf 3227943))) (node (node (node (lf 303109) (lf 1105937) (lf 303109) (lf 303109)) (lf 128105521160357) (lf 128107668906183) (lf 7584194637)) (node (node (lf 401425) (lf 126454038577176) (lf 401425) (lf 401425)) (lf 62125695672361) (lf 16040714439) (lf 132507192107241)) (node (node (lf 1269787) (lf 131956428636256) (lf 1269787) (lf 1269787)) (lf 279256166205636650) (lf 14765744330) (lf 17249050873)) (node (lf 8264866511433774596240) (lf 17248526521) (lf 6913024067) (lf 3162439))) (node (node (node (lf 40134926082057) (lf 15033491552) (lf 40134926082057) (lf 40134926082057)) (lf 102816082649251) (lf 113813212455107) (lf 1080994218401956012)) (node (node (lf 84672462880915) (lf 139649252048936) (lf 84672462880915) (lf 84672462880915)) (lf 3959840803) (lf 132506252353743) (lf 9445818464106941382832)) (node (node (lf 981871590655615122) (lf 138555109113976) (lf 981871590655615122) (lf 981871590655615122)) (lf 12685107381) (lf 6510321693) (lf 3178761)) (node (lf 95119098552483) (lf 6644342851) (lf 60480052314150) (lf 3318163))) (node (node (node (lf 9887797121271134814212) (lf 11275477032) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11879686315) (lf 5436448837) (lf 69826438291535)) (node (node (lf 10256524826167014998022) (lf 126456051843126) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 101717107859607) (lf 5570600981) (lf 2072701)) (node (lf 14832378013) (lf 69823216705591) (lf 53332690034767) (lf 3277077)) (node (lf 88858040197222780681601030) (lf 630853) (lf 136905372803273) (lf 1089553)))) (node (node (node (node (lf 1335429) (lf 15704342533) (lf 1335429) (lf 1335429)) (lf 31338833158153) (lf 8486430125394151096454) (lf 130857723322538)) (node (node (lf 1433745) (lf 16644186232) (lf 1433745) (lf 1433745)) (lf 11879702699) (lf 6376005711) (lf 9372026984762366017742)) (node (node (lf 101715094462613) (lf 136352864600136) (lf 101715094462613) (lf 101715094462613)) (lf 12416622761) (lf 1117015867454455960) (lf 140754603065534)) (node (lf 1318945) (lf 140200551833775) (lf 123709622460577) (lf 3309867))) (node (node (node (lf 1351813) (lf 11274616839) (lf 1351813) (lf 1351813)) (lf 8560118005452542083208) (lf 128107668971721) (lf 8389501005)) (node (node (lf 1450129) (lf 138548666662936) (lf 1450129) (lf 1450129)) (lf 11879702701) (lf 62128917192783) (lf 132507192074417)) (node (node (lf 10404224882845128286226) (lf 128658296356966) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015911211163) (lf 14698496154) (lf 141303956250849)) (node (lf 3422855203) (lf 17248493745) (lf 6644342821) (lf 3342663))) (node (node (node (lf 110512261243017) (lf 15704580202) (lf 110512261243017) (lf 110512261243017)) (lf 837765199746654370) (lf 129206375243971) (lf 62129856929895)) (node (node (lf 1946361877) (lf 14631207002) (lf 1946361877) (lf 1946361877)) (lf 12148056213) (lf 132506252353737) (lf 679987)) (node (lf 4093878299) (lf 103916399665325) (lf 8389369885) (lf 3195149)) (node (lf 774711505958748292) (lf 13356277955) (lf 131407143297191) (lf 3285391))) (node (node (node (lf 1286277) (lf 12215001142) (lf 1286277) (lf 1286277)) (lf 11879686309) (lf 7315497029) (lf 132507192090855)) (node (node (lf 100615985504407) (lf 138550679928886) (lf 100615985504407) (lf 100615985504407)) (lf 101167352037526) (lf 5503483924) (lf 8389361724)) (node (lf 1302559) (lf 69823216672799) (lf 69825498701855) (lf 3277079)) (node (lf 100616656707747) (lf 112163408068740) (lf 1117024664621465768) (lf 11274616837)))) (node (node (node (node (lf 1597575) (lf 16643981317) (lf 1597575) (lf 1597575)) (lf 252227970163572744) (lf 43985364631620) (lf 1941613)) (node (node (lf 1695879) (lf 17046839422) (lf 1695879) (lf 1695879)) (lf 11745452199) (lf 6375989319) (lf 9372026984762097385646)) (node (node (lf 119307817394327) (lf 126458467762266) (lf 119307817394327) (lf 119307817394327)) (lf 136901614182553) (lf 52232909905995) (lf 17114710206)) (node (lf 10625756950164884652048) (lf 12819341473) (lf 1153045214430625952) (lf 3309873))) (node (node (node (lf 188423) (lf 12214255623) (lf 188423) (lf 188423)) (lf 58827831861283) (lf 8560262138234951729288) (lf 132507057873101)) (node (node (lf 1812111379) (lf 102265856147496) (lf 1812111379) (lf 1812111379)) (lf 11879686313) (lf 62128917192777) (lf 132507057856689)) (node (node (lf 102814874558611) (lf 139653412798566) (lf 102814874558611) (lf 102814874558611)) (lf 103366643761306) (lf 53332555816989) (lf 9482770506747171700960)) (node (lf 11208532131) (lf 1153025970829459616) (lf 6577225764) (lf 3293515))) (node (node (node (lf 237585) (lf 16644104312) (lf 237585) (lf 237585)) (lf 4094009387) (lf 129207314800843) (lf 69826572574823)) (node (node (lf 99516339626131) (lf 16107602032) (lf 99516339626131) (lf 99516339626131)) (lf 34638441930791) (lf 8855446076609906933904) (lf 2072757)) (node (lf 4093878293) (lf 12685058221) (lf 123709890977949) (lf 3326221)) (node (lf 30239321546787) (lf 1613893) (lf 1071984270166769830) (lf 3187075))) (node (node (node (lf 1679517) (lf 13422960712) (lf 1679517) (lf 1679517)) (lf 15906218149) (lf 14832738507) (lf 140203907735783)) (node (node (lf 10671546515) (lf 123157785346106) (lf 10671546515) (lf 10671546515)) (lf 31339772715033) (lf 1769670) (lf 16980484317)) (node (lf 4228112411) (lf 12819325087) (lf 1843297) (lf 3178785)) (node (lf 127005875314855) (lf 56630151028807) (lf 61030211084363) (lf 12214255621)))) (node (node (node (node (lf 873787397950718084) (lf 17046683653) (lf 873787397950718084) (lf 873787397950718084)) (lf 128104984289447) (lf 43985364615176) (lf 7315742797)) (node (node (lf 927837191354318982) (lf 102264782405656) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452263) (lf 14027448519) (lf 62129789829200)) (node (node (lf 7969822190145161576596) (lf 138553095848026) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 34638710399019) (lf 423388948615217178) (lf 141304358969569)) (node (lf 15100813471) (lf 12819243169) (lf 876643) (lf 3309885))) (node (node (node (lf 1237127) (lf 13422878792) (lf 1237127) (lf 1237127)) (lf 129204361732267) (lf 58829979623499) (lf 139104396091597)) (node (node (lf 5570224147) (lf 128654135607336) (lf 5570224147) (lf 5570224147)) (lf 8855234388183685070992) (lf 114912858317001) (lf 9445818464107210014928)) (node (node (lf 120407194820755) (lf 139653681234026) (lf 120407194820755) (lf 120407194820755)) (lf 68723570860061) (lf 68725718605901) (lf 3219847)) (node (lf 1351717) (lf 1597507) (lf 61029808136231) (lf 3244369))) (node (node (node (lf 368645) (lf 17046757502) (lf 368645) (lf 368645)) (lf 7315267629) (lf 1053962173398221003) (lf 69826438324327)) (node (node (lf 1237015) (lf 102266795671606) (lf 1237015) (lf 1237015)) (lf 279253966913945622) (lf 6107586627) (lf 17249018041)) (node (lf 10537361557) (lf 16980091037) (lf 139103322218653) (lf 3260687)) (node (lf 56628540153895) (lf 565315) (lf 132506789404841) (lf 1089543))) (node (node (node (lf 385041) (lf 15033573472) (lf 385041) (lf 385041)) (lf 4228259887) (lf 15906513101) (lf 140203907735727)) (node (node (lf 1253401) (lf 136351925076026) (lf 1253401) (lf 1253401)) (lf 1405154423445192728) (lf 1622166) (lf 2089087)) (node (lf 6375858207) (lf 17114325175) (lf 53332622934048) (lf 3195173)) (node (lf 127005875364007) (lf 127007083520195) (lf 495455339820105770) (lf 13422362629))))) (node (node (node (node (node (lf 548899) (lf 15033475168) (lf 548899) (lf 548899)) (lf 1384489) (lf 127007486173379) (lf 130307900137643)) (node (node (lf 647215) (lf 16107044881) (lf 647215) (lf 647215)) (lf 4228243495) (lf 1695823) (lf 140203773485231)) (node (node (lf 252219172996677640) (lf 126457259802696) (lf 252219172996677640) (lf 252219172996677640)) (lf 12416639129) (lf 14564270233) (lf 69826371108926)) (node (lf 12819095707) (lf 140200551866551) (lf 123709890961569) (lf 3309863))) (node (node (node (lf 565253) (lf 1187975) (lf 565253) (lf 565253)) (lf 6789194545579406164104) (lf 128106595147913) (lf 7584194605)) (node (node (lf 663569) (lf 128653061865496) (lf 663569) (lf 663569)) (lf 11215841098488869093392) (lf 1071971074416656582) (lf 141303419363565)) (node (node (lf 50031738724379) (lf 136354475212896) (lf 50031738724379) (lf 50031738724379)) (lf 279256166205636634) (lf 14765744282) (lf 141304224686305)) (node (lf 1335331) (lf 12685025441) (lf 6913024035) (lf 3211591))) (node (node (node (lf 79790579942186610048679940) (lf 15435874311) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 129204361715875) (lf 120410416455883) (lf 1135037413930401964)) (node (node (lf 1220629) (lf 12215287862) (lf 1220629) (lf 1220629)) (lf 3959840787) (lf 123709085556937) (lf 9445818463007429755056)) (node (node (lf 981886983952629915) (lf 139654620758136) (lf 981886983952629915) (lf 981886983952629915)) (lf 12685107373) (lf 68725987057741) (lf 3227913)) (node (lf 99517145063587) (lf 5033746499) (lf 131407277777095) (lf 3195245))) (node (node (node (lf 1286289) (lf 1474577) (lf 1286289) (lf 1286289)) (lf 11611234469) (lf 6241787981) (lf 69826438291503)) (node (node (lf 10256632915856606773254) (lf 128655075131446) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 105015642742935) (lf 6241689621) (lf 68726792364093)) (node (lf 14832345237) (lf 69823216705583) (lf 69825498701915) (lf 3162391)) (node (lf 88859811084653856798556166) (lf 112713432342723) (lf 132506789159081) (lf 1187973)))) (node (node (node (node (lf 1597573) (lf 15704563818) (lf 1597573) (lf 1597573)) (lf 252227970163589156) (lf 1646665) (lf 1071986469458493610)) (node (node (lf 1695889) (lf 16912449553) (lf 1695889) (lf 1695889)) (lf 11879702695) (lf 7449747535) (lf 9372026984762366017710)) (node (node (lf 119307280507029) (lf 138551887888456) (lf 119307280507029) (lf 119307280507029)) (lf 12416622745) (lf 1794139) (lf 17181958334)) (node (lf 53328528793625) (lf 140200551833759) (lf 1153045214430691536) (lf 3178801))) (node (node (node (lf 1613957) (lf 11275395112) (lf 1613957) (lf 1613957)) (lf 8560118009301034123400) (lf 8560262142083443769540) (lf 8389500973)) (node (node (lf 1712273) (lf 139648178307096) (lf 1712273) (lf 1712273)) (lf 11879702697) (lf 53331750395977) (lf 132507191877809)) (node (node (lf 10404368998033204142098) (lf 131956831289446) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104466222637226) (lf 1810525) (lf 17249018097)) (node (lf 2886000675) (lf 17248428193) (lf 7315431461) (lf 3162443))) (node (node (node (lf 6198790635083801870468) (lf 16107044871) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1053937981860438178) (lf 129207314784459) (lf 69826572574827)) (node (node (lf 10182728842672787832836) (lf 15033860192) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 846777897163456660) (lf 8265082710607389065360) (lf 6577340466)) (node (lf 2214830101) (lf 103916399665309) (lf 105181121531399715726917660) (lf 3244301)) (node (lf 810742502000967812) (lf 13624713411) (lf 130857454854342) (lf 3309935))) (node (node (node (lf 1417349) (lf 12482723857) (lf 1417349) (lf 1417349)) (lf 12685025453) (lf 7315628109) (lf 140203907735787)) (node (node (lf 10671562903) (lf 139650191573046) (lf 10671562903) (lf 10671562903)) (lf 855785096552431766) (lf 50583038361620) (lf 17249050861)) (node (lf 4228128799) (lf 11732412989545260630046) (lf 69825364451407) (lf 3195163)) (node (lf 127004935774371) (lf 112163609419908) (lf 1117020816129196200) (lf 11275378728)))) (node (node (node (node (lf 1335443) (lf 16644087928) (lf 1335443) (lf 1335443)) (lf 97318121824421) (lf 360328107062231048) (lf 7584194667)) (node (node (lf 1433759) (lf 92369177608216) (lf 1433759) (lf 1433759)) (lf 12819226795) (lf 7449731143) (lf 9372022478413690945710)) (node (node (lf 119309428007063) (lf 128657491050586) (lf 119309428007063) (lf 119309428007063)) (lf 9150418326558640242840) (lf 52232909905947) (lf 141304359002353)) (node (lf 10805829789) (lf 17248542909) (lf 1153045214162190496) (lf 3178809))) (node (node (node (lf 319495) (lf 12214919222) (lf 319495) (lf 319495)) (lf 10994520702001000833058) (lf 8560262142083443769480) (lf 132507057873069)) (node (node (lf 3422724115) (lf 119858042454056) (lf 3422724115) (lf 3422724115)) (lf 132503030833321) (lf 101553310987325458780586000) (lf 132507057660081)) (node (node (lf 120407060603027) (lf 131957099724906) (lf 120407060603027) (lf 120407060603027)) (lf 104466155389082) (lf 6241869901) (lf 3162371)) (node (lf 11476967587) (lf 1153025970829394080) (lf 59380205125668) (lf 3342667))) (node (node (node (lf 368657) (lf 16912449543) (lf 368657) (lf 368657)) (lf 7315234859) (lf 129207314768067) (lf 62129856897071)) (node (node (lf 99516339658901) (lf 16644472952) (lf 99516339658901) (lf 99516339658901)) (lf 34638307680295) (lf 745555) (lf 16913465524)) (node (lf 6241361941) (lf 12685058205) (lf 139103053766861) (lf 3162383)) (node (lf 56627600613411) (lf 4899512387) (lf 130857387475110) (lf 3219847))) (node (node (node (lf 1679533) (lf 14630469649) (lf 1679533) (lf 1679533)) (lf 15906349229) (lf 15906480331) (lf 132507192058063)) (node (node (lf 12282159251) (lf 126456320278586) (lf 12282159251) (lf 12282159251)) (lf 66524279136297) (lf 1769622) (lf 16980484285)) (node (lf 6375596059) (lf 17114325179) (lf 53332690051153) (lf 3211553)) (node (lf 100617059360931) (lf 12027628456416746422278) (lf 61030211084331) (lf 12214902838)))) (node (node (node (node (lf 1089541) (lf 17046741118) (lf 1089541) (lf 1089541)) (lf 128104447402121) (lf 128106595147973) (lf 7315742765)) (node (node (lf 1187857) (lf 109961363914776) (lf 1187857) (lf 1187857)) (lf 16040583343) (lf 16040730831) (lf 62129789829168)) (node (node (lf 7969822186296669536392) (lf 139652607492186) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33539064487963) (lf 414381199000682522) (lf 17249067257)) (node (lf 10805813401) (lf 17248542897) (lf 811075) (lf 3277119))) (node (node (node (lf 1368199) (lf 14630469639) (lf 1368199) (lf 1368199)) (lf 102815948431523) (lf 58829979607107) (lf 139104396091565)) (node (node (lf 10134659219) (lf 131952670539816) (lf 10134659219) (lf 10134659219)) (lf 3959873587) (lf 132505178595533) (lf 9445818464107210014896)) (node (node (lf 120409073901723) (lf 136355548954736) (lf 120409073901723) (lf 120409073901723)) (lf 1423171021246398492) (lf 68725718605853) (lf 3227907)) (node (lf 2751766563) (lf 4765294659) (lf 60480052543558) (lf 3342673))) (node (node (node (lf 368669) (lf 10200743953) (lf 368669) (lf 368669)) (lf 4094009381) (lf 1679437) (lf 61030076833839)) (node (node (lf 30238247673875) (lf 109963377180726) (lf 30238247673875) (lf 30238247673875)) (lf 252231819058266134) (lf 6107586579) (lf 16712016089)) (node (lf 12684861595) (lf 9298010295745849426076) (lf 1008927827197264028) (lf 3293455)) (node (lf 56628003266595) (lf 5167980613) (lf 136904835915977) (lf 1106053))) (node (node (node (lf 647185) (lf 15435874321) (lf 647185) (lf 647185)) (lf 7449485359) (lf 14832738501) (lf 140203773485287)) (node (node (lf 18143619751945) (lf 138550948364346) (lf 18143619751945) (lf 18143619751945)) (lf 12416639157) (lf 15101272265) (lf 69826438225983)) (node (lf 10805829787) (lf 17114325167) (lf 436900847076114464) (lf 3227941)) (node (lf 6715398561535624495238) (lf 13893181639) (lf 486447590205374506) (lf 13422862408))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x252e0a1800b00f1 0x2224a6c0f109f1 0x1f5c3ac494f8eb2 0x254600480890e76) (w 0xf4a4a9c1e103c6 0xf8c482495588a2 0x256620184f492af 0xcc24adc3650e05)) (q (w 0x1154292495d868a 0x18ec31c807892bf 0x258e2e1892092c3 0x25963ab87d50f71) (w 0x19439b87d50e95 0x115c30849678012 0x1cde39b800892d3 0x1943a6c73d0e99))) (q (q (w 0x6ea3acc75912d7 0x11dc03c496d8536 0x25be306861304ee 0x224b8c55700f1) (w 0x77416d49738e76 0x25de1ba833092eb 0x1c2a4bcc1410a4d 0x25f633d897b8e2e)) (q (w 0x18024bfc64d1241 0x1c6c38549818b3a 0x261614f809c9307 0x261e2ce861b0bf5) (w 0x17f24c4c66d0c25 0x184a4c5c59d0c2e 0x129404e498d8496 0x12944c2498f8d16)))) (q (q (q (w 0x1cec2cf8008930b 0x135c36749918e7a 0x26562cd85b29327 0x10724cbc3e30b69) (w 0x20624ccc4190916 0xd641dd499b8daa 0x9c0108998933b 0x267e27f85969333)) (q (w 0x135c27649a18e46 0x26962d186ce9347 0x174a3d4c7d30f51 0x1b242da49a78806) (w 0x1f4c3c249a989da 0x26ae2cd85b48f0b 0x16fa4d6c027004a 0x14cc37649af87ea))) (q (q (w 0x26ce32a87029363 0x1e24dac30105d9 0xaec1dd49b786b6 0x26ee26685969373) (w 0x1c124dec2ff05d5 0xddc4ae49bf8ace 0x9c01189a29383 0x270e0fa82ec9347)) (q (w 0x13c24e2c6750e19 0x8443f649c78a86 0x272e22a852c9393 0xcc24e6c2bb0771) (w 0x188c4ca49cf8696 0x1dbe3eb876e93a3 0x274e38284990e05 0x1e24eac40309f5))))) (q (q (q (q (w 0x13fc27b49d78c7e 0x276e247870093b3 0x2224eec56b0b02 0x2724efc6590cb6) (w 0x7d44da49e18536 0x279620185ce93c7 0x1c2a4f3c4170ff9 0x7d42e849e98d12)) (q (w 0x27b61b882ea93d7 0x27be2cd86550b81 0x16fa4f8c59b0b85 0x27d632a89f38b36) (w 0x275a4fbc37d1379 0x18f436349d78c7a 0x27ee4d6880893f3 0x10724fec6650e01))) (q (q (w 0x188c37449ff896a 0x280e36987f09403 0x1602502c1410a59 0x1d0c3b04a07896a) (w 0x15e427847438112 0xec23b0c0270046 0x2724504c30d0576 0xb641b287f9068a)) (q (w 0x1cd43b0870506c2 0x63437280250aea 0x280c40a82f9020e 0x272637e80210046) (w 0x277e3f087d913bd 0x125424684ff13cd 0x1c041b5808909ee 0x1ce43ab89df0e06)))) (q (q (q (w 0x65439987751022 0x9c3ec89c9100a 0x38406e805b0fc2 0x280c40a82f9020e) (w 0x27263f880210046 0x271e0138023138d 0x20124efc2af0761 0x272440e8723138e)) (q (w 0x105a4e4c7f11336 0x13f42ca83f10952 0x13fc27887fd0a5e 0x26e618689b8882f) (w 0x8c010841709ed 0xc344e64417804e 0x271c20b880493cf 0x8c0108107031a))) (q (q (w 0x1fc44e4899b05f2 0x105e06e8a03102a 0x1dd24cdc48d13b5 0x39c0ca87670faa) (w 0x1c14083817b0ec2 0x8c01080010fb2 0x20741b0805b0fc2 0x3743f889bd06fa)) (q (w 0x27ea000c4170fea 0x417d87ed03ea 0x3743f882ff05da 0x280c40a84170fea) (w 0x1d743e6879e8003 0x260a02dc08906de 0x186c40644178cde 0x1d9e1f885d68ec3)))))) (q (q (q (q (q (w 0x175a3cfc1fb05d9 0x19dc2e749c983a6 0x280e0d1812093b7 0xbb2505c3ff09f5) (w 0x7ac1164a0d83da 0x284615d83b2941f 0x9c01280231351 0x284e36489969353)) (q (w 0x165a50ac4010b9d 0xc4c5014a178a16 0x28661be870e9407 0x1c4e1bf867d0e25) (w 0xeda4b8c55912e1 0x13f250dc1810312 0x50a210c4f70842 0x149427e80c30ab2))) (q (q (w 0x1140834a1d8a5a 0x174c33c81fe943f 0x288600d84090b9e 0x19e433b80f90139) (w 0x102451085cf09fa 0x1e42ae86469443 0x102c4ed4a238906 0x6842ae859293b7)) (q (w 0x289e18282e8944b 0x28a633c81f90ba1 0x8ba4dbc35d136d 0x28b61828a2b83ea) (w 0x28be1e7847307d9 0x1f3a3d7c7d50f5d 0x224334875f0f8a 0x28ce1f185b09463)))) (q (q (q (w 0x28ca51ac6190dd1 0x28e62ce8a378c36 0x1b0a51dc61b0dd1 0xce41db4a3d8c8e) (w 0x1ce439b4a3f86c2 0x13fc51c88748e6f 0x1ba239cc891110a 0x290643e8a398a86)) (q (w 0x2244442861b0e72 0x290e51d88848e73 0x21a23a5c74b00c9 0x1ce639c8a458daa) (w 0x1702523c5e30b9d 0x37427e4a4983a6 0x29361be870c9497 0x18042fe84630881))) (q (q (w 0x293e19c83b08c03 0x25ca3acc7590111 0x1cea39ec73d07ba 0x185c2d8473b8fae) (w 0x3344b349738b3a 0x208c3f1809f0192 0x294e30d86ea94a3 0x167430e83e50b61)) (q (w 0x136426d89668c3b 0x295e0ee85c294ab 0xeea52cc3e10b61 0x19742e04a5b85fe) (w 0x297e25a869c94bb 0x27fa530c2bf05b9 0x19742df49ff87c6 0x299622d852c94c7))))) (q (q (q (q (w 0x174a533c59d0b65 0x7ec2eb4a6983f6 0x29b639486c294d7 0x16fa537c64f0e01) (w 0xf8c2744a718c96 0x29d61f8843094e7 0x170253bc3390dd9 0x48253cc59b03c2)) (q (w 0xbcc4ce4a7b81e2 0x15ea53ec0ad0156 0x7742e04a7f896a 0x16c2541c59b1503) (w 0x19543804a858c2a 0xf8c54286c2950f 0x1b1437986c0950b 0x1b3a544c0af015a))) (q (q (w 0x192c3864a8b89be 0x2a3e20185ec951b 0x2a46448852f1401 0x293e3768361149d) (w 0x295a549c6950c15 0x18543744a958b36 0x22042d18884952f 0x1b0a54cc6750cde)) (q (w 0x21c254dc8850cde 0x14bc3764a9d94c2 0x2a8631185b0953f 0x2a8e00c814114c9) (w 0x1c12552c7191431 0x19743804aa786ca 0x2aae32586c29553 0x1d743e687790325)))) (q (q (q (w 0x1ac2af4aad8112 0x29f44344aaf80ce 0x1d6e3ad808894fb 0x29ca533c61714cd) (w 0x13fc43a8ab189ae 0x2abe43c852f155e 0x842559c64b0e05 0x7bc2e84ab5808a)) (q (w 0x2ae62cd86ce956f 0x197436186331109 0x2aee05780ad0c96 0x1c2a55ec3f109e9) (w 0x1c2a55fc7170cea 0x1cac2cb4ac18e32 0x1ac557855f0ac2 0x157e05780ab00ce))) (q (q (w 0x29f41b083771539 0xcc253ec7190e1e 0x22c41380fb0186 0x2abe1b08702953b) (w 0x12d420ac3e30829 0x2b1618983b09587 0x182a563c3e309e1 0x188c5194a7194e2)) (q (w 0x1c2a565c59b1593 0x3ec27e4acd8cfe 0x2a42567c0190812 0xfc420a4a91948a) (w 0x2b4e1b083b695a3 0xd2c1d881171539 0x2b4055836510e2 0x1c3a54ec36110da))))))) (q (q (q (q (q (q (w 0x28fc3814ad58e32 0x2b5e311869c947f 0x222456cc7210e15 0x30c5324adb9522) (w 0x19bc5214a658032 0x2a44444852f15b6 0xfc45254a439122 0xdf443685bf14fa)) (q (w 0x2a64385864b0e1e 0x1c5c55f870b1102 0x290e54888891486 0x2ac37886f9076d) (w 0x290c44a8aaf015a 0x22243788aba9497 0x292c52188951522 0x19b439c4a4b9102))) (q (q (w 0x143452585db1512 0x2a4444486d909ea 0x157e078855f0aa6 0x1bd436185c70d8d) (w 0x171e05780ad0de2 0x2254525cabb13e5 0xfc42e387291102 0x290c54888890abe)) (q (w 0x2a4439488888abf 0x2224525c8811496 0xfc452188951522 0x1ce433686c294fb) (w 0x1bc405780ad0dea 0x157c27e84f714fa 0x292a2afca911112 0x2a4444483f10b8e)))) (q (q (q (w 0x1c0a2e3ca43112a 0x1ca444088951576 0x171c27a84fd153a 0x2a444448a43112a) (w 0x1ce632589c88de3 0x26724e4c70305c2 0x272417988690e52 0x13f406e8a9d0de2)) (q (w 0x157c43685c709ea 0x2a4444480ad0156 0x158a2afca43112a 0x2224033806b0e66) (w 0x5442be45c79522 0x192c56987028de3 0x1bb430a83390d86 0x2bc05680ab0dd2))) (q (q (w 0x222429785c7133b 0x290c44a88911522 0x1c2a2afc55f0b8f 0x1b442e349c98e3e) (w 0x2a822afc55f111a 0x74c2e145c78b36 0x290e31385b2911b 0x2b62525c38705e1)) (q (w 0xddc38a4a7d8cea 0x2a461e7845a9513 0x24b23abc7d50ead 0x13f254cc59b0b3a) (w 0xdfc3864a9d8312 0xac433e86c49577 0x278601f89e0957f 0x28ca569c3e31205))))) (q (q (q (q (w 0x11f42674adb8b36 0xdec07682ea95bb 0xe941cb82e895bf 0x156c2ae8078874b) (w 0x152437886ec8abb 0x2b860fd82f08de3 0x2b8e15f8365064d 0xba2572c1f5144d)) (q (w 0x1f543d24ae783ea 0x190403b86428f4b 0x190e30a860c8c83 0x25ba574c3450761) (w 0x2bae19b832f02be 0x1b12576c59b0b81 0xf4a577c733099a 0x101427a4af188a6))) (q (q (w 0x2bd619c86ea95e7 0x69257bc2331315 0x280257cc17f02b6 0x13fc27a4afb8a66) (w 0x2bfe125832e95fb 0x222580c5670e01 0x2c0e25c896592ca 0x1b8a582c5671551)) (q (w 0x19fc38a4b078a0a 0x2c2e29986e89613 0x2bd2586c1b9065d 0x6dc0e74b0f8c46) (w 0x3040ae80da9623 0x2c4e124832e81b7 0x16fc36783c907ed 0x1d343c84b158b36)))) (q (q (q (w 0x13ea3a6c2a700ca 0x2258bc0dd07e2 0x100c523473b8e76 0x1afc23e86c49633) (w 0x2c7630c86ea9637 0x1d4a58fc6c90b61 0x27ba3a9c0650f8a 0x1c12590c70305aa)) (q (w 0x2c961b68b238ada 0x2c9e145828905b5 0x93a594caf50765 0x1d5c0444b2b84d6) (w 0x2cb6121832e8eaf 0x2cbe31a863700f1 0x13f2598c4cb0b29 0x1340914b33894a))) (q (q (w 0x2cde22a84a6966b 0x2ce622a86810c15 0x2cee2e881d305b5 0x2cf635f849f0d8d) (w 0x175a59fc19f0775 0x12f42184b418816 0x2d1602681209687 0x2a42517c02f145d)) (q (w 0xac06d4a9188e6 0x2be60558af881b7 0x73a0e6c02d0399 0xbc1f741cf805a) (w 0xfa601783e887df 0x8021f6c02f07d9 0xfc1024201807e 0x80e01f8202840b)))))) (q (q (q (q (q (w 0x7fa0e8c02d03a1 0xf407d41ff807e 0x2616020898481f7 0x1420d2c0ab0349) (w 0xec02740518076 0xaf605682bc809f 0x134206cc02b01b1 0x2bc26944d1815e)) (q (w 0x133e05784ce89a7 0xfaa029c03b00a5 0x10420643eb805e 0x135605784d4881b) (w 0x2c4256ec0af15b9 0x8c0674b1184ce 0x12e010804a819f 0x12ea25cc0a70971))) (q (q (w 0x8402344bb814e 0x1260108048808f 0xfe225bc0a7096d 0xe41fb43f98072) (w 0x7a601b81e887ef 0x79a0f2c03703c9 0xd407341e7806e 0x70e01281c281cf)) (q (w 0x652153c0a5054d 0x28c0c941958146 0xaae05282aa8327 0x392154c0a50551) (w 0x1044c740e5806a 0x28963958a24931f 0x2b7a389c7210e25 0x545674adf860e)))) (q (q (q (w 0x254e01b8952959f 0x264a510c0151441 0x1cfc0044b478b3a 0x263a080088e7f) (w 0x1923a0c75100c9 0x1d54032474f8e9e 0x1d463ae808880cb 0x1e22044c75f0111)) (q (w 0x1f5c3be47558faa 0x1d7e3eb878a8ebb 0x1f1a3bec7d70f61 0x1f4c3a347898fae) (w 0x1d8e3e987628e8f 0x1dfa3b5c7d30ed5 0x1f4c39f477f8fa6 0x1e2e3e687928e7f))) (q (q (w 0x1d023c9c7cd0f55 0x1f343a847418f9a 0x1d263e287488ea3 0x2223d5c7c50f69) (w 0x1e8c00440898f8a 0x1963d180648013 0x7201ec03d0039 0x1f6c00e4095812a)) (q (w 0xc6018801c8f47 0x7201dc03b0039 0x10400e403f807e 0x246048801c8083) (w 0x72049c0930039 0x209c00e47b1904a 0x1f16420801c8f6b 0x723e3c82f0039))))) (q (q (q (q (w 0x20ac00e47cd9092 0x1f56419801c8fa7 0x723ebc83d0039 0x217400e47db909a) (w 0x209e42a801c904b 0x72415c8450039 0x20dc00e482f90b2 0x76428801c9067)) (q (w 0x272008c0110139 0x5404e40138026 0x2763ef809c802b 0x11a025c0330095) (w 0xcc02440478066 0x12e050804a8093 0x122023c0a1008d 0xa402840498142))) (q (q (w 0x13e014804e80a3 0x2c42029c02900a5 0x7c3d147df805a 0xc63ee80308f47) (w 0x1ec201dc0290075 0x1f9c3da47b18fca 0x2763f3809c8f6b 0x1f1241bc371139d)) (q (w 0x1fbc3e347c59006 0x1f3640587cc8f8f 0x1f523e9c7eb0fa5 0x1ffc3eb47d58fe6) (w 0x1f6e40787da8faf 0x209a3f7c81f1049 0x201c4154803902e 0x206e40d882e9017)))) (q (q (q (w 0x72412c7f71065 0x7044ca401d9026 0x182c1358612904f 0x20be22b83d29057) (w 0x175a419c1b905d1 0x17c241ec041007e 0x21062e885d7084a 0x21163e285331015)) (q (w 0xbaa424c2650c19 0x2a4029484d81ee 0x2a64bf892280a7 0x214635586b10c15) (w 0x231449a8a9511dd 0x188c30d893690ab 0x21762ce85b090b3 0x186c2d8497f8fb6))) (q (q (w 0x24f2588ca99139f 0x19342fd4b4990ba 0x2d3630d893c9697 0x14cc48b4b499692) (w 0x168c52e4b4f9246 0x10401e84f894bb 0x2d4e2ed85ce96a3 0x18325aacb2f0c15)) (q (w 0x6ea5abc24b165e 0x8525acc299053a 0x239a5adc2fb008a 0xf3c2954b5d8c36) (w 0xbe417b8896879f 0x22cc17d889a912f 0x12b43ac4897912e 0x92c5754b5f8966)))))))) (q (q (q (q (q (q (q (w 0x2d8e15f82da96c3 0x2d9645882f7118d 0x25425b3c5a112a1 0x16842bd80b50912) (w 0x13ac28d85190b3e 0x2d9a244c5310d9e 0x1cfc3d94b678b3e 0x2dae1f284e896d3)) (q (w 0x1d043bc4b6d8a82 0x1dac3ad4b6f8326 0x4400987c496e3 0x160243cc879002a) (w 0x1d625b9c0a70146 0x133a5bac36906ce 0xd9416e4b77893a 0x2dee29884ea96f3))) (q (q (w 0x2df649b84b51211 0x7a25bfc1dd14b9 0x2e0610a82130352 0xeda5c1c0f105d5) (w 0x12bc2bd4b85831a 0x76c0eb8950970f 0x64e0c985829713 0x13da5c5c4dd0d9d)) (q (w 0xae43614b8d81e2 0x21fc4238758971f 0x18c403287c89723 0x137e26f873e9727) (w 0x135c5cac53114e5 0x2e662a08b86972f 0x2e6e26c84db0e6d 0x2e76078830705d5)))) (q (q (q (w 0x16d25cfc65512b5 0x25aa272c6c909ca 0x1a825d0c5450a82 0x19544924ba38546) (w 0x193c4ad4ba59242 0x2ea633685ce974f 0x12225d5c53716d5 0x1c1409483670646)) (q (w 0x14c426b85670a36 0x1fc44188867119a 0x1a72191c8db119e 0x175a244c6250966) (w 0x11420e4bad8812 0x2ec607f8212975f 0x15fa5d9c0450425 0x1a8c23582a3170a))) (q (q (w 0x19a431284b30b72 0x253c044896b0f9e 0x54008803e8967 0x2e16120860c8aff) (w 0x15ea5dac3e30b71 0x2dc40724bb79336 0x13a25b8c2dd164e 0x13c21edc4d907b6)) (q (w 0x253c3a58ba107ca 0x4941934bb98eae 0x2eee37d85270672 0x83a1e2c3c50d9d) (w 0x13a25dec27f0512 0x402509c3e31426 0x83a5dfc4db01ce 0x166c0f48669054a))))) (q (q (q (q (w 0x2f06367859d0b42 0x2e0a5e1c3e309d9 0x189c3344bc586c2 0x16e42ce859b1742) (w 0x2f1e1f189971426 0x2f260fd840b0afd 0x27ca4eac50713a9 0x2f2427e4bcb87e2)) (q (w 0x2f3e07889d4979b 0x9325e8c0dd09ed 0x136c39d4bd38372 0x3c41774bd589b2) (w 0xecc151820f03a6 0x19744914bd7860e 0x7a62d081e897b3 0x98c10785b3132a))) (q (q (w 0x2efc2754bdb84b6 0xd0c5d0815102aa 0x1e643c3876b17b6 0x1d5c4a780890eb6) (w 0x2f6c1a14bbf8ad6 0x1cdc3c187990687 0x1b3c2d0859f0e76 0x1e0e06680c909ca)) (q (w 0x15ec0a8899b1771 0x16d413184e10afa 0x2f025edc6c90b66 0x22425987870f9e) (w 0x234c31988d50cb2 0x15142ce859b0df6 0x2f6c27586cf0a5e 0x22645df87010f06)))) (q (q (q (w 0x1fc419c831b17ae 0xd8446c88671062 0xd94463836706d2 0x12ce2d089908637) (w 0x1b3c2da82c50e79 0x100c2eb473d8966 0x106c0e988cb0f07 0x234432584970422)) (q (w 0x266c4fe870101fe 0x1cf44a7856b13ba 0x20c43f880c909ca 0x95c194499190ce) (w 0x4040c88bb9025e 0x1b3426d85b301ce 0x1dac4a7876f0d92 0x100c27e43298eb6))) (q (q (w 0x2c5406e88d113bb 0xf8c16381011196 0x13ac276873d0af2 0x253c3a187ad0652) (w 0x20c43f8856b0dfe 0xd9c1b2836910ce 0xca42708bb6962b 0x2f025ebc6c90b6a)) (q (w 0x1cf43c387cf058e 0x2ee64a780891772 0x23545e0c5db13c9 0x2ee44fe865911a2) (w 0x13b42a283e31196 0x1c043258bd709d6 0x2e7444c8991162a 0x20c43f8850f0636)))))) (q (q (q (q (q (w 0xd9c1b4836110ce 0x253a18dc365118e 0xf6c39d49918efa 0xf6e06680c90e96) (w 0x2e841ed8bd509d5 0x1bea1edc757129e 0x18cc305844f136e 0x198429788d511a6)) (q (w 0x1c042bd864b0cb2 0x21a43f9856b1336 0x6fc0e083da97af 0x2f5c17d831b17b7) (w 0xd9c4638b9d1132 0x1fc41b0836906ca 0xc6e46c88671062 0x32c16e8343064d))) (q (q (w 0x1e1c16380b3016a 0x253c04487990e7a 0x231a1a1c4e50eae 0x13dc06e80f114c2) (w 0x15145dc473d8a0e 0x12645df832909d6 0x2342194cbbd0ada 0xb6c0ee81d30f06)) (q (w 0x1cf444c8329057e 0xd0c3e78bc71196 0x1fc45de894f0112 0x126432588671062) (w 0xca6382856d0e06 0x23441a1c59b132d 0xde42838bc91196 0x2b7c27e84f705da)))) (q (q (q (w 0x2d9444c80f1173a 0x143c19482f305f6 0x22c418d88690fe6 0xf8c5ea84e894c3) (w 0x253c5d0873d1196 0x126443388310fe2 0x2ee6382856d0e06 0x3c456f8bcd05d9)) (q (w 0x23445b188c7060e 0x2ee413d86670512 0x2ee638188690fe6 0x84c0228bc11195) (w 0x9fc14488d111aa 0x22641ed86670cb6 0x219c41887f11772 0x15b438184990c96))) (q (q (w 0xf8c20c4bb98e0a 0xfc428388cb178f 0x226407884fd09ee 0x2ee417d8b65041a) (w 0xc6c53081bf0382 0x774463420d9162 0x1d2c065873a8637 0x13ac27483e507ba)) (q (w 0x1d5c4a78ba117aa 0x298656884fc8197 0x2352106c20d119d 0x2342568c8d30c9e) (w 0x234a5dcc8d50caa 0x1b4446b4bd78b3a 0xc8c46d88d9041a 0xc8e2b58bb6841b))))) (q (q (q (q (w 0x8e2371c5e50dc5 0x1dcc09745f98bf2 0x2f161838bc4976f 0x8c01080010205) (w 0x151c5b785808003 0x253c2b583231336 0x151c5c3402192d6 0x2f760098802970f)) (q (w 0x5e60bc816f0209 0x4be0b980bb025d 0x1edc03288210011 0x18b44b540098886) (w 0xda41b38173929e 0x2f7e43388310fe2 0x18b40df8a5509d1 0x64a5f0ca1307c6))) (q (q (w 0x1d5c010877508d2 0x2f0446841938646 0x25ac465894f0cce 0x28043168be111aa) (w 0x192c43388310fe2 0x13c45c48bb08eeb 0x11b415486690b06 0x1c314862108d2)) (q (w 0x25ac3c787cf0006 0x253c3ab808907b6 0x15b43ba46218a86 0xcf45ef87030e0a) (w 0x1bb437483230676 0x1dd645888cf0a86 0x4400a80130fa9 0xcf40c947cf90d2)))) (q (q (q (w 0x2ec637686e90676 0x182c5efc471099d 0xcec3764be18d7a 0xcec31786ea97c7) (w 0x231a5f3c96b17cb 0x2f9c4a74bc5978a 0x219c41887f106ce 0xcec234875897cf)) (q (w 0x1bb4374857b0646 0x2fa6382836706d2 0x2de25f5c3790f9d 0x18bc4134b79857e) (w 0x266c24b841a97db 0x8343ba88da97df 0xda41b3894e841b 0x2fc60978ae28eeb))) (q (q (w 0xcec37582570649 0x29c051858284af 0x2fd620d887297e7 0x9541428ba1129d) (w 0x15ca5fbc32b064e 0xa9a5fcc7510f86 0x12d434e86a104ba 0x2ff60fb82e897f7)) (q (w 0x2fba5ffc1fd0bad 0x11420c4bef808a 0x14d4093851a9803 0xf3420f83e88a6b) (w 0xa94313869e879b 0x107e282895887d3 0x1bce30586f30a49 0x27921ebc3d707f1))))))) (q (q (q (q (q (q (w 0x2ab42c04c038bbe 0x29c5af4c0596e6 0xa94315869e96bf 0x30262a18bf2980f) (w 0x1d3a605c59b1269 0x54c6024c0d8e8e 0x16041b483670cb2 0x16ca602c7050e02)) (q (w 0x189c0e0820f03d2 0x1a6c2d941e9854a 0x2e840df85a10af6 0x1d6c3c281e907b6) (w 0xd9c32a8659129e 0x2a9c382870106d2 0x22c443388310fe2 0x169c0eb85c083d3))) (q (q (w 0x196c5ed8328981f 0x219c41887f10dfe 0xca62b3856b0ada 0x6fc0668bbf1629) (w 0x15b43f883db12d6 0x20c43ba83670ace 0x1c0c1f4856b10ce 0x7a4194895b0912)) (q (w 0x2364458872911aa 0x7a646788db041a 0x2264194c3651789 0x2c562838b8c87d3) (w 0x7a444c83e90e79 0x22620f4c8cb11b6 0x7a45b282fb162a 0x7a646b88b11196)))) (q (q (q (w 0xa945ad82610d45 0x1514602865916ea 0x2e6453f87050e02 0x2af420d42a5896a) (w 0x103c07e80450a1a 0x2faa1f4c8cf096a 0x2efe1838b8306f6 0x2cc05d8bf709d5)) (q (w 0xafc16e8b7109b6 0x11545df88c7178b 0x219c41887f10de6 0x193c469864b1132) (w 0x13f2379c72911aa 0x2efe0788bbf0816 0x1bcc32a8b6511a2 0xfa444c83290e06))) (q (q (w 0x159c2b6856b119a 0x1fc439488d5054a 0x233c45888671062 0x236c10681e911ae) (w 0x83446c872511b2 0x176c32589e483d3 0x2f945ba42a591a2 0x2fa42a382a50cca)) (q (w 0x219c41887f10de2 0x82152c8cb119e 0xa9438043e997ca 0xda45f78be6854b) (w 0xfa43788b870e02 0x22c415286f1170e 0x219c41887f1119e 0x1f52152c36706d2))))) (q (q (q (q (w 0x288453484fd01ee 0xfa643485db0806 0x303c2a18be307b5 0x20c43f883e911a2) (w 0x1baa379c8b110ce 0x1c96154825d0676 0xb1c08180b90d9d 0xfcc27e8b8901ba)) (q (w 0x166c02285bf07e2 0x1143928b810426 0x226417d86f31196 0x1d6c3c787850652) (w 0xa942b586ff0eae 0xda41b28367118e 0x20c43f888cf1162 0x2e634c88d710ce))) (q (q (w 0xbec31042a58e0a 0x1ba419d833d0326 0x234433385430dda 0x20c43f888b107d2) (w 0xf6c44c419390ce 0x2c9c39e825703aa 0x231c5b282bf16c6 0x233c45887030326)) (q (w 0x235c43388310fe2 0x1e143928b808327 0xca63ab875b0f1e 0xfa613f82890425) (w 0xca617d80450652 0x23441948bbf1131 0xca616888671062 0x106c2bb85af0dd1)))) (q (q (q (w 0x2d6c10985bd0832 0x2ec22dec2fb008a 0x1e3c39285bd0a86 0x1fc419486670eae) (w 0x15ac2b688671062 0x10641ec873a8653 0xfc45e2804501be 0x3740ea894f09fa)) (q (w 0xafc16e8b63164e 0x1c0c19488c716ca 0x15b42b581931196 0x1cd434c80b9054a) (w 0x233c458820d11ae 0x236c43388310fe2 0x280205cc1e90dca 0x18ac37541938a86))) (q (q (w 0x2e1c3a542a58676 0x15245ba43298de2 0x1fc41528a010a8e 0x235441888670cb2) (w 0x1c0446d88cf03d2 0x16f646d870511b6 0x1524315c33d0dd9 0x151c31486e88de7)) (q (w 0x1d5c15286f30e96 0x20c43f883670e4b 0x1cf62b5856d10ce 0x1c94434c65b0e05) (w 0x16f42b6856b0e7a 0x20c43f888cf11aa 0x1cbc0f488db10ce 0x256205cc20d0172)))))) (q (q (q (q (q (w 0x6bc11c41e989fe 0xc1c2818a7a841b 0x125420d45bd8346 0x1de40ca473d9336) (w 0xf7c29b84e88ef3 0x15cc26b896b14f7 0x15ce3a8894f0f86 0x4ac093853712cd)) (q (w 0x1efa095c5210a32 0x1f0e25b852180ca 0x1c0a5c0c5530b25 0x30c27b4bb18c9e) (w 0x2e04293819d0286 0x1bea512ca250aa6 0x25ca5c0c52f0c2a 0xd9c4344bbf87c6))) (q (q (w 0x29c05286a0978b 0x29bc32a892c97b7 0x1145e34be38e02 0x2fae24d84d097cf) (w 0x2fde29e853f16e9 0x17de19285f70e05 0x1a8a137c26f0579 0x29c0528c058c46)) (q (w 0x304e31188be9823 0x30560d582530471 0xed260bc2a9041d 0x135c28d4c198346) (w 0x307626585989837 0x21ca60fc56f0e01 0x308605380a1083a 0x27f2611c66d0ba1)))) (q (q (q (w 0x68c0914c258ade 0x4c00a803c984f 0x30ae0be894e9853 0x61407d4c2d892a) (w 0x30c6391870e985f 0x27ba619c6890e29 0x10442d84c35850e 0x19542cd86230d3a)) (q (w 0x30de4b58c2c8823 0x125461cc3bf07ed 0x2f6c3a187ad0b62 0x30d40be859b0c46) (w 0x125420880390e06 0x30da208c6550e02 0x10442df4c358072 0x1e2208c59b0caa))) (q (q (w 0x149c296816908ea 0x4c008880a986f 0xe1c1974c3b90fa 0xcd414b8b2a987b) (w 0x6bc11b4b2b8662 0x9a419b42818502 0x58419a42698662 0x1d40398646987f)) (q (w 0x310e2a186ec9883 0x31161f283dd12cd 0x182a623c67f0e19 0x10443e64c498c66) (w 0x313636484ec9897 0x1cda625cc4b0039 0x70a627c59f0b42 0x8c23bdcb9b0ef6))))) (q (q (q (q (w 0x62408d4c518576 0xa40168c5098a7 0x3156281812298a3 0x12e462bc1910b05) (w 0x1b3c2d584e898b3 0x31763368bc098b7 0x183262fcc5b0dd1 0x2c9c3814c618492)) (q (w 0xde41774c6386d6 0x142c5f54c6583e2 0x319e0d185930b2a 0x1c02273c4e70b61) (w 0x13da634c6590ad6 0xda45914c6b8a0e 0x31b614982bc9647 0x2c29684d70f89))) (q (q (w 0xafc4d2800f001a 0x1b41bb87fb1296 0x1f3425187f70fce 0x3c006880f0016) (w 0x1a14038806f0d12 0x14944224c6f813a 0x3c006800b0a5e 0x1c8c38c881b1402)) (q (w 0x3c006800b0e1e 0x31ce1a2832e98e3 0x742518c6f18e1 0x3c006800b0cf6) (w 0xd2c1974c6f813a 0x34638801c98eb 0x26c22d800f0016 0xdfc007868700e2)))) (q (q (q (w 0x30c2637cc6f0cfa 0x182419b4c718702 0xcfa63bc13f0a5a 0x7263cc7410f36) (w 0x1c64390881b0326 0x3c006800b0e1e 0xe0461888070702 0x149c4224c6f98de)) (q (w 0x206c00e8a010a5e 0x1c8c38c87211296 0x1c5438583770702 0x1f9c037806d00e2) (w 0x31bc006800b001e 0x21162ce86ce8fcf 0x18824a5c3c10881 0x2c9438189d3164e))) (q (q (w 0x1f4c37486f304ae 0xbcc186830f0f8e 0xb42a18a77059e 0x3c006801f0016) (w 0xafc3f287dd0056 0x207c3fd87f706ca 0x2c40387d50fce 0x309a310c00f001a)) (q (w 0x832613c02b0052 0x1ba2106c32514a6 0x1d2c3168c6f8a96 0x1d5c3c6820d067a) (w 0xb6c593817b0112 0x1c0c55389d305ba 0x1f943ee801f04ae 0x309a106c365057e))))))))) (q (q (q (q (q (q (q (q (w 0xbcc17c87eb0a06 0x1fdc3f3881f041a 0x8343698816841b 0x8363fd86210fe6) (w 0x188640d86d50fa9 0x3c006800b041a 0x1fae3948a10841b 0x146c1b081250661)) (q (w 0x10e23fdc5670e0a 0xbc01484cd09fe 0xdb407082dc984f 0x31f605a812c98f7) (w 0x1c1263fc46b0dd1 0x32061b682dd02f6 0x2a7a641c6610ead 0x262451e4a9f8672))) (q (q (w 0x1004250849d0be2 0x27432585d10bae 0xe6c1cc870303fe 0xcbc1b0837306ea) (w 0xc3436c806f00e2 0xac1068345059e 0x343f986d5005a 0x25fa1ccc7e7103e)) (q (w 0x34005880f0c36 0x7fc2eb480f801e 0xfc440782490cda 0x1f1c1f180450832) (w 0x25fe007800d0016 0x92433681ff0ba1 0x19e414a85d09313 0x1f5c2ed8989049e)))) (q (q (q (w 0x3c006800b12fe 0x193c4c5497f80de 0x1f9400f8c789313 0x12dc6408964947b) (w 0x1a8c5ad86590d96 0x96c6038bbd0b66 0x15343758a3d0382 0x280431185430a96)) (q (w 0xe62603c7e50fba 0x1f4c603881312fe 0xbcc18687c7061e 0xb40158345059e) (w 0x3c3f986d51036 0x83418c800b001a 0xe663fb87e7103e 0x209c2a5854d1479))) (q (q (w 0x253a4bfc6eb0dd2 0x3840d98c0797aa 0x13c408086cd0b5e 0x28f4066815109d6) (w 0x1f943ee801f0dce 0x2720d9c62d0c5e 0x25ac22a894f02da 0x1bb429c854d0f8a)) (q (w 0x182c11982490366 0x197433387db0c1a 0x7c005864b0cca 0x1f943ee800f001a) (w 0x18bc30a859b0632 0x7744bf85c10c5a 0x1f4c1cc87cd0b36 0xbcc186830f0f8e))))) (q (q (q (q (w 0x1b541a2881b059e 0x34005802d0fe6 0x1f9c40f802b001e 0x7e10683190fee) (w 0x1f520d9c72f0dc5 0x3c00f88170da6 0x2fe200fc00d0016 0xcda106c70513a6)) (q (w 0x18321ccc2490712 0x12542df46e3852a 0x1f1e0f985d48e5f 0x1f4e26b853909d5) (w 0x13a23eec5390dd9 0x313451947e587ba 0x123425c47e787c6 0x122c25d47f78b06))) (q (q (w 0xb0c26d86ce902f 0x28f629786e892ff 0x802626c7211499 0xe1c38a4c858536) (w 0x322607889ec990f 0x1aac3874c8b860e 0x5c43824c8d8e2a 0x1a1438a4c8f82de)) (q (w 0x1bb429785249923 0x2c3c40d4c9388aa 0xb43f986d5059e 0xac007800d0016) (w 0x325619c8c42961f 0x325e22a86710c15 0x106238bc7170e1d 0x266c25d4c9987e6)))) (q (q (q (w 0x327626286bc9937 0xf661ec859f0b69 0x1b02587cb0f0039 0x1c0a64fc4a90546) (w 0x1ae439a4ca18cba 0x13a2651c3b50762 0x1f14652c4d70a72 0x34005880f1396)) (q (w 0x2743108ca7801e 0xdc41bc837b0286 0x34005801f00da 0x32a63ff83e3001e) (w 0x1854371c29d0dc5 0x203c65386eb013a 0xd1440d83390286 0xb43f986d5059e))) (q (q (w 0xac007800d0016 0xba407c83e300da 0x1ffc00f8ca905d6 0x744f787cc80db) (w 0x8b462881f503a6 0x3c006800b005a 0x18823ffc01f0052 0x1886007800d0016)) (q (w 0xb3c64a8c27100d 0x1b4015802d0fe6 0x1b8c10048078c42 0xde41bd809c8dc7) (w 0x1f1464986e305d2 0x294c29c86150fb6 0xb3c19c86ed0dd6 0x3c006800b005a)))))) (q (q (q (q (q (w 0x1f54310801f0056 0x2c03688070bb6 0x2c587800f001a 0x72015c00f001a) (w 0x178c625401d8822 0x2c01587ff0bce 0x1884036800f001a 0x170432587148057)) (q (w 0x1f342cd82e903a6 0xac40f837d15ce 0x3c005800d003e 0x27638f8b06805b) (w 0x1f16100829d0e19 0xba438f809d0bbe 0x276006801f06fa 0x17b40fe82bd1651))) (q (q (w 0xba403786990c46 0x1f12037c01f06fa 0xba403788130bb6 0x1b4310802d013a) (w 0xac40f837d001a 0x172438a406f803e 0xba403787210bda 0xdf4036802d013a)) (q (w 0x1be00f802b103e 0x1a2404ec4d30865 0xa403887150b9a 0xfc404e45c9805e) (w 0x1f3410089f10136 0x2c39087230b92 0xa4007800d00e2 0x74c00f837d005e)))) (q (q (q (w 0xba4016806f0e1e 0x1b4015881f06fa 0x15c4382400b803e 0x3e29f86ec801b) (w 0x13f2014c0451931 0x17744f5402b881a 0xbe3548594805b 0x1145d788170831)) (q (w 0x1fca037c7bb00db 0x2e00f800b05fe 0xbba00fc68318c1 0xdc45734071860a) (w 0x6fc4b3409d860a 0x17022efc1c10b93 0x25aa310c1db177a 0x2e244a7820f04ba))) (q (q (w 0x265441385c88d53 0x172431086a88b93 0x79a2e4c59b0bbe 0xbfc1764621835e) (w 0x1f1633f85d68d53 0x6923f9c48d1855 0x1c844e247ff82ca 0x203e0058960900f)) (q (w 0x1e2409c00b12dd 0x2c4b840798016 0x258600589b6903f 0x288a4b7c00b13ad) (w 0x2c59749718016 0x275e0058aea936f 0x20f22aec00b0ab9 0x2c020483d8016))))) (q (q (q (q (w 0x288e0058b508083 0x25201fc00b007d 0x2c01e40958016 0x2460058090807b) (w 0x24a575c00b16a9 0x2c5b040938016 0x2c3e0058b56960f 0x15fa594c00b1799)) (q (w 0x2c5e4457f8016 0x2d460058c28965f 0xb6a005c00b186d 0x1ce61b2895b0e72) (w 0x2d564bf82c10e7d 0x2d5e01380250b71 0x2d8626687330b31 0x2f2639482bb0d8d))) (q (q (w 0x4c00880151049 0x1a2c55d482590da 0xe043874bcd8e32 0x12ac0a88758984f) (w 0x30a65c3857b0afa 0x174252cc62d14b1 0x30de2ee8c2b83e6 0x15ec0ba828b1605)) (q (w 0xf8c60d87050646 0x159c58084e907ca 0x312e33b84a69607 0x137a628c15b0285) (w 0x5a403c44dd89ba 0xcf43a544df8906 0x318637486ed0c52 0x275a434c27d10d1)))) (q (q (q (w 0x25b6301827512da 0x324e29985670a39 0x32661a6834f00f1 0xbaa653c24b0c21) (w 0x17ea654c2ed190a 0xd744074cab8c2e 0x32be15d86be995b 0x56c0e682170761)) (q (w 0xba419783310372 0x1cc1b882ff059e 0x32c40ae895c9963 0x2ac5744cb186e2) (w 0x1e1c0f24ae9815a 0x2c340ff4cb38112 0x185430d8a9a996b 0x28d254dc0af015a))) (q (q (w 0x14e43744cb78a86 0x148629084b89973 0x33a65dc62d0dd1 0x186c2d94cbd8ec6) (w 0x2a6e3908a9a997f 0x89a660c1410669 0x63c2be4cc3861a 0x2bc0558590998b)) (q (w 0x332622b8524998f 0x332e24684990d39 0x16842a5825f14a1 0x1bac37485b90b3e) (w 0x29461f18a330fce 0x331a666c6231971 0x1652667c55f09fe 0x294431188890e66))))))) (q (q (q (q (q (q (w 0x2bc0558ccf10ea 0x21842af8a451122 0x21d6333870290c3 0x196c528c36b0e05) (w 0x33461b08ab2999f 0xf7e2a583df09d1 0x2ba22afc55f198d 0x140c2af4ae986e2)) (q (w 0x5c0a1455f90c2 0x14fc29e896a90c3 0x331e1e8840c8a7b 0x1a43da81410499) (w 0x92c0a14069811a 0x22c0338069002e 0x8bc0da81ce80d3 0x189c3a547b58462))) (q (q (w 0x33560da81cc99a7 0x1a266bc5331475 0x11a42c1406988ae 0x1a42934cd988de) (w 0x22c047856710f2 0x336e2af887d011a 0x16c258fcb1f09d1 0x2c9c0b94cdd8b36)) (q (w 0x1f8c37486f304ae 0x21f42a18823013e 0x5ce1b282bf0abe 0x5cc1798a770761) (w 0x256c55383910ad6 0x2ac046808b05a2 0x2c8c2a186fd015a 0x5ce2af887d10e2)))) (q (q (q (w 0x1b043068cdb10a1 0x1bcc30a888517d2 0x1f8c4ce86e91476 0x208c05780ad013e) (w 0x157c43e8a011112 0x192c5278702813f 0x5cc43682ff013e 0x150c05680ab10e2)) (q (w 0x1b542b1889110fa 0x27e2af806b00ce 0x2212056c2ff15d1 0x1ba451d86150c1a) (w 0x159c43c8527065a 0xd8438187050c96 0x21f4046808b011e 0x1a443c40af8abe))) (q (q (w 0x22c047843b1926 0x4942af887d011a 0x19b4541888080d3 0x2574034860b0c96) (w 0x28ec30a8885065e 0x2bc50488650dd2 0x27c1a280ad10da 0x1ac03385630156)) (q (w 0x22442a18a011112 0x19e2af887d0daa 0x199c381828715d9 0x22c03387ce80d3) (w 0x289a033c08f011a 0x185c34e406b86fa 0x16840d485b28117 0x23e1be8ae4811b))))) (q (q (q (q (w 0x21f204fc01b07d9 0x2914448855f0326 0x2a6c2af8a408157 0x2ac4448067112a) (w 0x1c32033ca451122 0x2e8427440ab86ee 0x2be0f682e8815b 0x18320b9caf50775)) (q (w 0x31c167455f8496 0x6f43f1c4f10e1b 0x732432c3e31047 0xdf4174486d836e) (w 0x2ed4105841c90e3 0x21f62b589fc8417 0xbb2440c96b0fe5 0x15ea442c0f10606))) (q (q (w 0x30a2444c5670a66 0x1bb42be8263191e 0x225606384f09123 0xba24cec36516c5) (w 0xbfc4384a41955e 0x291615f82de90e3 0x27822bfc0130afd 0x4c41e49e180ce)) (q (w 0x20f60338011002a 0x543e64a15942a 0x293e03380130022 0x30ba1eac3d5085d) (w 0x12846634a9b8186 0x2f4e14a8bd295d3 0x30b2617c30518c9 0x29c3f94c2d8072)))) (q (q (q (w 0x30de33c8c368fe7 0x32aa531c5a314c5 0x20245c84c658b3a 0x2ab60518aac9723) (w 0x177a5c4c0371711 0x1b2c5aa45df804a 0x4ae26b812a96ab 0x1a36346809b0d1d)) (q (w 0x1ce2347c5f31621 0x19c2bf4739857e 0x2c4607c84f68aff 0x8c2649c29d0afd) (w 0x6244c24cab809a 0x13dc38584f5198f 0x1c7438780670a02 0x10dc23c83ec8e3b))) (q (q (w 0x4440d4cdb886a 0x206e0338013002a 0x13d266fc1a30b2d 0xa7c3484ce187fe) (w 0x3396342870a99c7 0x275a55dc6871575 0xba24ebc0670492 0x11fc2b14ce783e2)) (q (w 0x28bc296852502c2 0x126c23884d299d3 0x58423d856299d7 0x33ae675852d0a4a) (w 0x33b62a185391225 0x2d46033801116a1 0x33be4978ac3120d 0x19c3878cc70e15)))))) (q (q (q (q (q (w 0x33ce061814299e3 0x33c267ac62311f5 0x1c7e27a84f70e3e 0x50a67bc0730ac5) (w 0x33e6296852502c2 0x231a67dc47508b5 0x1f3a67ec8c9057e 0xa7c369867b0702)) (q (w 0x273e2ce89ce99ff 0x146414584931461 0x1f3a680c7050e02 0x18344694d0386fe) (w 0x1e44b680929a0b 0x115c22781390282 0x9cc197496d80ce 0x25b4306829f16b2))) (q (q (w 0x1f3c03c87d5048e 0x4fc22a844f08ae 0x25b603381410272 0x2332683cc031195) (w 0x236429785390a4a 0x236a684c6d30da2 0x2b2446c49c99392 0x341c369859d0da2)) (q (w 0x150c51d4d078da6 0x236c38e88cf1a17 0x1b4446c88d10822 0x236238ecd070da6) (w 0x341e36986d11a16 0x232c38fc5050e3d 0x1b4446c859d1592 0x107c3464d0d8da6)))) (q (q (q (w 0x17cc56488cb1a1a 0x1b4c2ce86d111b2 0x261a20fc71d0d32 0x2efc465468d8876) (w 0x343651988ca8e3b 0x236430d859d1782 0x1b4c20f88d50da2 0x343c53188d09a1f)) (q (w 0x236c28084f507e2 0x140427a4d0f8da6 0x19e446889f307e2 0x107c46a8d0f0c96) (w 0x28e44674d0f8da6 0x1b4446c861b1a1e 0x4f40624d0f8da6 0x7bc1164d1181ea))) (q (q (w 0x1b444e788d89a27 0x345636988cb07c6 0x233c4ddc72d1375 0xffc3e781811a0e) (w 0x235428284f709ea 0x345468786d3083e 0x260c67f870e9a0f 0x107c46a8d070e36)) (q (w 0x7c4513441f8da6 0x260e20888d48e37 0x1a1c33988d111b6 0x2e44644cff8d06) (w 0x234420889c89a0f 0x272636986d111b2 0x16440c280c318a1 0x149c268850109ee))))) (q (q (q (q (w 0x343e3648a7298a3 0xafc1714d159542 0x1cc42c94d1786ca 0x233c67f87cf02fe) (w 0x14bc29384550a86 0x14e4466841f11a6 0x1b4c68486d111b2 0x11542278c508e63)) (q (w 0x14e468488cf119a 0x1b4446c852f0a86 0x3146369841f11a6 0xf8c3688d1511b1) (w 0x25b42934d198da6 0x14e46848c51119a 0x300c4658d190a5e 0x107c46986d111b2))) (q (q (w 0x27264e486d30d32 0x233c46585431a31 0x1b4446c85010a0a 0x34644654c038da6) (w 0x1b4c60189590e62 0x2b6c46547319392 0x104446d871f1393 0x2364311873111a2)) (q (w 0x234238fc6d30da2 0x272636987319392 0x13d41f88ae914e1 0x234c2cd850114e3) (w 0x300e36988d1083e 0x13a4628c4d71199 0x234c2cd8a709a33 0x29c636988d1083e)))) (q (q (q (w 0x8b407c831b1161 0x2bb41f881d309fa 0x19c43ef87cf0b7e 0x182c308864b19fe) (w 0x23542cd86d111b2 0x1b4c20f88d30e3e 0x231c4bf89528637 0x5b407c83f507e6)) (q (w 0x19c43e785bf15da 0x219c3f8864b19fe 0x23542cd86d111b2 0x1b4c20f88d30e3e) (w 0x2f7e24d8bde9a37 0x2ba427e8d1b0d7a 0x1b8428480510636 0x300c53886df0db6))) (q (q (w 0x235446589c90c2a 0x19c36988d10e3e 0x2e6c15f86ce8637 0x288c19881a71192) (w 0x6243a5800b118e 0x52409980f901ea 0x99422c80790f9e 0x1af435f84c9051a)) (q (w 0x219c3f888310dba 0x1c7c46a85e50b36 0x13d41fd83ff09ee 0x2364317862d0a0a) (w 0x234c30a860d0da2 0x142603386d3083e 0xcdc36fc95b1191 0x3e40c28189118e)))))))) (q (q (q (q (q (q (q (w 0x192c67f86090f9e 0x105c46d86d111b2 0x107c469871f11aa 0x13d41ff84f70da6) (w 0x8a405c46e18a0a 0x1b8428481b29393 0x1414369871f11aa 0x288c12586de8a13)) (q (w 0x1f3c07c80f5118e 0x182c308864b19fe 0x1b4446c86150a12 0x1c7c46a841711b6) (w 0x13dc369841f11a6 0x141427a83fb07fe 0x1b7e68486e88a13 0x234c36888d90c12))) (q (q (w 0x2362304c6d3083e 0x1b8636986d10dbe 0x14bc29c85271199 0x2364538c1850dd2) (w 0x300e27b86d30da2 0x1afc36e872d1391 0xa3446486e10c0e 0x300c3e78249052a)) (q (w 0x235420b87df0c12 0x1b4c20f88d30e3e 0xc5618a8b348c13 0x15540b281670172) (w 0xc544dd80b88dbb 0x1b7429380db02b6 0xc2c0d940db8da6 0x288c0fb81bb03a2)))) (q (q (q (w 0x18dc27b80c31536 0xfec31a845901b6 0x26dc30984f507fe 0x105c28286730c1a) (w 0x1c7c46a841f11a6 0x149a06dc0670da6 0x1b4446c80db147a 0x184c306863508b2)) (q (w 0xfec28486090ce6 0x23542f284f507fe 0x107c46985050e3e 0x2c19a40db8da6) (w 0x116406d88c912da 0x183430986370c6a 0x182420f88d30ce6 0x13d41ff83fb0a12))) (q (q (w 0x1b4c38f88d50bca 0x1f3a06dc0670a0a 0xffc28480db14e2 0xc6c28284f709ea) (w 0x1b4c46886d111b2 0x232455388c681b7 0x27843e789d703fa 0x19b42e8841711b6)) (q (w 0x17644ed841f11a6 0x36c369871f11aa 0x2c1c55388c88367 0x3d40c488c71446) (w 0x105c46d84f701f2 0x19b42ec8ba90812 0x235420f88d301b6 0x19c0d986d30e3e))))) (q (q (q (q (w 0x7462a18a968367 0x23640d98501119e 0x1b6c5f086d30da2 0x276c5e081b30a02) (w 0x176420f88d30cda 0x1b4c38f88d501b6 0xcc40c480c48367 0x25b4293800b02ce)) (q (w 0x11643e7809100f2 0xa540dc826517a6 0x183435f83d108e2 0x127433685d10c16) (w 0x176420f88d31752 0x1b4c38f88d501b6 0x2f0456e430b80ce 0x2ea424e866d0aaa))) (q (q (w 0x234c4db80db0bb2 0x1b4c38f88d5083e 0x28a43ea431580ce 0x149c09981370f9e) (w 0x12741e88459062a 0x26dc06d85d91752 0x234c38f88d50c6a 0x1b7c03386d3083e)) (q (w 0x1b4446c830b0c2a 0x6642cb430b8da6 0xc562b388cf0a02 0x344404881ef0171) (w 0x15540b383351192 0x149c00583d10c0e 0xc5446681330a5a 0x17445d4841711b6)))) (q (q (q (w 0x1af44db86370366 0x36c33685d90616 0x1c7c46a841f11a6 0x1f3a0d9c0670da6) (w 0x1b1414781b313b6 0x234c33685d10616 0x235406d85d9083e 0x23620d9c6d30e3e)) (q (w 0x1cb446786d11472 0x1b4c38f88d50366 0xc5607a80908617 0x183414a81b90f9e) (w 0x102427b830b0c2a 0x2ea40d986db13b6 0x107c469866d0ba2 0x1c7c46a80db0bb2))) (q (q (w 0x154c37d40db8da6 0x1af4238845912c2 0x6ce03386330c16 0x132c2ae89610df5) (w 0x19c35f86bd0572 0x6cc42e88d28617 0x2f0420488cb07c6 0xc2c30a85cf13b6)) (q (w 0x14bc2a98d188367 0x132c4b086fb0617 0x157218dc0670d66 0x105e03386f5171e) (w 0x1b0c37d83a70b29 0x232c1f1831b082e 0x28ca18dc1b30bb6 0x18cc469841f8b3a)))))) (q (q (q (q (q (w 0x176c465831b0c2a 0x2cc44b041b38366 0x185418586fb0637 0x19b4469859d0b62) (w 0x19e433b87cf033a 0x140603383e30366 0xeec18dc6f90635 0x1652282c067033a)) (q (w 0x176c26686c70dea 0x1f3c0ce85011196 0x14060d986790cee 0xae4357855d0b29) (w 0x19dc3e7819d0a02 0x6ce03381b30cf2 0x314218dc0670635 0xafc1b286cf1776))) (q (q (w 0x74c57645018b36 0x140446382e90a13 0xe9c1d186c30c96 0x2324265831b072a) (w 0xd2c37c86f712c2 0x6ce03381b311a2 0x162c20b898509e9 0xeec28283b30b0e)) (q (w 0x6cc37d855d0572 0x1adc1dd431b80ce 0x25bc37a81a10b2a 0x6ce0d9831b00ce) (w 0x340a18dc2b90775 0x8cc13c43a78702 0x14062f386c6882f 0x31f2282c67b0e15)))) (q (q (q (w 0x179628f851902ee 0x70a304c0db0dad 0x1f3a35bc1dd03c2 0xe041bf870b0d12) (w 0x2da236dc6090e32 0x135c1e1894b046a 0x18744b98c650bfa 0x185c15f897f0d9e)) (q (w 0x2324325868511a6 0xdf41bb870b118e 0x166c3f888310e32 0x235424386db11a2) (w 0x8d61d3860912fa 0x231a36dc1870a4d 0x197446946dd85f2 0x1b860788a0a8dbf))) (q (q (w 0x1bde3e7818909ed 0x235438fcabd13e9 0x234c06d86d70c66 0x8d446d83611942) (w 0x234465088d30c1a 0xa7c14d82970f06 0x1bdc11a88db06c2 0x18cc39486bc8e5b)) (q (w 0x36c36b89f511aa 0x236c1b08ca111a6 0x10944688ab3046a 0x13f421083f10806) (w 0x236c1b087cf0312 0x2d7a4b6c72d046a 0x1a7c34e856d04b2 0x23540a486550e0e))))) (q (q (q (q (w 0x1b5c4ca8633101e 0x3284469860d0c2a 0xa6c14b878311a2 0x1fc4418827b053e) (w 0x36c11a88db06c2 0x13fc467896d00ce 0x4e419a47078e5a 0x185430f8d048e5b)) (q (w 0x26ee023841892db 0x166c25983f90192 0x2ed451981c10b3e 0x13b429d857312da) (w 0x1d1c3d483e309d2 0x9ec14b894f0eb6 0x232c43387f11062 0x192c4e984d70e0e))) (q (q (w 0xd8438285710e06 0x12ca4e4c23511b6 0x20c43f38a330192 0x29c638388cb0fe2) (w 0x105427484671935 0x1eec4a7865b07c6 0x232c433883114e2 0x1c0c4e984d70e0e)) (q (w 0x1bdc28188990ae2 0x62427e83f1119e 0xd8438289c90f9e 0x235237bc23511b6) (w 0x12a434d85950e4e 0x1b5c1f184150616 0x60c27e83f10dee 0x1c0c4e487cf0312)))) (q (q (q (w 0x232c11a88db06c2 0xc2e46780db0e0e 0xfc436184a90829 0x234446a85d70e4e) (w 0x18344698ca1177e 0x278414f82970522 0x18242a986db0f9e 0x8d446d83610c2a)) (q (w 0x233446787071196 0x4dc3ea46f78616 0x184c2eb880f07a2 0x234c46885270c1a) (w 0x166c14f82970376 0x1f3c4f081bd0b3a 0x154c36d8bb51466 0x233446787071196))) (q (q (w 0x1b5c03386f70616 0x27843b3430b81b6 0x192c2bb86db082a 0x1c0c38288d1119a) (w 0x2c7c2cd852f0a62 0x236c1b083e31466 0xc2c38388cb046a 0x1c142b6894e8def)) (q (w 0x2e8446987030cc2 0xa7c14b896d0c1a 0x233436d87cf04f6 0x1fc4418852f0a62) (w 0x8d446d836110ce 0x1d9e37b86150616 0x22c44688c3711a9 0x234c0df8ca1177e))))))) (q (q (q (q (q (q (w 0xa5c4a7860d0e76 0x219c3f8883104f6 0x136c19186f70c2a 0x13a427884e509b2) (w 0x15b4381864b07c6 0x1c1c46587670e0a 0xc2c11a88db06c2 0x116c5c287d48617)) (q (w 0x14b423a881f07a2 0x61c36d8d1109fa 0x233418587cf0312 0x1c0c26b80c70c96) (w 0xf8c3b384e909e2 0x232c11a88db06c2 0x19c37b86150e0e 0x234a185c0db0dae))) (q (q (w 0x185465c46db8c32 0x102c1ff87308def 0x236a383c6150616 0x1492398c235155e) (w 0x2d9a3b3c6090dea 0x1f9c51980c90cb6 0x1314465889911aa 0x129c46784ff0a06)) (q (w 0x1c142b3857109ea 0x1cc43258767119a 0x1fc441886150e0e 0x8d446d836110ce) (w 0x312a383c30b090e 0x2354398c40b098a 0x234c650864f11a2 0x192c2b3860b119e)))) (q (q (q (w 0x236c1b087030e0a 0x1d9e383830b046a 0x1aec4cb81bd04f1 0x2d4c2e784a71196) (w 0x1674468864b11aa 0x234c65087030c9e 0x1be440f832d0c22 0xd842928a1d0a5a)) (q (w 0xc2c04c823511b6 0x1d9c46687070c12 0x102c46846bb80ce 0x129430588d31942) (w 0x236c1b087070d76 0xb8235dc30b046a 0xb9c2ee88c716ca 0x175c2e788d503a6))) (q (q (w 0x328438188d10c9e 0x235c11a88db06c2 0x13f406e84a301b6 0x1be618586bb0942) (w 0xb9c46382f905c1 0x1c1e06e836103a6 0x28cc4cb82610ae5 0x175c468859b0cce)) (q (w 0xf8c274853b0e0e 0x13fc28188cb1132 0x1c142b38571119e 0x115446684d70e06) (w 0x13f427a86f911a6 0x121c35d84a30942 0xd8411a88db0616 0x235c43387f11062))))) (q (q (q (q (w 0x614679423581b6 0x135c32a8b028617 0x1c522b9cb010a62 0x3dc17846bb8d16) (w 0x1c1e2f189a68df3 0x15543b3c1330a4d 0x1f3e033844f00f2 0x25b600d8453049d)) (q (w 0x11624d3c5550a4d 0x9324e4c4a107a2 0xa641264a1d852e 0x7fa538c6110c16) (w 0x2fc07d4add853a 0x2d9e0b0830a9607 0x2da629684fd0a4a 0x331c2e84bbb8946))) (q (q (w 0x2f8603382ed0ba6 0x3ea017c6a7005d 0x1a9e27a84fd0a0e 0x300e033880f0c19) (w 0x312e13b8275059d 0x1342628c0671931 0x31f62c9859708f6 0x2f76033801517b9)) (q (w 0x14264cc3091705 0x331e03382270e0e 0x1e265fc59d197d 0xcbc19882430272) (w 0x136c4a94cf380ce 0x98c63c4cff89b2 0x203e033880e9a07 0x1e2409c0671025)))) (q (q (q (w 0x19c4c2407980ce 0x1460338050930b 0x263a027c067009d 0x19c40f498f80ce) (w 0x25860338960903f 0x25c24b7c06712dd 0x19c510497180ce 0x26de03389b69443)) (q (w 0x522aec0670ab9 0x19c008401580ce 0x4e03380128023 0x2c1a575c06715d5) (w 0x19c5874b0780ce 0x2ca60338b28961f 0x2a597c067165d 0x19c26f400b80ce))) (q (q (w 0x19e0338cac89bf 0x32b633886730021 0x28c2682c32d1439 0x1e2684c70313a6) (w 0x1e21a9c35306a2 0x4a688c349068e 0x14fc3ac4247848e 0x253c29e8c609a33)) (q (w 0x1c144e985710eae 0x318229ecbc5054a 0xda41528bf70eae 0x307e32c8c1e97ef) (w 0x14f65e2853d17ee 0x1e25fbc3511659 0x149409c8d1b889e 0x135c5bd4d1d8a4e)))))) (q (q (q (q (q (w 0xd5c1aa807896f7 0x1ae435882789a3f 0x348629c851e8d73 0x2e0c56f8a0b13c1) (w 0x348e285888501e2 0x320a692c5dd1791 0x73416746638cc6 0x2d42693c0d71907)) (q (w 0x2ad2694c6890d16 0x1140814ab585f6 0xc046734d2b85f6 0x106440b841c9a5b) (w 0x205e1ab81a48833 0x1114253847907a5 0x2ca60fe8b28888b 0x7ec00986891681))) (q (q (w 0x102c00880409a5f 0xc045734d318812 0x34ce22b8a7095cf 0x1d3a69ac7210e21) (w 0x19e45a84d378efe 0x1a045a84d398cee 0x4c6984d3b8d06 0xde45a882ec9a7b)) (q (w 0x34fe1bd89e105fe 0x13f26a0c33d0e99 0x543f74d4381ee 0xa443614d458022) (w 0x35265f08ae49a8f 0x35226a5c9610df5 0x35260fa83050bba 0x270a6a6c3710661)))) (q (q (q (w 0xde469e4d4f860a 0xbc269ec40b06f6 0x4a6a8c0f906f6 0x354e2eb86770cf2) (w 0x34a26aacbad0079 0x10240204d2981f2 0x35660fa87069aaf 0x356e00a840509f9)) (q (w 0xbba6aec2af044d 0x175a177c0f1060e 0x2546ad8d5f85ce 0x1c246978d31107a) (w 0x13f2384c38d071e 0x1c546948ae11aae 0x173437c47098e12 0x34c241ecd430e2a))) (q (q (w 0x350c41e838d071e 0x1c2450c483d802e 0x3ac0624709907a 0x2b8614d81fe907b) (w 0x2792694c1cb059d 0x3d427e4d2f8cfe 0x356e16386ce81eb 0x344a50bc4cd142d)) (q (w 0x11c41e94d13838e 0x19c43398b509ac3 0xaec2ee822e9ac7 0x30763998c1c9acb) (w 0x17026a2c0131a89 0x41232fc1db0cbe 0x359e0c7857d02f6 0x337a6b4c30d059d))))) (w 0x14e448a4d6b8e66 0x31443964d6d9266 0x1cb63068635136e 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3758301189),(4,17613853160288775911932482322849480708),(5,120409208225946),(6,69825095778335),(7,68725584134173),(8,113261375897747),(9,113261375938718),(10,113262785314974),(14,72542707243241762295095399),(15,1062978720179380399),(16,1416267477408586064645015188729272055726391300),(20,3800358079344857653273),(21,1035941177416237206),(22,1085498367583641769),(23,8892407134146174615712),(24,106663500726279),(29,106663500726409),(30,106663500767378),(31,106663836401810),(32,109414427410578),(35,145138219417609),(36,145140366901257),(37,145140367032329),(39,11275534473),(40,13423018121),(41,13423149193),(45,193137688850243785514731831302),(50,15089778950057228369924),(51,139104127639741),(52,8523669551),(53,140200014848166),(54,831929559864841930209755471897),(55,970578844264804520998457384985),(56,855784545857093782),(60,13691617436),(68,14942214005766452543494),(69,62129789821008),(70,7248076835),(71,140203236188329),(72,106663500832914),(73,106664373272722),(74,113812473921682),(78,127006143865001),(79,13691822243),(84,8634112177563251892320),(85,140754603065531),(86,118780540814820171860541444),(87,855785096552456355),(92,1144037462735388731),(101,1967586864104610942631370666590212),(103,1243008891927830546),(108,85772108734610),(109,249),(114,1252017190694215698),(115,1252030385236402194),(122,13288857747),(125,819742003801809042),(149,15620274832981769075802211998716968964),(151,1270064574820999191),(185,9445561724838488285292),(188,283757564930498568),(201,8389533793),(202,1297089471455674396),(210,1008894837821505688),(217,77380587593328781818232959),(225,1315075283132653602),(230,94569275629730),(231,98967590576290),(232,15905824865),(242,10846928735012546469922),(243,10847144907794660253730),(244,15503990985),(255,819750800968704162),(256,1035923583082487970),(257,1035927981128999074),(258,1035927981531652258),(261,3984857048028191006761),(262,314465787518850522659967598598),(282,1564852),(291,1058459173606678686),(299,562984042241605677),(308,104466155413658),(311,1080967826297438376),(320,1342104577746755623),(338,68727060521005),(339,1369121227842879528),(340,1369155862660497452),(341,1369155862660481064),(350,1080961229026328744),(375,104465886920857),(389,102265051635863),(394,106663500832919),(397,9445818436615929176224),(401,69825498677327),(404,960679252996409779283183140868),(417,6912811044),(425,139101912670395),(460,1148547110146531482),(466,141299929243814),(467,140201558532276),(482,45084607799346),(486,128106796474565),(487,990912327766794394),(490,8560262142083443769413),(491,12027736546106472456261),(492,4899495972),(493,16118471590744972842036193449180446724),(495,68724980293705),(500,499930348118155272),(501,13423386818),(502,13691822274),(503,13691846853),(507,1468216364308684866),(508,1468229558850871362),(518,1035941177416278210),(520,69827377897575),(522,5369307206),(523,8707709976289488437291),(524,101553901350688712183808008),(527,7248633929),(528,14027399318),(546,1071970524526592195),(580,62129789739085),(601,1769969080590188548),(603,12396644407632502292552),(604,12396716465226540220488),(605,12396716473473078771788),(615,1008921229322191048),(616,1080978823360118984),(617,1080987069898670284),(618,1080987069898670280),(622,14647124667723489001476),(623,130306960498860),(626,5570330645),(627,59380205330453),(640,77380144848943669944123561),(642,140754603090127),(644,11208081511),(656,2271830445472209030954462866440196),(666,3579091738697908314141),(670,314474553079723567647203311620),(686,139103322218668),(687,1071986469458370723),(697,4685936918816266256390),(703,113261375971486),(734,123707340300424),(739,68727060881476),(740,1148594558451811162241908863297452767048679428),(751,188186834760201105790816354310),(754,698225990808482368784529850389),(763,38387416644891793995292722),(764,90069069184355891866329122),(768,817073675336435017756311044138),(772,2064564),(782,876621),(784,10847144907794861588519),(789,68725651234845),(800,138554573168874),(801,130857655681133),(815,481941791554527273),(817,117572721930475793989894150),(838,111608819728491),(839,126452226678852),(851,905332388967727250),(852,100617462005910),(859,10773362440047520178213),(860,77682376290325531360313508),(861,140203236245679),(877,1053941277240729709),(878,819754096348569625),(879,1053941277374931047),(880,972891332455882905),(881,8707921675158453280930),(888,68725987065885),(889,68725986779165),(891,15905824859),(892,104465886920851),(899,127007083274406),(900,17114652855),(902,846777897163456533),(905,17114734767),(907,140204713058494),(909,104465886994601),(910,109963243298923),(911,118755779551335),(914,20771479586608467004649132729946914820),(918,72846562340426815028764842),(919,495452590437032015),(920,1085494518890488010),(923,14351864145614343290884),(924,8523287544602980450359),(925,14499438098204019703812),(926,572009384780570632),(927,14647012050793696116740),(928,14794631044877875544068),(929,15089787958356128956422),(931,3252489),(932,3318025),(933,14315015698961427202052),(934,188181697009966716149051817988),(935,14610163604140780027908),(936,14794640053176776130566),(937,14942204997467551956996),(938,3186987),(939,14351918195407746891782),(940,1582216129875072045039775274549252),(941,14610172612439680614406),(942,3219749),(943,3219755),(944,128651249950725),(945,3252501),(947,120960977199261),(949,3252503),(951,3219739),(954,118479416146543790858043398),(956,1801492629721169948),(957,25086834250646370157379588),(958,3219787),(959,3252517),(961,130857387499686),(962,3252519),(964,3219821),(965,3285297),(969,3285319),(975,1040432681274597526),(977,106663500726277),(978,3187015),(980,3252551),(981,3318091),(983,3187019),(984,106663500726289),(986,70124486750212318741995656),(993,1947311891813782304171306845863940),(994,1148547113099509926),(995,8781695141206178521257),(998,1035934577795940454),(999,8670983144969795371167),(1001,8389353492),(1002,106664708817042),(1003,900826588974825544),(1005,1053948976305422442),(1006,8389353532),(1007,12080996517),(1009,6936804533563036500036),(1010,6174687299),(1011,7248355348),(1013,9335137973273452019881),(1015,1144020968852832382),(1017,14462675240287337824262),(1019,831929559901820997195992203296),(1021,56826413176181623748255826),(1023,1008927823371681944),(1025,1116999371088609400),(1027,140203907670206),(1029,1008912980031717472),(1031,139104127639708),(1033,1071985916615409820),(1035,8264992624868060283032),(1037,1135020367473262716),(1039,139103053766828),(1041,6936804533558204465189),(1042,927841590474686518),(1043,59380540481577),(1045,130857655943341),(1047,1058466322244468931),(1049,855785096552472739),(1051,139100771770522),(1054,84672664207507),(1056,74962256325246108887744678),(1058,7181320242),(1060,1071986469458288813),(1062,104465954168979),(1064,1157557611157856458),(1066,9371981917425580884038),(1068,131957099831405),(1070,7248633924),(1072,837759151493054619),(1074,6936804533558204506149),(1076,69826572066863),(1078,94569476980901),(1080,140200014946470),(1082,69825901084719),(1084,981897980142665818),(1086,69825901371471),(1088,15786225513309700026372409321471393796),(1090,100617462005913),(1092,572025878663094352),(1094,91816133935174),(1096,172884213794293714328713153185646754447364),(1098,9999974468),(1099,819747501359702073),(1189,12175256455500821782597),(1190,118760544854169),(1191,14462598659850004201478),(1192,1582191371073917402547305542893572),(1193,2089281327771555914135819929124868),(1194,986402131136774339),(1195,123158724870213),(1196,15503917257),(1197,69826370822199),(1198,104466155479194),(1199,129207382008015),(1200,16980213949),(1201,8486511134105437519910),(1202,12433456811741953523718),(1203,1541626551262151142884897198227460),(1204,1062978719374139562),(1205,14499483139698522718212),(1206,7637866384454172639403),(1207,139104396091548),(1208,1067481769648562348),(1209,7584178244),(1210,3800308533151081578537),(1211,103366643671194),(1212,120960977428627),(1213,140204713058542),(1214,140204713058511),(1215,6577119251),(1216,60480320782378),(1217,1080962875139268711),(1218,131404995747998),(1219,68726859587658),(1220,69826572541994),(1221,62129789820970),(1222,1071985917487964323),(1223,1148549312122773662),(1224,12212095882857438904326),(1225,6577414194),(1226,7248601124),(1227,6577266724),(1228,5302198277),(1229,8523489359),(1230,571989592027619366),(1231,1153045213625262240),(1232,1148541613997891744),(1233,745477),(1234,58830784970802),(1235,123709756252314),(1236,5),(1237,6912770084),(1238,843781),(1239,495452590436900937),(1240,68725987041340),(1241,69826572509246),(1242,824258248953872534),(1243,132507057873052),(1244,9445818436615727816864),(1245,9740209672178912002072),(1246,104465887043734),(1247,69825498669118),(1248,140200283381914),(1249,1040432681274646678),(1250,1153061708514517182),(1251,8389402629),(1252,119860459299015),(1253,129207314800794),(1254,9445818437715440771232),(1255,8389484612),(1256,68727060881444),(1257,8523472958),(1258,127007083143318),(1259,1071985916682657967),(1260,15101141142),(1261,132506722296015),(1262,15503794326),(1263,7010609525906390458528),(1264,113262516822174),(1265,1040432131384615062),(1266,130857454854345),(1267,9445818437715239444640),(1268,140754603008207),(1269,1071984270166646953),(1270,102816686727318),(1271,69826572509222),(1272,6912786470),(1273,7382818886),(1274,69826572509254),(1275,140200014946454),(1276,77380587593332631719747760),(1277,1884165),(1278,69825901346895),(1279,62128917127176),(1280,8389533788),(1281,8302007703607811686536),(1282,120410080764051),(1283,508960090515644448),(1284,8892186430823445373088),(1285,118761148981398),(1286,828762948092846230),(1287,70124486727690471777525896),(1288,9445818437715709329577),(1289,6174613540),(1290,8781695141206379839646),(1291,9445818456958035034265),(1292,17181958327),(1293,1153024870512320663),(1294,860289794953273506),(1295,2693476858882863341588),(1296,1085495069048856744),(1297,118760276246674),(1298,9445872500154771898554),(1299,104465886945446),(1300,1085495069048692899),(1301,70126220762173494508462216),(1302,8560329682332281020552),(1303,1663173),(1304,2271904730338006148787891343589382),(1305,7248560201),(1306,68727060914268),(1307,68726658187337),(1308,8389492833),(1309,8389484636),(1310,14832083052),(1311,9445525687243161583677),(1312,828762947891224686),(1313,62128984006692),(1314,265743168031735830),(1315,1071983718397690025),(1316,91816603738210),(1317,1148520721598955670),(1318,140754603065527),(1319,1035941175671111782),(1320,69826370789423),(1321,8389484604),(1322,205521017735412419855581757444),(1323,463924642386993193),(1324,68726054035529),(1325,9445579743086698168480),(1326,69826169856038),(1327,508967238280945737),(1328,10066985033),(1329,69826169856070),(1330,8634062628077853401235),(1331,7584178212),(1332,1044962120432017571),(1333,1071983718196240547),(1334,9335137999664952508592),(1335,69826572542046),(1336,8707921659766498492578),(1337,6174687305),(1338,7969930299079092404295),(1339,12684599388),(1340,60480052191267),(1341,50033282621513),(1342,17114734823),(1343,508960090515800137),(1344,495452590436704297),(1345,60480052191273),(1346,77380144857950867520503881),(1347,69826572509278),(1348,17114710203),(1349,53882177077267),(1350,140754602672239),(1351,9150666052577101668520),(1352,128656686538949),(1353,628946084214071732560241180846),(1354,56629546901545),(1355,15905824860),(1356,15705358435),(1357,100065961246871),(1358,13289119903),(1359,14832607357),(1360,68727060840516),(1361,8634062628077853696147),(1362,17114833079),(1363,69825297080375),(1364,69826169856094),(1365,9445818463005818880111),(1366,23575750731575332442406918),(1367,12818833518),(1368,6174761033),(1369,16040058942),(1370,4464440851153048338457),(1371,1071984270166532259),(1372,6912884786),(1373,140754603040943),(1374,1769543),(1375,77380661380308926557708457),(1376,17114833134),(1377,62128917127238),(1378,7010609521507941220505),(1379,6174613524),(1380,68727060840521),(1381,68727060881481),(1382,140754603040999),(1383,1040438728521400472),(1384,1080992565510004847),(1385,119860189937733),(1386,17114833086),(1387,68727060938832),(1388,17114734830),(1389,7248601161),(1390,1076460377775333538),(1391,12282224793),(1392,860287595661549730),(1393,571990141984759834),(1394,127006345191593),(1395,1040435979809628329),(1396,126457461932231),(1397,1085498367852232860),(1398,7382818854),(1399,8892402627797768020144),(1400,1058459725174702275),(1401,14497210563),(1402,12684599404),(1403,94015828377707),(1404,123156108107928),(1405,68727060832347),(1406,15101141190),(1407,1058450378654703779),(1408,69826371133531),(1409,819742003801809045),(1410,572015983461146715),(1411,1071985916682657955),(1412,140203505017022),(1413,68726725288027),(1414,855787295844130979),(1415,8892402629444485013660),(1416,14497013919),(1417,1058450378654703791),(1418,13490380953),(1419,14496096279),(1420,130857387499689),(1421,9445818464106941358256),(1422,68727060914236),(1423,7248511044),(1424,4685981961960171184183),(1425,69825498406943),(1426,69825498374175),(1427,499930348655099951),(1428,1040432130445000854),(1429,8744810636617775857818),(1430,1058450378654703789),(1431,8523292078996651827358),(1432,9445818456959310471328),(1433,16040714390),(1434,65289410679062857581273236),(1435,8781708645408662216902),(1436,1062978720179642575),(1437,71939646596686239668559922),(1438,9445818463007429746864),(1439,9445579743636118282393),(1440,130857387548838),(1441,65289632134584929007206536),(1442,65289410679062857581273238),(1443,7181393970),(1444,1144042956669296708),(1445,4169450608248899780682),(1446,1144042956669296749),(1447,8634085152667758051421),(1448,113261375897751),(1449,1085498367583789254),(1450,14647012062340782800900),(1451,884741),(1452,131403384914083),(1453,4464440855001540362265),(1454,1053942376752324662),(1455,2292152470062705267505270049783812),(1456,8892344074404938457248),(1457,279255616248537126),(1458,819754099503210553),(1459,121508518387863),(1460,120410080854202),(1461,6174687309),(1462,6510231629),(1463,188180185373013794954013704196),(1464,151098332143503642042877495923767377002502),(1465,6510329873),(1466,21103076649220553042591711637287256068),(1467,1008921229187940551),(1468,571989592027619350),(1469,6510305300),(1470,8855491107651666583633),(1471,572015983460802601),(1472,1153060605445120093),(1473,104465954168985),(1474,1071986469458256035),(1475,563003286044123209),(1476,2089281327771039405301756061679620),(1477,53882177216562),(1478,14497013913),(1479,9445818464107209818285),(1480,569483248557709473859642834972),(1481,2515296122368746694291070814126084),(1482,53332421525577),(1483,6510305353),(1484,53332622811209),(1485,1751945887061426180),(1486,12752183449),(1487,572019281995718711),(1488,14499577742229806120964),(1489,97314363261008),(1490,8855473106448706035808),(1491,572019282264154167),(1492,1085496718383702214),(1493,6107578445),(1494,130857387450534),(1495,360328106927792153),(1496,69826572542014),(1497,2693476862731758125081),(1498,7248355364),(1499,14757800599428658323474),(1500,1080990366486749295),(1501,1076480721357947066),(1502,499930348118155300),(1503,7584178249),(1504,132507124949193),(1505,5503524884),(1506,69826572148783),(1507,4899520520),(1508,9335137998565172445353),(1509,13355565159),(1510,140204712976559),(1511,127007083389081),(1512,1769495),(1513,102266125508775),(1514,1769960285570908164),(1515,15704948835),(1516,8634085102639039438944),(1517,7584202769),(1518,9150512897751291936888),(1519,123159329726664),(1520,8560329686730864517286),(1521,1053968765165641822),(1522,8389091373),(1523,40136872370201),(1524,21104029974474776713742284939205853188),(1525,1080978823225893064),(1526,68726389317673),(1527,4685972937716472815641),(1528,698236568872411421204048740375),(1529,6510313489),(1530,900763910636969992),(1531,1139539911093215405),(1532,237713202851774099552966148102),(1533,91882531750321765860360232),(1534,855785096552505507),(1535,1071983718196240559),(1536,328801260268757017),(1537,1139541563380416668),(1538,68727060693040),(1539,205521622272109204564518944772),(1540,8389402641),(1541,139653412798563),(1542,9777116656828877504516),(1543,60480052076579),(1544,8389533713),(1545,1080956277935153192),(1546,1342130966160039973),(1547,752701395874702942785895710756),(1548,9445746380121671401625),(1549,51683221266458),(1550,8892344074404938490016),(1551,69826572410959),(1552,13422329873),(1553,1085496718383702182),(1554,69825901322319),(1555,17181958303),(1556,1393928620086824383383787193400215114419847172),(1557,1071984270166581417),(1558,14462675234789779685392),(1559,100617059377302),(1560,17114603710),(1561,140203236384958),(1562,1927017100693637863179502787624964),(1563,132506654728361),(1564,1468216364308684869),(1565,8265069193209423577184),(1566,1148521271623344298),(1567,995398884292640925),(1568,138554371817629),(1569,8389402684),(1570,170849024859902946555495235588),(1571,1153061708111863998),(1572,1139543212849717450),(1573,1067454278904684692),(1574,140203907727543),(1575,1751954682080706564),(1576,112162871140533),(1577,57732997009081030029770888),(1578,8301863583471933489288),(1579,436899746758762521),(1580,6815166954715606865514731088879641),(1581,59929558401074),(1582,132506923622601),(1583,68725651423282),(1584,960679253586696574746052657156),(1585,571987942693027887),(1586,62129789821002),(1587,77380107905922523895259289),(1588,69826572460111),(1589,13490135190),(1590,1080995314088116392),(1591,8389492813),(1592,17114603679),(1593,104466155479210),(1594,139100973129898),(1595,8818602133554873196703),(1596,22971841336687916407193604),(1597,4685725226541284319257),(1598,77380107905920325006196896),(1599,68726725124165),(1600,571987942693027871),(1601,56826302738952798155849876),(1602,1035932928931324066),(1603,140203705983159),(1604,102816686727321),(1605,12550856857),(1606,140203907686590),(1607,8523096095),(1608,140203504820414),(1609,131405465313438),(1610,12684599393),(1611,1085497268340744399),(1612,104465886945433),(1613,12396784036264589008972),(1614,77380144857966264442429647),(1615,8892402629997260054577),(1616,69826169856062),(1617,5152356036069322127097291221696672),(1618,8389353540),(1619,1062978718233223331),(1620,8486331036854419472534),(1621,70125113957525223174865049),(1622,1085498917607686291),(1623,9445818464107210014889),(1624,846779546565255325),(1625,1582161660513195954890786157494278),(1626,57430913249739798144680103),(1627,68727060914273),(1628,8389492827),(1629,8389361741),(1630,1787944446839660562),(1631,8389484580),(1632,986391685037899923),(1633,6678514081137148854408),(1634,436900847075713049),(1635,69822255277290414245445784),(1636,129207382008003),(1637,62129655504975),(1638,8389533787),(1639,69826572116015),(1640,16040583295),(1641,117269973957713831009583108),(1642,94569275646117),(1643,68726658179163),(1644,59929893904416),(1645,8560262138234951712904),(1646,7248601156),(1647,1153045214162190489),(1648,14497210569),(1649,8855513644349823500479),(1650,140754603040975),(1651,855785096552505513),(1652,138553499279557),(1653,1135039062526877905),(1654,123159933067357),(1655,8855473093252888666182),(1656,140754602746007),(1657,8670956115124821655739),(1658,1080966173539803194),(1659,1135030266232406189),(1660,986399381552087186),(1661,1053963822665654466),(1662,102266796671027),(1663,255040736181485135105280311300),(1664,172882053737965714429857608114666477846534),(1665,32946032764349313848573956),(1666,860282098304696475),(1667,1144037463138140328),(1668,2576143350272859703850055873200134),(1669,8389484641),(1670,109963243257954),(1671,6644531273),(1672,13691756731),(1673,70126220762172394527023240),(1674,563012082002894916),(1675,571989591960371222),(1676,170156637581812646928428209682656945815556),(1677,1058466322579816604),(1678,1058466873409495212),(1679,13691756725),(1680,562999986703908890),(1681,8301940157861751857305),(1682,9335137998565105336489),(1683,465521072037501322492722258073),(1684,6936804533563641110676),(1685,4464440851152175808532),(1686,855784546662473897),(1687,1148547113166889161),(1688,1040440927007817886),(1689,71335294313373298058428578),(1690,140203907727550),(1691,10810134324956612395012),(1692,1085498917339250839),(1693,1076489519061254295),(1694,127006949236919),(1695,113262516953269),(1696,20770729048315706297718023624333590532),(1697,13289054355),(1698,1144027566728003710),(1699,77380144857966262831538351),(1700,132506654793897),(1701,1153060608667254988),(1702,103366643867802),(1703,127005875314838),(1704,12282282143),(1705,8892371083904719020190),(1706,8781690601870007132306),(1707,127006948999314),(1708,127007083389097),(1709,53881573171219),(1710,6789190041979778793608),(1711,8781690619464139595927),(1712,941365035351441603),(1713,1085498917607686295),(1714,8892371076208338976904),(1715,3579082712253777256456),(1716,846776247090708628),(1717,1085491219751633049),(1718,1135033564565127261)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2471589,get4 s2471589 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2471589 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e46b7c44f15d5 0x25044b9893a9ae3 0x35d6533893a9ae7 0x163a6bbcb491291) (w 0x168c5404d798e66 0x23b44998d7b8c9a 0x35f64a0893b1186 0x50a6bfc5a30b81)) (q (w 0x104447d4d8182ba 0x361639986c29b07 0x361e14f82970c19 0x216449d86171281) (w 0xe241c580129b13 0x363612281ba9b17 0xfba6c7c1c904f1 0x24fa214c42908f2))) (q (q (w 0x21643754d918822 0x2a6c6c081229b27 0x3046c04d958186 0x36660de82269b2f) (w 0x366e49d865d1265 0x1fa236fc6df11a1 0xc2c29440018002 0x2b4656888da9b3b)) (q (w 0x23b44998b7f1185 0x36444984d9f9276 0x426c8c947128a 0x61c0a14da192be) (w 0x29b26d1c52d02c2 0xc2c2964da58572 0x26c1c84da789f6 0x351e14f8d469b53)))) (q (q (q (w 0x36a266fc72319bd 0x1b7c4ad4da98132 0x28d44694dab918e 0x155403c4dad91aa) (w 0x6422b8da29b5f 0x36c612182789b47 0x1c2a6d9c18916a1 0x13ea6dac4f5130a)) (q (w 0x2a844a44db79536 0x90c3084aa19286 0xa5c14882789b73 0x24bc32e89369b77) (w 0x1954327892c9b7b 0x440a14dbd9b7a 0x239c5ae885c8287 0x23fc1b288ec9b7f))) (q (q (w 0x370e55388ea9b83 0x371633c82b31b09 0xba401e81f716a1 0x2e140484dc785d6) (w 0x3726099813d00f2 0x182a6e5c2470c19 0x10444744dcd945e 0x374609e80909b9f)) (q (w 0x1a526e9c23d0c19 0x1a546e44dd5812e 0x746a24dd7812e 0x7640d8a4f0026) (w 0x7240dcc0b1541 0x67c59a401d8022 0x23dc55388e49543 0x23a455388fa9817))))) (q (q (q (q (w 0x18426eccc0b0caa 0x24826edc60b0532 0x2fc01e4ddd8a86 0x377e15f88ea817f) (w 0x3786276815709d1 0x189c69bcd370385 0x2be26f1c5b50b62 0x37961d983b70626)) (q (w 0xec26f3cb7310f5 0x19bc3884de9843a 0x1a8412e869c9bd7 0x2646eb85269bdb) (w 0xf401f80709baf 0x37be12381ba80e3 0x8f46f8c2ad04f1 0x37d66ec87009be7))) (q (q (w 0x23d26fbc5cb09f9 0x23526fcc8ff0a86 0x30c01e46db8db6 0x37f630c869e9bf7) (w 0x436174810d05e1 0x24ca076c0ed16a1 0x150c4924ddd9bba 0x367427b4dff9282)) (q (w 0x376c4af8a929b3b 0x22c454088c69527 0x7f41744e0191a2 0x254048801c9c07) (w 0x376c34a4e058126 0x363400946958c16 0x381e06384ec9b1b 0x766c681eb0039)))) (q (q (q (w 0x1bb26c6c0690eb1 0xcda704c4f102aa 0x8fc0dd4e0b8496 0x11cc09c80789c1b) (w 0x1bea707c5250a4e 0x36f43804e118696 0xd2c39486fa9c27 0x385e51785249c2b)) (q (w 0xcba70ccd1104f1 0x1b9c2784e1b84ca 0x37c611d8df09c3b 0x387e14a82990bad) (w 0x289a710c61b11f1 0x24ea6f4c3051bd2 0xacc1db4e238b3a 0x34446f880789c4b))) (q (q (w 0xcbc14683b29be3 0x38a62a189229c4f 0xcca715c54311c5 0x12d44874e2d9a22) (w 0x386615c8e189c5f 0xfbc21583cd09e9 0x2b3a1e6ce1708fe 0x14b2215c4f50a06)) (q (w 0x93a718c015027e 0x38ce1988335052e 0x5267bc07719ed 0x1e3c1544e3588a2) (w 0x224451c42a98eae 0x24ec48489230a86 0xa2c6f3884b101a 0x38923c7c7050e02)))))) (q (q (q (q (q (w 0x2d44015489186e6 0x19cc4eb402b802a 0x269c1348d709c4b 0x3894015813f18ee) (w 0x31de57484fc934f 0xac32581890c16 0x269c1b08d870e06 0x361c71249a7992e)) (q (w 0x13f4077850c9c4b 0x4fc2968ae909ea 0x38de64b8e250056 0x36ba71cc5031ad5) (w 0x361c5894daf8aa2 0x2f760088bdc9627 0x38ee2ca842d0b25 0x3832005c00b0661))) (q (q (w 0x38ea706c347161a 0x9a40054e3b9b5e 0x5a423a85628017 0x9a4198852d1b5e) (w 0x1e271ec14112f2 0x149c29281390896 0x38fe1fd83d28897 0xa82720c67b0d85)) (q (w 0x150c4824e438566 0xcba723c90f1c8b 0x1c0a724c34704d6 0x181c19a4e4b9b7a) (w 0x2372726cd110a56 0x412727c8b505ee 0x149a728c17b02e2 0x14bc54b4e53826e)))) (q (q (q (w 0x13f421284f6952f 0x395606b82ce884b 0x395e2a6854b0e95 0x396647d895b11d1) (w 0x39561798e55112d 0x24dc4918b7d0d39 0x23dc32e88f896fb 0x397669f82ea9cb7)) (q (w 0x149272fcd3f0765 0x1a3651d852f0d1a 0x2fe2730c371065d 0x12540be8e638196) (w 0x1c042df8c0f0e06 0x2e3c6d7858e9ccb 0x399e39984cd09fe 0x143c733864b1cc9))) (q (q (w 0x2e42ba8bf89cd3 0x5f404487a106de 0x2dfc38084951942 0x219c32e8a630cbe) (w 0x2a6428788b11062 0x133427f858e8cbf 0x234c32f88d09cd7 0x285e0d18a168cbf)) (q (w 0xf1c4c04e6d8e66 0xf1e16383211712 0xfda4c0c2ff05d1 0x1b3a1e4c4950792) (w 0x1ea41b783c9078e 0xdc044875b0f42 0x5f424a81dd03b6 0x29745318ca10cba))))) (q (q (q (q (w 0xdbe54c840f135a 0x2aa41b7868d111d 0x30d21b7c6d50cba 0x328412f846b02b2) (w 0x28ec5298a6300d2 0x230c1e3ccbf0d1e 0x1c0436a88630fda 0x197c2f7865d06de)) (q (w 0x1e86248894a86df 0x2e2627f84cd1af1 0x261c331856d1242 0x1943a587b70f42) (w 0x97c297846b02b2 0x32fc3478a3b14a6 0x35e6404884710fe 0x35e4737c6d51265))) (q (q (w 0x2dd419f4d798a1e 0x1e6c38087050cc2 0x70423581590e82 0x32fc3478a3b14a6) (w 0x39bc404884710fe 0x17bc1b788bb1af2 0x1bfc732436f8cbe 0x35e6406884b1106)) (q (w 0x398e170817b1cc5 0x39961f2862d0b61 0x1c0eb83f70b85 0x35e65f68d789cdf) (w 0x25d40ee82c11cc5 0x32e2b680ca9cc7 0x13fc30a8a3d0b1d 0x1ccc2668bed1cd2)))) (q (q (q (w 0x75c3ca8c169cd3 0x15b40658089037e 0x35e44e98e691246 0x212c44186990a1e) (w 0x305e0348bed101a 0xbec4738b15114d 0x24ec45e8c1705ee 0x197c54c85ef0daa)) (q (w 0x1bb260bc36f125a 0x1bc45f48d799a06 0x39a2738ca390a86 0x212c40687010cce) (w 0x399473889231106 0x24ec406884b1106 0x21b6133886c9cd3 0x24b454c86d51cd1))) (q (q (w 0x323c2c04e69917a 0x25ac3df894f0972 0x151c65d4e7380ca 0xdbc60b8e689977) (w 0x36ba1b7c5ef0cbe 0x13fc733858f0c6e 0x39ba32fc733099a 0x113c2424c178f52)) (q (w 0x39d62858d6a9cd3 0x1bec292844f12c1 0x39de31985530e4e 0x2fe273cc81f1a39) (w 0x2bb42df8037092a 0x166c03486ff02fa 0x1c0c325865e9cf7 0x197e28785751cf6))))))) (q (q (q (q (q (q (w 0x39f601c80370b85 0x337232fc8670cbd 0x121263fc62d18fe 0x18d42278e7f8aa2) (w 0x3a0e12180789d03 0x347c1b88cb1065e 0x1e40d08e3a9d0b 0x38ec31b8b8e9c77)) (q (w 0x192c743c4cd0e66 0x3a2e73d87031d13 0x397a746c5750a1e 0x347c74386ad0ce2) (w 0x774435873305fe 0x397e05280a10426 0x397c17d8e7510bd 0x3a047464e5f899a))) (q (q (w 0x11bc2d84e75899a 0x76c3338aec9d1b 0x3a0472f8e749d1f 0x13341b783cd0cbe) (w 0x150c2c1465f8bde 0x29c0518e5f90f6 0x32c60b875a9ceb 0x39f44d6856b0ada)) (q (w 0x371a065ce8f0b36 0x2cdc6a18d3f105e 0x21346e3482f85fe 0xbfc1ff83fb1a7e) (w 0x13d4216882e982f 0x238c0b688cf182e 0x274c731864b17f2 0x143c0658e7b0e06)))) (q (q (q (w 0x166c73e89ad081e 0x160a216cbed1d1e 0x350e376882f82a2 0x402216ce750859) (w 0x13ac176857901ba 0x23b446c80c905fe 0x74c0ee8bd50b92 0x83c73783dd0092)) (q (w 0x1d143d485b5042a 0x18c41381c104ba 0x253c3ab875b00be 0x24a42b5856d0196) (w 0x26b4207842d111e 0x126747859b1cfa 0x32e4718b151145 0x54410ac4b90b05))) (q (q (w 0x84376825d8f72 0x15ac2b685430eae 0x26b420780cb085b 0x39d463f859b1cfa) (w 0x22b2065ce8f17da 0xbec06588ed162a 0x1a641e6804905ee 0x12632f836f0bde)) (q (w 0x3a2a065ce7b0e05 0x218c28783cd1d02 0x31622e4c4cd0aea 0x1d5c216896b0f72) (w 0x28e4034862f129e 0x15ac2b6854318fe 0x218c46185c91172 0x1a6402487ed105a))))) (q (q (q (q (w 0x1261b785ef081e 0x16522e4c3cd1d01 0x6741db865f953e 0x19cc3818a4f06c2) (w 0x3a1c32586ad0ce2 0x2a7e26685c90e66 0x21fc3ab825d1721 0x55452a425d908e)) (q (w 0x6fc2d784f109d2 0x9f4143820e94ab 0x2292107cbbd0e06 0xbdc17d88e5162a) (w 0x18bc12e8a55041e 0x15ac2b686ed0c5a 0x2a7c4908ddd1472 0x211c40488bb1266))) (q (q (w 0x103c34c804910fe 0x233a024c36f0bde 0x1b54433425d8daa 0x23245fb8e7884fb) (w 0x39dc36a82350172 0x33ca024c36f0092 0x3a243804bbd98a2 0x13342e4804918b3)) (q (w 0x18aa6e3c36f0bde 0x39be5ba8e638a9a 0x233c5de8e7791ea 0x26b463f8bed1ce2) (w 0x1c141b0859b1cfa 0x2be43ff85269d13 0x328c5c189bd0302 0x347c5de8dc105fe)))) (q (q (q (w 0xdbc74488d906c2 0x371c38086650e0a 0x1d46b74ca38092 0x1c04325836f1946) (w 0x1ee425c4ca38092 0x3a263798b749adf 0x1246e38de71945 0x13342e48c589947)) (q (w 0x27f43178e7298b3 0x1bc463f8a3900d2 0x218c4618c591172 0x1a6465187ed105a) (w 0x1241b785ef081e 0x1bec2e4896098b3 0x18cc2a98727099a 0x33cc05c88f49947))) (q (q (w 0x16c26e3c9610daa 0x1ee425c83e508d2 0x15f42bd8c8f0eae 0x14bc3948d4a9d17) (w 0x18cc34c8dc71d16 0x1c141b089fd0b36 0x13242ab84849b8f 0x371a745c633089e)) (q (w 0x166c38086671cfa 0xf34745840f1bce 0xdbc2f78c591946 0xa2c7394c598092) (w 0x1c14191862d0c5e 0x37743788a390e02 0x103c34c8a9f1242 0x24cc404884710fe)))))) (q (q (q (q (q (w 0x328e36a88d0953f 0x17bc0248c59153e 0xd84679404986de 0xb5e16b86ce86df) (w 0x38fa54fc1391c99 0x9046c74c5988ae 0x329c0a0880299e7 0x296c54088ea9b1f)) (q (w 0x19c43398bdd033a 0x38ec74382b90c96 0x13342e48d1f0e66 0x130c1ff8b369b8f) (w 0xdd45ee4b378ce2 0x5271dcc9706e6 0x363c09f8249192e 0x2ef44ae832f089e))) (q (q (w 0x25aa6c7c3451c76 0x3936747894f0de6 0x214c40a856b0ada 0x363c47e8e651116) (w 0x166c6e3892717da 0x24c446089450bde 0x3a243824e738092 0x39944458853102a)) (q (w 0x3a2e5f6859b124e 0x3a2a748c1d31301 0x363c47e8e7313fa 0x166c46085ef1b8e) (w 0x363e02489451262 0x329c57f844f1a21 0x19cc0ce8bdc9b8f 0x13fc7338b370b2e)))) (q (q (q (w 0x1c1259bc733099a 0x2cda1b7cd1106de 0x200a59bc5ef0092 0x38ec6e38c591c7a) (w 0x17bc59b80b911fa 0x200e0248d8f079a 0x24c449c865d0d19 0x200c5eec945166f)) (q (w 0x1b5446b48038092 0x200c6e3c0491b1f 0x38ee6d78d1c9007 0x2a7a733ca39124d) (w 0x251430a8e671b5e 0x200c31b89b70c6a 0x1244a28b370092 0x39945f68e4c953f))) (q (q (w 0x3a1c493856b0ada 0x166c4458853102a 0x205646088fd128a 0x23f41ab8a5b1b85) (w 0x205473381a111ae 0x24c42f789b70c6a 0x1a9435a86b10c2a 0x12454f89451006)) (q (w 0x149a024c04917ba 0x371c02446a58272 0x90c0e582788093 0x3a02401c34d056e) (w 0x265c3eb48158996 0x9e466081bd038a 0x1f5a52dca770faf 0x90c15b89691a22))))) (q (q (q (q (w 0x179c71d859b102a 0x296a54fc3cd0092 0x25a429784e90d92 0x71470c4a5b8486) (w 0x25a452d89790f9a 0xf8c40a8243056e 0x2a7c71d89071266 0x296e1e680490bce)) (q (w 0xb3a54fcd99132d 0x38947184b3782ce 0x13f25eec457192e 0x150c4054d99807a) (w 0x179c52d8e369b87 0x113c6534a5b8092 0x24cc56d890e994f 0x1ba42978d1c9b8f))) (q (q (w 0x185431b8dc70c2a 0x296e02485e714b6 0xee01d803f1985 0x4f609e8c970285) (w 0x50e399819d1371 0x4f429684550022 0x9e4120823d0076 0x72c15b807314ee)) (q (w 0xcac0bb8bf88077 0x2bb437f84990cce 0x1b343bd81a90356 0x166c1f1899709d2) (w 0x223c499890f11fe 0x5209ec81910ae 0x9e411e8c970286 0x72c15b8a770076)))) (q (q (q (w 0x296c1288575027a 0x143c02482070bce 0xc4c0d183ba8077 0x162c6568d849987) (w 0x161427d4cad833a 0x286c2068d851a3b 0x37cc1c88da90c96 0xd8411283050e06)) (q (w 0xce42f383b70776 0xadc29787330dda 0x19c43398012844b 0x162c6568d850faa) (w 0x89615b8225033a 0x376c1db819d0029 0x89422b8da3192e 0xadc37687330672))) (q (q (w 0x14bc01d88d90a5e 0x36201dca5b0092 0x330c6f982cf1b42 0xc343998d1f0286) (w 0x72c15b807300ee 0x71412082788287 0x14941858c76838b 0x1cc2f382258a4e)) (q (w 0xee01d8a5b0092 0x179c01d8cf70449 0xee0398a5b0092 0x219c3f888311b19) (w 0x15b4464833d11a2 0x1ba431688cf0ad6 0x1ccc4dc42258dda 0x376e3398dca9b43)))))))) (q (q (q (q (q (q (q (w 0x149c0af815b1b41 0xf3440a80791b5e 0x38660aa8d029be7 0x21bc712c3e309e2) (w 0x38de31688f10ff2 0x1d2c0d38b9b09d1 0x21ec421880b07c6 0x363271dc905100a)) (q (w 0x1f3401887b10f46 0x14b41b08de48063 0x214432586ad0e06 0x1ab603c844f1ae2) (w 0x71c35681671ad1 0x38ec2b5856d0062 0xcf431682630672 0xec6f986e91c6e))) (q (q (w 0x14bc37680490bce 0x6c69947a394b6 0x1c360de870c8f63 0x13d23e6c01714e1) (w 0x59c06280eb0a1a 0x113c574852300f2 0x37cc3d887a30f9a 0x1242f38a5b0076)) (q (w 0x2b6c71b86ec8f47 0x1f364788df911ee 0x1dec3c08de10ea5 0x28cc4cb862f0386) (w 0x166c63f83e3034e 0x201443d88431016 0x4a3c0c921120a 0x214664b880b9bb6)))) (q (q (q (w 0xc435687678ece 0x1ba419c82630c5a 0x1ec43c086f30dda 0x2822018c2070bce) (w 0x61c0bf844f1a3e 0x370c42885270a4a 0x1e042b5856d0062 0x179c3e687b1040e)) (q (w 0x149409b8d1a8063 0x1e8c018817f8a4e 0xec52d80491be6 0x394c3b387d48063) (w 0xf3440a8daf00f2 0x98c11246ad8f62 0x1e02112c6ed0dd2 0x894297817f0a86))) (q (q (w 0x179c10380310d5a 0x296c01d87b10092 0x11bc0a48b928063 0x15d440a813d00f2) (w 0x20642f986990a1e 0x166c4cb8261111e 0x2eda09ec90f1266 0xcac1928751029a)) (q (w 0x6ac57686ff0cce 0x1b3426d877b0352 0x2db46f08b9282ff 0x24a42b5856d02fe) (w 0x17cc34c850f027a 0x23fc44788571032 0x265c6e3826107c6 0x4f648789330b36))))) (q (q (q (q (w 0x1242f382070062 0xc601d83cd14b6 0x36bc2ca815b0a4d 0x150c56d89208077) (w 0xec09e86e91c8e 0x1242f3820707de 0x1acc358861514b6 0xc431a89b70c6e)) (q (w 0x24243168e248063 0x1ba43768883101a 0x25422d403b9476 0x149409f8e35027b) (w 0x14bc4bc817f8a4e 0x9e411f823b0076 0xc6403b834d0396 0x1ab651d88d2844b))) (q (q (w 0x219c359ce7b1941 0x8943b3c8d111a6 0x5f45fc42258a1e 0x298c6508287092a) (w 0x223c499893b14ba 0x896287822510ae 0x9e411f823b02fd 0x25e403b834d0396)) (q (w 0x1e062a186ac82ff 0x30b43d1cbd51bc1 0x296e14381a9186a 0x328430e899707c6) (w 0x24ec4878a5d14c6 0x206442b888f1266 0x15d467b817f0f02 0x5fe1288a99044a)))) (q (q (q (w 0x242418683e30fc5 0xc92112ca3b14ee 0x1dfc60a81c3058a 0x39ec03489970eaa) (w 0x242447c874b0e9e 0x1b9c441880d125a 0x1d562a68e650c36 0x21cc48383c71211)) (q (w 0x1d543f1cb571466 0x2a6410382250eab 0x94428781cb1727 0x143c2ba87670aea) (w 0x2e4c2a182248ecf 0x1aca112c2510396 0x1e04490892310f6 0x8962878767044a))) (q (q (w 0x125461a87a30ee9 0x3284359c2870352 0xf8c30e8a5d14c6 0x24ec48788ff132e) (w 0x206442b888f1266 0x94415b817f044a 0x112c3ed417f9532 0x1d3c3bf81c3034e)) (q (w 0x24244cb8a3304c2 0x36bc4bc8883101a 0xf1c48342259cca 0x186c5ab8a3310e6) (w 0xec2a682250897 0x21ec1e3403b8632 0x8964908923100a 0x1bb41f18e191c39)))))) (q (q (q (q (q (w 0x28e44e388831212 0xec1128d0b0a86 0x234a01dce650632 0x187c52d444b8896) (w 0x32844cb83e30c3a 0x243c6e38a5d14c6 0x215c44789331276 0x179c103803b1032)) (q (w 0xee0188a990092 0x28cc0de82611725 0x15d454c8909132e 0x28ec12f87548ecf) (w 0x15d43b38cbf14a6 0x36323aaca99040e 0x220c425892d0c5e 0x1bcc6858a39138e))) (q (q (w 0x1f34112856b0ada 0x112c54c8e650eaa 0x187c35942259532 0x32844cb83e30c3a) (w 0x23fc6e38a5d14c6 0x223c499893b121e 0xec112881910ae 0x1242f3850f02fe)) (q (w 0x371a01dc0311532 0x179c01d86150fc6 0xc60188a990092 0xa0430f82530b65) (w 0x18040d781e506ca 0x1d6c3af877d0f0a 0x125461683f302fa 0x29745318ca1050e)))) (q (q (q (w 0x5fe31b88028077 0x35c2112c61515b5 0x192c1b08bbd00ea 0x1240bf87010e0a) (w 0x1ccc1d9417f8062 0x39c2140c30d06aa 0x20ec3fe89051cca 0x132c2e4444b90e6)) (q (w 0x1ccc68f83b28b93 0xd84359c2bb061a 0x112c3aac5c90e0a 0x166c01880490bce) (w 0xa0615b82808897 0x1d5601887550091 0x28cc3178e711ced 0x1d7e3828c7f0b36))) (q (q (w 0x1d7a3b3cbe51d11 0x1d544d68e7d1bce 0xc42cd844b13fa 0x1724359444b82fe) (w 0x248461486ec8eab 0xa2c1b487551bba 0x2f94380870506c2 0x211c404890711ee)) (q (w 0x1242f3844b10fe 0x18c2225c17f0062 0x1d543c489291732 0x98438283610eea) (w 0x23fc2cd89fd132e 0x223c499890f1b8e 0x1a640bf844b10ae 0x17cc01880490bce))))) (q (q (q (q (w 0xdbe2e4836e82ff 0x379c63f8e71119d 0x166c1b789ad1cfa 0x1b241ef436f91b2) (w 0x123c20a444b94b2 0x39bc464448f892e 0x308473e87050c5e 0x265c0128c7f1466)) (q (w 0x232c2cd89fd07c6 0x23441b788d111b2 0xc402485e702fe 0x1e3c1408dae82ff) (w 0x1c1432e83610d5a 0x1c02140c52f0e02 0x28ec496436f9b36 0xa06297836f0502))) (q (q (w 0xaec35984711b09 0x28cc46985250c2a 0x19741b089090f1e 0x2a6438087050c96) (w 0x241c51b892c8d5b 0xdbc54c82810d5a 0x16cc12f86ea8503 0x179c140436f8c5e)) (q (w 0xc60bf80310092 0x57c27e89a70615 0x1bec6648527081a 0x18cc2a9872712be) (w 0xadc12187d682bf 0x18cc5ee8e7906a2 0xa0636a88ca82ff 0x1ab63a187ad0791)))) (q (q (q (w 0xc9c1958339082d 0x5dc27481bd0d9a 0x21ec5fc83e3132e 0x3fc067441791ea) (w 0x1842578cd9083a 0x13a4278863109b6 0x1f242cd83e31466 0x1d443a180ff8eca)) (q (w 0x166c73e86e50d32 0x2fcc40f82510a5e 0x126433384170ada 0x18cc2f9850f0dfe) (w 0xadc297859b1cfa 0x21ec5fc4417903e 0x13a40d48c06895f 0x12541f189971842))) (q (q (w 0x16fc576817d050e 0x26b429784170e06 0xa042cd817f1cfa 0x30ec1588a6c82ff) (w 0x253c5d080fe882f 0x308413087510e86 0x15b41f189971466 0x12643338dc9082e)) (q (w 0x17cc37286990c96 0xa042cd8e7d135a 0x133c31985271992 0x3fe292844f08aa) (w 0x9844a78bd50159 0x265c5198c210352 0xa1c24a84af07c6 0x1c0c2df8aed02fa))))))) (q (q (q (q (q (q (w 0x57c140817f01fe 0x166c73e89ad0a1e 0x133a056c5e71946 0x1c207fcda5192e) (w 0xc14038c0af109a 0xc4056804882bf 0x155c31980fe815b 0x3fe3258553103e)) (q (w 0x5fe22786331a95 0x258207fc0ff0e01 0x1bec536860b08e2 0x1c0432587290576) (w 0x12431985e701fe 0x3782056c0ad0062 0x1eb41fb83c907ba 0xa1c3a187570e96))) (q (q (w 0x29742b5856d0c3a 0x24244828ca114c6 0x197401d40ff90e6 0xf8c61086d511a6) (w 0x26b473e80ff1cfa 0xf2636a88d28503 0x328c14084179552 0x207c2a982511532)) (q (w 0x3842257c2070a1e 0x18c639386a512de 0x10ec2fd861f01fd 0x242432e86310a4a) (w 0xa0207fc7fd1076 0xa064cb8a3304c2 0xec352c3e31841 0x3fc31882808077)))) (q (q (q (w 0x2a642f382070a1e 0x1242f380ad095e 0xc405684170062 0x237a07fc0311946) (w 0x256c0e98361144e 0x19744788a5d1942 0x3fc02485e71212 0xf2401840ff815a)) (q (w 0xec5544281815a 0xa04287865d1cfa 0x179c54c820701fe 0xc465180ad0092) (w 0xee36a86de8063 0x12618681cb044d 0xeda056c01701b1 0x149207fcd1106e6))) (q (q (w 0x32b401f417f82fe 0x1d546d080491b46 0xaec2aa89b7038a 0x305c27a42819b5e) (w 0x105e14b83308793 0x2f745c28cc10fdd 0x4fc19a44af8486 0x90c33886731a8a)) (q (w 0x15546d789b7095e 0x18c65a686e8895f 0x61c09c89b710a1 0x1fbc1258aff066a) (w 0x1fba3aac9791992 0x90c19a475f940a 0x8fc0e486b88f03 0xb1c1628736847f))))) (q (q (q (q (w 0x1ae61ee84e10d9e 0x14bc4a484af0c61 0x11d4653875e895f 0x26dc5ee814900f2) (w 0x20744498c790292 0x399437686318632 0x14bc51d893d0b36 0xc449a88c517da)) (q (w 0x18bc3188c428ebf 0x1d7c2f3891115b6 0x24f449a859b1cca 0x18c6018852f1476) (w 0x1d7e4888865132d 0x12bc4958cf70c61 0x12be01883451292 0x294c12f854d18f1))) (q (q (w 0x24f473285b31476 0x224c2578755169a 0x252449a859b103a 0x236c1a283190062) (w 0x18d465344af8062 0x1d561f889f08c63 0x10c41f88c1710a9 0x6742c3804f079a)) (q (w 0x17bc266899f0346 0x35da2c3c7330062 0x244402883e30502 0xae42c385e71986) (w 0x1ccc2a88daf1a3e 0x1cda140c031095e 0xfda2c3cb9b1ab6 0x75c60789f1092e)))) (q (q (q (w 0x16d41ee858703af 0x17bc462840f14aa 0x1d2c3d286e910b6 0x399440e88930676) (w 0x24ac37989350b36 0x179c186875e8f13 0x1bb43afc3390f12 0x252449a859b0502)) (q (w 0x14bc01884af1202 0x17ba140c03111b6 0x36823c4c7331cd6 0x50c68f80790342) (w 0x28cc6bb86150b92 0x166c2f3891107c6 0xc41408789126a 0x236a0a1c03111b6))) (q (q (w 0x24ac2a186ed0ebe 0x252449a859b0286 0x50e01884af1202 0x1bec1dd819f12dd) (w 0x1b5446d42818e52 0xc60188143095f 0xd2c1b98de50661 0x1544263858e8287)) (q (w 0x24cc6ee8a008b1f 0x6ea3afc92f0b93 0x71c47d81d30496 0x23a405f8b7905c2) (w 0x1346918a030246 0x1e2627f830d0346 0xdbc02580cd1819 0x1e244548e510202)))))) (q (q (q (q (q (w 0x2044443840f040e 0x115400e478982f6 0x74c6f7401d931a 0x23ec6c08d171396) (w 0x3ac05f81c7003a 0x348c501812311d2 0x13fc18681a3009a 0xbe41e488e8803b)) (q (w 0x323c3c4801d1152 0x31645fc816d02f6 0x221c2ba850f09fe 0x192c33286ff109e) (w 0x32c36b84110b36 0x31fc49b83cd00d2 0x17ac2f6850f078e 0x204444385751b22))) (q (q (w 0x381200ec0310822 0x102065cb071c7a 0x376427a884d015e 0x192c27f8c590196) (w 0xc140658dd8878f 0x192c1b083c718b2 0xf343808e130e0a 0xc42f585ed003a)) (q (w 0x32e3ef8226803b 0x1b3c14381b11965 0x1f042a747898e06 0xfc457e454f80ca) (w 0x744a085eb13ea 0x7ac6ae401d8062 0xec41b98d9683d7 0xabc0d1804d0246)))) (q (q (q (w 0x40436584e68f1f 0x23923d1c2f91902 0x1e3c45287a30792 0x5b40bd8171149e) (w 0x196c4af8bf90a4e 0x21fc2ba850f1b7a 0x14bc66584ff108e 0x188c37583390dd2)) (q (w 0x5c61868933125e 0x96c43484671101 0x56434f869d0e06 0xf240b888d08793) (w 0x211c43f86e90dd6 0x24cc49786231012 0x149451783c682e3 0x2f8c382852f06c2))) (q (q (w 0x24bc18686e90e02 0x188c0b888d11266 0x17b400e892f1266 0x760188d910bd6) (w 0x3f463f836f0859 0x25044278811110e 0x2494034892f0b36 0x33ac53a4171925e)) (q (w 0x103c0b883cd13ea 0x104449241718a0e 0x1340b8875e878f 0x12e42a48c5682e3) (w 0x1a43ab87b90e96 0x15ac2b68c7f06de 0x24bc49288a90b36 0x221c408884f1282))))) (q (q (q (q (w 0x1ea461c8de28793 0x78c1ed875b00be 0x2904476859b14f2 0x12244fa89ef03a6) (w 0x24a4456856b0ada 0x104440c8857111e 0xc3420782070caa 0x9fc12d8b9087b7)) (q (w 0x1524351869d0dd6 0x15b450085770a8e 0x24cc49086230ad6 0x103c0b883c907b6) (w 0x221c63f8e7082e3 0x2494497884f1022 0x2a1c3af43c99282 0x2a1c49943c98792))) (q (q (w 0x5c60b883c887b7 0x235446c841111a1 0x17b42f5801d02e2 0x1ae43a5401d8062) (w 0x1ba412f854d18f2 0x224c374846b0dd6 0x188c2cd885b103a 0xc44a189d11036)) (q (w 0x7600e8949126a 0x24ac4a181931291 0xf262638e6882e3 0x2354216c6d50039) (w 0x141c38f45778062 0x15de2bb80310bd6 0x299c0de8af704f1 0x207c4b086b9856a)))) (q (q (q (w 0x10ec292471f8aae 0x1c7e38f878f98ca 0x15de216857711a1 0x1e8e14a81b90409) (w 0x7143ea82431981 0x1ab43c441c5856a 0x23242b68bc512b6 0x81c356c495119e)) (q (w 0x27d42cd8e7d081e 0x1c044f7865517b6 0x258446a8655038a 0xc42f585ed18b2) (w 0x154c2ab83cd085a 0x28920e2c01d103e 0xf2427f86fb06a6 0x361c6f443c98e56))) (q (q (w 0x109457c8a9b16a2 0x375c4b0895f0a4e 0xf261e683c918b2 0x17b41e4844f1525) (w 0x15dc00e80310bd6 0x1ab438041c5838a 0x71421688d08793 0x235435c88d2838b)) (q (w 0x27ba1a9cdbd06a6 0x219c41889f50792 0x36f4103835311aa 0x24bc38f892c86a7) (w 0x155c40f855306a6 0x742f5840f0bda 0x7146de8a99085a 0x1e3c46943538062))))))))) (q (q (q (q (q (q (q (q (w 0x1cac37d43c991aa 0xf266de83c88aef 0x10b401881c506a6 0x21a43be8c2c838b) (w 0x384c6508c691296 0x1874632869f13ea 0x219c46788d3163e 0x18ec4688dbd11aa)) (q (w 0x143c297881f0aa6 0x122c3e143538c2a 0x1a744fa83e504b2 0x166c2d98cdd0d3e) (w 0x1fc4433840f0aea 0x9640468d368917 0x16cc34f848913de 0x219c3f8848b119e))) (q (q (w 0x5242cd88d51772 0x71430a8207101e 0x17b42f5801d085a 0x7141a983c90062) (w 0x2344018801d085a 0x10b446d401d885a 0x1d740e1401d803a 0x716075803c8063)) (q (w 0xd4e1c48b070125 0x31da1e4c1a10b29 0x6240c3852d084a 0x1414646867d0056) (w 0x19f46d9402b8e16 0x1c2c2128505191a 0x10b6714893a884b 0x7439084250055)))) (q (q (q (w 0x10964db8c968057 0x14b211fc34d047d 0x38f4048448988ea 0x35d44a0448b8716) (w 0x1ae615a83b08d5b 0x1c7e18681c7059d 0x1e260c181890241 0x1c523c7cd890dd1)) (q (w 0x21bc63c47c186fa 0x1f262d18b4a8f87 0x14b43e6c4750a4d 0x2eea061c0c314ca) (w 0x1c8c50c47d5894a 0x1f6e2cd88d08faf 0x14b23f1c46b1d19 0x338a3f7c52516ce))) (q (q (w 0x1ff6385870f0faa 0x1976484865d1221 0x1fba401c6df11b5 0x3ea40dc4f515d2) (w 0x206c27b481f8032 0x21366c189009037 0x2442432c0f9182d 0x11c4268488187c6)) (q (w 0xec2501c49b134f 0x120c3244a0595f2 0x28be04c8dd4944f 0x28de4a086551291) (w 0x234a520c29b0409 0x57406c4a4f8c2e 0x343c56440c18182 0x24841e3892a81b3))))) (q (q (q (q (w 0x2a0445a43c79252 0x296e0de82ce94ab 0x298e3638b3d099d 0x1702532ca990d9d) (w 0x32aa0efc65703be 0x9dc26f4a758626 0x252e230894a89bf 0x1e824b6c09b12d9)) (q (w 0x7f4597446188c2 0x1b8628386e08f43 0x122549c63f1b49 0x1a1c1a94049856a) (w 0x5fe394817e86a7 0x348a512c72b1449 0x39545b24ac98606 0x77e2d381de95ef))) (q (q (w 0x389a597c1851b29 0x10242154b4b86e6 0x1dee012877a8857 0x1f0a154c0a50551) (w 0x1b540d947c38ff2 0x50e15781428367 0x32c25b3cb7317d1 0x135c690434f869e)) (q (w 0x6ce39581b296e7 0x27e25c2c2a518c1 0x127c38549f98992 0x2e6642688fe9727) (w 0x8125d0c6231285 0x2ede118822d051e 0x23b25ddc9b71b09 0x192c5834bbd9b9e)))) (q (q (q (w 0x2f76382870106c2 0x183a5f1ccf7144d 0x14b467b8a27065a 0x324422a86850a4a) (w 0xd4c22b861297d3 0x38c21a9c6870492 0x25c2458bf388ae 0xe62245c13f1c16)) (q (w 0x122a1a9c3530282 0x9a412743998716 0x2d4452588248917 0x9243964a4b8afe) (w 0x3a40624c078ce6 0x18c46284c0d81a6 0x19c4009813f066a 0x18c61258c070e5a))) (q (q (w 0x2832396c48107dd 0x293c46a4a0d81e2 0xe0e1c18ce6949f 0x301e2968cfb0a4d) (w 0x24944828bbf1245 0xac6158822e981f 0x1bb4375861b0859 0x30a607c8b509843)) (q (w 0xcd261ac61b11a5 0xd0c4994417882e 0x93c23a8e2c8687 0x25c09f80911c62) (w 0x297c4874c3b8132 0x1046cc4c579282 0x212c44187588083 0x1cc3244759901a)))))) (q (q (q (q (q (w 0x260c46c4c6180ea 0x1c3a4c1c8d111b6 0x2645f94c7786ee 0x382c0484bf3812e) (w 0x2fce5f9813f1c7a 0x2ef64778bbd11c9 0x323645284111151 0x17f25cccb9911ed)) (q (w 0x323445645a38b46 0x329e146832e9947 0x2444565cacb1285 0x26dc3074cab926a) (w 0x19744834cad9ac6 0x4fc0c4800a8cbb 0x128c25085ce9963 0x174c64985ce9967))) (q (q (w 0x339e5da89089983 0x33ee00a80130081 0x2a4aac40712a9 0xa7c349400b827e) (w 0x27844c285d09a1f 0x12245514d1b9982 0x128c2508a6a8913 0x50424489789547)) (q (w 0x242c32789088913 0x235438e88d292f3 0x339e65f8ce69a43 0x348e12186370c19) (w 0x34ce14a82990ba1 0xa4e149828f0ba1 0x93a19bc48b066d 0x28a4009448b84ca)))) (q (q (q (w 0xcde04b83369453 0x23a26a2c3890d75 0x184a6a5c8fb16c6 0xf446604d5b8d06) (w 0x1a0c6154d5d9966 0x358e1bf870e9857 0x116c60380750615 0x186c4a247ef8fde)) (q (w 0x66c5624d699272 0x25564aa8014958b 0x17ea35dc37f0d75 0x24ea6bacb7d0b3a) (w 0x9e26bbc94118ca 0x86615a83b10432 0x8c21d2c3a51879 0x1a7215bc2b70396))) (q (q (w 0x24ec4a084b50c9a 0x1ba44998929121e 0xdfc38a4c3d9b12 0x13f26c1c6871b03) (w 0x3324293840d030a 0x235458e88d89b0f 0x13c2194d9591a6 0x11942bd4d978bda)) (q (w 0x17ec469446588d6 0x63c5af4d999b12 0x369613283b09b47 0x35da5a2c3131689) (w 0x301a6bbcd890dd2 0x24ca6d9c4a107a2 0x36f649d89410f92 0x1aa36ec6dd1131))))) (q (q (q (q (w 0x27cc4994dc383e2 0x304e60988c29b8f 0x7de1c681f705e1 0x14b2015c5db0055) (w 0x1ffc1db4db39b66 0x1f1e2f187c68fff 0x347c13b816306bd 0xd7e1d983b91a22)) (q (w 0x30aa6e4c7191575 0xf4467c4dcf8bc2 0x25ee33e897a9bab 0x29926ebc38915a9) (w 0x32dc4964dd9857e 0x376e490892f1266 0x1a9a6f1c67d0e29 0x28044974de787f6))) (q (q (w 0x24cc6ee87150cfa 0x19f61c48dd71a8a 0x1d326eec68d1251 0x2a46ee4de98a96) (w 0x35141a989251246 0x391c3c740a99bae 0xfc425a86a718ae 0x2a646c485bf0d3a)) (q (w 0x192c71e8d4518af 0xd4c33e8715012e 0x2a60548dd70712 0x19f64a0868d126d) (w 0x375c38a864b0152 0xa641d2838906a6 0x26c38a870f1926 0xe246f18389012e)))) (q (q (q (w 0xd4e38c87fc8153 0x232a1c4c0a9179a 0x37241c443a59586 0x32dc47d438992f6) (w 0x1a3647a88ff11f2 0x37f46bd833d1bd1 0x248c1528b1d146a 0x2f6c402892911c6)) (q (w 0x30c1f884fc8ffb 0x1ff454c8c570b7e 0x1a3404d80970b92 0x2a46c0864b0d76) (w 0x192c33e827b0712 0x24a061c3891b02 0x24e04d87ef03ee 0x35d46cb8d2d1b31))) (q (q (w 0x24c6ea8a991b12 0x1be467c843b1522 0x338c64980c305de 0x1aec6758d810c96) (w 0x26c0548389012e 0x379a049cd830e26 0x36c04940a98032 0x30e1f1890c8127)) (q (w 0x31da0fbc1e315d9 0x6d410243898e32 0x17046ed45c994ea 0x35fc49d467d9532) (w 0x32445f98a4a8d1b 0x2b5235dc2d1070e 0x1a1456046f98702 0x25ee0dc81fe8ffb))))))) (q (q (q (q (q (q (w 0x37aa525c2bf1571 0x195c0fb4a918e42 0xa9472b8b8483ef 0x2d444c784fc8caf) (w 0x362c00a8040931f 0x33dc61d40158716 0x4fc60385270036 0x122400a8715131e)) (q (w 0x1c84348438b8126 0x1c3c1c4838b0d23 0x24c24480150e2a 0x460088cfa802b) (w 0x6240c38db309f9 0x23fc6fc8a008717 0x32dc717448991f6 0x36246078b7d0d3a))) (q (q (w 0x24dc20f890a931f 0x35da49bcd89131e 0x10ec0c285270a5e 0x24dc2018b6909fa) (w 0x2b5440387150c96 0x5404980110716 0xe2c38a870f0d22 0x2c2200ac0930022)) (q (w 0x24c00a80110702 0x263e0778c6a8d23 0x1be604986f90021 0x103467b8a270f61) (w 0x3bc4c784fd1b0e 0x143440d4ab98732 0x27ce4f9875e9037 0x2354560ca0111b1)))) (q (q (q (w 0x158c0b481670e3e 0x113c0c285270a5e 0x2da427e8d970082 0x33ac4f983f101ea) (w 0x206c62c87150c96 0x1a441c08a911572 0x33a404980110732 0x27a200ac0150df2)) (q (w 0xd4a07ac0150e32 0x3d400a897d0712 0x2a2207ac0150ffa 0x24da1a9c015094a) (w 0x38f4325867b0d4e 0x2641a983770e2a 0x25a21a9c0f5002a 0x5041968095136e))) (q (q (w 0x32445f4898d0272 0xd4c34284551396 0x1aa04ac0f5002a 0x192c6cb867d03a6) (w 0x158c286847f190e 0x13f427a813901e2 0x129424f85250a5a 0x321c619867b0946)) (q (w 0x24c04a86bb070e 0x30f2035c0f5002a 0x128420585250a5e 0x24e07a801507fe) (w 0x4f42e781ef0be1 0x13f428680eb0bae 0x36b446c409589ea 0xb3c52381cc827b))))) (q (q (q (q (w 0x149c2978cf7027a 0x1a9c54d8b03002e 0x3d404c80950a0e 0x13f438a83970736) (w 0x2da4228844709ea 0x1f5438587210126 0x37fa04ac01500d6 0x36f43c7842d0f92)) (q (w 0x2da421d80950ebe 0x1c8407a8d890126 0x5403587d50e16 0x33dc513860a8127) (w 0x3d4049845512be 0x1ac3ea870b0e42 0x1f5438a837d002a 0x5606d806b002a))) (q (q (w 0x24e6b1806b8e46 0x14b428183871535 0x128c6da87d509fa 0x1c2c1c58011130a) (w 0x24c00a806b0e1e 0x256372878e8127 0x1c3a07ac62918dd 0x13fc574413d870e)) (q (w 0x61c27b84fd0a5a 0x1c3c6b180110312 0x24c0358acd002a 0x18dc42486be802b) (w 0x1ac6728014865b 0x193c63240158126 0x24e00a88f280d7 0xd4e27b80ef0021)))) (q (q (q (w 0x259a1c3c0eb1aa9 0x165a1c4c0b702aa 0x7b4116438b893e 0x34a403c41ed838e) (w 0x67c23c83999a3e 0x13459a8437086a 0x27841d846298626 0x26c04b82af045e)) (q (w 0xec417382048cfb 0x26e233ec67d045e 0x12f421946918e42 0x85c2e944338802) (w 0x7cc157822e897b 0x347c35c80788d4f 0x10dc21a84790d77 0x24459a83fd01ae))) (q (q (w 0x141c07481890336 0x178c189804d1a26 0x10dc24f89e48123 0x1a9c0488b510802) (w 0x141c189804d0bc6 0x1e415a867c8123 0x3a605f83e71a3e 0x283c00983ff19b5)) (q (w 0x10d21fec01b038e 0xff405f80e907f6 0xc4c02680d70212 0x102074c0910a0e) (w 0x29d40e380eb07f6 0xff62838629055e 0x18a41fe83ff16a1 0x3a6077850701d2)))))) (q (q (q (q (q (w 0x2d4200ec0150039 0x71c0f583fd99c2 0x1aec1f380bf08f3 0xc4c0268b3501ae) (w 0x1e2314c0ef0a0e 0x71c0f5467d8092 0x2d441cc83e7007a 0x18a4084819f19c2)) (q (w 0x3ac2838313009a 0x11e401e462981de 0x35c08486ba88f3 0x67c1cc46bb8626) (w 0x141c18986bb166a 0x11e41fd84311ac2 0x141c189804d0c52 0x1172314c0ef01d6))) (q (q (w 0x10a41e984710936 0xc4c06b8aa08853 0x1246dd820488bb 0xf9c68f80790396) (w 0x6c1fd84290862 0x3a42f4801d009a 0x141c22e80f10122 0xc4c026864108f2)) (q (w 0x3a407780eb0bce 0xff2214c6290a0e 0xf9c5a143fd86fe 0x90c1258079007a) (w 0xe441ff8345066a 0x113471f447996a2 0x71c03c803d07ce 0xabc14d82270092)))) (q (q (q (w 0xc4c02683fd08f2 0x141c22e814501e2 0x24407485e9003a 0x18a421480ef01d6) (w 0x7ac00940918daa 0x2445054013838e 0x13ec1fd8a2281d3 0x34c0cd80e90026)) (q (w 0xc4c026811f168a 0x172411740138122 0x4a048c313009a 0x7bc0e740138a0e) (w 0xaec1898d6514ea 0x1e22074c04d0026 0x99c13982190a0e 0x15fc0cd80e904ea))) (q (q (w 0x1a9c15d8d6514ea 0x116a074c04d0626 0x16a436741eb9966 0x247429889288433) (w 0x82469b426799da 0x265434f808d04b2 0xfcc1fa89508413 0xa6e3128cd284e7)) (q (w 0x13b41f3c3e3121d 0x245a214c7d307fb 0x252222ec91d0c36 0x2d744764479969a) (w 0x16a630a86ea8aff 0x23b22e4c7bf0831 0x159c48e45e99c56 0x124422146299292))))) (q (q (q (q (w 0x1405a8b731836 0x33c05b8c5e800b 0x55423687410eca 0x1f7437484e904c6) (w 0x5444940b789ae 0x19bc62646a790ee 0x544708919122e 0x2f040778d388d77)) (q (w 0x2b742e946f993aa 0x24741338d148f93 0xf8c58f47d587c6 0x206e06684ea8ffb) (w 0x3bc0758a290079 0x21262a1894881d7 0xca40108bef0ead 0x300a194cb870de2))) (q (q (w 0x10c249bc0730486 0x14e45394951899a 0x179c577495f89ae 0x141c5a249678576) (w 0xc8c556857c92d3 0x275626b8c5e9397 0x27f433284950b89 0xbdc0ee899c93e7)) (q (w 0x119623284e89417 0x29fa473cbbf11cd 0xf8c44f4a0f8a62 0xe3e1c78010913f) (w 0x1c124e6c3131399 0x184a145c7010516 0x2f445bc4a2397a6 0x29d633a8bc0948f)))) (q (q (q (w 0x29c2550c3031705 0x2ae600d80770902 0x24bc4748a83117d 0x99613282bc9507) (w 0x2d4a561c7c70021 0x1c8456644018802 0x1cac4b083b495ab 0xc1c55782ea95bb)) (q (w 0x19e433b8010955f 0x7d42ee8c228cf3 0x1f3e3e789c8966b 0x27266888375076d) (w 0x6640f78097049a 0x4431b8b1b0ba2 0x131435f89b7186e 0x6662ee866d0d8a))) (q (q (w 0x19b430987cf1751 0x30dc00881990c6e 0x1afc58d86c5098a 0x1af20ccc5dd0cda) (w 0x6623e7c6350996 0x182a0ccc7330576 0x18d4360847188e2 0x2f042674b438cda)) (q (w 0x19b436085cf093a 0x177415d8b430332 0x2d363748948968b 0x18cc4a488490dd1) (w 0x6644958b450c2a 0x2d166ab83d28333 0x2d462ee82bb0451 0x2d4e48b8a671231)))))))) (q (q (q (q (q (q (q (w 0x14325a2cb450081 0x2da627e84f70806 0x2df647482f91151 0x2e1645782f911dd) (w 0x2e1e0c18da91a35 0x7cc10e8ac50021 0x2fa61ba801097a3 0x2d1214bca1d052e)) (q (w 0x61c6064a1d8e3e 0xa5c6ad8010968b 0x173c10d85d6852f 0x184c682883c8437) (w 0x28745a282970d02 0x20f6186871f0762 0x174c08d84f30245 0x20f411182170442))) (q (q (w 0xb3c62580130e5a 0x1b54630839908ee 0xe1c0624217861a 0x1cd400a81471aae) (w 0x373c6ad82490766 0xa5c34182af03e6 0x102c38f830d0022 0x31841cc84771896)) (q (w 0x66c0d1830d0daa 0x1a0c0084147842e 0x51c10d82218d02 0xc3416782170336) (w 0x85e1ba832e828f 0x6ea10dc2230979 0xb341e9804103de 0x1cb4301860501a6)))) (q (q (q (w 0x1cd2111c1470026 0x66c1c083bb0a06 0x87c5e880110f12 0x175c2f081f3043a) (w 0x1b5418682230b9e 0x7bc578803e843b 0x1cb410e86810bae 0xfe0a380d30026)) (q (w 0xff427687d315a5 0x87e204803e843b 0x240a111c0ef09ed 0x87426b89190faa) (w 0x102c12382230a06 0x9ac3038a270a4a 0x1040f781c70376 0x31c069803f043e))) (q (q (w 0xfe36a8013028e 0xd141ba813b0661 0x51e6ab840b0022 0x1f1210ece591285) (w 0x73210fc67f1446 0x102427a422384ea 0x7e45ac85d084d7 0xe041bf801083f3)) (q (w 0xe1e2d28b8a852f 0x23d21e4c7330791 0x1c0a1fec8e3154e 0xcd225ec66706ce) (w 0x18bc68c45e18496 0x31fc37586ed00d2 0x18162b687248c07 0xcc4724816100f1))))) (q (q (q (q (w 0x199e4a98aec8c0f 0x242c4878411120d 0x82631382088e4b 0x27b23c4c1511559) (w 0x1a045a047d5860a 0x18342518610907b 0x19cc3388be8943b 0x166c2d081e69447)) (q (w 0x19c4339801083cf 0xeec14882bc955b 0x3540204291876a 0x2b4e2b38a6e81ab) (w 0x15ea093c127064d 0x173a5a0c57d1b46 0xd6c18d47c98f92 0xd6e28185988637))) (q (q (w 0xaf218dc31b0ab9 0x2d161d88e1b194e 0x181e24184df0c0d 0x1af25c5c61b1179) (w 0x2e721d4c6c10752 0xdfc1dc4bd186fa 0x26dc3234bef8566 0x2ca213ac48304ea)) (q (w 0x191e44280f115be 0x2fce0d187330775 0x301e38783810021 0x1eac044857108c1) (w 0x1eae24882370f1a 0xcc201ec0f30079 0xe041db40f382c2 0x3160628040981b)))) (q (q (q (w 0x303e04c80970d2d 0x22da619c3e3120d 0x135c48a4c3b89ae 0x31362ad8960987b) (w 0x235262bc1ef0e0d 0x1a1c008471d8e3a 0x328c45746858d0a 0x283e2b38a0e98b3)) (q (w 0x173a62fca731221 0x2efc4884c6b8812 0x24aa637c93d1286 0x2ca25ecc92117b2) (w 0x34f41bd85d305ce 0x328e2cd8992990f 0x1e210fc82b043d 0xed41d9816504e2))) (q (q (w 0x13842d841658906 0x2852270c6c90dd2 0x164250ac0110d02 0x1032653c1a30a16) (w 0x32de27b84fd09fe 0x285209bc1370081 0x28dc3814a159856 0x21244954c2b9292)) (q (w 0x334e0d085929093 0x56e0b1815b0bc1 0x10ba0b1c4d714f5 0x13ea260c4c107fe) (w 0x3ea53dc3ff0a0e 0x5c0a240fb802e 0x6600c8144802f 0x102058c0b10081)))))) (q (q (q (q (q (w 0x34c02041418282 0x346068804081a7 0x10207bc0f70081 0x4d4020413b8276) (w 0x4d63368aea8083 0x87a0a2c13b066d 0x8c1c4421f8cfe 0x18e0318208866f)) (q (w 0x82649484b51281 0x16521c4c5031719 0x19342d14cdb833a 0x4060a881008b47) (w 0x23fc671c6d51191 0x396c0dc860c99d3 0xbb43258b291952 0xc1c56f80f1155e))) (q (q (w 0x402557c0151202 0x26f463c80dd019a 0x18543178c971a7e 0x12243768e6511e6) (w 0x21bc36484d709c2 0x232451d88f90ff2 0x40637288f50a86 0x2db40668d790dd1)) (q (w 0x1fe4437810109d6 0x33a447a854311ba 0x159c55788f28203 0x18543168d030de2) (w 0x2f4448086ed1472 0x2abe2a187f910de 0x227205bc0b70fa5 0x23740808aaf955e)))) (q (q (q (w 0x2aba080c8f519d2 0x237445a810105f6 0x13c2080cce911ea 0x28e413187c302aa) (w 0x23c437683e30896 0x227446485430026 0x33d43fe88f0955f 0x2b9c5f085dd0bc6)) (q (w 0x1b5c0fa85430602 0x1b5a3fec6d90dca 0x15b44b24bd18dca 0x123448084b900d2) (w 0x2b1c3e985830d76 0x1f0c37880cd02a2 0x1ba4311862f0dda 0x23dc2cd8e651476))) (q (q (w 0x150c0808aaf0ffa 0x23d446e886f1072 0x15b4662410199d2 0x15b4647857c8d77) (w 0x259636988c88ffb 0x4060808aaf91fa 0x3632662cafb11f5 0x153440d4ceb98fe)) (q (w 0x25bc4b883c899f3 0x179c36386330c7e 0xeca4b8c2bb099a 0x205a67dc37d060a) (w 0x27dc67d89e70302 0x205e15d872106fa 0x2ed267dccf51971 0x1d5a682c6270382))))) (q (q (q (q (w 0x297c3518ccb04fe 0x24c4804ccb896a 0x1c3a049c56b0aca 0xc1c1dc4297852e) (w 0x2ac4478470f8346 0xef45aa4d138a72 0x23cc06e87ef05be 0x24c2b3875b16d2)) (q (w 0xbe4381870106d6 0x19e444e890102da 0x317437c8a7513b6 0x23f43fc886f1072) (w 0x74c4f2864b12ca 0x40447a84030ba6 0x1b54244409383d2 0x12260f483bd9192))) (q (q (w 0x18bc3a740938126 0xf7437489d516aa 0x1b5427488ff16da 0x20e427580cd1192) (w 0x14c426b87f910de 0x141c47a8101113a 0x275600a88f309fe 0x23ec14bc721052d)) (q (w 0x338c47f85331402 0x338400a88f311ea 0x1c8c67849e593aa 0x27544f284f509ee) (w 0x2bf443284f693ab 0x1b9436b886589fe 0x279667488dd12ca 0x1bac12f854d0f85)))) (q (q (q (w 0x295253ac9950dd2 0x1af4363864b0576 0x133463f8a750c2a 0x1b5447f884d0e66) (w 0x213604988f70b36 0x2794426896517a1 0x264c4794a5593aa 0x33f452a88ff144a)) (q (w 0x23dc4ea859b109a 0x279416884ff0126 0x68c39989cc909b 0x23fc3178a3893cb) (w 0x25ac2a48d42944b 0x1d0c3df84b9144a 0x1a4592887d129e 0x20e447f841118fe))) (q (q (w 0x23d408087f910de 0x2754480884d19c6 0x24e04988f7081e 0x98c3e181550fa5) (w 0x14e43ee8e650dd2 0x232436a88ff0b36 0x24c2dd801d11e6 0x176c244410192ca)) (q (w 0x24e049810111ee 0x32bc360873317bd 0x26ba080c5dd0576 0x153470444898cca) (w 0x232436a88ff07c6 0x1f0a426c09311e2 0x213458f86ed0c5e 0x23c447f844b07c6))))))) (q (q (q (q (w 0x97c3e149af8126 0x23c442686e7176a 0x62442847c38126 0x68c05883b50236) (w 0x31c44e80cf061e 0x6b40e149d58e66 0x2ebc62785b50d9e 0x10c68f89d50192)) (q (w 0x1efc40a8c9b0832 0x1941f587630efe 0x23e4664874f0e96 0x18543118cf50c5e) (w 0x138c3e186eb14a6 0x21343fc886f1072 0x24c478844b07c6 0x24042a18df90a5e))) (q (q (w 0x26bc29c88f3002a 0x326c530476391fe 0x149c3df81a71bf6 0x19447c8d3708ae) (w 0x186c2da85250bbe 0x136426d86230c5e 0x1d8c27687e70d92 0x14e447980151202)) (q (w 0x112c4d7852f0a86 0x1fe4437883907c6 0x23fc426809311e2 0x24e67189650dae) (w 0x180a3b1cbe105d1 0x19943974603984a 0x3dc27b466593fa 0x1dfe0ce8c0c8e5f)))) (q (q (q (w 0x1f0e6fd81850031 0x1f0e3e18185002d 0xbfc1b889ed12ba 0x19d405547f9869e) (w 0x130c35e40ab8e42 0xafc42248158bb6 0x68415c807892cb 0x1ccc68f83b50766)) (q (w 0x229e30d88a6935f 0xbec4eac0db1ad1 0x27f646188ad13db 0x27f445389ed1715) (w 0xdf4650847893db 0x24ec4998aa106c2 0x27f64f6864713da 0x2a82512c37d1541))) (q (q (w 0xdec0084a559a7e 0x1b4c6b44a6186f2 0x230c4fe857f05ee 0x186c48449fd91b2) (w 0x29d661a89fc9213 0x18bc4418ceb1259 0x142c5b04bd18c36 0x303630d892297c3)) (q (w 0x29ee59e8a7b0bdd 0x17bc25f8b330d79 0xb3c06b86e100f2 0x3c453d82b90726) (w 0x2a8464281b514aa 0x393910a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,10201006085),(2,817078208771338063420154093587),(4,17613853160288775911932482322849480708),(5,120409275457695),(6,69825095778335),(7,68725584134173),(8,13825851550),(9,110513066680473),(10,2089179),(11,981874339568910491),(12,981891931754954907),(14,136355080093915),(15,1062978720179380399),(16,1416267477408586064645015188729272055726391300),(20,3800358079344857653273),(21,1117025214377189577),(22,1085498367583641769),(23,8892407134146174615712),(24,1769938845497073698),(29,1139539364021264495),(30,873798943896756375),(31,594282856382804848253833912473),(32,873801142919995547),(35,145138219417609),(36,815246651652620424),(37,145140367032329),(39,11275534473),(40,13423018121),(41,13423149193),(45,193137688850243785514731831302),(49,279807698138767307039261720580),(50,15089778950057228369924),(51,139104127639741),(52,8523669551),(53,69826572542026),(54,831929559864841930209755471897),(55,970578844264804520998457384985),(56,873802793664045225),(60,13691617436),(68,14942214005766452543494),(69,62129789821008),(70,7248076835),(71,140203236188329),(72,574473698879455158262861996185),(73,1523770),(74,131957099831388),(78,127006143865001),(79,13691822243),(84,110514006311070),(85,140203907670203),(86,89620667891861),(87,855785096552456355),(88,13020446739),(91,4612100399622495797252),(92,1144037462735388731),(95,106663500767381),(96,10403119253),(97,136352864600133),(98,873787398487720084),(101,55617229322867031479206024),(103,1243008891927830546),(104,873787398689071253),(105,873797844385079445),(106,873797844385112213),(108,68727060791369),(109,249),(114,1252017190694215698),(115,1252030385236402194),(116,72846340961476386118508697),(117,72846340961476385648615575),(118,927842140230459543),(121,995399983871516829),(122,8389533773),(123,106664910143639),(125,819744752983539863),(127,9445651802879423799456),(128,72846562344937012799799465),(134,855784545655660693),(147,3357586677581344030749),(149,15620274832981769075802211998716968964),(151,1270064574820999191),(154,1085496718316355740),(155,986394981894955163),(157,873801142920011931),(158,140754602647735),(160,986394983572717723),(161,9445872499602868265129),(162,8633950029289935356063),(163,8523292081196144902306),(173,1058448727709327517),(175,106665380077737),(177,6107537481),(178,9445800440359764328632),(184,1144052859925168254),(185,9445561724838488285292),(188,283757564930498568),(191,1139543212648267995),(201,8389533793),(202,1297089471455674396),(204,9372031486162768306302),(210,1008894837821505688),(217,1139543211976884351),(225,1315075283132653602),(226,106663500783767),(230,94569275629730),(231,98967590576290),(232,15905824865),(235,12027741046407094935587),(239,62129319567395),(242,10846928735012546469922),(243,1324112719359836199),(244,15503990985),(245,8634121188616904990914),(246,70124486763725866201800840),(251,62129319632943),(252,1044962118888358051),(255,819750800968704162),(256,1035923583082487970),(257,1035927981128999074),(258,1035927981531652258),(260,9298240000213807407177),(261,3984857048028191006761),(262,314465787518850522659967598598),(263,571987942156083236),(266,831929559901807478700528697376),(267,103366643761311),(268,58829375422499),(269,1040440377453387941),(270,9372026955621817253998),(271,9408897950511454011578),(272,131407411994782),(273,130303403532450),(274,15905644617),(282,1564852),(287,77682376290324982141395107),(291,1058459173606678686),(299,562984042241605677),(302,16980377696),(306,1080961229026320552),(307,138553499271261),(308,104466155413658),(309,15503917251),(311,1080967826297438376),(313,17115291237433247915540746219387142148),(314,9298244510966770606236),(318,2072593),(320,76473450412164107768037529),(325,8523595823),(328,77380107739269544325480608),(329,127558852419759),(331,17114734798),(333,14315182367881767813124),(338,68727060521005),(339,1369121227842879528),(340,33852800861986789043453958),(341,1369155862660481064),(344,72846340749790159054356616),(347,72846340749793457857699976),(350,1080961229026328744),(363,441397847687356455),(375,104465886920857),(389,102265051635863),(394,106663500832919),(397,77380587593328784301293728),(401,69825498677327),(404,11602063193990439786260920118037930433401386483716),(406,9445818464107142906029),(411,1541626556400713137611967782060038),(417,1135033558256656420),(423,102816619602077),(425,118761081651353),(429,9445746396615687798937),(431,77380550681814691420242096),(439,8389410861),(449,842274297670394025),(451,56630956286002),(452,15100993689),(453,9445809449759787311264),(455,1148531167496429742),(457,42540326499457447592428557325267435673),(460,7527100343922078220436),(466,900818889104695366),(467,140201558532276),(468,8892402629997261095101),(478,131956429242426),(482,45084607799346),(483,9372081028507381792864),(484,1085491220020068509),(486,15638159557),(487,990912327766794394),(490,8560262142083443769413),(491,12027736546106472456261),(492,4899495972),(493,9298194910891220017246),(495,68724980293705),(499,138551887888453),(500,499930348118155272),(501,13423386818),(502,13691822274),(503,13691846853),(507,1468216364308684866),(508,1468229558850871362),(510,8264979114616651776094),(512,1085498367583838409),(518,1035941177416278210),(520,69827377897575),(522,5369307206),(523,103366643802266),(524,101553901350688712183808008),(527,7248633929),(528,14027399318),(530,1085496717511090332),(532,1135017063367720980),(533,1040455222068428958),(534,1135035763991068765),(537,70126220865768382243831944),(546,1071970524526592195),(549,8389238857),(558,1135035763588440154),(560,1486240109874995269),(562,436900847076130893),(568,1071986469458550989),(572,1144052859521712237),(580,572013784102199369),(581,1053939631262097570),(583,7449731145),(599,17047724158),(601,1769969080590188548),(603,12396644407632502292552),(604,12396716465226540220488),(605,12396716473473078771788),(606,69825901060143),(608,8560302678878539292868),(615,1008921229322191048),(616,1080978823360118984),(617,1080987069898670284),(618,1080987069898670280),(622,14647124667723489001476),(623,15906611389),(624,8389492819),(626,5570330645),(627,59380205330453),(640,77380144848943669944123561),(642,140754603090127),(644,11208081511),(656,2271830445472209030954462866440196),(666,3579091738697908314141),(670,314474553079723567647203311620),(679,2515256503451195987853398637674500),(686,139103322218668),(687,1071986469458370723),(697,4685936918816266256390),(699,1139540463198109884),(703,1135035761172521014),(707,117571651816631147593515012),(711,9445746396066469224649),(721,508966138702258218),(724,15905824828),(734,123707340300424),(739,68727060881476),(740,123314566103752037328519176),(751,188186834760201105790816354310),(752,1058449279075770522),(754,698225990808482368784529850389),(756,1135030263614251062),(763,38387416644891793995292722),(764,90069069184355891866329122),(768,817073675336435017756311044138),(769,2576175535806780921640613471895556),(770,172884213875423353045034717900634402635780),(771,130306960507067),(772,2064564),(782,876621),(784,10847144907794861588519),(788,9372081016405639307359),(789,68725651234845),(792,8892389109849510027427),(800,138554573168874),(801,130857655681133),(803,127005875413145),(811,14315236413278399889412),(814,9371999958214516793416),(815,9445746390017342963837),(817,117572721930475793989894150),(818,69825901379663),(819,2231320095626265235388298816520196),(828,132507192058014),(830,7527086826525925015688),(834,140203773485214),(838,9298212923639522451494),(839,126452226678852),(840,9408924948468308713632),(842,76775645045663053291045066),(850,13422370833),(851,8456454161),(852,100617462005910),(854,1135039063197188132),(857,8892344065607100440745),(859,10773362440047520178213),(860,7010609525906256240800),(861,572010485164269593),(877,1080992565509988461),(878,819754098429468729),(879,1053968768722526319),(880,113812943855769),(881,8707921675158453280930),(888,68725987065885),(889,68725986779165),(891,15905824859),(892,132506654941337),(899,127007083274406),(900,17114652855),(902,846777897162416149),(903,9445746380121335791769),(905,17114734767),(907,140204713058494),(909,104465886994601),(910,131954818580587),(911,846776247090700436),(914,9298240003517442941000),(918,15906439365),(919,118760276418722),(920,1085494518890488010),(923,14351864145614343290884),(924,8523287544602980450359),(925,14499438098204019703812),(926,572009384780570632),(927,14647012050793696116740),(928,14794631044877875544068),(929,15089787958356128956422),(931,3252489),(932,3318025),(933,14315015698961427202052),(934,188181697009966716149051817988),(935,14610163604140780027908),(936,14794640053176776130566),(937,14942204997467551956996),(938,13355507750),(939,14351918195407746891782),(940,579387977797812130688010534940),(941,14610172612439680614406),(942,3219749),(943,1135039062929571942),(944,128651249950725),(945,1044962119492493478),(947,21104029974469940420186047504741089284),(949,3252503),(951,3219739),(954,118479416146543790858043398),(956,1801492629721169948),(957,3062357696612105732102),(958,3219787),(959,9445881507351945937055),(960,1058449279075852442),(961,130857387499686),(962,3252519),(964,23576304192445988286431238),(965,3285297),(967,1135039063197196380),(969,3285319),(975,1040432681274597526),(976,1040440927611838622),(977,126456052408487),(978,3187015),(980,3252551),(981,172879228499638258845803380607088704225286),(983,3187019),(984,8707921669112951423148),(986,70124486750212318741995656),(992,17114710199),(993,119857237680279),(994,1148547113099509926),(995,8781690621113876734121),(996,8560329690579020873890),(998,120410282221722),(999,77380144857965714686615757),(1001,8389353492),(1002,102816619503766),(1003,17114603703),(1005,15436513379),(1006,8389353532),(1007,12080996517),(1009,6577430605),(1010,6174687299),(1011,7248355348),(1013,9335137973273452019881),(1015,8634062628077182599319),(1017,14462675240287337824262),(1019,831929559901820997195992203296),(1020,119859318284469),(1021,56826413176181623748255826),(1022,69825498677279),(1023,633893008114329787856862822552),(1025,1144042963649069167),(1027,140203907670206),(1029,8892393622246505341086),(1031,139104127639708),(1033,1071985916615409820),(1034,77380144857966264375173321),(1035,77077913339983071884419224),(1037,50583038042137),(1039,878301993499820183),(1041,6936804533558204465189),(1042,927841590474686518),(1043,59380540481577),(1045,130857655943341),(1047,436899746759024669),(1049,855785096552472739),(1051,139100771770522),(1054,129208120107174),(1056,74962256325246108887744678),(1058,7181320242),(1060,1144052858850623581),(1062,12482723869),(1064,8892393622247377756318),(1066,9371981917425580884038),(1068,131957099831405),(1070,7248633924),(1072,837759151493054619),(1074,123708548505781),(1076,69826572066863),(1078,11476992165),(1080,140200014946470),(1082,69825901084719),(1084,981897980142665818),(1086,69825901371471),(1088,139651399532613),(1090,100617462005913),(1092,572025878663094352),(1094,91816133935174),(1096,9445818436616130519200),(1098,9999974468),(1099,819747501359702073),(1103,109961363890200),(1107,1053925884077907992),(1139,1053942375946723382),(1156,1053952272356974664),(1179,1139541563380555949),(1189,1486237360290619461),(1190,118760544854169),(1191,14462598659850004201478),(1192,72846082639502610794053768),(1193,2089281327771555914135819929124868),(1194,8523382158137434161310),(1195,123158724870213),(1196,15503917257),(1197,69826370822199),(1198,104466155479194),(1199,8389353545),(1200,16980213949),(1201,8486511134105437519910),(1202,58829375496247),(1203,1085498367181136041),(1204,905316444572688534),(1205,14499483139698522718212),(1206,932356736383549611),(1207,139104396091548),(1208,9445872508951267451049),(1209,7584178244),(1210,3800308533151081578537),(1211,103366643671194),(1212,8855491107653075984456),(1213,819750801170038951),(1214,140204713058511),(1215,6577119251),(1216,104465887043750),(1217,1144052859925217460),(1218,131404995747998),(1219,68726859587658),(1220,69826572541994),(1221,62129789820970),(1222,1071985917487964323),(1223,13490184345),(1224,12212095882857438904326),(1225,6577414194),(1226,7248601124),(1227,6577266724),(1228,5302198277),(1229,8523489359),(1230,571989592027619366),(1231,1153045213625262240),(1232,1148541613997891744),(1233,745477),(1234,58830784970802),(1235,1080978823360110792),(1236,5),(1237,6912770084),(1238,843781),(1239,8892344065607100465333),(1240,68725987041340),(1241,69826572509246),(1242,824258248953872534),(1243,132507057873052),(1244,9445818436615727816864),(1245,9740209672178912002072),(1246,104465887043734),(1247,69825498669118),(1248,140200283381914),(1249,1040432681274646678),(1250,1153061708514517182),(1251,8389402629),(1252,9445651802879423676575),(1253,2576106208444534676650056919220230),(1254,9445818437714434064537),(1255,8389484612),(1256,68727060881444),(1257,8523472958),(1258,138554169557101),(1259,1071985916682657967),(1260,15101141142),(1261,132506722296015),(1262,15503794326),(1263,7010609525906390458528),(1264,113262516822174),(1265,1040432131384615062),(1266,1085491218006483097),(1267,9445818437715239444640),(1268,140754603008207),(1269,1071984270166646953),(1270,9298212947831596884025),(1271,69826572509222),(1272,6912786470),(1273,69825901223974),(1274,69826572509254),(1275,140200014946454),(1276,77380587593332631518388400),(1277,1884165),(1278,9298212947829717835833),(1279,62128917127176),(1280,8389533788),(1281,131955422748872),(1282,67706856507945140240998552),(1283,508960090515644448),(1284,8892186430823445373088),(1285,4686017986905946644521),(1286,828762948092846233),(1287,572019281593327689),(1288,9445818437715709329577),(1289,6174613540),(1290,8671014676764122488990),(1291,1153054010859135129),(1292,17181958327),(1293,1153024870512320663),(1294,129758144356522),(1295,2693476858882863341588),(1296,1085495069048856744),(1297,1085498917607956667),(1298,140200014946457),(1299,1135039063399309484),(1300,8892375605648972603550),(1301,70126220762173494508462216),(1302,8560329682332281020552),(1303,1144046262788341919),(1304,2271904730338006148787891343589382),(1305,7248560201),(1306,68727060914268),(1307,9372081028500267327591),(1308,8389492833),(1309,8389484636),(1310,14832083052),(1311,9445525687243161583677),(1312,1035932929870848162),(1313,62128984006692),(1314,265743168031735830),(1315,972847342460272695),(1316,91816603738210),(1317,56630352240695),(1318,140754603065527),(1319,131957100281965),(1320,69826370789423),(1321,8389484604),(1322,113261980065945),(1323,463924642386993193),(1324,68726054035529),(1325,846777897163325477),(1326,69826169856038),(1327,508967238280945737),(1328,13825990839),(1329,633898146602654643219580125360),(1330,128658296160306),(1331,7584178212),(1332,1044962120432017571),(1333,1071983718196240547),(1334,9335137999664952508592),(1335,69826572542046),(1336,8707921659766498492578),(1337,6174687305),(1338,9298212954429740392505),(1339,12684599388),(1340,60480052191267),(1342,17114734823),(1343,508960090515800137),(1344,495452590436704297),(1345,8855473083361713324142),(1346,77380144857950867520503881),(1347,69826572509278),(1348,17114710203),(1349,53882177077267),(1350,140754602672239),(1351,9150666052577101668520),(1352,140203907702974),(1353,1139543212849496237),(1354,56629546901545),(1355,15906611325),(1356,15705358435),(1357,100065961246871),(1358,13289119903),(1359,55617081717386493416980553),(1360,104465887043737),(1361,1040445327000658083),(1362,17114833079),(1363,69825297080375),(1364,69826169856094),(1365,9445818463005818880111),(1366,132507192090782),(1367,12483231802),(1368,6174761033),(1369,16040058942),(1370,4464440851153048338457),(1371,1071984270166532259),(1372,8670893063630996660410),(1373,140754603040943),(1374,1769543),(1375,77380661380308926557708457),(1376,138550545621084),(1377,71939609590684527153717406),(1378,7010609521507941212313),(1379,6174613524),(1380,1013420429359358105),(1381,9372026922632643141705),(1382,140754603040999),(1383,1040438728521400472),(1384,1144046262452387951),(1385,572019282264465499),(1386,140203907703015),(1387,68727060938832),(1388,17114734830),(1389,7248601161),(1390,9335065923376129704096),(1391,12282224793),(1392,860287595661549730),(1393,571990141984759834),(1394,127006345191593),(1395,1040435979809628329),(1396,126457461932231),(1397,1085498367852232860),(1398,7382818854),(1399,8892402627797768020144),(1400,1058459725174702275),(1401,14497210563),(1402,12684599404),(1403,56826228893425309376782393),(1404,123156108107928),(1405,68727060832347),(1406,15101141190),(1407,1058450378654703779),(1408,69826371133531),(1409,819742003801809045),(1410,572015983461146715),(1411,1071985916682657955),(1412,140203505017022),(1413,68726725288027),(1414,855787295844130979),(1415,8892402629444485013660),(1416,14497013919),(1417,1062978717293699247),(1418,13490380953),(1419,14496096279),(1420,130857387499689),(1421,9445818464106941358256),(1422,68727060914236),(1423,7248511044),(1424,4685981961960171184183),(1425,69825498406943),(1426,69825498374175),(1427,499930348655099951),(1428,1040432130445000854),(1429,8744810636617775857818),(1430,1058450378654703789),(1431,534846318811117921241675260040),(1432,9445818456959310471328),(1434,1085496718316200105),(1435,8154307658476785270941),(1436,1062978720179642575),(1437,71939646596686239668559922),(1438,9445818463007429746864),(1439,9445579743636118282393),(1440,18777313066954025293598654321611816964),(1441,8892389116999288594608),(1442,72542559786405306744242336),(1443,7181393970),(1444,1144042956669296708),(1445,1153024871250722991),(1446,1144052852273807452),(1447,8634085152667758051421),(1448,8892371076208338976932),(1449,1080992568059838500),(1450,14647012062340782800900),(1451,884741),(1452,131403384914083),(1453,4464440855001540362265),(1454,1053942376752324662),(1455,2292152470062705267505270049783812),(1456,8892344074404938457248),(1457,279255616248537126),(1458,819754099503210553),(1459,2576175533993503016814243766910980),(1460,1117019716214522006),(1461,6174687309),(1462,6510231629),(1463,188180185373013794954013704196),(1464,151098332143503642042877495923767377002502),(1465,68725584248858),(1466,21103076649220553042591711637287256068),(1467,1008921229187940551),(1468,571989592027619350),(1469,6510305300),(1470,8855256894083771007033),(1471,572015983460802601),(1472,1153060605445120093),(1473,104465954168985),(1474,9371765728147974070329),(1475,76775349875215683592568993),(1476,132506252443849),(1477,1053934680170930216),(1478,14497013913),(1479,9445818464107209818285),(1480,569483248557709473859642834972),(1481,140754602827983),(1482,53332421525577),(1483,6510305353),(1484,9372081028507381481530),(1485,1751945887061426180),(1486,12752183449),(1487,572019281995718711),(1488,1144046255204180077),(1489,97314363261008),(1490,8855473106448706035808),(1491,572019282264154167),(1492,1085496718383702214),(1493,6107578445),(1494,130857387450534),(1495,360328106927792153),(1496,69826572542014),(1497,2693476862731758125081),(1498,7248355364),(1499,574473698252265855907775398024),(1500,1080990366486749295),(1501,72846562340430114972893340),(1502,9372081028507381448758),(1503,7584178249),(1504,132507124949193),(1505,5503524884),(1506,69826572148783),(1507,4899520520),(1508,9335137998565172445353),(1509,13355565159),(1510,140204712976559),(1511,127007083389081),(1512,38884584145392182098724916701253648388),(1513,102266125508775),(1514,1769960285570908164),(1515,15704948835),(1516,9371999958216127406176),(1517,7584202769),(1518,1058448727709048926),(1519,123159329726664),(1520,8892344074403931488409),(1521,1135039063399334109),(1522,8389091373),(1523,40136872370201),(1524,113262516986030),(1525,1080978823225893064),(1526,68726389317673),(1527,9445881516147770515616),(1528,698236568872411421204048740375),(1529,8892344056810604724377),(1530,900763910636969992),(1531,1139539911093215405),(1532,237713202851774099552966148102),(1533,91882531750321765860360232),(1534,855785096552505507),(1535,1071983718196240559),(1536,328801260268757017),(1537,1139541563380416668),(1538,68727060693040),(1539,140754602803374),(1540,8389402641),(1541,8486340043501166444638),(1542,1053965466496508000),(1543,1144045712696983711),(1544,8389533713),(1545,1135039058767880232),(1546,1342130966160039973),(1547,905332938790838430),(1548,9445746380121671401625),(1549,51683221266458),(1550,8892344074404938490016),(1551,69826572410959),(1552,1135035763991224380),(1553,1085496718383702182),(1554,69825901322319),(1555,17181958303),(1556,113261980008599),(1557,9372081028500267262014),(1558,14462675234789779685392),(1559,100617059377302),(1560,17114603710),(1561,126457259802693),(1562,128654941069421),(1563,132506654728361),(1564,1468216364308684869),(1565,119858042396712),(1566,126458467762259),(1567,995398884292640925),(1568,138554371817629),(1569,8389402684),(1570,170849024859902946555495235588),(1571,1153061708111863998),(1572,1139543212849717450),(1573,1067454278904684692),(1574,139103322218685),(1575,1751954682080706564),(1576,112162871140533),(1577,57732997009081030029770888),(1578,8301863583471933489288),(1579,127007083274403),(1580,9372081028507381202968),(1581,59929558401074),(1582,132506923622601),(1583,1144024264971354194),(1584,138554573168797),(1585,571987942693027887),(1586,62129789821002),(1587,77380107905922523895259289),(1588,69826572460111),(1589,130857454854339),(1590,1080995314088116392),(1591,1144046262452551806),(1592,17114603679),(1593,104466155479210),(1594,139100973129898),(1595,17181958331),(1596,22971841336687916407193604),(1597,4685725226541284319257),(1598,77380107905920325006196896),(1599,8389451853),(1600,571987942693027871),(1601,56826302738952798155849876),(1602,1035932928931324066),(1603,127558852534455),(1604,102816686727321),(1605,12550856857),(1606,8855473066866287550488),(1607,8523096095),(1608,140203504820414),(1609,131405465313438),(1610,12684599393),(1611,1085497268340744399),(1612,104465886945433),(1614,77380144857966264442429647),(1615,8892402629997260054577),(1616,69826169856062),(1617,6912958514),(1618,8389353540),(1619,1013430876397707417),(1620,8486331036854419472534),(1621,9372026979812281139325),(1622,72846451511316645086986391),(1623,9445818464107210014889),(1624,120409073901719),(1625,127558852665547),(1626,57430913249739798144680103),(1627,1035951623179354262),(1628,8389492827),(1629,8389402701),(1630,1787944446839660562),(1631,8389484580),(1632,1044962120969011358),(1633,9445746379021354344601),(1634,8855274893637262729274),(1635,69822255277290414245445784),(1636,129207382008003),(1637,7890137142913954516684994110423046),(1638,8389533787),(1639,69826572116015),(1640,16040583295),(1641,1153045214430691485),(1642,94569275646117),(1643,68726658179163),(1644,59929893904416),(1645,1153045214430625951),(1646,7248601156),(1647,1148541614534819993),(1648,14497210569),(1650,140754603040975),(1651,1053952272356966436),(1652,12483264570),(1653,21104029989325219710870354255985819652),(1654,123159933067357),(1655,8855473093252888666182),(1657,71335294173754012357468323),(1658,1080966173539803194),(1659,138553499295917),(1660,68724979900441),(1661,1080966173539655738),(1662,102266796671027),(1663,255040736181485135105280311300),(1664,172882053737965714429857608114666477846534),(1665,32946032764349313848573956),(1666,62127306285097),(1667,1144037463138140328),(1668,2576143350272859703850055873200134),(1669,8389484641),(1670,109963243257954),(1671,9372026984762365821119),(1672,13691756731),(1673,900822188444835898),(1674,563012082002894916),(1675,571989591960371222),(1677,1044962120968954014),(1678,1013431426220605590),(1679,13691756725),(1680,131957100445876),(1681,1085498367852109997),(1682,9335137998565105336489),(1683,465521072037501322492722258073),(1684,6936804533563641110676),(1685,4464440851152175808532),(1687,1148547113166889161),(1688,1040440927007817886),(1689,127558852403371),(1690,140203907727550),(1691,188180185631299740482142339076),(1693,1076489519061254295),(1694,127006949236919),(1696,20770729048315706297718023624333590532),(1699,9445818463005819003055),(1700,132506654793897),(1701,72542412185389879429365798),(1702,103366643867802),(1703,127005875314838),(1704,12282282143),(1705,8892371083904719020190),(1708,127007083389097),(1710,1044962120767660190),(1711,8781690619464139595927),(1715,3579082712253777256456),(1716,1135043461243666541),(1717,1085491219751633049),(1718,1135033564565127261),(1719,14315177848892333588552),(1720,8892402629446632571036),(1721,1135039063197188164),(1726,76171182126845787448344700),(1727,60480321019942),(1730,8892402629996791333040),(1732,138554573144173),(1735,16980574328),(1736,9372081032906099441784),(1737,131957099831356),(1738,1135039063197646908),(1741,9298212981914779746415),(1742,8117553799511410163868),(1743,76170960747876115205316732),(1744,8892344056810403340448),(1746,7010609525906256257184),(1747,8080646792868259119260),(1748,1144028117624897718),(1749,8634112154478004133947),(1751,123709890977964),(1752,71335294173757310892351652),(1755,972886383378260120),(1756,1062978718233223341),(1757,8707723493685574607012),(1759,1053942376751988790),(1760,9297996782744386895935),(1761,140200014897321),(1762,8892393620048757522607),(1763,1135033558256959558),(1765,8781713157804248031390),(1766,130857723322565),(1768,986394981894971547),(1769,1071986469458272429),(1772,1053968762145300535),(1775,1116992771199557683),(1776,5503483933),(1778,77379517452468584166269083),(1782,62129789599789),(1784,8707782039930974535836),(1786,8855473085561676226654),(1787,128108608151702),(1788,1135030263882686522),(1790,563012083211132976),(1791,1135039062526001245),(1792,8486322028005896863842),(1793,1040435979876753583),(1795,9999892548),(1798,855786745148768419),(1799,990912327766728876),(1801,1080992568865448030),(1802,1139543212715376827),(1803,14765744325),(1807,127006881996971),(1808,1053944575775580218),(1809,138554169589859),(1812,1053965466496483421),(1813,1008906380478488630),(1814,918838790138970266),(1816,8080601756871784095918),(1817,8633923006041897058458),(1820,132506252345497),(1824,77380661380311125581226160),(1825,8892402604704668139686),(1826,1008916276083138632),(1829,1080992568865447998),(1831,6863008542919232012345),(1832,427872753006354440),(1836,8855274924975357558894),(1838,927842690590482582),(1839,1008875041376698385),(1840,103366643867818),(1841,8389091357),(1842,8389410893),(1845,1153054010859290825),(1846,132506252288153),(1850,15033409553),(1854,6913015815),(1855,71334925378498971968291012),(1857,1058458075168858268),(1858,1058458075168956597),(1863,69825900961833),(1864,104465887043623)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2471589 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17bc25f8ab30d81 0x9e406b86e100f2 0xe4c1cb839f059e 0x321423c81b50372) (w 0x221452a836106fa 0xbcc6c486151542 0x35a417b857f13da 0x29d44fe8b8b01b6)) (q (w 0x35a417b857f0c8e 0x27b453a8b8b01b6 0x36bc1e441b593fa 0x39fc5c7827980f2) (w 0x111c13c43938e66 0x1ccc26284a7171e 0x186c317875884f3 0x12fe07889c2872f))) (q (q (w 0x3aa4e1c6790d81 0x133a075c4090816 0xc2425f49ed88f6 0x27f60e38b50897f) (w 0x3da10cc2c10431 0x102420580f91452 0x4415986be94eb 0x31ac07b4a7b8cf2)) (q (w 0xe044034b338cf2 0x19e464e8a7a96a3 0x314c1da4a7b8e66 0x314e1878d1f01ae) (w 0x24b205bc539016d 0x2cf434b4c9b8c36 0x1c8472046978d7e 0x1b944af845c993b)))) (q (q (q (w 0x20343b388f899c7 0x186c316884b1106 0x130c1cf86c099e3 0x19e42ea89e1102a) (w 0x17562ed8403153a 0x175440ac9bd1869 0x2cca2eac61510b2 0x100c53485d501f2)) (q (w 0x175648488590bb6 0x3e46a885cd09f9 0xe5a2e6c8590cf2 0x11bc2bc8a9d8516) (w 0x303423c86ed031e 0xec439987210672 0xa8c0c6814f0772 0x121c1098103020a))) (q (q (w 0xb941738011008a 0x2ffc5c581b503a6 0x3c4453802d0bae 0x1b9427e80dd01f2) (w 0xb62e685d510b2 0x29ac63580f709f9 0xb9669e802c831f 0x15e617280f91029)) (q (w 0x394440ac14f072d 0x274c382810508d2 0x2e2c0228d2b0836 0x17642ee88a71ad2) (w 0x37453a80f105e6 0x4417882e904f6 0x216437285790f42 0xb420583f10baa))))) (q (q (q (q (w 0x266c40a457985ca 0x106c082817908d2 0x35a45c580451a56 0xbcc2ec85dd114e) (w 0x9ec06e8a7501e2 0x1e8400882f105d2 0xfc42ea88590dca 0x15e4172802d0816)) (q (w 0x84c64f841a8af3 0x2b7c45345d9808a 0xbcc42c86150bb2 0x3e417881d305d6) (w 0x172c1f885cd0baa 0x3e417881f51716 0xb601682e50af2 0xb94016871508f1))) (q (q (w 0xca2016c5cd0dca 0x15ac4cc87010c5e 0x3422041c07f0106 0x201c42c42e59096) (w 0xc5c1648df085e3 0x34440d181a11696 0x1ccc6e284cb01fe 0x20c1cb42c98566)) (q (w 0x24c1648c0d0de2 0x18543828aa706da 0x1b64016857f0c5a 0x9ec2ed89091716) (w 0x21642ee82f108f2 0xcf442643298dca 0x303429f82c90dda 0x15bc2b38571072e)))) (q (q (q (w 0x1b64016862d0c2a 0x11e413d88590bba 0x15e619486e505e2 0x116c27b85850a49) (w 0x132c164842b0fde 0x25e04b809b1b8a 0x387c12284090281 0x24c1a2895d065e)) (q (w 0x20c1cb86f3186a 0x117404b8c0d0ada 0xbc423c83290af2 0x1b64016862d0c2a) (w 0x242437285dd1716 0x20e13d88590bb6 0xe5c02a861b05c9 0x18b442c86990ada))) (q (q (w 0xb9204bc9d30e0a 0xe5c02a833d0bee 0x274c71082bf1902 0xd841b9837f08f2) (w 0x18b434c827b0106 0x6d4016857f0b76 0x20e37288590bba 0x147428d83cb0011)) (q (w 0xcf40d780e302f6 0xcac5b182dd0dce 0x4a404282bf064e 0x5b41c8801508ba) (w 0xd84372857f0c5a 0x26317880d1c42 0x121c3ac833d024d 0x541c0845d0022)))))) (q (q (q (q (q (w 0x18bc1b0862d0dca 0x2146848478810b 0x220c0048b6303b2 0x388415f861b1096) (w 0xb42bf85bb0d32 0x2e2c37281b50106 0x261b088590bba 0x229c1878e07059d)) (q (w 0x16bc61a8045068a 0x9fc3668213037a 0x242463181d9041e 0x30342058278810b) (w 0x18542b88b2508ba 0x1b94016857f10b2 0x220c04282e481c7 0xb42bf85bb0d32))) (q (q (w 0xd8438280e30e06 0x11e41ba86790022 0x176c04180090156 0x17745c586e5036a) (w 0x12841c9400990b2 0x22093c4c504f2 0x338c48440098c36 0x83e42c85db0253)) (q (w 0x9e63168b251539 0xafc38180851c41 0x2642042cc6306d6 0x124c2fa84431096) (w 0x53428e851b0796 0x9fe02a853f0dda 0x2409f895d11a5 0xb42bf8aa71c42)))) (q (q (q (w 0x83c372801508f2 0x442438a308593 0x1a6442588830592 0xdb438080850b76) (w 0x6d42ed80830e0a 0x11e442c85dd1716 0xb42bf820f002a 0x502164c61b0dca)) (q (w 0x257216eccb51aa6 0x2c71042f1827e 0x1a640b682e506ca 0x11e404280090b76) (w 0x2e2c0da820f002a 0x15fc42c85db0bba 0x186c44186e5005a 0xd1416e895c8017))) (q (q (w 0x30346788c350816 0x121c071812705ca 0x2c33c801112aa 0x214164861b1106) (w 0x83c00a83cd08f2 0x2e2c0da80830012 0x1a6430a85dd0bb6 0xb42bf85bb10b2)) (q (w 0x276c51440098dca 0x2e33c8c6b0282 0x13245ef847b0a55 0x2c1988d110752) (w 0x21640048a7b0cf2 0x276c008400b8c2a 0x2164004800b06e6 0x20e26180108017))))) (q (q (q (q (w 0x19e45e040e38d82 0x318c04b412790b2 0x30342dd81b5012f 0x15fc71082bf06ca) (w 0x25a107c6e5005a 0xafc1b28c0d0b76 0x1b94016857f1c42 0x133c23d8524812f)) (q (w 0x19e42e7840b0593 0xaec08086c110b2 0x11e40058127041e 0x2453d8679002a) (w 0x2e372861510b2 0xacc36084a91111 0x29f423c800b08ba 0x2453d8c0d0dca))) (q (q (w 0x2e42c86790c2a 0x4442c800913b5 0xc8c13c400b8016 0x49e2b385330de2) (w 0x83e372802d0afe 0x1b040748bdf0591 0x6d417c82bb114e 0xb42bf88590c2a)) (q (w 0x2c04c80090dca 0xdd409f83308593 0x1bb404b833905bb 0x11742ba800b0592) (w 0x25e2a186e5041e 0x1b9404b8b5108f1 0xcc204bc00b10b2 0xd947108d110262)))) (q (q (q (w 0x11e40428d0906c2 0x1e4425888316a2 0x133426582b90c36 0x1af435f8b8b036a) (w 0x25c6068733195e 0x16ec42c86990c2a 0x24372802d0afe 0x2722042c00b02da)) (q (w 0x67439986af0996 0x15bc0aa8396812f 0x1bb46d7845d0fa6 0x1654363852f0572) (w 0x1c0c710836b012e 0x1854372895b0e02 0x1ccc325816d0c5a 0xb42bf819d10b2))) (q (q (w 0x19d423c800b0012 0x263728859010a 0x38841b082f11869 0x49c22e895b0e06) (w 0x2c016857f0dca 0x21433a84790c96 0x2460686e510b2 0x35a43698c348013)) (q (w 0x3272004c6e50012 0x140c2c9400b898a 0x15fa016c1291b5e 0xa7c710870f12b6) (w 0x1a5c35f80ff0c96 0x7401680770572 0x285c094801508f2 0x1b6400486150dca))))))) (q (q (q (q (q (q (w 0xb60d188590e66 0x5d4249827f072d 0x1c141458c1b0a32 0x135c29c862d0e02) (w 0xce44dc8c34810b 0x24b422e85710c06 0x186c00e884b1106 0x1c14381864b195e)) (q (w 0x1b6400487610c2a 0x216437284790e66 0x279c61a409786c2 0x25e42c8733012e) (w 0x1b1c00e85e70251 0x1ccc36c80090c2a 0x326a07fc8590576 0x1acc61a41278012))) (q (q (w 0x3fe42c80ff0996 0x1e44f0804911a5 0x192c6c284cb098a 0x103c02887031942) (w 0x11e401681270c2a 0xd8442c82bb0dca 0x5d626685008093 0x3fc0ba80491211)) (q (w 0xaec04b819d0342 0x12642c87330c2a 0x15fc61a82ff135d 0x132c325829f1502) (w 0x185436386bf0d2e 0x1b9409388590e66 0x2eba04bc0091532 0x2a2a07fc4a90b5e)))) (q (q (q (w 0x9cc5fc805b058e 0x16fc0be839700aa 0x1af432587010e06 0x6a40ee81db01fe) (w 0x25c1518b5b0426 0x185420780450bde 0x15d436c87610c5a 0xb445388590e66)) (q (w 0x49c3328e7d1716 0x1b940da8a9908f2 0x13fc2c740978012 0x1e406687d308ba) (w 0x2f4207fc6e50292 0x2a640938e7d0ec2 0x7435e420f8012 0x1c0c13fc45d0c96))) (q (q (w 0x1b6430a817d0ae2 0x1c04042827e8593 0x185407f820f0592 0xb445387330db2) (w 0x2a6423c81270cca 0x242426680090dca 0x21642c8049012e 0x15429f862b00b5)) (q (w 0x117416481db041e 0x1c0438185c11502 0x2e3c363864b003a 0x242426680850572) (w 0x2e2c73e8665012e 0x185437284790092 0x1b6409380091532 0x5d2024c8590e66))))) (q (q (q (q (w 0x1dfa042c7330576 0x2c008819d0cbe 0x340a04bc7130e66 0x77415f82130142) (w 0x3fc3678a190afe 0xa8c15c87dd09ae 0x2145c581b5012e 0x1d843168615099a)) (q (w 0x1ccc09380091532 0x117401688a710b2 0x25e3728049002a 0x84c0ee8a190afd) (w 0xaec5c581b5008a 0x216402487330546 0x1b9401688a71212 0x1f72016c127012e))) (q (q (w 0x2c008877f0672 0x54389845d005a 0x1ccc30a86e50092 0xa5c42c400b90b2) (w 0x21643908505005b 0x1bc429085808093 0x15243dc8214812f 0x25c2b68ceb0eae)) (q (w 0x1bb204bc06910fa 0x323c675854902a2 0x186c3178883012e 0x1d8431688590d32) (w 0x11e4093887d081e 0x2c60686e50092 0x49c0048a991cfa 0x12645a7857a8093)))) (q (q (q (w 0x12ac23c85bf002a 0x2a64372848907ea 0x3fe60681270012 0x1a4433d85ef0d79) (w 0x63425488d3005a 0x1b6430a857d0af6 0x1bb419c88590e42 0x303400a8049169e)) (q (w 0x2d8a0bac0090016 0xdf42bf82f903c6 0x1d6433d871106c2 0x31dc71086f3005a) (w 0x1c8422e81750ad2 0x18bc3168859002a 0x3034372861b01fe 0x2c0248909024e))) (q (q (w 0x16c17c8106805b 0x39f42df87030826 0x2e2c0da8a1e83b7 0x76c32586c10576) (w 0x1bb42c181550952 0x742a481910de6 0x159c2b6845d17a2 0x1b643b088590c2a)) (q (w 0x220c0048a991cfa 0x11e4034861b01fe 0x2c6068909005a 0x76e09380490dca) (w 0xacc1d68833049d 0x1af4360832f0572 0x2d3c254801d0752 0x323c35d857f0b02)))))) (q (q (q (q (q (w 0x2f4413c836119e2 0x1c0437887050c96 0x3fc016847903b6 0x1d8442c86150c36) (w 0x30344848e7d0db2 0x49c02486e50016 0x15fa016c0091532 0x1c145928361173a)) (q (w 0x229c372800b181a 0x39f43b08bd1005a 0x1bc423c80091532 0x49c372800b181a) (w 0x2454c84790912 0x49c02486e51212 0xb430d8174805b 0x3fe00a8128805b))) (q (q (w 0x16c3ae86b7132d 0xe5c44186f3185a 0x15b4381861b0c5e 0xfd407f847900d2) (w 0x39f431685c10b7e 0x1b940058c0d1212 0x2454c81270092 0x55456340ff805a)) (q (w 0x15b41cb85490dda 0x2424316847900d2 0x124372800b181a 0xb407f8499024e) (w 0x216407f864b15b2 0xb637289d50017 0x1262e182890b7d 0x4207fc37105d1)))) (q (q (q (w 0x262449d4127833a 0x74c41e41299282 0x2a046a0417585c2 0x7dc3f1869f0dd6) (w 0x280415286230b36 0x256c40e8949126a 0x2e645de821d17b6 0x7de51b893283b7)) (q (w 0x24ea107c6d311b5 0x85649989410c9a 0x9e648c864f122d 0x183430884a308b1) (w 0xa260ce89c884ff 0x1ba214bc4111229 0xb2620886231ada 0x19cc306823d1ae1))) (q (q (w 0x380c07682ea85cb 0x17fc329823681db 0x1e3439f83c118ca 0x8de2ce87530e9e) (w 0x1684178c2c50d9d 0x4fc1ba818a864f 0x72194ccb10336 0x141c21884390806)) (q (w 0x12b42b2857a803b 0x23bc17b88c48727 0x22146428b82872f 0x11b42f284ee8753) (w 0x15821e5c96b08c6 0xf121e6c07700e6 0x177465743c38786 0xfd66028886878b))))) (q (q (q (q (w 0x104e6388aad0e15 0x3394218cc710021 0x1c8c566445b8e46 0x1c8c55d845a88bb) (w 0x118e2628d6a88b7 0x1e2244ca011285 0xc2c4de4493856a 0x12ae1878bf28943)) (q (w 0x6742c58aad1b09 0x133e3fb857c895b 0xcf419d83271a6d 0x1406375899509c2) (w 0x2f6c34f825918f1 0x147643482a68a37 0x14862eb8d3b05d9 0x21ca295c0f91a75))) (q (q (w 0x176c1fa453f8d4a 0x294053888f0a7e 0x29841da43f584fa 0xbcc57b88730802) (w 0x84c20d8cd50342 0xfc41968d1f00f2 0x2ea439987cf03a6 0x3044443866d1846)) (q (w 0x39d405280a1014e 0xfd410386d31116 0xcb6433827d111e 0x1ba21fac6a1110d) (w 0x1b544474579805a 0x223c19c8a528aff 0x1d6418786d5059e 0x1f402a807b065a)))) (q (q (q (w 0x162e02b807f00b2 0xb42bc859d09cd 0x1d6405080a3020e 0x1f402a807b065a) (w 0xbec02b807f00b2 0x139e2bf858b10be 0x1f9c43d81e910e5 0x139c06387591a16)) (q (w 0xcb436a888f005a 0x1ec03e807f00aa 0x222a273c05700b2 0x139e43384e70da6) (w 0x6f41968cbf0eb1 0x1f403f805509ce 0x15fc02b805900f6 0x21c4435432d90ce))) (q (q (w 0x28410981d303ba 0x1641968b91014a 0x1f402b807f00aa 0x139e433889300f6) (w 0xbec4358a2510bd 0x222c43384e705ee 0x223a273c89301b6 0x19545ed427d84fa)) (q (w 0x74c44288668b17 0x28410981dd10d6 0x1641968b91014a 0x1f402b807f00aa) (w 0x1aa4433458f80f6 0x74c051810501ba 0x28410981dd10d6 0x1641968b91014a)))))))) (q (q (q (q (q (q (q (w 0x1f402b807f00aa 0x163e2c7885f00f6 0x221c231c50308c5 0x223c38186551cea) (w 0x2a8452a83610daa 0x15402c832d1722 0x1ec03e805700fe 0xbdc435886709ce)) (q (w 0x222c2c782fb10be 0x178c5fa432d81b6 0x7d42eb89eb07e2 0x284053865510fe) (w 0x139e325832d10c6 0x224a2c7c7231499 0x139e325858f09ce 0x221c32589670a7d))) (q (q (w 0x139e196886309ce 0x132c19c85a90d85 0x1c0c1b089af0766 0x1b5444782bb09ce) (w 0xcb44318a191126 0xb4375458f8e66 0xecc0ce8339155a 0xaec381836113ce)) (q (w 0x223c2c785a98e66 0x1ccc50c86d51126 0xfd4273832d10c6 0x294053886709ce) (w 0x30442bf43f585e6 0x120c64e44e7910e 0x2fbc1c080110b2a 0x1c0a1c0c4cb0e66)))) (q (q (q (w 0x16542c7c4831556 0x347c26583811126 0x1ccc4f284ab06c2 0x217c0d184e70576) (w 0xfd443582f910ce 0xfd6179832d10c6 0x15fa273c0130a7d 0x219c1fa887b1812)) (q (w 0x15fe1f1841c87eb 0x1c1df81c30b69 0x12cc3c989f107ee 0x1da43b681d30eba) (w 0x20843f080e7136a 0x3744f18b9105a2 0x15402c832d10c6 0x1ec03e805700fe))) (q (q (w 0x103c08381050166 0x217c1fa80a10146 0xcb443184e70a7e 0xc4c60c40a190ce) (w 0x39e02080788167 0x1c64443858b1125 0x32843ac41078e52 0x21dc353817f06ca)) (q (w 0x21ec2c1852f0a62 0x218c05180a712e2 0x41c050886b065a 0x1ec03e807f00aa) (w 0x224a0bfc05700b2 0x1a8432586550e16 0x29c083817f110e 0x256c4494107814a))))) (q (q (q (q (w 0x2c657864b0cde 0x8a40de89950c2a 0x2844358867061a 0x2e19688630576) (w 0x179c00587331cbd 0x41c4478c11110e 0xcb443180a3014e 0x18540428e748017)) (q (w 0xc3411481bd132a 0xcb443182bb0bce 0x224a051c27d10ce 0x1a8432586551512) (w 0x2c43780a3110e 0x1652005c0a5014e 0x440ce877f09be 0x259c04282bb0cf6))) (q (q (w 0x28e2f384cd157e 0x218c005870710fd 0x42005c53f065a 0x28fc3754107898a) (w 0x1a8c311827c82ff 0x62a052c0a5014e 0x1041ba8197062a 0x348c03c8c6b1a62)) (q (w 0x19b400581ef03e6 0x177415d8b431752 0x201a020c32d10c6 0x26745b1889306c2) (w 0x21ac1fa804110de 0x221c00581d30142 0x275c1024041814a 0x2bb432580a1160e)))) (q (q (q (w 0x2c0e980411722 0x1ec03e807f00aa 0x1c7a053c05700b2 0xd24433833502ba) (w 0x218c0538a41161e 0x1e8c0528887065a 0x2e44576864b0142 0x15400581d30082)) (q (w 0x16403d807d00fe 0xd8469a40a780ae 0x21bc4ce8b631126 0x2e44576864b014e) (w 0x74c050886b0082 0x1f403f80550016 0xfd402b805900f6 0x1a9a020c0a5110e))) (q (q (w 0xafc4ce86cf09ae 0x28443583f510de 0x1d642ce800b03a6 0x1ec03e807f00aa) (w 0x2bb2053c05700b2 0x2ac1bb8b91151a 0x15400581d30e42 0x16403d807d00fe)) (q (w 0x104053889300ae 0x149a055c0a5110e 0x32e443b8c6b0282 0x218c2ee800b03de) (w 0x57651d852f065a 0x10ec2888e3110ed 0x19e43808987028a 0x28ec0ae864b0cee)))))) (q (q (q (q (q (w 0x29444380a7005a 0x297443f81ef03e6 0x15402087590156 0x16403d807d00fe) (w 0xcb443181d300ae 0x13f2052c27d0016 0xb8406e8867028e 0x28443580a506c2)) (q (w 0x21fc0f781f3014e 0x1043ac80ab14ba 0x1ec03e807f00aa 0x74c1fa805700b2) (w 0x2e005832d10c6 0x2c44586d310cd 0x1062a58b6a8017 0x363a02ac5e7195d))) (q (q (w 0x113403c40578da2 0x92c121813b0262 0x23fc3ee88f280b3 0x1f62818cde80f7) (w 0x2c3b784d70795 0xf0451d844280ff 0x5540a684ef0a3e 0x253c3be807f00c2)) (q (w 0x1f74131853909ae 0x2c2b785711972 0xdc01c89f080ff 0x2961848a0c8143) (w 0x215a053c6d31061 0x20fc29c80ab8daa 0x141c27a4145802a 0x215a0c5c40302bb)))) (q (q (q (w 0x5441f86d519ae 0x20fa0e1cd2f1096 0x20c40a280151562 0x7a40e18842828b) (w 0x2aa0e1c0a1108e 0x70c2ed884f15f6 0x7a44218015107e 0x28442381451076)) (q (w 0xe45e340ab9062 0x146c37540398066 0x213c50086230a9a 0x175c2e9864b0bb6) (w 0x215c70f8041196a 0xd143ec86d5065e 0x28442388390806 0x1b341b080391076))) (q (q (w 0x345c16f82e11062 0x2ac42d803505a2 0xcc01b8211040e 0x150c3a08778828b) (w 0xce468f86ed08be 0x41406680c7059e 0x215c32388290206 0xd43ec82ff0daa)) (q (w 0x96405088470102 0xdc10881bd0426 0x2c0a288350066 0x191c41840819062) (w 0xbdc17d88351052 0x214c05088470102 0xe441d4081814e 0x51605088470316))))) (q (q (q (q (w 0xc34167821b0761 0xd84063818d068a 0x40c08288391062 0x20d417c8d1705c2) (w 0xe441d84031ab2 0x211c01b8033006a 0x20b4055885b0142 0x214c0a288290102)) (q (w 0x1c4c0084033814e 0xde0d18be0806b 0xe629785431172 0xce437586ed1826) (w 0x20600983591186 0x4467b83290f61 0x185421282e51992 0x280445f86e9005a))) (q (q (w 0x28646188b90a86 0x22fc20881e91175 0x5446280a11cda 0x28600986d51186) (w 0x230c05087d3116d 0x31c06b80d30daa 0x2dc45b40a18026 0x4c3f680fd014f)) (q (w 0x85c72740ab8016 0x192c341895b0022 0x32fc45e860d1672 0x2314111886d037a) (w 0x230c16780ab002a 0x20418780a10daa 0x199a081c0131166 0x183445c864b164a)))) (q (q (q (w 0xb41ee84ab0cca 0x16cc4bf85b5117e 0x40c45d859b0822 0x9b40558015118a) (w 0x230c0de886d0446 0x28436a82cf1906 0x20445987ed061e 0x29a040c00b0026)) (q (w 0x33aa050c00b0fda 0x18c40b688b5067a 0x98c30a802d10a2 0x22fc3f686ed0dd2) (w 0x2c00a88c50822 0x199445f80390066 0x28400a88c50822 0x4c07e88bb0b36))) (q (q (w 0x150c0f488b88073 0x22fc62e802c8143 0x4c0508a010dd2 0x230a01cc0810072) (w 0xe600980390daa 0xa42040c1a30b25 0x9c414840a1879a 0x1c8c50b40a78776)) (q (w 0x131c68f80a08157 0x1c8c0558cdf0b26 0x68c009830f002a 0x23a2055c50b0daa) (w 0x285c29781039402 0x1b5447681a30b26 0x51601c82f70a16 0x2ef20e1c9591779))))))) (q (q (q (q (q (q (w 0x1ccc36a80ab03d2 0x2ae01c82f7028a 0x51626385510b21 0x70e28586d50385) (w 0x2ac19c85e90dd9 0xe417b835911da 0x13c41ff83d4840b 0x25ac13d8155104a)) (q (w 0x12e43dc87bb0eae 0x28e43768cd904c6 0x5401588ef0ada 0x1b6434c80b711c2) (w 0x123425487f5081e 0xcc005857d0b06 0x2ac7158a008423 0x844474803905ee))) (q (q (w 0x2ac47180fd1c56 0x66c0c6803905ee 0x84e36a88ec8423 0x84601c82f70422) (w 0x1fd407e80b70425 0x84e005803905ee 0x1b5447685e91401 0x263c412421791d2)) (q (w 0x86e64b8af705ca 0x47430680ef1559 0x2d7410d82cd10da 0x323c3c4421b8c2a) (w 0x31744728e8f012e 0x1a643fa840f16ba 0x25e005803304c6 0x238c476821b1471)))) (q (q (q (w 0x238410b86d505ee 0xc3c10282110426 0xe417b80ab0026 0x18b404b40398a0e) (w 0x23bc51c86ed0646 0x3f405b88e1002a 0x85c00588e30fea 0x23b400988b30bd2)) (q (w 0x540e140978daa 0x142c0d1852f16c2 0x14e447040ab812e 0x2ae36a88ed0156) (w 0x1b544768b610205 0x2ac04b850b0346 0x13342c48290840b 0x8446b581028423))) (q (q (w 0x68c0098205079a 0xc3c05586ed0672 0x25c28586d511da 0x25c73681c28157) (w 0xec204bc0ab002a 0x2ae1b086ff1746 0xc94195814d025d 0x25246668942825f)) (q (w 0x1bc44e5414d923e 0x388a0e1c0330516 0x992102c6cf0dda 0xd145a54211851a) (w 0x1bcc12b80208427 0x7dc51c8cd9138e 0x76c2b682bf06ca 0x5c46fa83c71732))))) (q (q (q (q (w 0x4413d800b0066 0x63407e840307fe 0x1b540cd8015012e 0x8410980108043) (w 0x1b6439a815d07fe 0x66c00a86d5061e 0xcbc12281408043 0xffc0088373082e)) (q (w 0x5740edc34507f6 0x385c21a42138336 0x10d208cc5070232 0x44418581c5079e) (w 0x46416781c909f2 0xc3c68f856300f2 0x13e208cc19f0a0e 0x46426484370222))) (q (q (w 0x46601582130a0e 0x74239847f1b39 0x141c26484f70222 0x7636c8213033e) (w 0x1b04325895b10a9 0x24c0e2811f0846 0x1e41678c4b0392 0x4c187801d1a3e)) (q (w 0x67c00a8507012e 0xfc436c802b0426 0x4415983fb0806 0x13da00ec19b07fe) (w 0x8408c801d0212 0x7636a86d90a0e 0x2b8c19582550bf1 0x2f405d878d0d9e)))) (q (q (q (w 0x320424c8b710112 0x2a9c1b28b7918c6 0x2c01982bf12b6 0x23dc54a88b48043) (w 0x12640018b708177 0x2a9c1b280211902 0x215405d82bf12b6 0x149205ec00b0066)) (q (w 0xfc4217847308fe 0x5428380fd017a 0x46626486d90056 0x10bc08fc3f10179) (w 0xe400981188427 0x383a08cc6f9012e 0xb740ed842f08fe 0xac2648119068a))) (q (q (w 0xae03b85070db2 0x13ec6d3830b0f99 0x71408e411980ea 0x100c05e411d81a6) (w 0xa441a2811907e2 0x3f403b802b0e6a 0x25c01c8013061e 0x1b5436c80150a0e)) (q (w 0xb740ed401d803a 0x3f41f88403017a 0x5404b80390026 0x46669380788057) (w 0x347c283802b09e9 0x1ac439a401d803a 0xec41dd8dbb06fe 0x4403c82ad0392)))))) (q (q (q (q (q (w 0x48409180ef01ae 0xfec1ff8427023a 0x141c18786d902ba 0x80c15041db8daa) (w 0x2f4008823f0476 0x1aac2ed83f107fe 0x4c07e83a102ba 0xae401c819b012e)) (q (w 0x85e1ff815c8407 0x440ae8373023d 0xae410183b3042e 0x4c18780fd0bb6) (w 0x47e0cd80970072 0x47c101ca8f02b9 0xd208fc0130db2 0x47c27a820307fe))) (q (q (w 0x76c0cf819b00f2 0x47e28380130db2 0xec41568c6d0e29 0xfb426984390222) (w 0xffc008871306fe 0x13d44c780a909ee 0x2a62838013061e 0x1cd204fc09f0399)) (q (w 0xdcc1da83b10566 0x2f427b80ef0022 0x44636c830f01fa 0x4240e281c9059d) (w 0x4440cf807909ee 0xfc420183fb07fe 0x25c01c8013061e 0x47c05486d50a0e)))) (q (q (q (w 0x1e3c6be40a982ba 0x1c8428280348213 0x2ec3438dd88223 0x2a0205dc37f0e2a) (w 0x1b2461d8c3d0c96 0xfc41bf80bb0e2a 0x5c0088335017a 0x263c670895907e2)) (q (w 0xe400980fd09ea 0x1d400e8507012e 0x30ea05dc1b70152 0x73208fc6c914ae) (w 0x2a403b80130176 0x1c4c20b80bc8177 0x3f407787c30022 0x372a0dbc4f707e2))) (q (q (w 0x2994123861308ee 0x24c3af82bf023e 0x5c008841716b2 0x3bc090411f80ea) (w 0x1d40db811f0336 0x42c27b411f87e2 0xffc069811f0217 0xb3c0ae840307f6)) (q (w 0x4c18780a90176 0x1b5428380970072 0x328c48e40a9803a 0x2ee133875f0dda) (w 0x247449982bf1945 0x1be413386ed00f6 0x19fc5e98812823f 0x316c0108b4d0f8a))))) (q (q (q (q (w 0x247426b8205064e 0xafc19c82670dda 0x1ec15f80bb0806 0xd5419c80fd023e) (w 0x74054834506ae 0x7604b80390daa 0x3f423f85ed0425 0x268436c85070026)) (q (w 0x25c00e81a3098e 0x141c26385910072 0x20203dc01d0346 0x141c009830f0142) (w 0x2de2040c6d50346 0x5345cc80bd162e 0x1ec68f80810e46 0x25c01c801301fa))) (q (q (w 0xe600e86d50a0e 0xd8408c8da5065d 0xc3c709870517ba 0x1bfc541407b868a) (w 0x3a3c03f40978156 0x204445f8919125e 0x1c0c0fb82c90066 0x329c254807b012e)) (q (w 0xc640d18013029a 0xe41a280810e46 0x7436a830f1cda 0x1ec263859080f7) (w 0x1ee00e81a30a0e 0x443258dcd0981 0xec41b083750e06 0x289c0848b13057a)))) (q (q (q (w 0x14bc1e685ed029a 0xd14040872300f6 0x141c00986d90072 0x7473686d50346) (w 0xac57e4039861e 0x141c01c81451a3e 0x760c5801d0346 0xae37486230439)) (q (w 0x24d201cc5e31429 0x377c47e407b9816 0x388c1f385b480ff 0x2600486e88103) (w 0x32fc04040978102 0x22ec20888be8103 0x2a600589528143 0x25aa055c00b0e95))) (q (q (w 0x2c3a740bb8016 0x1960058064817b 0x222084c00b0e81 0x1d42044c0330016) (w 0x1d0a08cc0330016 0x1d5a08fc0330016 0x1d6a0a2c00b0066 0x253a0a6c0330016)) (q (w 0x1cda0aec0330016 0xcc39f41b78066 0x76e019873a839b 0x80e019800b16e1) (w 0x2d7a102c03316cd 0xcc5ba42138066 0x2c3ba42178016 0xcc259421b8066))))))))) (q (q (q (q (q (q (q (q (w 0x88e0198b9a843b 0x4aa11dc03317a9 0x1fca095c0330016 0x2c2ef423f8066) (w 0xcc26e42478066 0x2c019857284cb 0xcc0058d0084db 0xa360058cfe84fb)) (q (w 0x14f2148c00b1a05 0x198a150c00b0066 0x313a156c0330016 0xcc68442bd8066) (w 0xcc5fc42c98016 0xcc3bd42dd8016 0xaa601982a885bf 0x153a172c00b18f1))) (q (q (w 0xcc3b343098016 0xcc2c343298016 0xcd6005874c865b 0x34da1aac00b0cad) (w 0x2c62243578016 0x2c19b43598066 0x2c13943378066 0x2c30242738066)) (q (w 0xcc5a0437f8066 0xa6e005829a877f 0x1eaa031c00b00c5 0x33aa1e5c0330016) (w 0x16a1e6c00b0066 0x332a02dc0330016 0x8321e7c0330016 0x2da106c0330016)))) (q (q (q (w 0xcc11b40b78016 0x2c5b742378016 0x2e005850087ab 0x2aa019c03316a9) (w 0x9841ab43ed828a 0xfd61f189970b62 0x1e2211c1cd0299 0x2d9446b44258482)) (q (w 0x10be5768934884f 0x277a20bcc51082d 0x10d604d830514c2 0xe3a21bc1d310e1) (w 0x1df40ae438d871a 0xc461888d28871f 0x32a221cc38f0885 0x25842bb444d81ee))) (q (q (w 0x123617a897488bf 0x12660a6878503c9 0x1a52259c0c9048d 0x5321e8c3d1080a) (w 0x57225cc0470e8e 0x1b4c46644c18cb2 0x132c1448010898f 0x2802144cd85098a)) (q (w 0x134e48e84c984ce 0x168a26ec0530b79 0x101457844e78c2e 0x1406311892489f3) (w 0x25ea137c26f0769 0x18a453f4505852a 0x1efa288c92904ce 0x5146b7451b80ca))))) (q (q (q (q (w 0x14444a0453d9336 0x14fe1338ab08a23 0x85a09dc13b0661 0x1942e4454f867a) (w 0x15de19687b88ae7 0x4b605a814b0259 0x13ba0a5cd5f09f9 0x15e2011c0270046)) (q (w 0x118c00844ef8a72 0x26740ea802088c7 0x15f6549855c83ab 0x132c2628a61135d) (w 0xc4c59f458785fe 0x10f429b85188b13 0x14de0448794887b 0xd9415f8c7b0419))) (q (q (w 0x162e45088f305f2 0xdc41da87331689 0x168e0d18303068a 0x19f22d7c2fb1765) (w 0x26e40c181a113c2 0x132c39986b31a3e 0x135c4d245c9898a 0x81423482908b97)) (q (w 0x1bc42bd86e90dda 0x27c40248498840b 0x1a2c21845cd8b36 0x1c8c38544318d12) (w 0x60c33c44318862 0xaec1d989b9195e 0x70e3fe81c28307 0x16a2e9c2490021)))) (q (q (q (w 0x1b022eac7fd0646 0x128c64945d98cda 0x128e308860d145e 0x22822efcd33049d) (w 0x91c16780c9061e 0x16842cf88cd06ae 0xce412f8de1018e 0x1bac1f187e71466)) (q (w 0x13840de880107be 0x32427643df8c46 0xafc36785ad057a 0x33e402080ab05ca) (w 0xb44400801d1142 0xf7c481862309c2 0x233412f84c71236 0x16b401986ce8083))) (q (q (w 0x169c0e645ad87ba 0x4f6390813c8b4f 0x179638b897d0719 0x244a24cc1a90931) (w 0x55417245ed9472 0x17de564801c8beb 0x188c2ce84e10d9d 0x23416082da8bf3)) (q (w 0x180e15d8bf2811b 0x18162cd86650799 0x13c40638a5b09c9 0x20bc1e644e589d2) (w 0x1a433287fd0a7a 0x2cd440b8915123e 0x4c45082f911c2 0x13942d583e31206)))))) (q (q (q (q (q (w 0xbcc40086ed0672 0x245c3728267119a 0x244c263891b1a16 0x188c48c862d0c5e) (w 0x184637282670dd2 0x246c17c80131141 0x31741d44617898e 0x1bcc055832d034e)) (q (w 0x2464450880111e6 0x18b4016862f09a6 0x240c37485ab07ba 0x244c64a84e507c6) (w 0x238417986e504ce 0x246c45b82fb05ee 0x32244668611098e 0xbec17b88a111c2))) (q (q (w 0x131c48d8611116e 0x168c47041a785e6 0x22dc17d82f71142 0x2462269c4c71236) (w 0x368448a83e30b8e 0x68c1a2809d1206 0x23340d384d30026 0x188c1ef8bb489cb)) (q (w 0xd146d0891907bf 0x238430b89030346 0x23340d384d309ca 0x153412f82e489cb) (w 0x188c50089d10dd6 0x28422d5c59b1cca 0x24542d589190e66 0x23841a28371013a)))) (q (q (q (w 0x200427288a105f2 0xc6417984c71236 0x134e46681a709a6 0x13964508389034d) (w 0x2d4c5da80391205 0xc9c573835706f6 0xa9400584e1122a 0x188c500854b0a9a)) (q (w 0xa9645b88010d32 0x24522d4c64b0b51 0x177430a844b0016 0x259c36286c31206) (w 0x233417988010b52 0x69c39984d311e6 0x2e48f88b70576 0x246439985871432))) (q (q (w 0x246c27282fb054a 0x23cc0d388cd098e 0x5141aa42a589a6 0xf7c4814355978a) (w 0x2284466801d07bf 0x246c15288e105f2 0xe0400544d3898e 0xaec6d08d1f0996)) (q (w 0x68c269891913ca 0xbe417b88a1116e 0x131c48d82a511c2 0x2e0d388cd05e6) (w 0x99a0d3c6e114a9 0x69c02986e50b7a 0xa960d3890314e6 0x2ca41f885c31229))))) (q (q (q (q (w 0x3c40e98adf09fa 0xa9615286c9110a 0x7345ad81a90b5d 0xfa412b814d0552) (w 0x274c38188f306aa 0x2c400836106e2 0x246c26d84d90d9a 0xb3a154c045098e)) (q (w 0x6f406384e314ee 0x74c06e8ab51a56 0xe0617f82e9137a 0x2c1548e510e09) (w 0x247a154c361008a 0x246c1c082a906fa 0xafc63142a9898e 0x23cc263891b0b16))) (q (q (w 0xb740e989f28703 0xd841b4870105d2 0x421f4c9b30caa 0x32b46c28449051e) (w 0x134e03a8aad0c6a 0x2f4c2698a5d122d 0x26bc0e980f900ee 0xbfc17489bd0ff2)) (q (w 0x134e2c381e9122a 0x138e27f8ce114c1 0x24644d9836707d1 0x138c3fc84d311e6) (w 0x15d417f81e9122a 0x228417c838086cf 0x131c48d88e1003a 0x100c6db895c87d3)))) (q (q (q (w 0xfa4263891b003a 0x246414b857509fe 0xfa636a891c852f 0xb941ee82c50659) (w 0x97c3f180ab0bf2 0x167465f8a3b02b2 0x134e4008b1d12e6 0x274431180410dd5)) (q (w 0x1f5c22e88e1122a 0x1061f484d3122e 0xfa40208411123d 0xd542438c2889a7) (w 0xd841b48e03137a 0x832271c2ff1002 0x24542718bc50aea 0x10448f83e909a6))) (q (q (w 0x52e69e814a89cb 0x22dc45080451ca1 0x240c0a58ae71542 0x1c1432584e506ce) (w 0x134c48a84e30e06 0xfa4020891f0016 0x138c3fc88f289c7 0x1a6414b83de89c7)) (q (w 0x10448f83e909c6 0x96c23382e4852f 0x28d46fe869d02b2 0x245c13c8619163a) (w 0xd5213cc6991002 0xd9415f89d31902 0x10448f800b1002 0xf7e27188e107d2))))))) (q (q (q (q (q (q (w 0x5d2233cccf0419 0xd8423344e581c2 0x247c27188e1052e 0x5d2233c5750082) (w 0x1c14008846702f6 0xa5c1b0837306ea 0x23841ef88f304f2 0x247c269891509c6)) (q (w 0x1061f4800b0082 0x368414481a1136d 0x24540ee88b70576 0x1c0c325873309ca) (w 0x2de4479834505c2 0x228404d817b0016 0xdb438284c51c72 0x5d61f480411232))) (q (q (w 0x240c13cc02d1465 0x245c65089151782 0x390a14bc7030c96 0x5d400883730492) (w 0x1b2c47981d3052e 0x2c6408b7905c2 0x5ec381864b02da 0x10448c836d0e0a)) (q (w 0xffc253417587d2 0x1e400889170892 0x24540d0819d16fe 0x133427f8bc10b2e) (w 0x22dc15982b90e66 0xa5e02089190576 0x1ba4170c62d0175 0x6540e0852f0eee)))) (q (q (q (w 0x34ac0c6814f0b2a 0x76410682d9020a 0x22845ad80450b5e 0x1ccc2ba88011c72) (w 0x246c1f4800b02ea 0xaec45b82a3098e 0x10448c82971206 0xe040988976829f)) (q (w 0x347c03c819d18a6 0x15d426284cb0022 0xae41f4800b0e66 0xaec14b80530566) (w 0x53e0a780411232 0x1bac26586151b09 0x2d6a0cac3391a3e 0x240c45b81d984b6))) (q (q (w 0x11ac2ed85dd05ca 0x20044ca85b9122a 0xa5e0ac84c71236 0xa5c12f854b05c9) (w 0x245a14bc1591002 0x1baa16cc91516fe 0x361430a86e9052e 0xc6445087330d8a)) (q (w 0x15d40ca84ab0702 0xfa400580411232 0xb9412f81d8852f 0x1ba4375846b02b2) (w 0x41406e84fa83b3 0xa24448818d0b1a 0x106c1f881d90c2a 0x172445b8045175e))))) (q (q (q (q (w 0x12a4266890300a2 0x22841c08319052e 0x20040a781950956 0x2c263891b0aea) (w 0x10448c873307d2 0x11439e82dc820b 0x2ab433c82d8829f 0x7640ce899e83b3)) (q (w 0x15d40a78903099a 0xdac38081750e66 0x2464082864b0e06 0xc342d4414f8082) (w 0x228418783b482eb 0x22dc0ec814f033a 0x1c0c1b0873302ea 0xd141f480411232))) (q (q (w 0x414325895b11e6 0xaec18683b2820b 0x28cc13085b4829f 0x1ee43dd82bd0176) (w 0x378403680c903b3 0xf8c154844b09da 0xa9445088b71002 0xa5c1b38902852f)) (q (w 0x41447080410aea 0x26dc48b429787d2 0x24541b081a11942 0x6542ee814f1b42) (w 0xaec0ba8d850d8a 0x4144708587052e 0x10448c873307d2 0x414209891e820b)))) (q (q (q (w 0x9e402089190e66 0x28c48183e90b36 0x24643998105123e 0x10c448a40a38082) (w 0x28e082891f0146 0x9e201ac4c50069 0x1b142ed89030b3a 0x245c33a873307d2)) (q (w 0x247c5a8803508ba 0x5d60208919020a 0xe742ca852f0011 0x2d4401a81750e22) (w 0x247c1f4845d0cea 0x10448c8733020a 0xddc5b188f2806b 0x35fc48b417586c2))) (q (q (w 0x5d43888a910c96 0x22dc01a891503ba 0x247c50c88e10146 0x1ccc1f4800b020a) (w 0x2fa201ac0411232 0x684407404186e6 0x28e39586fb0b2a 0x124a01ac0351199)) (q (w 0x258456e83b30342 0x11f423841058e56 0x11244b680e682eb 0x92412180590022) (w 0x1bec1e4896e80b3 0x2a2073c7330afa 0x6565bc8c7b01be 0x9e63998b3108bd)))))) (q (q (q (q (q (w 0x13f213fce8304fd 0xdfc164429781f2 0x2a9c2b6856b18c6 0x2c01a89131002) (w 0xf32005c2bf06ca 0x188c2f642a997ca 0x2c8c37983cc857b 0xaa216cc8f317ca)) (q (w 0x15b42b583678de6 0xd448988010e0a 0xe06205852086ff 0x245436a837f1239) (w 0x23cc5308d510702 0x26041b082ff01fe 0xdfe4708871123e 0x328448a840b1abd))) (q (q (w 0x1c0c325837f122e 0x2604530836105da 0x238417f8871123e 0x2474676857886ff) (w 0xe062f986d5006a 0x7f4698803d1cb9 0xbfc205840903f6 0x1c846138110807b)) (q (w 0x20043fc82d88223 0x245401a891310fa 0x1f0216cc6d5123a 0x247c4fb80f90d0a) (w 0xb661c0891705b2 0xf7e48e80350991 0xdfc286803d09e9 0x131c59a82a518ba)))) (q (q (q (w 0x24741c08917006a 0xf616c82d10daa 0x1b5401e83df1231 0xa9636a83de807b) (w 0x4040ff81470bad 0x7c306860b0496 0x1ba216ccc5d0cda 0xd416c861504ce)) (q (w 0x2c47982a51232 0x1b5448e891f0b76 0xe0448b803d11c2 0x245c152891915aa) (w 0xf8c267400b8702 0x20041b342a589e2 0x1b5448e80351226 0x2baa16cc00b122a))) (q (q (w 0x92402c88790262 0x10457f8c7312ba 0xd9e1a28381122e 0x524224845304fd) (w 0x1bb430a82910c16 0x20041338c7f1472 0x23cc48e80351226 0x23cc1b38381122e)) (q (w 0x2c48a887d05b2 0x238401a8913164a 0x44448f86d5007a 0x6145e584fc84ff) (w 0x19c4556804112ba 0xb64479827f0c96 0x44448f8b2510fa 0xe0448b80351226))))) (q (q (q (q (w 0x2c48a803d11c2 0x246401a82bc8017 0x2e36a891d0016 0x1840aa81510549) (w 0x98c3cc87b9067e 0xf61b58874806b 0xfda0a8c28700b5 0x5562e085c50b4a)) (q (w 0x23320c2c28d0d9d 0x2984572400b8016 0x301a0fac1f5107a 0x9fe38c8bcd13d2) (w 0x1602148c621025d 0x2c22109c21307aa 0x98c2db42bd86ee 0x33c3b2810904be))) (q (q (w 0x13a427886c909b6 0xcfe1ff801085b3 0xd9e55086e10719 0xafc01080030405) (w 0x1c300400393a6 0x2f2101c1e5035e 0x83c4a3436b997a 0xdfe0c081a4841f)) (q (w 0xe0624184750c1d 0xcca1c6c49f0b21 0x2aa199c50515c2 0x5400543d5865a) (w 0x9be13783b887bf 0x13a427580cd06b1 0x104e08f87d087d3 0x306a218c0d10189)))) (q (q (q (w 0x99e00a800b04ce 0x24ec4a083e712e5 0x119e00a87f88893 0x1f5c3748533119d) (w 0x4f46c480150016 0x5623388d908ce 0x23b209ec1c509f9 0x1b5a233c9331496)) (q (w 0x19aa06ac0db01aa 0x78453c89f1092e 0x110e221851e88d7 0x17ba238c0f90f3d) (w 0x36c2f8448381b6 0x125e06d85ea8927 0x22aa24fc0db1261 0x36c46b44ab81b6))) (q (q (w 0x132606d850c898f 0x2512267c0db1219 0x36c39a44d381b6 0x139606d893e89c7) (w 0xc5a27dc0db11d5 0x36c49c431781b6 0x147e06d89268a1b 0x21022bec0db1181)) (q (w 0x36c6c8458181b6 0x30e06d80c28b17 0x1fa2c6c0db16d1 0x36c213407f81b6) (w 0xbfc18280b881b7 0x71421842e985d2 0x3662a180d8838b 0x10321edc3db1281)))))))) (q (q (q (q (q (q (w 0x109e27e849d0842 0x2a218c52d0015 0x149400545298a52 0x14b67278aae8a4b) (w 0x9d20ccc1110331 0x92c02c427592de 0x169627f8ce080b3 0x28621ccc30d0731)) (q (w 0x11cc55c45a98e42 0x100633b840088e7 0x5922d5c72b12e1 0xc040f6416589be) (w 0x137e17f8e5c83db 0xd5a1bcc3790e35 0x9c1ac4025804a 0x3a62f180e886af))) (q (q (w 0xea218dc72b0635 0x135c21e43038606 0x3ce0b480f286b3 0x14fa0b4c33b0a9d) (w 0x32ec19443a98a1e 0x10f63728c208653 0x1442002c5390009 0xc340c145118a1e)) (q (w 0x75e00381d68307 0x163a02ec05d00c5 0x10243e4406388f6 0x113c005453f8036) (w 0x115e22b800a889f 0x2a223c4470015 0x1544005445588aa 0x15462a9800a8a9f)))) (q (q (q (w 0x2a2a9c5550015 0x4fc00545558aae 0x4e609c800a827f 0x2a099c1330015) (w 0x156400545238a46 0x1146228800a8aaf 0x2a09bc1370015 0x374400541418282)) (q (w 0x2e293800a8ab3 0x6222cc50f08b1 0x143c00b40198a1e 0x143e2878560802f) (w 0xf42214c4d70851 0x17740c143d18812 0x2062f980808307 0xaaa02ec05f00b9))) (q (q (w 0x169400842ab8a3a 0x149e0fd87628a3b 0x264a2b0c2351861 0x33941ef858f97ae) (w 0xddc1d38cfd0e32 0x311c3ed8992874f 0x163e2c7871907be 0x163a1d3c3df074e)) (q (w 0xe9e1ef83a706fa 0x1c645528c7719f9 0x2bec46c43a7874e 0x36a1d3c3df074e) (w 0x23522c7c6dd13ca 0x4442b088cf074e 0x76c0ef811e874f 0x77e1fb87a70f5a))))) (q (q (q (q (w 0x13922b0c67f0f81 0x36222d7c50d0c32 0x36222dbc5610e42 0x15842db837d138a) (w 0x158436a83a68ac3 0x16de06483568ac3 0x206a2dec07f0d9d 0x15c4ea45c58a8a)) (q (w 0xb7e53c82de8b8f 0x133a2f5c7290789 0x19dc4f645ed94e6 0xd2c2f58d250df6) (w 0x4fc19845ef8e52 0x17e65bf84fa8be3 0x10140d2811309f9 0x440a083b3076e))) (q (q (w 0x1e46f88e0d0572 0x155c2aa87df027e 0xd2c70a8c750662 0x34a089c7290daa) (w 0x1e200bc019002e 0x2c3424546018aaa 0xcbc07f8b4b0766 0x10ec29240ff86e2)) (q (w 0x8162b382048917 0x345a308c5570c01 0x11d40f5461783c2 0x2a0f5c4310016) (w 0x132c71c4619824a 0x15c269461b9a3e 0x134e262859480af 0x1b0a310c13f0015)))) (q (q (q (w 0x1e2314c2b30532 0xf4a315c54f0aa6 0x1cc28746318812 0xbc4196407380ee) (w 0xcb60a0800a85e3 0x19367018c2905d5 0x14a20e6c1cd0f79 0x25842c446578272)) (q (w 0xaec5e4863d12de 0x15742cc463d8e52 0x270c04845998e56 0x179c15d809b0986) (w 0x12542b681de8123 0x1b3c54384d909b6 0x9e20efc6550b7e 0x19561ae896f189a))) (q (q (w 0x70a32fc44f0a49 0xaaa331c5670a66 0x1a846f688690a6e 0x14de2b6856b0dfe) (w 0x189c312865b0425 0xec415186a30d42 0x281c0c6815302de 0xd8425a853714fe)) (q (w 0x5be281826a82a7 0x134424d838d0c1d 0x115429242138b22 0x126e09c800a871b) (w 0x111c292453780f2 0x199e22a860a8c1f 0xcd21aec35d0b11 0x3d434f8ccf04b6)))))) (q (q (q (q (w 0xa8c0b9466f8dd6 0x15d446c84e30d46 0x9dc6614173896a 0x3bc4b44277856a) (w 0x5cc28188ce8ceb 0xcd412d86ea8cf7 0x196c50085490a8e 0x151e25a8a5f0d46)) (q (w 0x1e442d080310b71 0xcd41558a5907c2 0x19ec2c8403184b6 0x12a429788cf0346) (w 0x1fc42a382f30557 0x235446c86e9040e 0x185406d83a711b6 0x1bac0ac80310d46))) (q (q (w 0x1fc430a82070dd2 0xe9c46d865b11b2 0xc646588d501b6 0xf8638183610d71) (w 0xc4500854d0cdd 0x235430a820711b2 0x1fc406d83a711b6 0x11f403c4031918e)) (q (w 0x1574395859919a6 0x41611a81048a93 0x1cac13b85030a91 0x152601880db0346) (w 0xf3c3a280470afd 0x54c25a8b250e0a 0x185452f8ad100ce 0x233c46a88cb0062)))) (w 0x3f41d388db0a92 0x36c10388c70fe2 0x3185e6 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,10201006085),(1,314470319957642904091991719960),(2,99740992281656927681945619),(4,128658363621468),(5,14765211738),(6,69825095778335),(7,68725584134173),(8,13825851550),(9,110513066680473),(10,1148556459149582519),(11,54709723211336026663592027),(12,878288799226093659),(14,905323592807555193),(15,1062978720179380399),(16,4685738737890257813528),(17,6174687237),(18,2804103279580172009500),(20,3800358079344857653273),(21,76775644820453927817166940),(22,15704498285),(23,8892407134146174615712),(24,72544293834388681922912313),(25,1787965339641208836),(26,117269937064237232757907514),(27,1085491220020011161),(28,1058472919515340958),(29,1139539364021264495),(30,69825901027375),(31,594282856382804848253833912473),(32,13825990843),(35,145138219417609),(36,56631426072623),(37,145140367032329),(39,11275534473),(40,13423018121),(41,13423149193),(42,9445818464107209760937),(43,1015928),(44,1058457525413044379),(45,2877975834164675854366),(46,508967237944975399),(49,77380144781388024588001342),(50,1842014031989407748),(51,139104127639741),(52,8523669551),(53,69826572542026),(54,831929559864841930209755471897),(55,970578844264804520998457384985),(56,873802793664045225),(57,138553297576027),(60,13691617436),(61,9371981919625543467102),(62,140202833739929),(63,102266796179507),(64,138551887749156),(65,1085482422651699358),(66,1085497267669508265),(68,222656339492894),(69,62129789821008),(70,486422848375021603),(71,140203236188329),(72,596758433196767925730442199193),(73,1523770),(74,131957099831388),(75,9298212982469434245156),(78,127006143865001),(79,918842637423018149),(80,8855473075662380572712),(81,9335110970919288963260),(82,100616656674969),(83,77380107959948125895196832),(84,255039224581488759049782706180),(85,1747438439814627332),(86,89620667891861),(87,855785096552456355),(88,13020446739),(89,9445746380121671278745),(91,68725583839236),(92,1144037462735388731),(93,1769956437951479812),(94,1783467236833591300),(95,106663500767381),(96,10403119253),(97,13422755909),(98,873787398487720084),(101,55617229322867031479206024),(103,1243008891927830546),(104,873787398689071253),(105,873797844385079445),(106,1135013769598181525),(108,68727060832329),(109,100067639099449),(113,596759038729728511354462388382),(114,1252017190694215698),(115,9335137999664214311100),(116,8892371088305114390681),(117,8892375605648502759575),(118,8523323608043005337753),(121,121508787085469),(122,8389533773),(123,106664910143639),(125,819744752983539863),(127,9445786911418738999479),(128,72846562344937012799799465),(129,1080963974516408374),(130,9335065923375727018153),(131,1085491219281592478),(132,1805985234970443780),(133,118757524676745),(134,855784545655660693),(136,2089201),(137,76473450484241493418008666),(140,220457316237342),(142,65289152424652422851592345),(143,224855362748446),(147,123708883976353),(148,9298240005711567224874),(149,232760233178463117417726099460),(150,1270046982769172501),(151,85232590976020240381853719),(153,87421711769690),(154,1085496718316355740),(155,873787398689087578),(156,102814874558554),(157,7158192487895150117023),(158,108864671596697),(159,102815008776282),(160,873801142919979098),(161,9445872499602868265129),(162,213860246470686),(163,8523292081196144902306),(165,130857387417783),(166,217708537167902),(167,9445818437715709305001),(168,2877975834164675797022),(169,31240590178783520632485323019139612676),(170,12027772588647722319910),(173,1058448727709327517),(174,215509513912350),(175,106665380077737),(177,6107537481),(178,1153051811567354040),(180,314474551788383930695167729668),(183,127008694100121),(184,1144052859925168254),(185,42208100627658035271876018370314510409),(186,130857656000717),(188,283757564930498568),(191,77377746429895980700516460),(193,77380144848956313455468713),(194,255045269653308696012603506692),(197,15503794329),(199,1071984270166769847),(201,8389533793),(202,172880557788473845234996022732917355782148),(204,1085496718316085374),(210,1008894837821505688),(211,110513200996505),(217,1139543211976884351),(218,1135035760232996921),(219,1751936541212688388),(225,4686035998008270356504),(226,873787398689079449),(230,1517749360589422596),(231,98967590576290),(232,15905824865),(234,4685738737890257870872),(235,1468230108203786275),(236,101854804536431869893427204),(237,1769950939722170372),(239,314470925933361388377359138820),(242,10846928735012546469922),(243,1324112719359836199),(244,15503990985),(245,8634121188616233500762),(246,8560113508450185797768),(250,129208119910569),(251,9372081028507380973679),(252,1044962118888358051),(255,819750800968704162),(256,1035923583082487970),(257,449221575695813872622077860534568731607079),(258,4686035998008136130564),(260,9298240000213807407177),(261,3984857048028191006761),(262,4685905389768638054430),(263,17046683768),(264,131953275003048),(265,39881627104113766640356597568703381664),(266,9298240005718479437935),(267,314460346836157933512206548996),(268,58829375463459),(269,1765480878152605755),(270,216060678782980),(271,9408897950511454011578),(272,131407411994782),(273,213860581916676),(274,15905644617),(282,1564852),(283,153825576596613297182540045960594323554308),(285,216059605172228),(287,1765463286167887918),(291,2804202359321729925138),(299,562984042241605677),(302,16980377696),(306,1787979085415464964),(307,1148556458477731866),(308,104466155413658),(309,15503917251),(310,69825901371483),(311,77380107748276743714439328),(313,255037713608641146354984435716),(314,1085497817156591772),(315,9445800442557646577817),(316,9335137998564702781600),(318,2576143350272859847990536810676254),(319,17114833127),(320,76473450412164107768037529),(324,633898146676459634461542580398),(325,8523595823),(326,31132902365903947156406276),(328,400218920854903678837517294263458528026647),(329,127558852419759),(331,13289054367),(333,1747458785141817348),(336,4686036006804161781764),(338,101553901355201108105232404),(339,1369121227842879528),(340,314474552710730139378796167172),(341,2832537684719817727565415121490611966795456585),(342,1751970081485447198),(344,72846340749790159054356616),(347,72846340749793457857699976),(350,140203505017019),(356,38387527320874626991898654),(363,441397847687356455),(364,27808098062513986515173380),(366,3542202753600092225566),(367,33249260442510495066685477),(368,14499703851815465615364),(370,2804179850669911670788),(372,9371954900226870132795),(375,104465886920857),(376,14352008287193919873028),(385,8486326532155280474265),(388,307038147393944822736010575876),(389,102265051635863),(392,6936791018366443921556),(394,106663500832919),(395,833265998702641304),(397,9335137992517120098464),(401,69825498677327),(403,5503410211),(404,38388006895674952721588228),(406,990898583200088154),(409,56826413423918640950165658),(410,22971398560786952654913540),(411,22972025817643301749407765),(415,110514274680990),(417,1135033558256656420),(423,102816619602077),(425,118761081651353),(426,38388006967732546490843140),(427,310772565826306066),(428,58830181064781),(429,9445746396615687798937),(430,9445872473213381091481),(431,77380550681814691420242096),(435,1148528418180472985),(437,22971214012270425875300356),(439,8389410861),(444,12282355881),(447,1008894837687255191),(448,1071985918763180202),(449,842274297670394025),(451,56630956286002),(452,15100993689),(453,9445809449759787311264),(454,129207381909594),(455,181974409265182),(457,508960090381574223),(459,9371765736944067092537),(460,918833841128571028),(466,900818889104695366),(467,2089140),(468,138553498230857),(478,131956429242426),(479,2292152473993411290722491982618628),(481,4631060530),(482,9445818464107210006697),(483,9372081028507381792864),(484,1085491220020068509),(485,2576101250941131395784070798860322),(486,314474552710730131132458958852),(488,9372026983113165430979),(490,242659219725743166133761179652),(491,12027736546106472456261),(492,4899495972),(493,9298240003512543969374),(495,2089050),(496,56826302702922351332286574),(499,138551887888453),(500,27808319315341636364550148),(501,13423386818),(502,23576857594774246886965252),(503,13691846853),(506,29621486814442383944679428),(507,1468216364308684866),(508,1468229558850871362),(510,8264979114616651776094),(512,132506654990537),(518,1035941177416278210),(520,69827377897575),(521,201765618565150),(522,5369307206),(523,918837140468916378),(524,101553901350688712183808008),(527,7248633929),(528,14027399318),(529,23576488659887275137712132),(530,1058458074095050908),(531,126457864536214),(532,138551887618068),(533,1040455222068428958),(534,1135035763991068765),(535,1144040757645918246),(536,13557252186),(537,70126220865768382243831944),(538,846777347005030560),(539,140200014946343),(540,32039412254177979615526942),(542,128657893859388),(545,6693457640302031268416813194035226),(546,1071970524526592195),(547,113813212455002),(548,1135039063197810812),(549,8389238857),(550,8486376073401455673506),(551,129206375243866),(552,113813078171738),(554,129206509461594),(555,129206240960602),(556,927853687049044059),(557,17114685665),(558,140203505017057),(559,1139540463198109900),(560,1486240109874995269),(561,1085491216932651161),(562,436900847076130893),(563,9298194941127789527099),(565,906210194052764332745143205923),(568,1040432681274597535),(569,1058458625595957434),(572,1144052859521712237),(577,128108541313192),(580,1144046255204180060),(581,14764687435),(582,3800308532600990146585),(583,7449731145),(585,131957033337000),(587,131957033582792),(588,23576045938032805247492126),(589,120958829699162),(591,15436021862),(592,7010600518157782450331),(593,76775645045663053290750119),(597,10201530392),(598,72846488553453821007102113),(599,17047724158),(601,22972025727563611546787861),(603,12396644407632502292552),(604,2877899263073795112969),(605,12396716473473078771788),(606,69825901060143),(607,127005875314841),(608,14462819373070820950046),(611,1474680),(612,123159866572952),(615,13422755912),(616,1080978823360118984),(617,9445818456959310487712),(618,1080987069898670280),(622,1013419879603437721),(623,113261980065942),(624,8389492819),(625,1157564759124345056),(626,16107110512),(627,62129588461610),(631,15704498267),(636,129206509404355),(637,12214796342),(640,1080987064260730976),(642,100067035119783),(644,11208081511),(646,15704457322),(647,1135028615823720539),(648,76776087785529166401331273),(653,1517754858818732036),(654,123708548432030),(655,15033368672),(656,71032915189935411398230174),(657,121509659238490),(658,14765604954),(659,1044962119492493475),(660,120959836307546),(661,1076489519061459095),(662,837769597523804217),(666,3579091738697908314141),(667,990904080758308954),(670,38387527208270343327563806),(671,1044962120230682792),(675,314474553079800149735415021572),(679,123709890863194),(680,139103322218586),(681,123709890469978),(682,139103053652058),(683,139103053258842),(684,873787398823305306),(686,139103322218668),(687,1071986469458370723),(688,140203236188269),(697,2271867583068813984076554485956612),(699,12433546894731563515908),(700,15704498268),(702,11275272232),(704,8855509139100055961766),(707,1085491219281666229),(708,9445579739237602009241),(709,1144052859925217400),(710,127008626638998),(711,72846082522398573913382969),(716,9335065929974407332000),(721,8301877106917078532249),(722,15101190345),(723,14647178719717258051588),(724,17114734775),(725,1139543211977023657),(726,14647084127631670812676),(727,1080992561818959981),(731,2545848859249099350037),(734,837769594302906450),(738,53331817111577),(739,15704457325),(740,8892344068355275432072),(741,58830785044530),(742,31132717862433863353253918),(745,1058459174680486046),(746,38386973855480580177051694),(748,72846488553457669969150128),(751,8634121188614757245090),(752,1058449279075770522),(754,140204713058487),(756,1135030263614251062),(757,9335137999664952697001),(758,109959216595026),(759,626470506366937857970289467561),(760,855787295844065370),(762,2804179850669911613444),(763,1013420429224910969),(764,6715186865960832000041),(768,1139532213303607386),(769,8892344056810604667033),(770,38388006922677856573292548),(771,130306960507067),(772,2064564),(775,120960172269658),(776,139103053381722),(779,4685936897923129565206),(780,14764687387),(781,1085491217939472537),(782,876621),(784,120958829715546),(788,9445818463005818871979),(789,123709890592858),(792,127007150604483),(798,9335137996364538257561),(800,138554573168874),(801,130857655681133),(803,127005875413145),(806,1040444776372437175),(810,1139543211976925344),(811,990902981246558298),(814,9371999958214516793416),(815,129207381893210),(817,572025878663094296),(818,69825901379663),(819,1071986469458534490),(823,2576175538829796663138514991546372),(826,905316444572737689),(828,132507192058014),(838,9298212923639522451494),(839,126452226678852),(843,5192925804921273150664215358734510),(854,1135039063197188132),(857,8892344065607100440745),(860,7010609525906256240800),(861,572010485164269593),(877,1080992565509988461),(878,819754098429468729),(879,1053968768722526319),(881,8707921675158453280930),(889,68725986779165),(891,15905824859),(900,17114652855),(902,846777897162416149),(910,131954818580587),(911,846776247090700436),(914,9298240003517442941000),(918,15906439365),(919,118760276418722),(920,1085494518890488010),(924,8523287544602980450359),(931,3252489),(932,3318025),(938,13355507750),(943,1135039062929571942),(949,3252503),(951,3219739),(958,3219787),(960,1058449279075852442),(961,130857387499686),(962,3252519),(965,3285297),(976,1040440927611838622),(977,126456052408487),(978,3187015),(980,3252551),(983,3187019),(986,70124486750212318741995656),(994,1148547113099509926),(995,8781690621113876734121),(1001,8389353492),(1002,102816619503766),(1003,17114603703),(1005,15436513379),(1006,8389353532),(1009,6577430605),(1010,6174687299),(1011,7248355348),(1013,9335137973273452019881),(1021,56826413176181623748255826),(1022,69825498677279),(1023,633893008114329787856862822552),(1025,1144042963649069167),(1029,8892393622246505341086),(1031,139104127639708),(1037,50583038042137),(1039,878301993499820183),(1041,6936804533558204465189),(1043,59380540481577),(1045,130857655943341),(1051,139100771770522),(1058,7181320242),(1060,1144052858850623581),(1070,7248633924),(1072,837759151493054619),(1074,123708548505781),(1078,11476992165),(1080,140200014946470),(1086,69825901371471),(1088,139651399532613),(1090,100617462005913),(1094,91816133935174),(1096,9445818436616130519200),(1098,9999974468),(1099,819747501359702073),(1103,109961363890200),(1139,1053942375946723382),(1179,1139541563380555949),(1189,1486237360290619461),(1190,118760544854169),(1192,72846082639502610794053768),(1195,123158724870213),(1197,69826370822199),(1199,8389353545),(1200,16980213949),(1201,8486511134105437519910),(1202,58829375496247),(1203,1085498367181136041),(1207,139104396091548),(1209,7584178244),(1212,8855491107653075984456),(1215,6577119251),(1216,104465887043750),(1217,1144052859925217460),(1218,131404995747998),(1220,69826572541994),(1221,62129789820970),(1222,1071985917487964323),(1225,6577414194),(1226,7248601124),(1227,6577266724),(1229,8523489359),(1230,571989592027619366),(1231,1153045213625262240),(1233,745477),(1235,1080978823360110792),(1236,5),(1237,6912770084),(1238,843781),(1239,8892344065607100465333),(1240,68725987041340),(1241,69826572509246),(1243,132507057873052),(1244,9445818436615727816864),(1245,9740209672178912002072),(1246,104465887043734),(1247,69825498669118),(1248,140200283381914),(1251,8389402629),(1254,9445818437714434064537),(1255,8389484612),(1257,8523472958),(1260,15101141142),(1261,132506722296015),(1262,15503794326),(1264,113262516822174),(1270,1008927826593300680),(1271,69826572509222),(1272,6912786470),(1274,69826572509254),(1276,77380587593332631518388400),(1277,1884165),(1278,72846303856305310170136739),(1279,62128917127176),(1280,8389533788),(1281,131955422748872),(1282,67706856507945140240998552),(1284,8892186430823445373088),(1285,4686017986905946644521),(1287,572019281593327689),(1289,6174613540),(1293,1153024870512320663),(1294,129758144356522),(1296,1085495069048856744),(1297,1085498917607956667),(1298,140200014946457),(1301,70126220762173494508462216),(1302,8560329682332281020552),(1305,7248560201),(1308,8389492833),(1310,14832083052),(1313,62128984006692),(1314,265743168031735830),(1315,972847342460272695),(1316,91816603738210),(1319,131957100281965),(1320,69826370789423),(1322,113261980065945),(1324,68726054035529),(1326,69826169856038),(1328,13825990839),(1329,633898146602654643219580125360),(1331,7584178212),(1332,1044962120432017571),(1333,1071983718196240547),(1334,9335137999664952508592),(1335,69826572542046),(1336,8707921659766498492578),(1337,6174687305),(1340,60480052191267),(1341,8892393620598916128926),(1343,508960090515800137),(1346,77380144857950867520503881),(1347,69826572509278),(1355,15906611325),(1356,15705358435),(1357,100065961246871),(1359,55617081717386493416980553),(1361,1040445327000658083),(1363,69825297080375),(1364,69826169856094),(1366,132507192090782),(1367,12483231802),(1369,16040058942),(1371,1071984270166532259),(1374,1769543),(1376,138550545621084),(1377,71939609590684527153717406),(1378,7010609521507941212313),(1381,9372026922632643141705),(1383,1040438728521400472),(1384,1144046262452387951),(1385,572019282264465499),(1387,68727060938832),(1389,7248601161),(1391,12282224793),(1393,571990141984759834),(1395,1040435979809628329),(1396,126457461932231),(1397,1085498367852232860),(1398,7382818854),(1399,8892402627797768020144),(1401,14497210563),(1402,12684599404),(1404,123156108107928),(1405,68727060832347),(1407,1058450378654703779),(1408,69826371133531),(1409,819742003801809045),(1410,572015983461146715),(1413,68726725288027),(1414,855787295844130979),(1415,8892402629444485013660),(1416,14497013919),(1417,1062978717293699247),(1418,13490380953),(1420,130857387499689),(1421,9445818464106941358256),(1423,7248511044),(1424,4685981961960171184183),(1425,69825498406943),(1426,69825498374175),(1427,499930348655099951),(1429,8744810636617775857818),(1430,1058450378654703789),(1431,534846318811117921241675260040),(1435,8154307658476785270941),(1437,71939646596686239668559922),(1438,9445818463007429746864),(1441,8892389116999288594608),(1443,7181393970),(1444,1144042956669296708),(1445,1153024871250722991),(1451,884741),(1457,279255616248537126),(1462,6510231629),(1465,68725584248858),(1467,1008921229187940551),(1468,571989592027619350),(1469,6510305300),(1470,8855256894083771007033),(1471,572015983460802601),(1472,1153060605445120093),(1473,104465954168985),(1474,9371765728147974070329),(1475,76775349875215683592568993),(1476,132506252443849),(1478,14497013913),(1479,9445818464107209818285),(1480,569483248557709473859642834972),(1481,140754602827983),(1482,53332421525577),(1483,6510305353),(1484,9372081028507381481530),(1487,572019281995718711),(1488,1144046255204180077),(1490,8855473106448706035808),(1491,572019282264154167),(1492,1085496718383702214),(1493,6107578445),(1494,130857387450534),(1495,360328106927792153),(1496,69826572542014),(1498,7248355364),(1499,574473698252265855907775398024),(1500,1080990366486749295),(1501,72846562340430114972893340),(1502,9372081028507381448758),(1503,7584178249),(1505,5503524884),(1506,69826572148783),(1508,9335137998565172445353),(1511,127007083389081),(1513,102266125508775),(1515,15704948835),(1516,9371999958216127406176),(1518,1058448727709048926),(1519,123159329726664),(1521,1135039063399334109),(1522,8389091373),(1523,40136872370201),(1525,1080978823225893064),(1526,68726389317673),(1528,698236568872411421204048740375),(1529,8892344056810604724377),(1531,1139539911093215405),(1533,91882531750321765860360232),(1534,855785096552505507),(1536,328801260268757017),(1537,1139541563380416668),(1543,1144045712696983711),(1545,1135039058767880232),(1546,1342130966160039973),(1547,905332938790838430),(1549,51683221266458),(1550,8892344074404938490016),(1551,69826572410959),(1554,69825901322319),(1556,113261980008599),(1557,9372081028500267262014),(1559,100617059377302),(1560,17114603710),(1561,126457259802693),(1563,132506654728361),(1564,1468216364308684869),(1567,995398884292640925),(1568,138554371817629),(1569,8389402684),(1572,1139543212849717450),(1573,1067454278904684692),(1574,139103322218685),(1578,8301863583471933489288),(1579,127007083274403),(1580,9372081028507381202968),(1582,132506923622601),(1583,1144024264971354194),(1584,138554573168797),(1585,571987942693027887),(1587,77380107905922523895259289),(1588,69826572460111),(1589,130857454854339),(1591,1144046262452551806),(1593,104466155479210),(1594,139100973129898),(1598,77380107905920325006196896),(1599,8389451853),(1600,571987942693027871),(1601,56826302738952798155849876),(1603,127558852534455),(1605,12550856857),(1606,8855473066866287550488),(1608,140203504820414),(1612,104465886945433),(1616,69826169856062),(1618,8389353540),(1621,9372026979812281139325),(1625,127558852665547),(1626,57430913249739798144680103),(1627,1035951623179354262),(1628,8389492827),(1629,8389402701),(1631,8389484580),(1632,1044962120969011358),(1633,9445746379021354344601),(1634,8855274893637262729274),(1635,69822255277290414245445784),(1638,8389533787),(1639,69826572116015),(1640,16040583295),(1642,94569275646117),(1645,1153045214430625951),(1646,7248601156),(1651,1053952272356966436),(1652,12483264570),(1655,8855473093252888666182),(1657,71335294173754012357468323),(1658,1080966173539803194),(1659,138553499295917),(1660,68724979900441),(1661,1080966173539655738),(1662,102266796671027),(1666,62127306285097),(1667,1144037463138140328),(1669,8389484641),(1670,109963243257954),(1671,9372026984762365821119),(1672,13691756731),(1673,900822188444835898),(1674,563012082002894916),(1675,571989591960371222),(1677,1044962120968954014),(1678,1013431426220605590),(1679,13691756725),(1680,131957100445876),(1687,1148547113166889161),(1688,1040440927007817886),(1694,127006949236919),(1699,9445818463005819003055),(1700,132506654793897),(1701,72542412185389879429365798),(1702,103366643867802),(1703,127005875314838),(1704,12282282143),(1708,127007083389097),(1710,1044962120767660190),(1711,8781690619464139595927),(1715,3579082712253777256456),(1721,1135039063197188164),(1730,8892402629996791333040),(1732,138554573144173),(1737,131957099831356),(1738,1135039063197646908),(1741,9298212981914779746415),(1743,76170960747876115205316732),(1744,8892344056810403340448),(1748,1144028117624897718),(1749,8634112154478004133947),(1752,71335294173757310892351652),(1755,972886383378260120),(1756,1062978718233223341),(1759,1053942376751988790),(1760,9297996782744386895935),(1761,140200014897321),(1762,8892393620048757522607),(1763,1135033558256959558),(1765,8781713157804248031390),(1769,1071986469458272429),(1776,5503483933),(1778,77379517452468584166269083),(1782,62129789599789),(1786,8855473085561676226654),(1787,128108608151702),(1788,1135030263882686522),(1791,1135039062526001245),(1792,8486322028005896863842),(1802,1139543212715376827),(1809,138554169589859),(1812,1053965466496483421),(1813,1008906380478488630),(1814,918838790138970266),(1817,8633923006041897058458),(1820,132506252345497),(1826,1008916276083138632),(1829,1080992568865447998),(1832,427872753006354440),(1836,8855274924975357558894),(1840,103366643867818),(1841,8389091357),(1842,8389410893),(1845,1153054010859290825),(1846,132506252288153),(1858,1058458075168956597),(1864,104465887043623)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2471589 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ac06884570a51 0x2342068c1390bc2 0xe9c46d826d0316 0x256c0c58bb8879f) (w 0x15261d388db118e 0x15242ab80d11191 0x67c08288cf079e 0xbcc407863900ce)) (q (w 0x2342033c03101b6 0x2ec4169818b03be 0x231c1d388db0fe2 0x11f42cc42d3881e) (w 0x142c39582770c8a 0x2f5c16988cf0346 0x36c46a806711a6 0x62c4c140678062))) (q (q (w 0xe9c018806704ef 0x67c2ab80d08063 0x34606185b080cf 0xd72169c6dd098d) (w 0xd7615d896f0e52 0x16e42d0825f0049 0x74446c43cf8b62 0x36c169803106ba)) (q (w 0x233c57a8bf288fb 0xaec1ae88d908fa 0x36c17986150062 0xa141f6403185a6) (w 0x95c38189d302ee 0x23243828ae3064a 0x1534269804119fa 0x1bac376852f08de)))) (q (q (q (w 0x68c1b0865511b2 0x236c169858f0e66 0x5de46387f1074e 0x95e0bb8c43119d) (w 0x159c2aa861915c5 0xd2c46483650e0a 0x233c12b88d912c2 0x231c1d388db02ee)) (q (w 0x95e11a87ea82ef 0x233c12b8c4311b1 0xbcc15d817717e6 0x23520bbc0db05a6) (w 0x9da0c9c1770326 0x113c5f54277874e 0x140c13b85910a4a 0x68c37281771b2a))) (q (q (w 0x14bc1698193119e 0x1bea0c9c6ed0a72 0x232a13bc72b0aa2 0xa1606d85e313fe) (w 0x1c0c5fd82d502a9 0x11c14288d11772 0x2243a387a90f2a 0x81c6348b25029a)) (q (w 0x236c66782d301fa 0x231c46a80db074e 0x23241a583b482ab 0xa16381895b06c2) (w 0x41403b81750b31 0x140c142864b15a2 0x55446781a30e56 0x236c0bb82d305e6))))) (q (q (q (q (w 0x64c46c80db074e 0x5d41ad42d5918e 0x192c56881050ab6 0x5dc06d83a705e6) (w 0x236439582d30346 0x68c39582850326 0xe9c46d82d305e6 0x416463819311b2)) (q (w 0x2c040cf82b50c01 0x1bec11a83b50766 0x29220bac3a711b6 0x62c11788d10fb6) (w 0x2fdc469404d809a 0xebc1d0804d0e3a 0xc4467834b02ea 0x8be17980db05a6))) (q (q (w 0x1ed4465804313fd 0xebc16a822f009a 0x256c464834b02ea 0x233c1d388db11aa) (w 0x5dc0c988d9020a 0x36c1698031118e 0xbcc1f0404385e6 0x236c4ad88c90696)) (q (w 0x13646380db074e 0x4fc157860f0021 0x155411a83310762 0x13403c41758696) (w 0x8be53788d2809b 0xa1609c85570015 0xbcc5808175009a 0x256c4648105119e)))) (q (q (q (w 0x236406d83a711b6 0x10e02188c70326 0x1362e783f10749 0x10c3258bb90316) (w 0xb4c16a8105119e 0x5dc46a83a711b6 0x236431185468087 0x113c03c41058fe2)) (q (w 0x2ac19e803482eb 0x21f4592862f028a 0x31fc2a18a3900d2 0x1a643f8825711b2) (w 0xb4c15d8bf3119e 0x236c021833905e6 0x234406d88c7074e 0x23545dc8b2082ef))) (q (q (w 0xe9c46d88d102ee 0xad42ae4177918e 0x64e3958cc30df6 0x10c19c82f304ad) (w 0x21c1eb425781b6 0x11c153841d0836 0x1e6c3d287490f16 0x1a841a087990f3a)) (q (w 0x132023c95b1bda 0x12d4023864b02aa 0x16ec07e82071196 0xe9c46d86e502ee) (w 0x64c467825711aa 0xb4c01880430672 0x5dc0c588c701b6 0x264048404785a6)))))) (q (q (q (q (q (w 0x399416c404d81d2 0x232c1f18a730d92 0x2fcc4678543009a 0xb4c07e82f30576) (w 0x5dc19c87f10062 0x11c46c833d01b6 0x11c560404d8086 0x1a8a043c04d11aa)) (q (w 0x19bc32d83350556 0x150c373818b1196 0x81c17980870a96 0x236c0bb87f105a6) (w 0xcf419d80db074e 0x10c463804711b2 0xb4a026c04d11aa 0x182a043c1770316))) (q (q (w 0x102c4d3409182ea 0x14bc27a85250b22 0x140c3118cb90dd2 0x23640bb88d501d3) (w 0xb4c0d18087008e 0x36c16982f30c06 0x160a0aac0430672 0xed4351818d0dce)) (q (w 0xaec46a84e3096a 0x10c19c82f30546 0x36c1d3804711b2 0x21c4658155119e) (w 0x160c297852482eb 0x1b0408084a90cc6 0x138c0c686790bba 0x5d41d983b1158a)))) (q (q (q (w 0xc416980fd05e6 0x23640bb80430672 0x36c1d388db008e 0x10e0438155119e) (w 0x23520bac5dd1679 0xe841ce8175020a 0x236c0238031040e 0x55446780db074e)) (q (w 0x1040bb80871196 0x41602688c90086 0x1b6c0bac6810ccd 0xbcc46a81730cc6) (w 0x5dc01882d301fa 0xe9c46d804711b2 0x21c4658155119e 0x13446480430082))) (q (q (w 0x19e42e74031820a 0x102c01885dd008f 0x36c02183750082 0xc602688c902ee) (w 0x333c59284c10e01 0x13632d84c08087 0x1040088d110275 0x182c22a8457089e)) (q (w 0x1c0a043c01f0abe 0x36e6678701047e 0x131a082c50306a5 0x78c13940318062) (w 0x4ee53c85c10b7e 0x1a0402085f10021 0xd2c00fc087003e 0x1042918e2c810f))))) (q (q (q (q (w 0x32a0aac2431b72 0x28740aa40cb8f46 0x5de0cd867482e7 0x351a0c6cafb0a3d) (w 0x36a41c886fb13da 0x17620c9c729072a 0x8fe5d48b4316ee 0x39212bc4570c15)) (q (w 0x2a40a68d170ed6 0x11ec0c385288153 0xaec3638a63139a 0x2c3c0a040e58336) (w 0x7a0c3c13904ae 0xa64639401f868a 0xeca139cd0f0d26 0x14214cc6b50d62))) (q (q (w 0x89e11382290bce 0x17fc2fe86610881 0x18dc25683ba8547 0x153c3158d1f0572) (w 0x6841ce8bba854f 0xb4e5bd89288557 0x2c3c4c6807508b1 0x30fc2ca42d58036)) (q (w 0x2c3c125815b0692 0x107c267415b898a 0xb6656d84ce8497 0x8aa192c56902b9) (w 0x1492115c4970f46 0x8f4008434188a2 0x2ab45758c0308a6 0xd260d68024847b)))) (q (q (q (w 0xd4e4698a4f10b9 0x61e0c3813f1559 0xd6e05680c11655 0xe5646f88e711d1) (w 0x14921d0c17d05b9 0x14ec40d43a58aa2 0x135c2b78217075f 0xf86209866887af)) (q (w 0x1b2c16087e307e9 0x79c103849287db 0x79e16d86cf1676 0x2eaa048c80f0121) (w 0x4e403c42db89ae 0x15741d2800b089e 0x12c423786a28827 0xcbc14f8dca8837))) (q (q (w 0x90c09f80110282 0x2c1c6845706a2 0xd462a883a50826 0x12120d8c1b103c9) (w 0xf9466e41e5889e 0x5740a280bb0536 0x110617880aa87cb 0xd46209863b06a1)) (q (w 0x352c15f8c810309 0x61647d881111d2 0x1c040a8c17d02a1 0xc641a88c1f0e06) (w 0x104e26b896486a3 0x13d427e85031535 0xe940058e6b15d2 0xb22229c7270aa2))))))) (q (q (q (q (q (q (w 0x126c4b742c998c6 0x33428d446f8aa2 0x16c40a4835688f7 0x233a23ec61512de) (w 0x1aa242c8d315a6 0x24225ac9731296 0x197a048c937050a 0x3f42c642858aaa)) (q (w 0x3765bc800301ba 0x3c40e9875509f9 0xa3416b44c1910a 0xb5e0e085b2851b) (w 0x142e4918aa91241 0x146e2bd87fd0a79 0x148e275812d1835 0xb5e2ce861f05ad))) (q (q (w 0x1e94111899703ad 0x136c26c80ab048e 0x148e26b85228a7b 0xca232c54108c9) (w 0x265a019c6cd0fca 0x10e20ebc1d7037e 0x14641458c250782 0x1ff413e846509d2)) (q (w 0x14c413ec56709ae 0x11962e285b68873 0x1dc43d9812d0885 0xb6c36782bf0066) (w 0x13a41ee84eb1346 0x1594192403389ae 0xe1c2d386ce825b 0xe1e3658d0c864b)))) (q (q (q (w 0x1bec1988131101d 0x832098c34b06ea 0x2f14640844386ca 0x122e245806a8a83) (w 0x23522a3c5510719 0x122c46945498daa 0xf2a2adc4d70aa2 0x6ac14182530642)) (q (w 0x2ec4537898b108a 0x193c533897300d6 0x1b542ad88d30643 0x28a257c4af0a92) (w 0x113c0f484d112c2 0x28e2a883a50a8e 0x13465bc80df0041 0x1bec30a81e9070d))) (q (q (w 0x33f41a58bf70aba 0x156e36a82350e56 0x157405881310855 0x23241a58bf715fe) (w 0x5742d0821d09a2 0x333c2ad8c810d9e 0x1fc439588c7046a 0x307c26b86d50062)) (q (w 0x13f2051c0a30a92 0x232a058c18f0a56 0xfc444c88b117ce 0x7d40f484930162) (w 0x12bc36a80a30712 0x2c654d8cb68147 0x2c227845718ce 0x1cac2a883a50a8e))))) (q (q (q (q (w 0x2a1c0be828c831f 0x1f6c5dc85c11366 0x307c1d2c8d1118e 0x1b544fd818f11aa) (w 0x10ae09885d2831f 0xf9416e806107ad 0x1740be82870126 0x27bc332870306a2)) (q (w 0x1f6c5dc8899150e 0xb4436a857511a2 0x63c2a489fb0712 0x1b5446d80a3095e) (w 0x231c5d388c880bb 0x10aa030c8d511a6 0x1045fb8c750aba 0x2c4428e40a38e56))) (q (q (w 0xa1e10e85b0831f 0x233c46a8a0f1195 0x4c4110809086a3 0x5521ebc0870dde) (w 0x155437a807902ea 0x5ca0aac3d70aae 0x155440780790486 0x2ba429241738aae)) (q (w 0x421ebc15509ea 0x50c098865708aa 0x4c60b986ef101e 0x73c5db83ad0455) (w 0xd2c57f8bf718ea 0x32c50e4143892e 0x50c1cd839f0082 0x5cc09886fb010e)))) (q (q (q (w 0x2ba46db40cb8696 0x50e26485250016 0x3764ad836501b9 0x233c59181cf918e) (w 0x32c01881430126 0x50e02e835100a2 0x13dc5748a9b0861 0xf441e9422b89ea)) (q (w 0x150447a439b88ae 0x8aa1cfc92511c6 0xeb602e83510992 0x24c1cf87fd039d) (w 0xc40a1852f075a 0x1441a880cb19fa 0x1b5469086d500ba 0x1c043b7804c8197))) (q (q (w 0x159c3fe827d0a46 0x420a1c8cf0a62 0x73e1c6800b027e 0x4c60b981311626) (w 0x17418c834b0286 0x192c58c41738be6 0x159c13ecdf50e02 0x9f40654351919e)) (q (w 0x115c218427d82e6 0x277401c8a9b062a 0xe9446a403998ae 0xe7c13e856b0072) (w 0x5cc67e80cb06a2 0x5ce02e80310fe2 0x29bc14583590a35 0x50c46785670a62)))))) (q (q (q (q (q (w 0xd4611788d484fb 0x22c25a877d01b5 0x9f456888d3118e 0xd442b580cb081e) (w 0x1740b98319119e 0x1b540b9806111aa 0xafc1b2829080c3 0x22e5cf899d16f2)) (q (w 0x50a065c1b103bd 0x1742f983190daa 0x14bc53f88ca8287 0x5ce46784c907ae) (w 0x32d41478a050665 0x6c43c183a48363 0x1c14634864b06c2 0x225c0008bdd0e02))) (q (q (w 0x50c1a58173062e 0x235402e8061119e 0x5541d241438daa 0x159c2b588970002) (w 0x50c02e8061119e 0xf2a0a1c6d511aa 0x16cc2fe82d7037e 0x22c45eb8ccf0bf6)) (q (w 0x2b4452788d306a6 0x1840a18319045e 0x50e36a88d5118e 0x55626b85310ff5) (w 0x2c94021876f0a45 0x1b5468340438a62 0x18602e80610286 0x4c2021c5670085)))) (q (q (q (w 0xc6402141318696 0x19e1a580668287 0xe92043c80f010d 0x19c04387f118d2) (w 0x174030825d0286 0x234a033c6d5118e 0x2c9408f87b7096a 0x12144638c69199e)) (q (w 0x19c02e86d5119e 0x256a033c6d511aa 0x23d464083650006 0x2a9c021408791c6) (w 0x22c46441438ace 0x5740a6876f0f0a 0x81c6348ccf1902 0x3f467e80870286))) (q (q (w 0x174033803100c2 0x231c02e80671a0e 0x29cc0df823a8063 0x1b5401840619426) (w 0x1364054403191aa 0x166c25e86cf12fe 0x1b540184067857e 0x21e18e8bb08063)) (q (w 0x22e1a581550261 0x2a60fa8bb90e01 0x13d20a1c9f519dd 0x7d40a183f10992) (w 0x32c5764173919e 0x1e145dc88d10fb6 0x15b44648bc5029a 0x27ec10382d10152))))) (q (q (q (q (w 0x22c0b9840f03ea 0x17401888cf18d2 0x4e414280788117 0xdc441b8bf702aa) (w 0x2e446788c90696 0x22e02e80310116 0x1df446984850969 0x2f14591815d0153)) (q (w 0x32e04e8c691192 0x10d435c80af049d 0xdc441b8af918ea 0x86a057c3050696) (w 0x392c63488c90152 0xc446780cb015e 0x234a054c05d0116 0x31d41198ad11316))) (q (q (w 0x2a405c88c906e2 0x22e02e80310116 0x1c0c0e9836105dd 0x12fc4908ba513de) (w 0x17464588f50172 0x2532054c08b0062 0x322c46440cb8a0e 0x50a0b9c0310116)) (q (w 0x2e3427e850707e2 0xcfa0a1c4bf01e2 0x3c40658177185e 0x5cc0a180b88197) (w 0x22c018805d0152 0x1761b88c748063 0xc2045c3611d21 0x298407640318daa)))) (q (q (q (w 0x3b658089228153 0xc636a803111a9 0xa0a1ca610c99 0x2c9447d8e5906ca) (w 0xc446d417391d2 0x35c09140318daa 0xc20bbc30f033e 0x33f44c94031874e)) (q (w 0x131c36a80308363 0x86e5df84ce83bf 0x77a0c7c4ff031d 0x18cc1e2422f8daa) (w 0x28aa127c7290cda 0x97618284bf00a2 0x268c274853b07e9 0xf8c46382190c3a))) (q (q (w 0x2f5c46988cb09ae 0x9e4099896e84fb 0x9f40ce85510016 0x81c61b89db0022) (w 0x17742d5825d049e 0x7aa13ec22f0576 0x13d4204858d1536 0x2e54465428f8bba)) (q (w 0xa3a148c4d7119e 0x9742648291049e 0x3b2147c2bb0bba 0x39446d84d7108a) (w 0x2f7c67e864b0cf2 0xd7431e85ef0bd6 0x93c13f8729051e 0x8bc15d85dd04ba)))))))) (q (q (q (q (q (q (q (w 0x286c2c640e584fa 0x1b143e3808281db 0x27e44b080ed0cf2 0x1ca4072818b0806) (w 0x9f411785dd0576 0x26405181b08107 0x117c40f8d1c8147 0x132c262845915d2)) (q (w 0x28c5568a6d0c16 0xee2051c6330fb6 0x29b2072c19d06f6 0x3945568011098a) (w 0xaec394830506f2 0x28c22940ed8c66 0x16ac04182bb01da 0xf8c46540a3845e))) (q (q (w 0x33f470a852f09d2 0xe1a076c4d70d9e 0x135c07686cf0c2a 0x16ac0518a9908a6) (w 0x89a076c083045e 0x265c52e81bd03a6 0xaec46988cb11a2 0x6c61828a990b56)) (q (w 0x6c2127c34b01fd 0x3b4041822f0146 0x28e117811111b6 0x140c18d8c1d08bd) (w 0x28c0d1835d0626 0x9b446840a3845e 0x3b604180a3119e 0x3e45748aad1891)))) (q (q (q (w 0x3b427b84f50456 0x28c2648083045e 0x25fc592813a8363 0x232c46388d10dbe) (w 0x2a6405189fb119e 0x155c185413b8106 0x13d457485250862 0x3b409d80af09ee)) (q (w 0x28c26480830362 0x2be117811111b6 0x2f245568a1b0841 0x27e44b0863300aa) (w 0x4ee15d85e70e52 0x1bec607829f0ffd 0x27e44b080550d2e 0x15615d85e70e52))) (q (q (w 0xc141dd8af90015 0x8ae6d580928363 0x3b4308849b0362 0x179c39489f912c2) (w 0x1544b7863f0576 0x20c05180af0276 0x44446d822f0222 0x10e44674055845e)) (q (w 0x3c42138a6c815f 0x66c0c9823d155a 0x16241dd87eb0c22 0x4c414289610502) (w 0xd7408882bb0e52 0x2ba076c13b0626 0x15407685f30d32 0x2be11780830146))))) (q (q (q (q (w 0x24ac098cb971221 0x44409d80ed015e 0x1540518083045e 0x3b658088ce815f) (w 0x1c0c1b081130455 0x29b201dc03b01da 0x32644c28011093a 0x3c461784fd15be)) (q (w 0x20c05782bb0076 0x28c117805506ba 0x1b54117811111b6 0xd2c23782768077) (w 0xedc15c861080ab 0xc1c4b781a51c2a 0x20dc1278139027e 0x20e394834b06e2))) (q (q (w 0x2884534855903d5 0x10042ed84031982 0x179401d8d068147 0x8046a840af845e) (w 0x5846248135155a 0x385457f80590492 0xd2c1b8883700ba 0x8bc01d8633015e)) (q (w 0x236c0aa88ce80b3 0x164057834b0106 0x16636a822f0bca 0x86405a843f0845) (w 0x175460d85190ffa 0x26fc29884d716f6 0x159c38086610516 0x1a6421c87f10107)))) (q (q (q (w 0x44401d80b90062 0x44446d88cf0062 0x200c70040af8062 0x1c0205ac03b1532) (w 0x25ba076c56b0cc2 0xd2c08983310272 0x1ad43088e148227 0x45408b83bb0572)) (q (w 0x100427a84fd0992 0x44c020840b13b6 0x2e4049834b016a 0x2bc1ef80310e52) (w 0x44a02cc03b00b2 0x16468380911446 0xc405783df0076 0x13a2018c6d5098e))) (q (q (w 0x135c20f83e31702 0x200a02cc34b1196 0x18a40c7409183d2 0x1cac04885fd0c2a) (w 0x167402e82330dfa 0x231c3958059099a 0x11ec276405991a6 0x18741f180450832)) (q (w 0xb5c3f888cb09ae 0x6cc1d1859480bb 0x14bc37d80310e56 0xc9c163847d07d2) (w 0x1fc446484d7108a 0x13342ce872b05ae 0xc42ba805d0062 0x226401880590d32)))))) (q (q (q (q (q (w 0x16601d88b111a6 0xc1c18d803709b9 0xc40d1803b118e 0x104c464403780b2) (w 0xec18b81b280b3 0x234a02ec2d10062 0x39a02cc03700b2 0x140c08284c50716)) (q (w 0xd2c44881a30e56 0x1cac02e81a300b2 0xed201bc0370062 0x1660208011033a) (w 0xdc02ec3a711b5 0x2461d18278806f 0xf52057c55104ee 0x16cc0a483dd037e))) (q (q (w 0x2bc30a896f10ba 0x1fc40d982d70c3a 0x167401880550126 0x22c402e803711a6) (w 0x24437d40378076 0x12b41db403b8e56 0xec626855d0572 0x18cc39581b3046a)) (q (w 0xc601b805d0062 0x77a01bc6831ba5 0x28b2018c6d50062 0x18aa01dc2bb0bba) (w 0x15609f862104d2 0x182202ec4570c61 0x9841a440918062 0x5fa057c5b519ba)))) (q (q (q (w 0x26dc3258aad032e 0x21415d89670c2a 0x41c6c240b58e66 0x3941138aad03e2) (w 0x2e639982bb060a 0x29cc3678cf907d9 0x41e3258d8481cf 0x44e09c89b7030d)) (q (w 0xc447f809d11d9 0x45e26b8324822b 0x574026899b15ad 0x13342ed86bc809b) (w 0x4e61598010826b 0x4ee1b28c810591 0x5fe4df828b0ba9 0x61e30a823f0059))) (q (q (w 0xc820c7c4570c25 0x24ec0358a6f0a2a 0x5f41c741938062 0x2ec4141849108c2) (w 0x35cc094806b14de 0x65e01886991276 0x1af435f84c50271 0x3209cc733155a)) (q (w 0x199463f83cd042e 0x3a0d8cbe50b36 0x6ce0d8800f867a 0x366c582820314b9) (w 0x1e1408f87b71276 0xc44998665029a 0x10422a843083bf 0x10ba0f5c1130662))))) (q (q (q (q (w 0xb820f1cb2703c6 0xc446141f18c5e 0x86601886408407 0x158a115c0310c91) (w 0xc4487422f8062 0x8f60188948846b 0x24ca11fc0311251 0xc44a0424f8062)) (q (w 0x98601888ac84bb 0x138a134c03111d9 0xc449d42778062 0x9f6018881884f3) (w 0x370213fc0311881 0xc46c442818062 0xa3e0188df8850b 0x367a148c0311ae5))) (q (q (w 0xc42c542c98062 0xbbe0188d9a85c3 0x33da182c0311bfd 0xc43af43078062) (w 0xc5e018842c8627 0x2ef218dc031078d 0xc41a1431d8062 0xc9601886ac8643)) (q (w 0x304a198c03117c5 0xc46e343338062 0xd0e0188e22867f 0x1a321a4c03106bd) (w 0xc423c434b8062 0xd4e01885e886a3 0x10a21acc03107cd 0xc4392435d8062)))) (q (q (q (w 0x826018820886bf 0x31621c3c0311855 0xc4424438b8062 0x8560188214871f) (w 0x6d20fbc03103ed 0xc409441b58062 0x25e01880968253 0x5c2040c0310101)) (q (w 0xc463041718062 0xe8e0188510873f 0x99a1d2c0310751 0xc400a42678062) (w 0xe9e0188448802b 0x3521d4c03108cd 0xc45cc40d58062 0xf1601883da875b))) (q (q (w 0xb4a1e3c0310a1d 0xc403942d38062 0xaec2ee81868063 0x4064db810080e7) (w 0xf363ea83791851 0xf461568a510289 0xcbc57c8211076d 0xede1b88c8b1a9a)) (q (w 0x26e04d86710511 0x3284554815114b9 0x159c299817e82a3 0x3cc23a822e82ff) (w 0x4409f84310016 0x3ce61b89db0082 0x13f407c880b01ed 0xe342928ae908ae))))))) (q (q (q (q (q (q (w 0x7ce0f982b0845f 0x67439984cd133d 0x3e41c282ea8513 0x1bcc59186048563) (w 0xffc530815e870b 0x5fc47a43d387f6 0xf5666288f482ff 0x2ec19a80db0d41)) (q (w 0xdf464883cc81b7 0xf4c27a43d7802a 0xd5402d43db89fe 0x1c04382865902f2) (w 0xda400641798516 0x18ac32f8536801b 0xd1e1a38b2c8517 0x24021b4c1b11255))) (q (q (w 0x14cc102417f82fe 0x74c1b082e8840b 0x2e421f2caed0e06 0x159c03d43e798c6) (w 0x16d21f6c1b31242 0x1dcc1e1812f182a 0x46400181950f1a 0x2c8c4ce8b790112)) (q (w 0x26fc38189d31942 0xa042cd82bf007a 0x33a411e823f04d2 0x238a001c27d049e) (w 0x2f941c288b91416 0xd43fe8144832b 0x1a451c887d0dda 0x23dc47a828f0d32)))) (q (q (q (w 0x74c54f43c3875a 0xf4c2e18051120a 0x2442cd830107e2 0x104e22a84a687f7) (w 0x132407c80110986 0x13041fd84f509fa 0x6cc1c2864b17b2 0x2f9415d837907ca)) (q (w 0x199c53043fb8122 0x1c0c325825700e2 0xb421c8323042e 0x32ec3798d0b0c2a) (w 0xfec4908a390a86 0xf0c4fd830117ca 0x572180c0910d32 0x2c8c43e84bd03e2))) (q (q (w 0xc6c1898a390de6 0xc064fd83c30602 0x124488848f0cd5 0x166c1f883d30b7e) (w 0x179c55680e28093 0x13d427e84c901f2 0x124071c0910982 0x15e430a81f10f96)) (q (w 0xaec3798d0b0dd2 0x24ac480838f0d32 0x27ec180893502e2 0x2984174404986f2) (w 0x182c30684550372 0x24417f8257089a 0x5241ee844085d3 0x18544db8cdd09c2))))) (q (q (q (q (w 0x192c5ec8ba505d2 0x166c1f283850366 0xba2180cbe518fe 0x185401682171566) (w 0xc8c65d8d0b0872 0x1a6451c85430de6 0x2f9418083131242 0x85e02489fb0786)) (q (w 0x13a41638465019d 0x1d9419386cf09d6 0x399437981090a7a 0x23141c78bed0b36) (w 0x85c49a892b1202 0xc82024c04913f6 0x170c2e682350352 0x166c16883f107a6))) (q (q (w 0x8a2067c207049e 0x179c0de8c39111a 0x13242d98cdd1466 0x33c07184f50c2a) (w 0x13042cd83790576 0x33e04882ff049e 0x209c0a48b6d0175 0x75c30a89b70476)) (q (w 0x7dc067820305d2 0x9f41f2864b05de 0x1ea40ae826d0b36 0x12f443e8b23029a) (w 0x33a4127823d047e 0x2a1447840498092 0x23e407280b5155a 0x54439985870576)))) (q (q (q (w 0x199417f82d1075a 0x8ba05ac0910b36 0x185401680e3854e 0x426048873305fe) (w 0xf7405584e105e1 0xdbc3758cdd067a 0x2f4c25141a98b36 0x6f4118822d056a)) (q (w 0x42424b835f132e 0x1440d48615005a 0xe2405a81b307b6 0x27ec2cd82ff0092) (w 0x39aa05ac09118fe 0xbfc3998109054e 0x242084c091005a 0x6fc2bb41d790ca))) (q (q (w 0xf8c4cb84190052 0xe2c0eb835f008a 0xe240d481090666 0x31fc05a80930366) (w 0x166c02485750822 0x2ab436140b593f6 0x6a210bc615005a 0x85a114c59b1cca)) (q (w 0x161c39982ff01ca 0xb1c1f4422d8122 0x14e445783270d9e 0x250c084838909ae) (w 0x2d448082290c46 0x1242cd89fb06de 0xf6c61983ce816b 0x1ba4375854b0a9a)))))) (q (q (q (q (q (w 0xaec116422f840e 0x8be1178623125e 0x1f4c19380c907d1 0x15ca11dc4d70a72) (w 0x1141f1844b0a9a 0x75c08489070dd2 0x1a641c488a50476 0x5e2136c8090aea)) (q (w 0x241c02680451ca2 0xe240eb80bb114a 0x28045e280f50a9a 0x8bc45d826d125e) (w 0x24d440482d117ca 0x13602480b511ee 0x2e411382ef0a11 0x24417f824f0576))) (q (q (w 0x11a42bb84ba816b 0x80c5d78029037e 0x28cc0de8615016a 0x15d411a83590642) (w 0x93c2cd866504fa 0xe240eb82610d32 0x2bb40458702816b 0x93c11e80b503ee)) (q (w 0x13467480490122 0x75c17f80e28093 0x320416e404d8122 0x238c1fe82bf0117) (w 0x19941e183ed070a 0x166c4d6806906de 0xafc1f340b58092 0x1bcc5928cbb0646)))) (q (q (q (w 0x24844728be50a86 0x2d602480b511ee 0x1b3c3e8846b0445 0xdbc03280ab03c6) (w 0x1a643798cbb057e 0x2404477859b1a16 0x24d40b8892b103a 0xa9a032c049016a)) (q (w 0x39ac2cb82170756 0x1ccc27f84cd0512 0x164a05ac091005a 0x68c1878503054e) (w 0x1b205cc0910e66 0x38e0df8029039a 0xaec2e4810705bd 0x14407188b501ce))) (q (q (w 0xf8c4cb80b9113a 0x166c2ba80b511e2 0x39e048802d0c2a 0x41e3ee85f50fa5) (w 0x1ba4375854d05c9 0x23744bf810701ce 0x27ec0328049075a 0x2672073c59b06de)) (q (w 0x5e644d802103c2 0x17241538cdb042d 0x1ccc016830d0576 0x15dc03641cd8122) (w 0x265c45981bf0052 0x110c2cd88df07c6 0x734241813902da 0x2d405c805102f2))))) (q (q (q (q (w 0xb430a80690822 0x27ec63f81b30352 0xd9418e41398aea 0x19940738139030a) (w 0x1242cd841118fe 0x274c04540e780ca 0xafc03d808b98c6 0x1ee47b88e506ca)) (q (w 0x2f9409cc23b016d 0x39c40488f700f6 0x1ee03285750092 0x265c0e680e31189) (w 0x244444088af00a2 0x1b3c26b80b50172 0x188c316894312fe 0x166c11482bf005a))) (q (q (w 0x24d440e890111de 0x1942ba804900f6 0xafc0458aa680cb 0x1b3c26b807b86ca) (w 0x9a42cd8575057e 0x93c674823d0006 0x2982001c0650092 0xa844744049871a)) (q (w 0x134c53040658fea 0x1d40d08553135e 0x1d6048873305fe 0x22e47187f50409) (w 0x2d604c88610a51 0x68c18785030241 0xdbc17240e38122 0x5b6088800281cf)))) (q (q (q (w 0x2420bcc9a3016d 0x2bec482418586ce 0x2dc1ef41a99216 0x6ce07e89fb0006) (w 0xea20f1c811016d 0xf7c26b8359030a 0xf7c26b853109d2 0x6cc11f8ce90006)) (q (w 0xc7c1e08b72830b 0x1408b82c5066e 0x11b405580bd0f5e 0x98c26b87d309d2) (w 0x140429986f31362 0xc4c65c802d0be6 0xc1ef83d513f6 0xfdc4f8400582da))) (q (q (w 0x21c40ed81d30f4e 0xea41d2832707ba 0xf7c26b824f04fa 0x13a41c980c90122) (w 0xf7c26b853105a6 0x33a4130825d047e 0x5b40018185000a 0xf7c22d84ee800b)) (q (w 0x31f205ec0050006 0x1c8c281807d1726 0x10dc1a5407d8346 0x9e42e582bf04d2) (w 0x93c1ef845b042a 0x33a400280030122 0x228a001c0bd02da 0x317405140059472))))))))) (q (q (q (q (q (q (q (q (w 0x35640168cb90147 0x38406e40bd98ba 0xa3c7158b79000a 0xc2bc802d071e) (w 0xc05e801d18ba 0xb92002c1110122 0x120421940e18382 0xacc15c80790022)) (q (w 0x19e453d8aef04fe 0x7a400241178bb6 0x2f3c00140058006 0x50a0b6c091003a) (w 0x61604882ff02ea 0x5c465c82050a01 0x1400181e90367 0xc0b68001030a))) (q (q (w 0x4cc2278398842f 0x24400585250182 0x1ff419183548453 0x1ce471588e311d2) (w 0x40b883bd0806 0x60f48003000a 0x5b60b68003042e 0x81447a82a11249)) (q (w 0x21c4c4421782e2 0x364c1de83051c52 0x7a40b880878af2 0x5b6001800502da) (w 0x24417f838d0151 0x29c1bf89bc8153 0xbfc0f482770092 0xce405480911ab2)))) (q (q (q (w 0x1854374852f0dd6 0x140b6839f0006 0x7400080028153 0x1410c80910152) (w 0x60b686f702da 0x161ef85611971 0xf7c2f18d2f09dd 0x32e428286428153)) (q (w 0xf7c33f87c502db 0xf7c20180a909de 0x60018001000a 0xe2002c6230609) (w 0x35408040398316 0xc542ac80c50862 0x2adc5d48c6b1a62 0x2a633685dd186e))) (q (q (w 0x12414c89db0c99 0x18d43748d1f0a5e 0x24417f81850c2a 0xd4c2648a4681ab) (w 0x22cc5f3889a8203 0x35c212418b91be 0x347c18782cf01a6 0xafc09d42198122)) (q (w 0x220460088ae8277 0x4ec117c911118a 0xfc404982190316 0x113c43685050bae) (w 0x16ec305860d04ae 0x19b434c83df0be6 0xd4a136c0030152 0x2e4049838f0276))))) (q (q (q (q (w 0x1a641ef85f30b76 0x12a45d7428f8006 0x22cc44d83c907c6 0x1a64080813b11be) (w 0x167c25942998a5e 0x28cc2a587e7176a 0xa6448888c5115e 0x1ba40a4828f0126)) (q (w 0x3541368615136e 0x2a41ef85f30b76 0x4da06ac0010006 0x52612b81331b96) (w 0x374c12085590021 0x52612b814900f2 0xf7c1cd847307dd 0xad467980d28483))) (q (q (w 0x24468f80790732 0x5ac099801084af 0x16240cf80d7055e 0x13540f28d1f04ae) (w 0x4ce04883df04ee 0x197c34181490425 0x41428181a30016 0x40a099c1750266)) (q (w 0x5c408084c9148e 0x8840a4860c8203 0x4cc114800b0cbe 0xd520a4c3eb02ea) (w 0x5cc5918c69138e 0x5c4080850101fa 0x8c20b5c0010dd2 0x2fc0288cc71bee)))) (q (q (q (w 0x95c15a81cb19e6 0x153c2a9862b0732 0x14bc376833902d6 0xc3412080930292) (w 0x6141ef80d50002 0x2320a4c0910006 0x7541b280210666 0x4040b580fd06a6)) (q (w 0x38a010c00102e2 0xc3c28181a3165e 0x1ec117408d8122 0x2a6c27e83f10316) (w 0x15d402983df011a 0x40c03d84888203 0x15d4080800b0a5e 0x6140a480930042))) (q (q (w 0xc1ef80d50002 0x52606083988207 0xe7c01f800b0cbe 0x1ba429786eb0672) (w 0x3da0b5c0910c2a 0xbfc02482eb0a4e 0x24c0b584930042 0x1ba4297872d00ba)) (q (w 0xc1ef81030c2a 0x8604880d50002 0x2c080830b09bd 0x24c0b58021071a) (w 0x18541cf86e90a5e 0x35400080030206 0x14bc01540218122 0x4ec474402b8c96)))))) (q (q (q (q (q (w 0x4061f183ce81ab 0x56447d88f101ea 0x40e67a86e90dd6 0x98c26b80230271) (w 0x32e40bf85390dda 0x11c45518dca8047 0x3714305860d049a 0x8c3998587171e)) (q (w 0x19b401082d105fe 0x8e04880030222 0x237a0b5ca7311e1 0x1a642dd813b14e6) (w 0x5ac62f853909ae 0x8c2f984d70a72 0x8400181110002 0x23ea011c0210dee))) (q (q (w 0xc2dd894301aa 0x35601085f3199a 0x6a465c8b970a01 0x7d406a845d02d7) (w 0xc00080230042 0x3dc3408c6a82e7 0x149c64389bd0c9a 0x3540bac09105fe)) (q (w 0x8c00081730926 0x5b42e840d58006 0x124c0ba80d50cfe 0x8c001802102e6) (w 0x188c5ab40218002 0x3563f180e68047 0x1bac0ac88f90b3a 0x5b60168b570af2)))) (q (q (q (w 0xb4722841f062d 0x26bc223873082e7 0x67433c814b0c9a 0x1ccc17f85870b2a) (w 0xf8c6df417f8122 0x84000807b11be 0x6a64408b488317 0x5cc2ba817f0315)) (q (w 0x5b40d480090a5e 0x14e400180010042 0x2601080030012 0x2b9c1b08ab30295) (w 0x1e820c5c09102e7 0xbb44de84fd06f6 0x14920eac09105fe 0x75407c80f71aba))) (q (q (w 0xbfc0c584930a4e 0x31bc001807b072a 0x4020c5c0910aea 0x79601689790896) (w 0x1c0c1ca836115cd 0x24410381e512b6 0x1ba4297818a8443 0x31bc043816d005a)) (q (w 0x14e400480210002 0x6010802d0dd2 0x41ef802109dd 0x1bb42fa84f08003) (w 0x276c643864c8013 0x85a010c09105fe 0x280c294416d9346 0x68c281808d0b22))))) (q (q (q (q (w 0x1ee03d8268811b 0x9a2010c5db0041 0x2c8c01080dd81ba 0xc0f4823d047e) (w 0x3002010c00119d2 0x132401d8203157a 0x754078826100a2 0x8fc59180dd046a)) (q (w 0x1c3206ec359047a 0x153c04b84f11a3e 0xbfc0bf82a70a5e 0x15d403d80910e66) (w 0x1ee1ac823d01ba 0xec10181d900d9 0x9f413080510192 0xe241ac82350d32))) (q (q (w 0x37841ae8b9702c6 0xee11a835909ae 0x9a415f88450275 0x1ec1d284d70076) (w 0xc2dd8021046a 0x434c823d19d2 0xee20182968043 0xb9c0d281fd04dd)) (q (w 0x2f3c01d852104ee 0x356420181e903aa 0x6141cf809105fe 0xc12e823d032e) (w 0x1e0a01dc0010042 0x256c4ce864b03a6 0xc01d806d84d2 0xee000823d19d2)))) (q (q (q (w 0xefc10e81c11485 0x159c29885350192 0x2f3c11f82d304c2 0x57426b827d03d2) (w 0x80c5e28c1f001a 0x8f467480031ab2 0xec000802104ba 0x8f4674800300da)) (q (w 0x1284294403b8002 0xb3c68f844f0092 0x2c7c0de80c70a5e 0x18541cf8bb50fce) (w 0xd6404882ff030a 0xec11a823d032e 0xc000802104ba 0x5d40fa84928093))) (q (q (w 0x1240c9800300db 0x8f4010825d0076 0x17c5f840498002 0x4bc0d7823904aa) (w 0x6bc195405f857e 0x17c0f3851704ca 0x5343b987870f1a 0x274c32581190112)) (q (w 0x256c4ce8b791902 0xa0415f8ba7154e 0xc5e2804904d2 0xec11e8ce904fa) (w 0x86000802104ba 0x2d1c13c403b8222 0x1261ef85e31a5e 0x1e409682510255))))))) (q (q (q (q (q (q (w 0xd8c1cf8477043a 0x29145b1860d01be 0x8fc0e985050876 0x117433f8783043e) (w 0x1b3c19383430b3e 0x9a415f83df04fa 0x98426b840319d2 0xf7c0008003003a)) (q (w 0x9a415f80490122 0x33a400180210e12 0xe9201dc0010076 0x264c1ef834308ba) (w 0x1c2413482bf07be 0x8401d823519d2 0x6c2000c0030002 0x229445788a30de6))) (q (q (w 0x1a40a240038fd2 0xbf43cb85430ffa 0x8645288af1146 0x15e201dc6710825) (w 0x2b405f40498a86 0x9fc23b84510732 0xec15d86c1094e 0xe84381405f8122)) (q (w 0x2484495850b00d2 0xec02f864b0092 0x3e400884870986 0xf4c2f3837909fa) (w 0x1854585405f8196 0x130c33886c080f7 0x24461484de8113 0x15e403d8088812f)))) (q (q (q (w 0x20145f2823a80f7 0x17c29c802100f6 0x81c16885e70196 0xde404b84870576) (w 0x17e1c0865e8043 0x1ee54c804912c5 0xe6403b8bd300be 0x129406980c5026e)) (q (w 0x74c27e83f1080a 0x25c44280f1014a 0x89a03bc09106f2 0x1c407b82e7038e) (w 0x132427a84f7080a 0x25c15d82f300ee 0x4049802106f2 0xda449040718122))) (q (q (w 0x22410281308113 0x844fd8071001e 0x1ea010c0930002 0xfc457484a50c26) (w 0x2c540e981b909fa 0x22140788a550606 0x122038c0910042 0x2ff414e844d031e)) (q (w 0x298404b8981052a 0x22e417d88a280f7 0x10c40b089b68113 0x19c422a82e9071a) (w 0x224048807b0092 0x24c00082f300e2 0xbec46240718042 0x27ec0448003040a))))) (q (q (q (q (w 0xc07e80b68007 0x4010807113f6 0x15ac19440038126 0x1c60b08aea8043) (w 0x1ee22a8431071a 0x2960e18aa706a5 0x1c621880710a49 0x2b622b8ae90279)) (q (w 0xc1c0b089b714e1 0x2fe05684310a4a 0x13f468f810f0e3d 0x1c4206844f09ea) (w 0x32e048801b00f6 0x32c32583290e05 0x24c052856b017e 0xc00e89fb01fa))) (q (q (w 0x39941b540bf8122 0x166c1b7897f09e2 0x24d41c788ef1102 0x1bcc05f80cb93f6) (w 0x24c00180fd003a 0xb8a05fc0490122 0xfd41b2817b03c2 0x31fc7318067015e)) (q (w 0x238c1fe859b0cca 0x24844ab892b120a 0x3f400e89fb017e 0x24410380030126) (w 0x37643e82a8817f 0x2c8c37988a50fd2 0x23943fa80dc81bf 0x1bcc59180df05f2)))) (q (q (q (w 0x238c17c88a281bb 0x3765c280dd01bf 0x3f405f89fb016d 0xc049800101ba) (w 0x2b60568070817f 0x13f407781d11b95 0x1ec056801b081a 0x8601087028037)) (q (w 0x124010864b0035 0x24c37980cb014a 0x225c00e89fb01fa 0x24405f80030002) (w 0x24840ca892a8037 0xc04989fb0036 0xbdc471401b817e 0x198c00d40939172))) (q (q (w 0x225c07e83970126 0xe0008003017e 0x198c10282fb0fd9 0x227417c88dc8037) (w 0x1c0c519865c815b 0xe340a78a9906c2 0x1ba4375852f0672 0xaec116873303ae)) (q (w 0x32e40488379012e 0x2fe00182bb045a 0x24439982a70719 0x24d44408cdc8197) (w 0x3941bc851d017e 0x1ccc00082f3045a 0x180a05fc2bb0006 0x18aa06ec0910c36)))))) (q (q (q (q (q (w 0x39ac0428b031896 0x37439989d90512 0x265c32e40f18122 0x89c15581bd1532) (w 0xe4438189e1053e 0x53c0ce83611b52 0x1bac29783390b2a 0x1ccc00082f30dd2)) (q (w 0xc02885c90576 0x1440e68b850122 0x417980dd01e2 0x39aa078c0bf0006) (w 0x192c381836102ca 0x3e63998967010a 0xbe400781b111c9 0x344c2748027016e))) (q (q (w 0x2e1426b853901f2 0xbcc05f80f101ba 0xeca007c0030002 0x80205fc6c519a2) (w 0x1e44c08447016a 0xacc15c839d012e 0x14bc19c8595017e 0x417986e90dd6)) (q (w 0x120c03a85870e66 0x2d6048810903ae 0x2fe46282fb115d 0x347c1e3809f166d) (w 0x25445c4803108fe 0x13c27f8289182e 0x25a04fc0910712 0x8b435e82b30ce2)))) (q (q (q (w 0x120c65c8615036a 0xe2405f80b5013e 0x1ccc00082f30b0e 0x2d6048800f0006) (w 0x347c1b080631839 0x118c15983bb0772 0x14c031c12101de 0xe5c00e85030346)) (q (w 0xbcc00780b5112e 0x24400187330002 0x36a414f81268007 0x24468f86b31b42) (w 0x244260824e801f 0x15b403340b58006 0x9f411f887d0e0a 0x80c06e80fd047a))) (q (q (w 0x2d4134828105ee 0x33a4127800105e6 0x33a05ac003047a 0x2c8c08f81df0f5a) (w 0x33a411f806910fa 0x166c17c8269047a 0x2d413082fb0406 0x33e001824f0002)) (q (w 0x1ccc07283790a39 0x9a415d82f3019e 0x98417d820305f2 0x3c60018001016a) (w 0x1ccc55682250d85 0x89c0de832081f3 0x3e413c8a5d03a6 0xaec39980e50b0e))))) (q (q (q (q (w 0x244127823d046a 0x80c13480f1019e 0x2d413082fb05f2 0xe00082f30006) (w 0x2d610182fb04c1 0xa067c6470121 0x7ec07b40bd817a 0x19344c089bd15e6)) (q (w 0x34f427a40f18122 0x33c05e84c901e2 0x2d4001800105e6 0xc0008d49019e) (w 0x3dc22289ae817b 0x102c53581d50296 0x33e04881430cee 0xc00082f3017a))) (q (q (w 0x3c62ee89da817b 0x34c0628cb90ab1 0x102427e40c58122 0x30dc00840c5818a) (w 0x17740c380f1018a 0x31604882bb0026 0x3c604881ef13f9 0xab41f887451375)) (q (w 0x15b413c84fd12b6 0xd644df87050152 0x8fc1348281046a 0x3c410380c519d2) (w 0x4c07e800105e6 0x3ac02340a98122 0x11e2ee80a901de 0xd4449e888110b9)))) (q (q (q (w 0x4c06e80470332 0xc05e800105e6 0x19e456140478122 0x9a417c82608153) (w 0x282419c843c818b 0x100405481890302 0x317420180c50b1a 0x11c00180910002)) (q (w 0x9ac18a40a9817a 0x13244ed80110b1a 0x1774054805103e6 0x11c00182f301e2) (w 0x9d466d40a98002 0x1b1c336867904fe 0x1442e482310d8a 0x11c054873303d2))) (q (q (w 0x417985dd0576 0x9a2023c0910006 0x1832054c20305ee 0x35c16689b70432) (w 0x440cd80ef0236 0xf8422b844f04f6 0x17cc336807b00e2 0x15ac4e380490042)) (q (w 0x1a64052801b0ada 0x3f41cb852d0b76 0x74029800305e6 0x11c04980a9112e) (w 0xe0488001017a 0x1ccc0d1850300c5 0xe5c00e80530006 0x41798047112e)))))))) (q (q (q (q (q (w 0x237a001c091017a 0x5b403b401b85f2 0x2e0c1b0870303ee 0xc0b8800105e6) (w 0x27ec0338312808f 0xd94382856b0ada 0x5c41d6831b063a 0x11e023800301fa)) (q (w 0x1261278281070d 0x18e37981f11471 0x27bc61c84990b69 0x9740fb833f0b36) (w 0x47c0ae87ad00c6 0x25c2438313097a 0x103c168820706f2 0xc6c4fd83ad1646))) (q (q (w 0x93a031c00302e2 0x2bcc3974067870e 0x7b41bc80970992 0xc0488051092e) (w 0xe2a031c04700c6 0x18c03bc31d05f2 0x11e0018001008e 0x5c2031cd3d1abd)) (q (w 0x244023800302e6 0x5b401c8086817b 0x5c4000801d018a 0x24405e80470006) (w 0x58438f81c481d7 0x174099825702ce 0x24468f83ef007e 0x197c015860a80bb)))) (q (q (q (w 0x2bd401f402b889e 0x21c02e802b0c2a 0x11c05e817102da 0xae048800301d6) (w 0x274c5e284b90839 0xd6412e82091646 0xac11f8281046a 0x5c410380fd077a)) (q (w 0xae00180eb017a 0x11e33182f90115 0x37c2a18a0116f9 0xc000802b018a) (w 0x524218402b817a 0xe3422a85530a9e 0x152c0b4408b8122 0x22c04a8e4b1b26))) (q (q (w 0x121c4fd835f12be 0x5f424c408b9956 0xc841c384bd15da 0x8f411a81f7078a) (w 0x121c28e808b049e 0x81c1bc80970132 0xc1d6838905a2 0xd7c488408b8056)) (q (w 0x5ec30b83f48133 0x12f4106859b18fe 0x257c55383651cc6 0x188c1e786ea817b) (w 0x37e49780f507c6 0x398c06f80bd1595 0x12411e40bd93f6 0x1dc0098099017a))))) (q (q (q (q (w 0xc00083ad063a 0x22c0158575040e 0x2b400040498122 0x18c55981a880ef) (w 0x2b9c1b08d4f03ea 0x18e0248d590122 0x18c1ac806d0521 0x18e02480031ab2)) (q (w 0x4c02e854f0cbd 0x8846c9405d8122 0x204405b8e6300ba 0x40c07e80490056) (w 0x2440098003040e 0x398c0f2895a8117 0xa8402e83951b26 0x81c081808b0046))) (q (q (w 0x4c03180490056 0xf3a045c0910006 0x1bac500833d0a96 0x22044a18623015b) (w 0x81c001808b1202 0x2b8a045c0910026 0x144c055832b04aa 0x58c5398de1028a)) (q (w 0x274c02e84d7001a 0xafc3828291199e 0xa041ac825d046a 0x9f4674823d04d2) (w 0x124031802b0116 0x3604880030026 0xf3c1f1801b113d 0x2804375854d0a96)))) (q (q (q (w 0x6e5be80c50c46 0x1a8c3dd8659096d 0x2f1419a80bb0d3e 0x15342a5833b16ae) (w 0x188c500840f0dd6 0x31403b8b7d0036 0x15d4031800d170a 0xc00082070056)) (q (w 0x323417d80a0801b 0x69c00e401b816a 0x1304189402b8122 0x173a024c0910006) (w 0x1c0c32580491a7a 0x41798b8306c2 0xac006849302e2 0x6540b840498006))) (q (q (w 0x29c5c3834880bb 0x183468f822b04e2 0xc4c2e8850500be 0x271c010864b00ba) (w 0x24c0238087014a 0xac24980490152 0x5c4006800105e6 0x3f400183bd04ee)) (q (w 0x7440c240218122 0x6c0b68087008f 0x8405a88970112 0xc006800102e2) (w 0x43 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,12483239992),(1,139654151487609),(2,1080987064260730973),(4,37782326406177683235241988),(5,14765211738),(6,139650460360825),(7,628946386556162050368524959913),(8,13825851550),(9,110513066680473),(10,140203437547703),(11,54709723211336026663592027),(12,878288799226093659),(13,72544035435839965681885241),(14,905323592807555193),(15,8707921675709484277850),(16,139653010636921),(17,8389533701),(18,2804103279580172009500),(20,3800358079344857653273),(21,13490135161),(22,15704498285),(23,8892407134146174615712),(24,14832476251),(25,32040150196007318933921822),(26,117269937064237232757907514),(27,1062978720179282093),(28,8671010156670545633370),(29,8892389103803538391130),(30,69825901027375),(31,594282856382804848253833912473),(32,13825990843),(33,4685981954812540305463),(35,8671010146771115188314),(37,145140367032329),(38,633898146602668157318406266970),(39,11275534473),(40,13423018121),(41,13423149193),(42,1013414382313660506),(43,1015928),(44,77379554418014326361620654),(45,2877975834164675854366),(48,1769965235990765572),(50,72542264363746459019337782),(51,1144046262183493694),(52,8523669551),(53,69826572542026),(54,1080993118688968887),(55,970578844264804520998457384985),(56,1085498367852232794),(57,72846304036459740625084525),(58,1085491217536622682),(60,13691617436),(61,1085498367852273754),(62,1148549861475942553),(63,102266796179507),(64,13422649380),(65,4685954933214776082436),(66,1085497267669508265),(68,8264898033330282037305),(70,4868335444392378937074729861840986),(71,140203236188329),(72,180),(74,131957099831388),(75,13825925294),(76,1144046262184116296),(77,633898146602668154568419270832),(78,127006143865001),(79,72846082571939269527797851),(81,8892371085555127353434),(84,819747499480653881),(85,1747438439814627332),(86,4612194984563472556072),(87,31133455759226106819182620),(88,69521536590522534925131928),(89,9445746380121671278745),(90,756688308604444729),(92,1085496717913301082),(93,1769956437951479812),(94,5152326320064228016459858701639720),(95,9371702677753190883385),(96,10403119253),(97,13422755909),(98,819738703387631673),(101,8892389113149387112538),(103,1085494518890299575),(104,109959216726114),(105,873797844385079445),(106,37782547843663913124331524),(108,68727060832329),(109,21103786617740532383811219436322652164),(110,1085491217603829913),(112,22971841336686267743830020),(113,123705327009928),(114,9445746376822800908447),(115,37782547767102719459033092),(116,594281042625000917852390137969),(118,69826169806927),(120,1085494516138713251),(121,72846340961486280783634522),(123,106664910143639),(125,819744752983539863),(127,9445786911418738999479),(128,3984839033629211688988),(130,123708883976345),(131,4612095887778813149188),(133,118757524676745),(134,855784545655660693),(136,2089201),(137,1085496715363180634),(138,1040424430977105974),(139,72846414748463126317088904),(142,65289152424652422851592345),(148,1080992561953210410),(154,77380144857966264375320777),(156,562999985160159236),(159,102815008776282),(160,873801142919979098),(161,127007418941623),(162,213860246470686),(163,8523292081196144902306),(166,217708537167902),(167,9445818437715709305001),(168,4685954936512438550582),(169,31240590178783520632485323019139612676),(170,846779542806470747),(173,633898146676455130863257477283),(174,215509513912350),(175,106665380077737),(177,6107537481),(181,1080987069294026843),(183,127008694100121),(184,139654084690046),(187,972877035851686024),(188,8389353496),(193,77380144848956313455468713),(198,1008875044061716571),(199,1071985917018062938),(203,1053912140115484762),(212,1144042961635360893),(217,9372026976508712804356),(219,1751936541212688388),(231,1058466871261904986),(234,15503646870),(235,15101141175),(237,1769950939722170372),(241,1080932637562593304),(242,4868357721265763476453154470821916),(244,15503990985),(245,1085496715430551642),(251,1144046262183493743),(252,1044962118888358051),(255,819750800968704162),(257,11275305000),(258,572025878663094276),(261,3984857048028191006761),(263,17046683768),(264,131953275003048),(265,39881627104113766640356597568703381664),(266,1080992568865423471),(268,8670888555631577694361),(269,109959216767083),(273,213860581916676),(275,72844569826326987182211224),(278,8892344054061288366189),(282,13422788680),(283,153825576596613297182540045960594323554308),(286,17046683772),(287,15033401440),(291,2804202359321729925138),(293,109959216726123),(295,15436054630),(302,16107143280),(304,10201563160),(307,140202765697050),(308,12214829110),(313,76775645059173300806574261),(315,141304291786976),(316,15704490090),(318,1015813),(319,15906717853),(322,16108044397),(323,1769974031748055044),(324,132506252288159),(325,1058469620040958042),(326,255045269653344727558401540100),(328,131957099823172),(329,127558852419759),(333,1747458785141817348),(337,6693509638619974900721425469423658),(338,101553901355201108105232404),(339,633898146565729628224159653978),(344,102816686727327),(347,72846340749793457857699976),(350,140203505017019),(356,8634112154477198827644),(362,72846562340419668203036763),(363,7181017129),(364,109959216726119),(365,745549),(368,139654084739192),(370,2804179850669911670788),(375,1053968765165731951),(386,131956428636253),(388,307038147393944822736010575876),(392,6936791018366443921556),(394,106663500832919),(395,128657893703773),(397,1144046262184312928),(398,1144046262183968822),(400,126452159291428),(401,69825498677327),(402,131957099823140),(406,990898583200088154),(408,131957301969117),(416,120960172187738),(419,129205368479917),(423,102816619602077),(427,310772565826306066),(428,13422788677),(429,71637488735172819424575637),(430,13422518292),(431,1080990367828926536),(439,8389410861),(444,12282355881),(449,842274297670394025),(451,1144046255069782078),(452,15100993689),(453,1144046262183723032),(455,139653010145373),(459,9371765736944067092537),(460,918833841128571028),(465,9372026976508645695561),(466,15033131081),(467,131957100445820),(470,1144046262184001594),(471,50033282228249),(475,77380107901401330940829864),(482,1080990362929954910),(485,2576101250941131395784070798860322),(486,113262248517801),(487,3984839030880432619548),(488,14352138905327814238238),(489,110514274754729),(491,140200283398313),(492,4899495972),(495,2089050),(500,27808319315341636364550148),(508,1468229558850871362),(522,5369307206),(523,918837140468916378),(524,101553901350688712183808008),(525,508957890351538224),(527,7248633929),(540,572018732441542747),(542,128657893859388),(549,8389238857),(550,8486376073401455673506),(551,129206375243866),(554,129206509461594),(555,129206240960602),(557,17114685665),(561,1085491216932651161),(581,990861744594051162),(582,3800308532600990146585),(585,131957033337000),(587,131957033582792),(591,15436021862),(597,10201530392),(603,12396644407632502292552),(612,123159866572952),(615,13422755912),(626,16107110512),(627,62129588461610),(636,129206509404355),(637,12214796342),(640,1080987064260730976),(642,100067035119783),(646,15704457322),(654,123708548432030),(655,15033368672),(658,14765604954),(659,1044962119492493475),(660,120959836307546),(662,837769597523804217),(671,1044962120230682792),(679,123709890863194),(700,15704498268),(702,11275272232),(704,8855509139100055961766),(721,8301877106917078532249),(722,15101190345),(724,17114734775),(726,14647084127631670812676),(727,1080992561818959981),(734,837769594302906450),(739,15704457325),(740,8892344068355275432072),(751,8634121188614757245090),(758,109959216595026),(763,1013420429224910969),(764,6715186865960832000041),(769,8892344056810604667033),(771,130306960507067),(782,876621),(784,120958829715546),(789,123709890592858),(815,129207381893210),(818,69825901379663),(828,132507192058014),(839,126452226678852),(861,572010485164269593),(881,8707921675158453280930),(960,1058449279075852442),(978,3187015),(983,3187019),(1003,17114603703),(1009,6577430605),(1011,7248355348),(1022,69825498677279),(1041,6936804533558204465189),(1045,130857655943341),(1058,7181320242),(1070,7248633924),(1078,11476992165),(1080,140200014946470),(1086,69825901371471),(1096,9445818436616130519200),(1098,9999974468),(1099,819747501359702073),(1192,72846082639502610794053768),(1195,123158724870213),(1197,69826370822199),(1203,1085498367181136041),(1215,6577119251),(1216,104465887043750),(1226,7248601124),(1233,745477),(1236,5),(1237,6912770084),(1243,132507057873052),(1244,9445818436615727816864),(1248,140200283381914),(1255,8389484612),(1264,113262516822174),(1271,69826572509222),(1272,6912786470),(1277,1884165),(1280,8389533788),(1289,6174613540),(1294,129758144356522),(1298,140200014946457),(1308,8389492833),(1310,14832083052),(1315,972847342460272695),(1324,68726054035529),(1328,13825990839),(1335,69826572542046),(1355,15906611325),(1356,15705358435),(1357,100065961246871),(1364,69826169856094),(1367,12483231802),(1383,1040438728521400472),(1389,7248601161),(1397,1085498367852232860),(1398,7382818854),(1407,1058450378654703779),(1414,855787295844130979),(1421,9445818464106941358256),(1425,69825498406943),(1426,69825498374175),(1445,1153024871250722991),(1451,884741),(1470,8855256894083771007033),(1471,572015983460802601),(1482,53332421525577),(1483,6510305353),(1488,1144046255204180077),(1494,130857387450534),(1496,69826572542014),(1498,7248355364),(1503,7584178249),(1505,5503524884),(1511,127007083389081),(1522,8389091373),(1529,8892344056810604724377),(1534,855785096552505507),(1536,328801260268757017),(1551,69826572410959),(1554,69825901322319),(1560,17114603710),(1578,8301863583471933489288),(1582,132506923622601),(1588,69826572460111),(1593,104466155479210),(1601,56826302738952798155849876),(1605,12550856857),(1608,140203504820414),(1616,69826169856062),(1618,8389353540),(1625,127558852665547),(1628,8389492827),(1631,8389484580),(1638,8389533787),(1639,69826572116015),(1642,94569275646117),(1651,1053952272356966436),(1657,71335294173754012357468323),(1661,1080966173539655738),(1666,62127306285097),(1674,563012082002894916),(1677,1044962120968954014),(1679,13691756725),(1700,132506654793897),(1702,103366643867802),(1708,127007083389097),(1710,1044962120767660190),(1715,3579082712253777256456),(1730,8892402629996791333040),(1737,131957099831356),(1752,71335294173757310892351652),(1761,140200014897321),(1776,5503483933),(1778,77379517452468584166269083),(1812,1053965466496483421),(1817,8633923006041897058458),(1820,132506252345497),(1826,1008916276083138632),(1840,103366643867818),(1841,8389091357),(1842,8389410893),(1845,1153054010859290825),(1846,132506252288153),(1858,1058458075168956597)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2471589 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xc741af82f70179 0xe242fb83970152 0x340018001075a 0x12604880210aea) (w 0x17634084551055 0x41202fc3890041 0x18ac20581c903f2 0x244281808d09ea)) (q (w 0x7e416583b080c7 0x2440088d1b0526 0x192c4ad806480ef 0x18c03b840b0b9e) (w 0x38c091811d01de 0x840d1850302de 0xe5c29682f30092 0x124c02980010152))) (q (q (w 0xc006805f003a 0x14bc1a040498122 0x754293857901ee 0x50c0f4849300da) (w 0x2f944d1813880bf 0x22fa032c00319f6 0x17a03bc8a905f6 0x2d444b801b00ca)) (q (w 0xbcc0108049017e 0xe00680030002 0x16a41ef85390129 0x370c1be80971922) (w 0x854576400d8006 0x25c648800d049e 0x21c40e9837d1b86 0x244001808f0b52)))) (q (q (q (w 0x6e0888002801b 0x1f4001816b07bd 0x244009801b0006 0x14e450081e28043) (w 0xc02fc3df0093 0x135c5ca823e80cb 0x8411a807d010f 0x6c009800307be)) (q (w 0x4445be40218122 0xf7c06285391402 0x4010800d0006 0x3f400d8064801b) (w 0x6c51280a88037 0x24400680030002 0x44450080768037 0x2d41ef80890a66))) (q (q (w 0x4006801b0006 0x400d88970fae 0x322c000c003001a 0x2441a281ea8007) (w 0xf3a00dc001001b 0x28e42a6854b12ae 0x8621e802d0af2 0x84032c1790035)) (q (w 0x1c846f24021840e 0xaec1a289c106ee 0x151444a40778122 0xf440de80ab059e) (w 0x217430e80810c3e 0x2c94006827901da 0x8d411f8359074a 0x8413e823d04d2))))) (q (q (q (q (w 0x4c301800300ee 0x4187834501fa 0x56407340038122 0x15e454c86eb0fc6) (w 0x27ec0008319005a 0x320c371810c8043 0x841a38aff136e 0x741b8834f179e)) (q (w 0x4001830f068a 0x296417240778122 0x564714859d06de 0x15e421e8b571c8a) (w 0xc64032807d805a 0xdd423140658002 0x68c3998891076a 0x3f403b80650113))) (q (q (w 0x244000830f068a 0x136c2a2824680cb 0x31c5e184f109b2 0x20430e81bd059e) (w 0x8fc1d2801b04f2 0x24411a8001068a 0x80c01583590112 0xc3c1a2800300ca)) (q (w 0x22001c0910002 0x418c862d07c6 0x2637686e904c6 0x2441a2803f003d) (w 0xd401e81448057 0xc8c0008319125e 0xc7431180358a86 0x28e43fe8c8b0dda)))) (q (q (q (w 0xc0b8831b0a86 0x268c0d9403f8002 0xc6403e803f0056 0x24400180130002) (w 0xc440858230807f 0x140c14581cb056a 0x125c048830f068a 0x401f80658056)) (q (w 0xfe04880130006 0x152c172825f19cd 0x15e46c98b570a9a 0x418c803f005a) (w 0x12404880030026 0x2ca01fc00301fa 0x17c01f40778e46 0x19a01fc00301fa))) (q (q (w 0x8fc1d181530056 0x81c187834501fa 0x4c11a825d04fa 0xae048823d0002) (w 0x17e048801300c9 0x196434d83f90829 0xa6c66780db0f4a 0xf642dd81150c4e)) (q (w 0xb3c0de8321176a 0x58c1ae8de1018e 0xa44015805f09ae 0xc3c1a28319047a) (w 0xc12e827d040e 0x4c01f823506b2 0x21a015c0910002 0xac1ef837700ee)))))) (q (q (q (q (q (w 0xd14009803f046a 0x3982009c0910002 0xd141b883b30422 0x2802015c091061e) (w 0x2201fc90b1c8a 0x17e18d89fb0a86 0x56417281c11171 0x2d5c51c86e9176a)) (q (w 0x17c00f86150dd6 0x24400083190896 0x7403e803f0092 0x3f418c82770056) (w 0x24400180130002 0x264074890a807f 0x25fc1f9824680bf 0x7742cd89ab13e2))) (q (q (w 0x3845da406587c6 0x24bc00f86150dd6 0xc6445f88e900ca 0x196048844b0002) (w 0x2ed4033c0e1079d 0xc6403286230dd6 0x19622583e30002 0xb46c9806719cd)) (q (w 0xc64004854d00ca 0x2622583e30002 0x17a011c0231021 0x7401181a30012) (w 0x4c000803f0b46 0x3f402480910006 0x66c00b40098006 0x84416783b101ae)))) (q (q (q (w 0x27041bb8c7310da 0x244187834507be 0x5742978060802f 0x8d45928ccf039e) (w 0x74134819718d2 0x8fc13b802b1696 0x80c13e830f068a 0x5c004823d04ba)) (q (w 0x24400080030026 0x12c4105841a807f 0x92410940498c4a 0x18540e785030cbe) (w 0x12418481570fce 0x15d413e80010a5e 0x12611a825d1a0a 0xd6402488231425))) (q (q (w 0x168c00e83a7046a 0xc3c1a2803f0346 0x4c00b80090406 0xfe04880010006) (w 0x9dc021802b04d1 0x8f412e8319047e 0xc00980170012 0x3152015c03f0002)) (q (w 0x14c11a8bc3018e 0xac0d185a3003a 0x5c004803f09ae 0x418780030026) (w 0x113c20b40038122 0x352004c529039e 0x564000831916ae 0x1ba4714859d0dd2))))) (q (q (q (q (w 0x24408980088027 0xb3404840098c56 0x761878090802f 0x242015c30d0121) (w 0xd14048403f8396 0x1261a680908087 0x24202fc2cf0121 0xbfc048406181ae)) (q (w 0x19e4dc809080cb 0x24203bc34f0121 0x3a14048407d9a3e 0x22615b8090810f) (w 0x242045c3990121 0x34c048408d828e 0x24e4e08090811f 0x24204accf30121))) (q (q (w 0x31cc0484099823a 0x2964c080908143 0x242053c1830121 0x53c04840a98b92) (w 0x2de15380908167 0x24200fc01f0121 0x5dc04840bd84e6 0x242c2a581008123)) (q (w 0xdb438240bf82b2 0x11fc0e740c78ae2 0x35341c184f90032 0xf341b8807702be) (w 0xac02182b1010e 0x1aec01a86ec8033 0x36c203bc501000a 0xfe021803f056a)))) (q (q (q (w 0xa2c0028a0100ed 0x345d0838b063a 0x185401f80190006 0x11b408340058002) (w 0x1bb42748263004e 0x135c29c80010632 0x282002c0050033 0x73a013c3730492)) (q (w 0x32e40008027147a 0x26dc04d4005800a 0x19c15d80590342 0x160028020807f) (w 0x6629c80190dd1 0x16002806787be 0x1de00080190019 0xd1c1218a1d0081))) (q (q (w 0xc745008034810f 0x9dc18d83b70d76 0x2e8400080430716 0xa2a01ac0030dd2) (w 0x1ba430a8035010e 0x9c0e7852f0dda 0x6403b80050002 0x33a002c0670042)) (q (w 0x2784050402180ca 0x173c2ef85d1080e 0x38cc09f81410cf2 0x642a582e504a2) (w 0xc642ee802b01e2 0x5645ab80010086 0x1401686eb0af2 0xb400986ea806b))))))) (q (q (q (q (q (q (w 0x914050401380ee 0x13f420580410022 0x2c5678a9b065a 0x8600080030042) (w 0xb9412f811719cd 0xc6400986210a96 0x5642978b570002 0x1401686eb0af2)) (q (w 0xc03b8035009e 0x6ac15140138032 0x2ac01287af000e 0x32fc2ce825f0fc6) (w 0xb45ab8317071e 0x2a5c0e7400782b2 0x1400c8027003e 0x79434f40258002))) (q (q (w 0x7a412d81a9017e 0x5642a5800705ca 0x940168d930af2 0x8c00083190032) (w 0x1e1038013000a 0x194060886d00bd 0xc0008d4d1cc2 0xc5c24583048033)) (q (w 0x1602011c52f02e2 0x346c27b80bd161a 0x50400c80fb1966 0x1884249800b1aba) (w 0xc01181e90a4a 0x364c19c80010a5e 0x1400980250af2 0x942bc8539000e)))) (q (q (q (w 0x1e0ad82d4800b 0x16404586771635 0xaec13f835b1696 0xc2ee80a70056) (w 0x152009c0010086 0x19c002402386ea 0x8fc21c801a800b 0x1a642f98005047a)) (q (w 0x44c3c080088037 0x641b880b2804b 0x8d2016c0010086 0xf7473580af0052) (w 0xcc0ed852f0a76 0x309401e80c702ba 0xb6c4bf85f304fa 0x1b3c160800304c2))) (q (q (w 0x10c01284d70b36 0x4399802d04d2 0xac01f4029800a 0xd639980270086) (w 0x1411e80290035 0x1a4146805a8053 0x16fc0be849513de 0x9741e281f7070e)) (q (w 0x8f413e80010632 0xfe002824f0b36 0x32840a8856d0519 0x8fc3328aed1552) (w 0x8f413e80010632 0x21202ac0050b36 0x6f404089950c2a 0x74c01582bb044e))))) (q (q (q (q (w 0x1540018aed0592 0xa413c823d05de 0xb4002824f007e 0x9e417780550e66) (w 0x8f4127803f0052 0x2342eb4029800a 0xd4016800703fe 0x19b400d8733004a)) (q (w 0xa400080270086 0x7c19881ce800f 0x8f411f81550037 0x401380290086) (w 0x10201fc005000e 0x73c303862b00ba 0x6200fc027003e 0x660008043013a))) (q (q (w 0x3784064829b050d 0x98413e835906ba 0x7a400284d70006 0x333c60f814502ba) (w 0x7c00c8269018e 0x8f4003825d007e 0x1e0148001000a 0xa9201fc5dd01e5)) (q (w 0x2ac2a28191019a 0x1ee401f820305ae 0x9a459280ed07a2 0x98413e80010032) (w 0x1a64014823d0006 0x1c13c861d047e 0xc6411f8083000a 0x9e411e827d0002)))) (q (q (q (w 0x1ee200cc005000e 0x10640df84e90446 0xd64040852f008a 0x18740f48021046a) (w 0x401180130406 0x9e4001826104fa 0x1ccc2ba8699000a 0x4e39980128043)) (q (w 0xd5c05d806f0469 0xb0c1f4853b03d2 0xc130827d0582 0x1426b85750d32) (w 0x8c01682688047 0x80c422861d05ae 0x1ccc01084d70026 0x1c13c80290032))) (q (q (w 0x6ac1e54013800a 0x29bc5d8828304a6 0xc94148812900d6 0x1c13c801304ba) (w 0x1411e80010632 0x240248024800f 0x4e08880068013 0x3244019809704d1)) (q (w 0x99c29885650ad2 0x30c413c83df047e 0x4941bb8279004e 0x8cc27380010126) (w 0x40218377065e 0x135c1d740198b36 0x1c00c824e8043 0x66002801304ba)))))) (q (q (q (q (q (w 0x1c00c82bd0001 0x5342988d668033 0x1a8c3288653096e 0x9643a2804b0d3e) (w 0x8dc0db82470f7a 0x6b41ee85ad0586 0xa445df884504d2 0x9e400a8285064a)) (q (w 0x418c80210032 0x4c12e84d704fa 0x14001826105b6 0x312009c00707be) (w 0x400980b507ae 0x60038003000a 0xec2bc400380ae 0xf4c1bc80970986))) (q (q (w 0xc28f85430006 0x19c403d40058002 0x171c1bc8097000f 0x127c00284cf15b6) (w 0x63c22640058002 0x19cc0528bfd052a 0x194003809714c2 0x1428f85430af2)) (q (w 0x2aa002c0010006 0xc4d48e6317ca 0xf4591887d028a 0x13ec001859b1cca) (w 0x127c1078aaf000a 0xa002c0010a3e 0x142a1800d0af2 0x1600080030a3e)))) (q (q (q (w 0x1d439989b70099 0x40eb824a800f 0x14003850d0b8e 0x115c05840078002) (w 0x37429280cb0016 0x14399802b016e 0x153c0074013800e 0x34439989671cd6)) (q (w 0x1c002849f0b36 0x3e00080130b8e 0xd9405c848d0955 0x2dfc28640138002) (w 0x15f4000849f0026 0x1c27d807f001e 0x4002820f155e 0x1ccc03280fe800f))) (q (q (w 0x1a3a007c0090086 0x400185a50186 0x10c39980b30082 0x4e00080090a1a) (w 0x13ec0098b7f0af9 0x1c004850d001e 0x424f820f000a 0x83c102851e800b)) (q (w 0x400289a90006 0xde428e82d8800f 0xac399822d01ca 0x2600180010576) (w 0x426b859b0b79 0x4e00085ec801f 0x1c24f8009001d 0x4a004c001000a))))) (q (q (q (q (w 0x135c29c8065013e 0x127c2cd85bd0006 0x2400284d7000e 0x416c40098002) (w 0x2cc2e380410b4a 0x10c399849f006a 0x11fc4a8400f8002 0xc41ff81a100f2)) (q (w 0x9c73580110b2e 0x13fc14484cd0e66 0x17e4032809e802b 0x39b402780150a1a) (w 0x56000849f0afa 0xc26b85390025 0x24007820f002a 0x4440008005000e))) (q (q (w 0x146a480a2800b 0x273c023850c800f 0x1428f80070186 0x19406780010006) (w 0x31742bc4007800a 0x4002851f0a86 0x1cc51c40098006 0x428f8009000a)) (q (w 0x335402f400f8006 0x26dc31b807d00c2 0x1414309860d089e 0x14336801d000e) (w 0x6ec22782188027 0x18400b808f15d6 0x86200ac0050cda 0x2bac306844f10da)))) (q (q (q (w 0x5e002866d136e 0x2440cf84f30235 0x175c5d68015002e 0x273c286866d0026) (w 0x30c002800f00a6 0xc000801d0012 0x345238aae8027 0x15f417a89cf0a1a)) (q (w 0x1c27d820f001e 0x132425580c307be 0x400180090026 0x1f415c8bf28013) (w 0x38e42c984cb0c56 0x1ccc00e81a30a06 0x19e40ce802e801b 0x22436386c50c56))) (q (q (w 0x177401582bb0152 0x7a400680510e66 0xfc4600400f800a 0x42558a9b09fa) (w 0x161418a84f68027 0xdc04a8d850022 0x2c31582b90c6e 0x115c227807d0026)) (q (w 0x133c336807108aa 0x15f4002800d03d2 0x107a006c001001e 0x30c006850d0b8e) (w 0x140f484cf000e 0x133a003c0010012 0x1428f8b9718ba 0x2600085c7000e)))))))) (q (q (q (q (w 0x4d40618ca5000d 0x19b430a80090e66 0x400180050b8e 0x1465c8006800b) (w 0x427240058006 0x41704007800a 0x116c0c64009800a 0xc003800107be)) (q (w 0x32e41ef400d8012 0x400280030b5e 0xa004c00d0012 0xe2006c0070c46) (w 0x2b2007c0091ab2 0x1c001800d040e 0x3c55780010186 0x7c28f40118002))) (q (q (w 0x4003800301b2 0x3c26780110012 0x3465c400f8002 0x147a006c003001e) (w 0x431181e91472 0x3e00380030012 0x68c00e80630131 0x4600480050a06)) (q (w 0x4c005852f1a29 0x15f4036853f0022 0x3424980530186 0xc26780d90a3e) (w 0x40028009000e 0x1c3118cb9001e 0x9c00d400b8006 0x24002800b003e)))) (q (w 0xe0038003199a 0xe00180010a19 0x1c001800f0435 0x2) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h26 h32 h42 h44 h50 h52 h58 h59 h61 h64 h96 h107 h111 h114 h122 h123 h125 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2471589 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3921,(R u1 Z5 1),(R u1 Z5 1)⟩,Z947,Z1778,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u7 Z292 7),Z4004,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u7 Z1122 7),(R u70 Z1950 70),Z2844⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4089,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1403,(R u107 Z2255 107),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u71 Z717 71),(R u96 Z1570 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3495⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3939,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z989,Z1830,Z2761⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4023,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1158,(R u71 Z1997 71),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z578,Z4141,Z578,Z578⟩,Z1439,(R (R Z2302 u61 61) u173 173),(R u96 Z3299 96)⟩,⟨(R u96 Z781 96),(R u96 Z1623 96),(R u57 (R u50 Z2497 50) 57),Z3611⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3962,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1037,(R Z1874 u5 5),(R Z2800 u114 114)⟩,⟨⟨(R u65 Z399 65),Z4045,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1231 57),Z2042,Z2908⟩,⟨⟨Z625,Z4163,Z625,Z625⟩,(R (R Z1503 u26 26) u32 32),(R u42 Z2340 42),Z3327⟩,⟨(R u50 Z858 50),(R u1 Z1647 1),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3749⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3980,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1076 6),(R u6 Z1912 6),Z2820⟩,⟨⟨Z480,Z4068,Z480,Z480⟩,(R (R Z1347 u59 59) u155 155),(R u42 Z2122 42),(R u122 Z3094 122)⟩,⟨(R u70 Z668 70),Z1534,(R Z2380 u106 106),Z3390⟩,⟨Z913,(R u50 Z1705 50),Z2682,Z3899⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3927,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z952,(R u107 Z1786 107),Z2742⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z4008,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1129 7),(R u7 Z1962 7),Z2849⟩,⟨⟨Z554,Z4108,Z554,Z554⟩,Z1409,(R u107 Z2259 107),Z3246⟩,⟨(R u71 Z729 71),Z1575,Z2475,Z3517⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3943,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z999,Z1837,Z2767⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4028,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1187 u32 32),Z2011,Z2888⟩,⟨⟨Z596,Z4145,Z596,Z596⟩,(R (R Z1453 u61 61) u157 157),(R (R Z2326 u111 111) u125 125),(R u96 Z3305 96)⟩,⟨(R u1 Z795 1),(R u96 Z1628 96),(R u57 Z2506 57),Z3645⟩⟩,⟨⟨⟨Z163,Z3968,Z163,Z163⟩,Z1045,Z1881,(R Z2805 u114 114)⟩,⟨⟨(R u42 Z425 42),(R Z4049 u26 26),(R u42 Z425 42),(R u42 Z425 42)⟩,(R u122 Z1310 122),Z2049,(R u57 Z2926 57)⟩,⟨⟨Z633,Z4167,Z633,Z633⟩,(R u96 Z1510 96),Z2345,Z3357⟩,⟨Z876,(R u1 Z1655 1),Z2627,Z3817⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z3984 u26 26),(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1091 70),(R u6 Z1921 6),Z2829⟩,⟨⟨Z501,Z4073,Z501,Z501⟩,(R (R Z1370 u89 89) u123 123),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u70 Z679 70),Z1550,Z2386,Z3424⟩,⟨Z924,(R Z1742 u114 114),Z2693,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3931,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z975 u52 52) u148 148),Z1800,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u71 Z308 71),Z4012,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1144 71),(R u7 Z1973 7),Z2855⟩,⟨⟨Z558,Z4112,Z558,Z558⟩,Z1415,Z2278,(R (R Z3261 u111 111) u125 125)⟩,⟨Z752,Z1586,(R Z2483 u111 111),Z3546⟩⟩,⟨⟨⟨Z88,(R Z3947 u26 26),Z88,Z88⟩,Z1003,Z1847,Z2777⟩,⟨⟨Z368,(R Z4032 u26 26),Z368,Z368⟩,Z1196,Z2023,Z2896⟩,⟨⟨Z609,Z4155,Z609,Z609⟩,(R (R Z1477 u89 89) u125 125),(R u42 Z2330 42),(R u96 Z3309 96)⟩,⟨(R u1 Z806 1),(R u96 Z1634 96),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3663⟩⟩,⟨⟨⟨Z189,Z3972,Z189,Z189⟩,Z1057,Z1889,Z2809⟩,⟨⟨Z448,(R Z4057 u26 26),Z448,Z448⟩,Z1322,Z2060,(R u122 (R u121 Z2973 121) 122)⟩,⟨(R u6 Z647 6),Z1516,Z2357,Z3376⟩,⟨(R Z897 u114 114),(R u65 Z1679 65),(R (R Z2642 u113 113) u123 123),Z3825⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3988,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1099 70),(R u70 Z1935 70),Z2835⟩,⟨⟨(R u107 Z510 107),Z4078,(R u107 Z510 107),(R u107 Z510 107)⟩,(R (R Z1374 u89 89) u123 123),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),(R u122 Z3196 122)⟩,⟨(R u7 Z695 7),(R u96 Z1561 96),Z2398,Z3445⟩,⟨Z929,Z1746,(R Z2699 u114 114),(R Z3907 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3935,(R u65 Z32 65),(R u65 Z32 65)⟩,Z979,(R (R (R Z1823 u44 44) u52 52) u164 164),Z2755⟩,⟨⟨(R u71 Z312 71),(R Z4016 u26 26),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1152 71),(R u7 Z1978 7),Z2859⟩,⟨⟨Z564,Z4136,Z564,Z564⟩,Z1428,(R (R Z2297 u61 61) u173 173),(R u96 Z3294 96)⟩,⟨Z769,(R u96 Z1618 96),Z2487,Z3598⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3951,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1027 u5 5),Z1851,Z2787⟩,⟨⟨(R u1 Z377 1),Z4040,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u96 Z1204 96),Z2034,Z2903⟩,⟨⟨Z616,Z4159,Z616,Z616⟩,Z1481,(R u42 Z2335 42),Z3318⟩,⟨(R u65 Z830 65),(R u96 Z1638 96),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3689⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3976,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1069 6),(R Z1900 u69 69),Z2814⟩,⟨⟨(R Z469 u106 106),(R Z4061 u26 26),(R Z469 u106 106),(R Z469 u106 106)⟩,Z1339,(R u57 (R u42 Z2072 42) 57),Z3052⟩,⟨(R u6 Z653 6),(R u96 Z1520 96),Z2365,Z3384⟩,⟨Z903,(R u50 Z1696 50),Z2678,Z3895⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3998,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1105,(R u70 Z1944 70),Z2839⟩,⟨⟨(R u107 Z519 107),Z4085,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1385,(R (R u107 (R Z2220 u105 105) 107) u123 123),(R u122 Z3203 122)⟩,⟨(R u7 Z703 7),(R u96 Z1565 96),Z2439,Z3472⟩,⟨Z937,(R Z1772 u43 43),Z2713,Z3911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3922,(R u1 Z15 1),(R u1 Z15 1)⟩,Z948,(R u107 Z1780 107),Z2729⟩,⟨⟨(R u7 Z294 7),Z4005,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u7 Z1124 7),(R u70 Z1951 70),Z2845⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z4104,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1404,(R u107 Z2256 107),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u71 Z720 71),Z1571,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3500⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3940,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z990,Z1832,(R u50 Z2764 50)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4024,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1163,(R u71 Z2000 71),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z579,Z4142,Z579,Z579⟩,Z1440,Z2311,(R u96 Z3300 96)⟩,⟨(R u96 Z784 96),(R u96 Z1625 96),(R u57 Z2499 57),Z3613⟩⟩,⟨⟨⟨Z141,Z3963,Z141,Z141⟩,Z1039,(R Z1875 u5 5),(R Z2801 u114 114)⟩,⟨⟨(R u65 Z405 65),Z4046,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1232 57),Z2043,Z2909⟩,⟨⟨(R Z627 u69 69),Z4164,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1507 u26 26) u32 32),(R u42 Z2341 42),Z3328⟩,⟨(R Z866 u26 26),(R u1 Z1649 1),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3754⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3981,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1077 6),(R u6 Z1915 6),Z2821⟩,⟨⟨Z486,Z4069,Z486,Z486⟩,(R (R Z1348 u59 59) u155 155),(R u42 Z2124 42),(R Z3103 u123 123)⟩,⟨(R u70 Z673 70),Z1545,(R Z2381 u106 106),Z3415⟩,⟨Z916,(R u50 (R u42 Z1707 42) 50),Z2683,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3928,(R u65 Z21 65),(R u65 Z21 65)⟩,Z963,(R u107 Z1789 107),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u71 Z301 71),Z4009,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1130 7),(R u7 Z1965 7),Z2850⟩,⟨⟨Z555,Z4109,Z555,Z555⟩,Z1410,Z2267,(R (R (R Z3258 u111 111) u123 123) u125 125)⟩,⟨(R Z735 u111 111),Z1576,Z2476,Z3519⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3944,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1000,Z1839,Z2768⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4029,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1189 u32 32),Z2016,Z2890⟩,⟨⟨Z599,Z4146,Z599,Z599⟩,(R (R Z1454 u61 61) u157 157),(R (R Z2327 u105 105) u125 125),(R u96 Z3306 96)⟩,⟨(R u1 Z798 1),(R u96 Z1630 96),(R u50 Z2547 50),Z3647⟩⟩,⟨⟨⟨Z164,Z3969,Z164,Z164⟩,Z1048,Z1883,Z2806⟩,⟨⟨(R u42 Z428 42),(R Z4051 u26 26),(R u42 Z428 42),(R u42 Z428 42)⟩,Z1312,Z2051,(R u57 Z2927 57)⟩,⟨(R u6 Z638 6),(R u96 Z1511 96),(R u42 Z2346 42),Z3372⟩,⟨Z882,(R u1 Z1658 1),Z2630,Z3820⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3985,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1093 70),(R u6 Z1923 6),Z2830⟩,⟨⟨(R u107 Z504 107),Z4074,(R u107 Z504 107),(R u107 Z504 107)⟩,(R (R Z1371 u89 89) u123 123),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z682,Z1552,Z2390,Z3425⟩,⟨Z925,(R (R Z1743 u106 106) u114 114),(R Z2694 u114 114),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3932,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z976 u52 52) u148 148),Z1806,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u71 Z309 71),Z4013,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1146 71),(R u7 Z1974 7),Z2856⟩,⟨⟨Z559,Z4132,Z559,Z559⟩,(R u96 Z1418 96),Z2280,(R (R Z3262 u111 111) u123 123)⟩,⟨(R Z760 u32 32),(R u96 Z1615 96),(R Z2484 u111 111),Z3548⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3948 u26 26),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1004,Z1848,Z2781⟩,⟨⟨(R u1 Z370 1),Z4033,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u96 Z1198 96),Z2025,Z2897⟩,⟨⟨Z610,Z4156,Z610,Z610⟩,(R Z1478 u125 125),Z2332,(R u96 Z3310 96)⟩,⟨(R Z814 u145 145),(R u96 Z1635 96),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3665⟩⟩,⟨⟨⟨Z190,Z3973,Z190,Z190⟩,(R u6 Z1063 6),Z1890,Z2810⟩,⟨⟨Z450,(R Z4058 u26 26),Z450,Z450⟩,Z1323,Z2061,(R u122 (R u121 Z2976 121) 122)⟩,⟨(R u6 Z648 6),Z1517,Z2358,Z3378⟩,⟨Z898,(R (R Z1687 u105 105) u113 113),(R (R Z2644 u113 113) u123 123),Z3854⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3991,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1100 70),(R u70 Z1938 70),Z2836⟩,⟨⟨Z512,Z4081,Z512,Z512⟩,Z1375,(R u107 Z2205 107),Z3198⟩,⟨(R u7 Z697 7),(R u96 Z1562 96),(R Z2404 u43 43),Z3446⟩,⟨Z931,Z1749,Z2700,(R Z3908 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3936,(R u65 Z33 65),(R u65 Z33 65)⟩,Z981,(R (R (R Z1824 u44 44) u52 52) u164 164),(R u50 Z2758 50)⟩,⟨⟨(R u71 Z313 71),Z4017,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1153 71),(R u71 Z1988 71),Z2862⟩,⟨⟨Z574,Z4137,Z574,Z574⟩,Z1429,(R (R Z2299 u61 61) u173 173),Z3295⟩,⟨(R u96 Z771 96),(R u96 Z1620 96),(R u57 (R u50 Z2490 50) 57),Z3602⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3955,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1032,Z1852,Z2788⟩,⟨⟨(R u1 Z379 1),Z4042,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u96 Z1207 96),Z2035,Z2904⟩,⟨⟨Z618,Z4160,Z618,Z618⟩,Z1490,(R u42 Z2336 42),Z3319⟩,⟨(R (R Z840 u89 89) u113 113),(R u96 Z1639 96),Z2594,Z3690⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3977,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u6 Z1071 6),(R Z1901 u69 69),Z2815⟩,⟨⟨(R Z472 u106 106),(R Z4062 u26 26),(R Z472 u106 106),(R Z472 u106 106)⟩,(R (R Z1344 u59 59) u155 155),(R u57 (R u42 Z2074 42) 57),(R u122 Z3090 122)⟩,⟨(R u70 Z661 70),(R u96 Z1522 96),Z2369,Z3385⟩,⟨Z905,(R u42 Z1698 42),Z2679,Z3896⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3999,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1110,(R u70 Z1946 70),Z2840⟩,⟨⟨Z521,Z4086,Z521,Z521⟩,Z1395,(R (R (R u107 Z2221 107) u111 111) u123 123),(R Z3208 u125 125)⟩,⟨(R u7 Z704 7),(R u96 Z1566 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3488⟩,⟨Z939,(R u107 Z1774 107),(R (R Z2721 u61 61) u181 181),Z3912⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3923,(R u1 Z16 1),(R u1 Z16 1)⟩,Z950,(R u107 Z1783 107),Z2730⟩,⟨⟨(R u7 Z296 7),Z4006,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1126 7),Z1952,Z2846⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4105,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u96 Z1406 96),(R u107 Z2257 107),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u71 Z723 71),Z1572,Z2472,Z3501⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3941,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z992,Z1833,(R u50 Z2765 50)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4026,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1176,(R u71 Z2003 71),Z2886⟩,⟨⟨Z580,Z4143,Z580,Z580⟩,(R (R Z1450 u61 61) u157 157),(R (R (R Z2323 u105 105) u111 111) u125 125),(R u96 Z3303 96)⟩,⟨Z787,(R u96 Z1626 96),(R u57 Z2502 57),Z3642⟩⟩,⟨⟨⟨Z161,Z3964,Z161,Z161⟩,Z1041,Z1879,(R Z2802 u114 114)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4047,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u57 Z1234 57),Z2045,Z2910⟩,⟨⟨(R Z628 u69 69),Z4165,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u96 Z1508 96),(R u42 Z2342 42),Z3351⟩,⟨Z872,(R u1 Z1650 1),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3756⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3982,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1086 70),(R u6 Z1918 6),Z2823⟩,⟨⟨(R Z496 u43 43),Z4071,(R Z496 u43 43),(R Z496 u43 43)⟩,Z1356,(R u42 Z2126 42),Z3158⟩,⟨(R u70 Z674 70),Z1547,Z2384,Z3417⟩,⟨Z919,(R u50 (R u42 Z1710 42) 50),Z2690,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3929,(R u65 Z22 65),(R u65 Z22 65)⟩,Z965,Z1795,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 Z302 71),Z4010,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1139 71),(R u7 Z1967 7),Z2853⟩,⟨⟨Z556,Z4110,Z556,Z556⟩,(R u96 Z1412 96),(R Z2275 u106 106),(R (R Z3259 u123 123) u125 125)⟩,⟨Z739,Z1578,Z2479,Z3524⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3945,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1001,Z1842,(R u50 Z2770 50)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4030,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u96 Z1191 96),Z2019,Z2892⟩,⟨⟨(R Z601 u5 5),Z4153,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1468,(R (R (R Z2328 u105 105) u111 111) u125 125),Z3307⟩,⟨(R u1 Z800 1),(R u96 Z1631 96),(R u50 Z2551 50),Z3651⟩⟩,⟨⟨⟨Z187,Z3970,Z187,Z187⟩,(R Z1051 u69 69),Z1884,Z2807⟩,⟨⟨(R u42 Z434 42),(R Z4054 u26 26),(R u42 Z434 42),(R u42 Z434 42)⟩,(R u122 Z1315 122),Z2054,(R u57 Z2928 57)⟩,⟨(R u6 Z641 6),Z1512,(R u42 Z2348 42),Z3373⟩,⟨(R Z894 u114 114),(R u65 Z1670 65),Z2639,Z3823⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3986,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1095 70),(R u6 Z1924 6),Z2833⟩,⟨⟨Z506,Z4075,Z506,Z506⟩,(R (R Z1372 u89 89) u123 123),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z686,Z1553,Z2392,Z3427⟩,⟨Z926,(R (R Z1744 u106 106) u114 114),(R Z2695 u114 114),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3933,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z977 u52 52) u148 148),(R (R (R Z1820 u44 44) u52 52) u164 164),Z2753⟩,⟨⟨(R u71 Z310 71),Z4014,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1148 71),(R u7 Z1976 7),Z2857⟩,⟨⟨Z560,Z4134,Z560,Z560⟩,Z1421,Z2287,(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨(R Z763 u32 32),(R u96 Z1616 96),(R Z2485 u111 111),Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3949,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1022,Z1849,Z2782⟩,⟨⟨(R u1 Z373 1),Z4034,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u96 Z1200 96),Z2028,Z2898⟩,⟨⟨Z612,Z4157,Z612,Z612⟩,(R (R Z1479 u89 89) u125 125),Z2333,Z3311⟩,⟨(R u65 Z821 65),(R u96 Z1636 96),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3668⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3974,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1065 6),Z1892,Z2811⟩,⟨⟨Z453,(R Z4059 u26 26),Z453,Z453⟩,Z1327,Z2062,(R u122 (R u121 Z2979 121) 122)⟩,⟨(R u6 Z650 6),(R u96 Z1518 96),Z2359,Z3380⟩,⟨Z900,Z1693,(R Z2645 u123 123),Z3866⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3992,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1102 70),(R u70 Z1940 70),Z2837⟩,⟨⟨(R u107 Z513 107),Z4082,(R u107 Z513 107),(R u107 Z513 107)⟩,Z1383,(R (R (R u107 (R Z2217 u105 105) 107) u111 111) u123 123),(R u122 Z3201 122)⟩,⟨(R u7 Z700 7),(R u96 Z1563 96),Z2435,Z3469⟩,⟨Z933,Z1752,Z2703,Z3909⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3937,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z984,(R (R (R Z1825 u44 44) u52 52) u164 164),(R u50 Z2759 50)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4018,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1155 71),(R u71 Z1991 71),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z576,Z4138,Z576,Z576⟩,Z1430,(R (R Z2300 u61 61) u173 173),Z3296⟩,⟨(R u96 Z775 96),(R u96 Z1621 96),(R u57 (R u50 Z2493 50) 57),Z3603⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3956,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1034,Z1860,Z2793⟩,⟨⟨(R u1 Z383 1),Z4043,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1212,Z2038,Z2906⟩,⟨⟨Z619,Z4161,Z619,Z619⟩,Z1491,Z2337,Z3320⟩,⟨Z845,Z1640,Z2613,Z3691⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3978,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u6 Z1073 6),(R Z1902 u69 69),Z2817⟩,⟨⟨Z474,Z4063,Z474,Z474⟩,(R (R Z1345 u59 59) u155 155),(R u57 Z2081 57),(R u122 Z3091 122)⟩,⟨(R u70 Z664 70),(R u96 Z1523 96),Z2371,Z3386⟩,⟨Z907,(R u50 (R u42 Z1701 42) 50),Z2680,Z3897⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4000,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1118 7),(R u70 Z1947 70),Z2841⟩,⟨⟨Z527,Z4087,Z527,Z527⟩,(R (R Z1396 u26 26) u32 32),(R (R (R u107 (R Z2222 u105 105) 107) u111 111) u123 123),Z3211⟩,⟨(R u7 Z706 7),(R u96 Z1567 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3489⟩,⟨Z942,Z1775,(R (R Z2722 u61 61) u181 181),Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3924,(R u1 Z17 1),(R u1 Z17 1)⟩,Z951,Z1784,Z2736⟩,⟨⟨(R u7 Z297 7),Z4007,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1127 7),Z1958,Z2847⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4107,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u96 Z1407 96),(R u107 Z2258 107),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u71 Z726 71),Z1573,Z2474,Z3505⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3942,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z998,Z1835,(R u50 Z2766 50)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4027,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1184 u32 32),(R Z2005 u111 111),Z2887⟩,⟨⟨Z590,Z4144,Z590,Z590⟩,(R (R Z1451 u61 61) u157 157),(R (R (R Z2325 u105 105) u111 111) u125 125),Z3304⟩,⟨Z792,(R u96 Z1627 96),(R u57 Z2503 57),Z3644⟩⟩,⟨⟨⟨Z162,Z3967,Z162,Z162⟩,Z1043,Z1880,(R Z2804 u114 114)⟩,⟨⟨Z421,(R Z4048 u26 26),Z421,Z421⟩,(R u57 Z1235 57),Z2048,Z2911⟩,⟨⟨(R Z630 u69 69),Z4166,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u96 Z1509 96),Z2343,Z3353⟩,⟨Z873,(R u1 Z1653 1),Z2626,Z3811⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3983 u26 26),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1089 70),(R u6 Z1920 6),Z2824⟩,⟨⟨(R Z500 u43 43),Z4072,(R Z500 u43 43),(R Z500 u43 43)⟩,Z1365,(R u42 Z2135 42),Z3178⟩,⟨(R u70 Z677 70),Z1549,Z2385,Z3422⟩,⟨Z921,Z1720,Z2692,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3930,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z973 u52 52) u148 148),Z1799,(R Z2750 u125 125)⟩,⟨⟨(R u71 Z303 71),Z4011,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1142 71),(R u7 Z1968 7),Z2854⟩,⟨⟨Z557,Z4111,Z557,Z557⟩,(R u96 Z1413 96),Z2276,(R (R (R Z3260 u111 111) u123 123) u125 125)⟩,⟨Z746,Z1579,(R Z2482 u111 111),Z3545⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3946,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1002,Z1846,(R u50 Z2771 50)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4031,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u96 Z1194 96),Z2022,Z2895⟩,⟨⟨(R Z602 u5 5),Z4154,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1476 u89 89) u125 125),Z2329,(R u96 Z3308 96)⟩,⟨(R u1 Z804 1),(R u96 Z1633 96),(R u50 Z2560 50),Z3661⟩⟩,⟨⟨⟨Z188,Z3971,Z188,Z188⟩,(R Z1053 u69 69),Z1886,Z2808⟩,⟨⟨(R Z442 u26 26),(R Z4055 u26 26),(R Z442 u26 26),(R Z442 u26 26)⟩,(R Z1316 u89 89),Z2059,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u6 Z644 6),Z1513,Z2353,Z3375⟩,⟨(R Z896 u114 114),(R u65 Z1673 65),(R (R Z2641 u113 113) u123 123),Z3824⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3987,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1097 70),(R u6 Z1925 6),Z2834⟩,⟨⟨(R u107 Z507 107),Z4076,(R u107 Z507 107),(R u107 Z507 107)⟩,(R Z1373 u123 123),(R (R (R u42 Z2142 42) u58 58) u170 170),(R u122 Z3195 122)⟩,⟨(R u7 Z694 7),(R Z1555 u32 32),Z2396,Z3443⟩,⟨Z928,(R (R Z1745 u106 106) u114 114),(R Z2697 u114 114),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3934,(R u65 Z31 65),(R u65 Z31 65)⟩,Z978,(R (R Z1821 u44 44) u164 164),(R u50 Z2754 50)⟩,⟨⟨(R u71 Z311 71),Z4015,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1150 71),(R u7 Z1977 7),Z2858⟩,⟨⟨Z563,Z4135,Z563,Z563⟩,Z1425,Z2289,Z3292⟩,⟨(R u96 Z768 96),(R u96 Z1617 96),(R Z2486 u111 111),Z3581⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3950,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1025 u5 5),Z1850,Z2783⟩,⟨⟨(R u1 Z376 1),Z4039,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1202,Z2033,Z2901⟩,⟨⟨Z613,Z4158,Z613,Z613⟩,(R (R Z1480 u89 89) u125 125),(R u42 Z2334 42),Z3317⟩,⟨(R u65 Z824 65),(R u96 Z1637 96),(R (R (R u50 Z2566 50) u58 58) u178 178),Z3670⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3975,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1067 6),Z1895,Z2813⟩,⟨⟨Z459,(R Z4060 u26 26),Z459,Z459⟩,Z1333,(R u57 (R u42 Z2070 42) 57),(R u122 (R (R Z2998 u106 106) u114 114) 122)⟩,⟨(R u6 Z651 6),(R u96 Z1519 96),Z2363,Z3382⟩,⟨Z902,(R u42 Z1695 42),(R (R Z2646 u113 113) u123 123),Z3868⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3997,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1103 70),(R u70 Z1941 70),Z2838⟩,⟨⟨(R u107 Z516 107),Z4084,(R u107 Z516 107),(R u107 Z516 107)⟩,Z1384,(R (R (R u107 (R Z2219 u105 105) 107) u111 111) u123 123),(R u122 Z3202 122)⟩,⟨(R u7 Z701 7),(R u96 Z1564 96),Z2437,Z3470⟩,⟨Z935,(R Z1768 u43 43),Z2704,Z3910⟩⟩⟩,⟨⟨⟨⟨Z35,Z3938,Z35,Z35⟩,Z987,Z1828,(R u50 Z2760 50)⟩,⟨⟨Z315,Z4020,Z315,Z315⟩,(R u71 Z1156 71),(R u71 Z1994 71),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z577,Z4139,Z577,Z577⟩,Z1434,(R (R Z2301 u61 61) u173 173),(R u96 Z3297 96)⟩,⟨(R u96 Z777 96),(R u96 Z1622 96),(R u57 (R u50 Z2496 50) 57),Z3610⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3961,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1035,Z1869,Z2794⟩,⟨⟨(R u65 Z396 65),Z4044,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1229 57),Z2040,Z2907⟩,⟨⟨Z622,Z4162,Z622,Z622⟩,(R (R Z1502 u26 26) u32 32),Z2339,Z3321⟩,⟨(R u50 Z849 50),(R u1 Z1644 1),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3696⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3979,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1074 6),Z1905,Z2819⟩,⟨⟨Z477,Z4065,Z477,Z477⟩,(R (R Z1346 u59 59) u155 155),(R u57 Z2083 57),(R u122 Z3092 122)⟩,⟨(R u70 Z667 70),Z1532,(R Z2377 u106 106),Z3388⟩,⟨Z911,(R u42 Z1704 42),Z2681,Z3898⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4003,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1120 7),(R u70 Z1949 70),Z2843⟩,⟨⟨Z538,Z4088,Z538,Z538⟩,(R u96 Z1402 96),(R u107 Z2254 107),Z3231⟩,⟨(R u71 Z714 71),(R u96 Z1569 96),(R (R Z2459 u64 64) u176 176),Z3491⟩,⟨Z945,(R u107 Z1777 107),(R (R Z2725 u61 61) u181 181),Z3916⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
