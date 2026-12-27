import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2451806 : Store4 := (node (node (node (node (node (lf 548899) (lf 33539064487979) (lf 1585320401323032608) (lf 3252619)) (node (lf 1270046982769180699) (lf 14228750533) (lf 140203907735727) (lf 116560447045686)) (node (lf 31339370061833) (lf 16040714439) (lf 141304358969585) (lf 31339370061833)) (node (lf 3959857203) (lf 123709622493385) (lf 3359035) (lf 3959857203))) (node (node (lf 1433759) (lf 68723570860061) (lf 130857454583974) (lf 3359103)) (node (lf 6241624093) (lf 119311039013063) (lf 132507057660081) (lf 1736788)) (node (lf 3959791659) (lf 132506252353737) (lf 3326211) (lf 3959791659)) (node (lf 101716973625493) (lf 1558296054712647706) (lf 3178833) (lf 101716973625493))) (node (node (lf 14295441557) (lf 69823216705583) (lf 1941613) (lf 131951596797976)) (node (lf 1302683) (lf 6107521091) (lf 141303956185305) (lf 117661971955796)) (node (lf 11879686309) (lf 1531274456545771588) (lf 3260687) (lf 11879686309)) (node (lf 855785096552431766) (lf 53332555767837) (lf 3359067) (lf 855785096552431766))) (node (node (lf 118209782161559) (lf 1144019320927797406) (lf 139104396091565) (lf 139649252048936)) (node (lf 29140078370853) (lf 15906513101) (lf 17181941996) (lf 138553095848026)) (node (lf 12819226791) (lf 188022327492630) (lf 3162411) (lf 12819226791)) (node (lf 136901614297269) (lf 14698602703) (lf 3539301) (lf 136901614297269)))) (node (node (node (lf 110512261243017) (lf 11584834534455804051498) (lf 17248821457) (lf 3449251)) (node (lf 120409073901723) (lf 1468216364308684866) (lf 1974385) (lf 138550679928886)) (node (lf 101716705222823) (lf 62127843434569) (lf 141304224751841) (lf 101716705222823)) (node (lf 3959840803) (lf 119311307448473) (lf 3277119) (lf 3959840803))) (node (node (lf 1237141) (lf 103916399665325) (lf 16712016073) (lf 3473791)) (node (lf 10805813397) (lf 128107132035269) (lf 8892402629997261095088) (lf 1966192)) (node (lf 102816082665643) (lf 1080987069898670280) (lf 3514795) (lf 102816082665643)) (node (lf 103366241058964) (lf 14698496154) (lf 3375445) (lf 103366241058964))) (node (node (lf 117110136316053) (lf 11732412989545260630046) (lf 893005) (lf 98967321215016)) (node (lf 1318945) (lf 1679437) (lf 140754200363224) (lf 136353669906516)) (node (lf 15906218149) (lf 1531274456545656852) (lf 3277079) (lf 15906218149)) (node (lf 31339772813337) (lf 68725718556701) (lf 3277149) (lf 31339772813337))) (node (node (lf 1253401) (lf 1613893) (lf 138554371571884) (lf 109963242962996)) (node (lf 10773132750418941878306) (lf 5436465227) (lf 2089087) (lf 138553498501216)) (node (lf 1450033) (lf 14564384919) (lf 3375413) (lf 1450033)) (node (lf 101716973658265) (lf 17114554527) (lf 3285391) (lf 101716973658265)))) (node (node (node (lf 368669) (lf 855787295844155546) (lf 23891640356) (lf 3219847)) (node (lf 1946378261) (lf 14430101703) (lf 1657386792662171696) (lf 116560715481146)) (node (lf 6789194545579406164104) (lf 62128917192777) (lf 1157564759124345056) (lf 6789194545579406164104)) (node (lf 33538661834773) (lf 136904298930329) (lf 3227973) (lf 33538661834773))) (node (node (lf 1220629) (lf 139100906021021) (lf 136905372803241) (lf 100065759117336)) (node (lf 2214846487) (lf 8560262142083443769540) (lf 679987) (lf 116561655005256)) (node (lf 7315234859) (lf 6107619411) (lf 3178765) (lf 7315234859)) (node (lf 11437260579666835947542) (lf 53332555816989) (lf 3490133) (lf 11437260579666835947542))) (node (node (lf 47830836387863) (lf 140200551866543) (lf 8389533805) (lf 109962437656616)) (node (lf 123705863954585) (lf 6241787981) (lf 1153058409375531192) (lf 123159664394326)) (node (lf 7449600047) (lf 14497259668) (lf 3195163) (lf 7449600047)) (node (lf 66524279136281) (lf 15101288655) (lf 3440993) (lf 66524279136281))) (node (node (lf 101715094462601) (lf 46734412161093) (lf 7584210991) (lf 123157382692916)) (node (lf 1368103) (lf 7449731147) (lf 210015244632126) (lf 139654083887216)) (node (lf 97318524526761) (lf 119311441764553) (lf 3506485) (lf 97318524526761)) (node (lf 833265998702641304) (lf 1008926177661403294) (lf 3457393) (lf 833265998702641304)))) (node (node (node (lf 1679533) (lf 33539064504365) (lf 1908935) (lf 3441021)) (node (lf 4093911069) (lf 1477224663142154248) (lf 132507192107217) (lf 136351925076026)) (node (lf 8560118009301034123400) (lf 123709085573321) (lf 3187075) (lf 8560118009301034123400)) (node (lf 11363446580124630417428) (lf 9150593986187843141784) (lf 3424585) (lf 11363446580124630417428))) (node (node (lf 46732801187861) (lf 1135011022429847708) (lf 199018987487274) (lf 116558433779736)) (node (lf 4228112407) (lf 8560262142083443753096) (lf 25233924152) (lf 131954818023496)) (node (lf 11879686315) (lf 51132995625029) (lf 3326221) (lf 11879686315)) (node (lf 105015777091751) (lf 68725718605901) (lf 3424599) (lf 105015777091751))) (node (node (lf 10671562903) (lf 860289795624386718) (lf 68727060930605) (lf 123156577386536)) (node (lf 1351717) (lf 7315628109) (lf 208915598770236) (lf 139652339056726)) (node (lf 16040468655) (lf 1761367) (lf 3244321) (lf 16040468655)) (node (lf 66524279021593) (lf 17114603735) (lf 3391845) (lf 66524279021593))) (node (node (lf 7969822190145161576584) (lf 11953868503918762827842) (lf 8523735087) (lf 139650057355316)) (node (lf 12282355879) (lf 16040730831) (lf 140754603065534) (lf 12282355879)) (node (lf 97318457409704) (lf 136904298930391) (lf 3424567) (lf 97318457409704)) (node (lf 1116994424494424216) (lf 1144034166482518174) (lf 3424627) (lf 1116994424494424216))))) (node (node (node (node (lf 17314627618) (lf 34638576115755) (lf 193520556703776) (lf 3375481)) (node (lf 1270064574955225115) (lf 1630279) (lf 17114718415) (lf 123157516910646)) (node (lf 10920724719606218129416) (lf 1958095) (lf 141304358969569) (lf 10920724719606218129416)) (node (lf 3557187619) (lf 136904298930389) (lf 3391803) (lf 3557187619))) (node (node (lf 1695903) (lf 68723570810925) (lf 16712081641) (lf 3383707)) (node (lf 10805813403) (lf 114912455614601) (lf 141303419314353) (lf 1753174)) (node (lf 3959808043) (lf 1008921229322191048) (lf 3416479) (lf 3959808043)) (node (lf 103366442524836) (lf 12765561280206010400794) (lf 3211601) (lf 103366442524836))) (node (node (lf 14295474325) (lf 69823216705567) (lf 925805) (lf 136349643374616)) (node (lf 12819095703) (lf 12175256455500821782594) (lf 141303956185273) (lf 119860995244116)) (node (lf 12685025453) (lf 1531274456545771540) (lf 3227925) (lf 12685025453)) (node (lf 104465886920854) (lf 68725987057741) (lf 3391835) (lf 104465886920854))) (node (node (lf 14429708439) (lf 4765294659) (lf 138554573168844) (lf 100067638165556)) (node (lf 3020234789) (lf 15906480325) (lf 140754468831420) (lf 139652607492186)) (node (lf 16040452263) (lf 188022327394326) (lf 3195179) (lf 16040452263)) (node (lf 101717107875993) (lf 17114554583) (lf 3359083) (lf 101717107875993)))) (node (node (node (lf 11275534473) (lf 11584834534455804051482) (lf 17248821409) (lf 3473785)) (node (lf 14698373275) (lf 1468220762757849154) (lf 62129856946257) (lf 139650191573046)) (node (lf 101716168335497) (lf 62128917192783) (lf 141304224686305) (lf 101716168335497)) (node (lf 1482805) (lf 136903762026649) (lf 3350935) (lf 1482805))) (node (node (lf 1269909) (lf 103916399665309) (lf 16712016041) (lf 3506559)) (node (lf 12684894365) (lf 128107668906181) (lf 9445818464107209818288) (lf 2031736)) (node (lf 11678351531) (lf 5839167571) (lf 3547567) (lf 11678351531)) (node (lf 1499191) (lf 53332555817045) (lf 3391829) (lf 1499191))) (node (node (lf 117110136348821) (lf 105015911309487) (lf 892973) (lf 100066832859176)) (node (lf 53328528793625) (lf 5167996997) (lf 140754200363192) (lf 138552693194836)) (node (lf 15906349229) (lf 119311307415701) (lf 3326231) (lf 15906349229)) (node (lf 66524279136309) (lf 105180088500219139439820828) (lf 3342685) (lf 66524279136309))) (node (node (lf 18143619768341) (lf 4899512387) (lf 1957999) (lf 116560312827956)) (node (lf 99517413531813) (lf 5436465223) (lf 25636626542) (lf 139653010145376)) (node (lf 62125695688745) (lf 14430036119) (lf 3391797) (lf 62125695688745)) (node (lf 136901614280873) (lf 17114521807) (lf 3375473) (lf 136901614280873)))) (node (node (node (lf 147339658756124) (lf 103366643761306) (lf 23891312676) (lf 3375485)) (node (lf 4093878299) (lf 117661570236615) (lf 1657386792661942320) (lf 117660227125306)) (node (lf 8560118009301034123428) (lf 12396644407632502292552) (lf 1157564758855909600) (lf 8560118009301034123428)) (node (lf 29140480991253) (lf 136903761928345) (lf 3227975) (lf 29140480991253))) (node (node (lf 29139004497941) (lf 139100905971885) (lf 136904835670185) (lf 102264782405656)) (node (lf 4228128799) (lf 8560226109437932765320) (lf 24830951474) (lf 117661166649416)) (node (lf 4094042157) (lf 5839151171) (lf 3195149) (lf 4094042157)) (node (lf 11437233557518980268054) (lf 51133398294605) (lf 3539285) (lf 11437233557518980268054))) (node (node (lf 47832447000599) (lf 140200551866527) (lf 7584194637) (lf 116559507521576)) (node (lf 88521290514584) (lf 7315529805) (lf 2072701) (lf 131955757547606)) (node (lf 11879702699) (lf 118761551593620) (lf 3277083) (lf 11879702699)) (node (lf 31339638497305) (lf 17114603739) (lf 3490145) (lf 31339638497305))) (node (node (lf 101715631349909) (lf 5167980613) (lf 69826572574799) (lf 131953475846196)) (node (lf 100617059377319) (lf 7449731143) (lf 17249067247) (lf 138555109113976)) (node (lf 132503030849709) (lf 136903762043093) (lf 3522869) (lf 132503030849709)) (node (lf 1116994424628740264) (lf 1144037465285902494) (lf 3482023) (lf 1116994424628740264)))) (node (node (node (lf 13691617436) (lf 33539064504349) (lf 1908903) (lf 3473789)) (node (lf 6241394717) (lf 1477224663142137864) (lf 141303419363505) (lf 138550948364346)) (node (lf 8560118009301034107016) (lf 132505178595529) (lf 3195139) (lf 8560118009301034107016)) (node (lf 11363464594523139899412) (lf 1794139) (lf 3457353) (lf 11363464594523139899412))) (node (node (lf 1243022086335823893) (lf 1135011022027194524) (lf 1630363545496010794) (lf 117657945423896)) (node (lf 10805829787) (lf 1663051) (lf 25233924152) (lf 136352864600136)) (node (lf 11611234469) (lf 51132995624981) (lf 3162383) (lf 11611234469)) (node (lf 104465954168998) (lf 68725718605853) (lf 3473751) (lf 104465954168998))) (node (node (lf 12282175639) (lf 1144019321196298414) (lf 8389501005) (lf 131952670539816)) (node (lf 29139809902627) (lf 13758980293) (lf 208915598639164) (lf 123159932829786)) (node (lf 11745452199) (lf 47834326425623) (lf 3277089) (lf 11745452199)) (node (lf 11511308765289750265880) (lf 15101255839) (lf 3424613) (lf 11511308765289750265880))) (node (node (lf 7969822190145161560200) (lf 117111747322053) (lf 17114734831) (lf 102266795671606)) (node (lf 100067236446375) (lf 1695947) (lf 141304359002361) (lf 100067236446375)) (node (lf 131953275027628) (lf 136903762043081) (lf 3506487) (lf 131953275027628)) (node (lf 1531963) (lf 1843297) (lf 3473779) (lf 1531963))))) (node (node (node (node (lf 40134926082057) (lf 34638576115739) (lf 15101272273) (lf 3408249)) (node (lf 14698127515) (lf 47833655337027) (lf 17114718383) (lf 131953610063926)) (node (lf 101716168335525) (lf 1712209) (lf 141304358904033) (lf 101716168335525)) (node (lf 3959873587) (lf 123709622493337) (lf 3522875) (lf 3959873587))) (node (node (lf 1695919) (lf 68723570810909) (lf 16175145161) (lf 3408255)) (node (lf 10537361557) (lf 119310502125705) (lf 9445818464107210014928) (lf 1785946)) (node (lf 3959775267) (lf 1080978823360118984) (lf 3449251) (lf 3959775267)) (node (lf 103366442524820) (lf 1558295504352788506) (lf 3244369) (lf 103366442524820))) (node (node (lf 14295670933) (lf 69823216672815) (lf 8389533805) (lf 138548666662936)) (node (lf 1302679) (lf 120410416455883) (lf 141303956054201) (lf 123159530176596)) (node (lf 15906250925) (lf 1531270608053633044) (lf 3277077) (lf 15906250925)) (node (lf 1515577) (lf 68725987057693) (lf 3440987) (lf 1515577))) (node (node (lf 14429905047) (lf 5033730115) (lf 138554573168812) (lf 102266661453876)) (node (lf 3557105701) (lf 1062963875027697860) (lf 17181941948) (lf 131956428636256)) (node (lf 16040583343) (lf 1540278906820018198) (lf 3244337) (lf 16040583343)) (node (lf 136901614297257) (lf 14698602655) (lf 3391851) (lf 136901614297257)))) (node (node (node (lf 13423018121) (lf 104466222637226) (lf 1153045214162190496) (lf 3506553)) (node (lf 981886983952629915) (lf 13893181639) (lf 62129722499121) (lf 1523770)) (node (lf 101716705222821) (lf 53331750395977) (lf 141303956250849) (lf 101716705222821)) (node (lf 31339638579237) (lf 136904298930377) (lf 3547567) (lf 31339638579237))) (node (node (lf 1269911) (lf 139100906021045) (lf 15638012073) (lf 92369177608216)) (node (lf 12684861589) (lf 119310502109321) (lf 9445818464106941382832) (lf 2064508)) (node (lf 12483657899) (lf 6107603027) (lf 3383707) (lf 12483657899)) (node (lf 31339772796951) (lf 53332555817037) (lf 3424597) (lf 31339772796951))) (node (node (lf 954862087519273109) (lf 105015911309471) (lf 8389501005) (lf 102265856147496)) (node (lf 53328528777241) (lf 7315497035) (lf 140754200232120) (lf 139652204838996)) (node (lf 4228243499) (lf 14497259716) (lf 3424537) (lf 4228243499)) (node (lf 31339772715033) (lf 105181121517887267174711324) (lf 3375457) (lf 31339772715033))) (node (node (lf 10330428896601853558792) (lf 46734412128323) (lf 8523751535) (lf 117659824472116)) (node (lf 11544101029) (lf 7449747535) (lf 210015244632126) (lf 136355548954736)) (node (lf 62125695672361) (lf 118761685827734) (lf 3424565) (lf 62125695672361)) (node (lf 136901614280857) (lf 17114521759) (lf 3408241) (lf 136901614280857)))) (node (node (node (lf 1417373) (lf 104466155389082) (lf 195720318058532) (lf 3391869)) (node (lf 6241361947) (lf 1646665) (lf 1657386792527724592) (lf 123157785346106)) (node (lf 8560081976655523119240) (lf 12396716465226540220488) (lf 1157563659344281824) (lf 8560081976655523119240)) (node (lf 11363464596172608782372) (lf 9150593986187843240136) (lf 3342663) (lf 11363464596172608782372))) (node (node (lf 46731190542357) (lf 139100905971869) (lf 1117024664621220008) (lf 1245208)) (node (lf 2080595991) (lf 8560262138234951729288) (lf 2039929) (lf 119860189937736)) (node (lf 4094009381) (lf 6107586627) (lf 3244301) (lf 4094009381)) (node (lf 11437260579666835849238) (lf 68725718605909) (lf 3359063) (lf 11437260579666835849238))) (node (node (lf 47832447049751) (lf 140200551833775) (lf 7584194605) (lf 117659019165736)) (node (lf 123156108132508) (lf 6241755205) (lf 68726792364093) (lf 136353804124246)) (node (lf 11879702695) (lf 14295793812) (lf 3178785) (lf 11879702695)) (node (lf 66524279119913) (lf 15101288607) (lf 3514795) (lf 66524279119913))) (node (node (lf 6789122479188201341064) (lf 5704851525) (lf 69826572574767) (lf 136351522422836)) (node (lf 11745435815) (lf 14027448519) (lf 17249067199) (lf 139654620758136)) (node (lf 132503030849705) (lf 119311441764505) (lf 3359031) (lf 132503030849705)) (node (lf 1116994424628740248) (lf 1144037465285836958) (lf 3359091) (lf 1116994424628740248)))) (node (node (node (lf 647199) (lf 68723570860085) (lf 1958055) (lf 3506557)) (node (lf 4093878293) (lf 114912455614661) (lf 141303419347177) (lf 139650460008506)) (node (lf 1400875) (lf 123709085556937) (lf 3219847) (lf 1400875)) (node (lf 11363464596172608667668) (lf 51133398278219) (lf 3162443) (lf 11363464596172608667668))) (node (node (lf 1243039678521868309) (lf 1564735) (lf 199018852991018) (lf 119856968712216)) (node (lf 1319071) (lf 6107537483) (lf 25233924152) (lf 138551887888456)) (node (lf 12684992683) (lf 46734814781461) (lf 3211535) (lf 12684992683)) (node (lf 104465954168982) (lf 53332555767885) (lf 3490135) (lf 104465954168982))) (node (node (lf 14429659287) (lf 1144019321196298398) (lf 8389500973) (lf 136350717116456)) (node (lf 2751766563) (lf 15906480331) (lf 1711436585126035516) (lf 131956025983066)) (node (lf 12819226795) (lf 188022327492678) (lf 3227941) (lf 12819226795)) (node (lf 101717107974313) (lf 17114603727) (lf 3457381) (lf 101717107974313))) (node (node (lf 1269787) (lf 13691846853) (lf 16175194319) (lf 1490998)) (node (lf 1384489) (lf 16040714443) (lf 141304359002353) (lf 1384489)) (node (lf 131953275011240) (lf 119311441666201) (lf 3522871) (lf 131953275011240)) (node (lf 34638710399019) (lf 193520556802128) (lf 3506547) (lf 34638710399019))))) (node (node (node (node (lf 145140367032329) (lf 32439015923739) (lf 17248821465) (lf 3424633)) (node (lf 120409073885339) (lf 47834058006599) (lf 1144046262788145326) (lf 136351656640566)) (node (lf 92919941079177) (lf 53331750412361) (lf 141304224751857) (lf 92919941079177)) (node (lf 3691405347) (lf 136903762026697) (lf 3277117) (lf 3691405347))) (node (node (lf 13825851550) (lf 11658617006051033448476) (lf 16175145129) (lf 3441023)) (node (lf 12684861595) (lf 119311039013061) (lf 9445818464107210014896) (lf 1835104)) (node (lf 10994520702001000833058) (lf 1080987069898670284) (lf 3482023) (lf 10994520702001000833058)) (node (lf 101167217803412) (lf 14698504347) (lf 3342673) (lf 101167217803412))) (node (node (lf 117108525703317) (lf 69823216672799) (lf 1024109) (lf 139648178307096)) (node (lf 1564831) (lf 13826097355) (lf 136904835801273) (lf 131955623329876)) (node (lf 12684992677) (lf 12544200348022960848916) (lf 3326229) (lf 12684992677)) (node (lf 31339772813353) (lf 68725718556749) (lf 3490139) (lf 31339772813353))) (node (node (lf 963870386419859607) (lf 5033746499) (lf 131957301805228) (lf 1474612)) (node (lf 3557138469) (lf 1695823) (lf 16980476092) (lf 136354475212896)) (node (lf 8781505959783715651750) (lf 14564384967) (lf 3326257) (lf 8781505959783715651750)) (node (lf 136901614297241) (lf 17114554575) (lf 3457387) (lf 136901614297241)))) (node (node (node (lf 13423149193) (lf 104466222637210) (lf 23891640388) (lf 3187075)) (node (lf 2214830107) (lf 14430052551) (lf 1657386792662171728) (lf 109963645616186)) (node (lf 128104984289445) (lf 62128917192781) (lf 1157564759124410592) (lf 128104984289445)) (node (lf 33538661834789) (lf 123709622395033) (lf 3178821) (lf 33538661834789))) (node (node (lf 10335994004) (lf 139100906021037) (lf 136905372803273) (lf 98966247473176)) (node (lf 2214846491) (lf 128106595131529) (lf 9445818463007429755056) (lf 2080894)) (node (lf 1417261) (lf 5704933443) (lf 3227913) (lf 1417261)) (node (lf 11437260579666835947558) (lf 68725987057755) (lf 3473749) (lf 11437260579666835947558))) (node (node (lf 1237015) (lf 140200551866551) (lf 8389500973) (lf 1376296)) (node (lf 1297054836638056472) (lf 5436448837) (lf 136904768684216) (lf 119861129461846)) (node (lf 7449468967) (lf 118761551593620) (lf 3522841) (lf 7449468967)) (node (lf 66524279136297) (lf 15101288663) (lf 3408225) (lf 66524279136297))) (node (node (lf 10330428900450345598984) (lf 5704818755) (lf 7584211023) (lf 119858847760436)) (node (lf 12081004709) (lf 5302214727) (lf 25636626494) (lf 138554572243056)) (node (lf 1369121227842879528) (lf 123709622509781) (lf 3473717) (lf 1369121227842879528)) (node (lf 136901614182553) (lf 1144037465285902542) (lf 3441009) (lf 136901614182553)))) (node (node (node (lf 1679517) (lf 1548349) (lf 1958121) (lf 3416479)) (node (lf 2214830101) (lf 44535120453701) (lf 141303419363565) (lf 131953878499386)) (node (lf 8560118005452542083208) (lf 114912858317001) (lf 3162371) (lf 8560118005452542083208)) (node (lf 11363464596172608782356) (lf 8265118743802991411352) (lf 3408201) (lf 11363464596172608782356))) (node (node (lf 46732801155093) (lf 851282596235411612) (lf 199018987487306) (lf 109961363914776)) (node (lf 4228112411) (lf 8560262142083443769480) (lf 3080313) (lf 123158724870216)) (node (lf 7315365933) (lf 1744981) (lf 3260685) (lf 7315365933)) (node (lf 11437260579116744491030) (lf 51133398294557) (lf 3408215) (lf 11437260579116744491030))) (node (node (lf 1252030385236410391) (lf 140200551833759) (lf 68727060930637) (lf 119858042454056)) (node (lf 2885984291) (lf 7315497029) (lf 208915598770268) (lf 138552827412566)) (node (lf 12819243183) (lf 118761551593620) (lf 3211553) (lf 12819243183)) (node (lf 66524279119897) (lf 15101255887) (lf 3375461) (lf 66524279119897))) (node (node (lf 7969714099905612644488) (lf 5704884293) (lf 8523735119) (lf 138550545711156)) (node (lf 12282306727) (lf 1712335) (lf 17114718399) (lf 139654889193596)) (node (lf 132503030833321) (lf 123709622509769) (lf 3408183) (lf 132503030833321)) (node (lf 1116994424628641944) (lf 1144037465017401502) (lf 3391859) (lf 1116994424628641944)))) (node (node (node (lf 148439304618014) (lf 68723570860077) (lf 1630375) (lf 3539325)) (node (lf 6241361941) (lf 119310502125765) (lf 141303419347121) (lf 1638472)) (node (lf 32438747504683) (lf 132505178579145) (lf 3227907) (lf 32438747504683)) (node (lf 103916265447573) (lf 1558296054712647754) (lf 3342667) (lf 103916265447573))) (node (node (lf 12147957909) (lf 69823216705591) (lf 199018987208746) (lf 123155503644696)) (node (lf 12819095707) (lf 6107553867) (lf 25233924152) (lf 139651399532616)) (node (lf 15906218155) (lf 51132995510293) (lf 3244303) (lf 15906218155)) (node (lf 101167352037526) (lf 68725987057749) (lf 3539287) (lf 101167352037526))) (node (node (lf 100615985504407) (lf 1144019321196232862) (lf 139104396091597) (lf 138549740404776)) (node (lf 3557072931) (lf 14027432133) (lf 141304224653501) (lf 136354072559706)) (node (lf 16040452267) (lf 1540278906820018198) (lf 3457321) (lf 16040452267)) (node (lf 101717107974297) (lf 17114603679) (lf 3506533) (lf 101717107974297))) (node (node (lf 50031738724379) (lf 14228717765) (lf 16175194287) (lf 109963377180726)) (node (lf 31339370061861) (lf 1695943) (lf 141304359002337) (lf 31339370061861)) (node (lf 3691421747) (lf 136903762043033) (lf 3178809) (lf 3691421747)) (node (lf 34638710399003) (lf 193520556802080) (lf 3539315) (lf 34638710399003))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x199a052c0a50035 0x1bee33e86f98396 0x180a37ec06106d9 0x12cc25c85f50c46) (w 0x1c0629286188dff 0x14f400f470389ae 0x146c308853c8e0b 0x13b2383c003003e)) (q (w 0x183c2d04709847e 0x14b430184b68e17 0x14ea387c5b50e1b 0x188c2ba470b8e16) (w 0x145c30785308aeb 0x1c4e00187118026 0x14ca28bc5170005 0x14f428ec0130a3a))) (q (q (w 0xc07387108e2b 0x1c5e29685a88e23 0xfa438cc3e7004d 0x1c5e38b85b48e37) (w 0x177238ec0530361 0xc41a1471f8a4e 0x1c8e30b86048e43 0x9a420947258bb2)) (q (w 0x94c12880268e4f 0x1cae16e84e08e53 0x10e22f1c6230bc5 0x1141a8472d8886) (w 0x140c1c884cc8e5f 0x1cce13a84128e63 0x1cd60c0821d0329 0x1cde147837b06d9)))) (q (q (q (w 0x1ce6211850d0991 0x1c8e25e87230ad5 0x164a39dc37106d9 0x1cf629f85938c02) (w 0x1cfe2dc86090c4d 0x1cea3a0c60b097d 0x11ec210473b851e 0x14b42c04743884a)) (q (w 0x17ba3a2c2090b03 0x18823a3c6070c12 0x1d2e30187498c46 0x16aa3a6c1eb099d) (w 0x17542b8474f8c2e 0x6643a9c5b10ea3 0x17742f985ae8eab 0x14a42d845af868a))) (q (q (w 0x1d5e0ee81be8bbb 0x12ea3acc74b0975 0x16ac291875b8c0a 0x14ae29585728ebb) (w 0xdcc26645738332 0x1d861b984ce8ebf 0x18143b1c6170c29 0x1d9e23d84f88ecb)) (q (w 0x6f2293c5270abd 0x17ac248455f83c2 0x83a3b4c6210a5a 0x11cc275476b845a) (w 0xd7417984ea8edb 0x12ec3a584ee8edf 0x154630885508e97 0x1d323b8c21709c9))))) (q (q (q (q (w 0x149430347738866 0x1dde13d834c8eeb 0x6a3bcc42f0991 0x185c2ec446188c2) (w 0x13aa3bec5970ef7 0x185c2b5477f8eb2 0x14a430684ba8ad7 0xbb617684ea8a53)) (q (w 0x13223c0c1e10999 0x58401347838846 0x1d5e07b87568f0b 0x13b4386c70d0c41) (w 0xc0618084ac8f0f 0x16b23c4c24f041d 0x1c042b6478b8e02 0x118622f84608f1b))) (q (q (w 0x1e3e063816104bd 0x13bc3c8c7490bad 0x1e5604582148f27 0x135a3cbc1e1099d) (w 0x185c2e7479988a2 0x1df414d479b8b56 0x1e7618884028efb 0xba3cfc45f0035)) (q (w 0x1e8e02287a18116 0x1e7a3d2c45109b1 0x16223cfc2350466 0x7c12485410bd2) (w 0x162631185b48493 0xd722dcc6090b71 0x1ea627787a78e7e 0x13323d5c7490c25)))) (q (q (q (w 0x1d3c30247ad83da 0x1ec611f84ee8f5f 0x13ba2cdc5f30b35 0x181425b47b38e1a) (w 0xd142d587b58a46 0x1ee60ba84ac8f6f 0x12b23ddc725096d 0x3dc08c47bd88fe)) (q (w 0x1f0616d82808f7f 0x18522cec60f0b39 0x111426b87b58f6a 0x103c38185da8f87) (w 0x1f1e01b81968f8b 0x145a3e4c44709ad 0x16bc20745178a32 0x1f2e13a840e8a33))) (q (q (w 0x181a3e6c0370685 0x75c25d46078e06 0x14c629880128f9f 0x6ca3e8c033032d) (w 0x1c5400f47d380a6 0x146e308851a8e2b 0x12ca3eac443081d 0x141c27047d7830a)) (q (w 0x1f6e22384d88fb3 0x132a3eec031034d 0x103a3efc4230a0e 0x139a3f0c44904ee) (w 0x9a41aa47e38882 0x1f9e28584e08fcb 0x1252139c273081d 0xc4424747e98622)))))) (q (q (q (q (q (w 0x1f6c38085da8fd7 0x176c2084701881e 0x13aa292c6190a4a 0x175c20847ed88da) (w 0x1f2c13a85ae8fdf 0x1fce27e84e08fe3 0x181429185d90821 0xcac37f45d98976)) (q (w 0x1fde3dd84108feb 0xd0a3fcc0cb0805 0x7ac26547fb8656 0x1ffe0f281be8ffb) (w 0xaca400c23d09dd 0x16242b448038506 0x201e18883fc900b 0xd02404c32b0681))) (q (q (w 0x20140cb480b84ea 0x13c2da8360900b 0x14a42de45b58a5a 0x14c1b0452986c2) (w 0x203e0728198901b 0x20462db86170bed 0x14b629685f50965 0x15ee2de85d50af5)) (q (w 0x189c2bcc6090af1 0x205601b81989027 0xa3c214837b056d 0x1cf639e801e902f) (w 0x173c29185ab1015 0x20661bf87ac8b57 0x138a40dc0450351 0x1d8c2e7481d8882)))) (q (q (q (w 0x208630384b8903f 0x17aa411c7ab09d5 0x17ae24786210c46 0x181e25c84510c0d) (w 0x148e291861509ad 0xd8a310c21d09b5 0x103a412c283009e 0x174a413c35304d2)) (q (w 0x204c0d845d38baa 0x20a611f818509de 0x15042f4855b019d 0x14fc00f482b803e) (w 0x15ee2bd81b08a7f 0x10423d3c7a709d5 0x1d440cb482d8886 0x1ebc1a045b18b62))) (q (q (w 0x17cc2f84751896e 0x1ebe2f587ec8be3 0x9d41a4482f88da 0x15f62c6857c9063) (w 0x1662419c09907fd 0x18242a645998c12 0x175431584ea8a9b 0x18242ed48358b7a)) (q (w 0x149629284d68bb7 0x20de24785230bd9 0x9d41a087030b59 0x16b630485ac8e07) (w 0x1fea381c4510e05 0x6040ca483980d6 0x15042f485489077 0xd722a4c01f00ae))))) (q (q (q (q (w 0x118241ec4b31022 0x183c29d483f815a 0x1f5c408880c8a77 0x21061f680269023) (w 0x19ea421c37306a1 0x9a422c18102fe 0x29c00d484784aa 0x1de61bd87789093)) (q (w 0x1a7c425c32d1015 0x213e35286a1109b 0x21461f683eb004d 0x214e0ba84810959) (w 0x13e242ac2750d3d 0x2166240885784a2 0xd9c42dc7850841 0x108c27c83ed10bb))) (q (q (w 0xfac280847b0f06 0x188c2fa87d690bf 0x17de2fb84b28beb 0x1f5e230823509c9) (w 0xc8a430c4310ff9 0x1404264486385c2 0x219e063825e90cb 0x8da434c0bd01a9)) (q (w 0xd72435c0170032 0x17ac384486d85d6 0x21c612384ee90df 0x17441e2883309b5) (w 0x8412d48338c32 0x54233425b84ba 0x1c2433e425d802e 0x61411f820a90e7)))) (q (q (q (w 0x21de07b81ba90eb 0x118e231801908c9 0x1b0a232c7630bd9 0x47439648798662) (w 0x21f6064840290f7 0x1c2e18a870b003d 0x21fe30b861509b1 0x135a440c0530c71)) (q (w 0xe4c2684883875e 0x18042c848858866 0x221e1d787988b23 0x1eba28dc51b0005) (w 0xb8425647af8622 0xebc3614889894e 0x185c30a87a49117 0x2236198835c8c2b))) (q (q (w 0x65a447c09f032d 0x6ba019c033044a 0x4a0a7c151029e 0x135c11282230786) (w 0x89426d489189b2 0x4fc0954893878a 0x14ee29d801e912b 0x181244bc0c1041d)) (q (w 0x1134009487f90fe 0x18442998891089e 0x224c23b801f0a7a 0x14f630b85e48a67) (w 0x12ea2b6c6090ad9 0xddc15845e590fe 0x17cc2f3487f851e 0x17ce0e4871c8bcf))))))) (q (q (q (q (q (q (w 0xbe625382f9095d 0x8ea448c62709dd 0x4e40bd48998032 0x227616d82c69137) (w 0x221244fc13b01dd 0x1144292488583de 0x147e28f80028a4b 0x4a001c5210005)) (q (w 0x14d400945218a6e 0x4e29c80128a6b 0x12ca00fc541003d 0x17e425945378bf6) (w 0x15062fe84b28a73 0x16f2259c5ff0965 0x17542e345bd8baa 0x153e2c6854e8b8f))) (q (q (w 0x17022c2c58d0b09 0x185c2c1458d8c46 0x170630b85c28b07 0x14e22e1c6170bed) (w 0x183c2b045398c12 0x158e30885628ac3 0x150a297c6010a5d 0x18042ae45438c02)) (q (w 0x147e300851e8abb 0x7a290c5e90a41 0x162c2a3401f8bd2 0x152e2c5854a8a8f) (w 0xa2b3c58b0acd 0x162c00940038b16 0x162e0a9889a8027 0xe1c2eac429099d)))) (q (q (q (w 0x6940a380ec8bd3 0x17e602285f7834e 0x6ca2fdc0e50e69 0x1e3426c435b86b6) (w 0x87422885fb0bfb 0x180603281bc8bff 0xfbe1f9802307dd 0x103a1f9c02107ed)) (q (w 0x1ec433e4609888e 0x184611f867c8c1f 0xca230bc60f0d19 0x314033432985ee) (w 0x1bac1d786e28c47 0x7440e7862c8f1b 0x192c0ec86309137 0x14c1b1489b9136))) (q (q (w 0xa9c15584a89143 0xc3c18587149147 0xbdc17f82b6914b 0x22a60c281ae914f) (w 0x72e32481cb0c95 0x72c0e781d50cc5 0x199a455c4b90397 0xd82456c64f03aa)) (q (w 0x154438248af8662 0xd0c2d685c48aa3 0x33c04780970742 0xffc176801f0ab6) (w 0x23e19683ab07fa 0x189a2aac555019d 0x23c31e48b18a72 0xdc407463d8c7e))))) (q (q (q (q (w 0x22d613b83409167 0x6042e148b7877a 0x105422084e09173 0xa2400185949177) (w 0x14842ad400385de 0x1dc441d42ef819e 0x22ee13a88ba917b 0x1ec245fc2e309c1)) (q (w 0x79c26548c19162 0x15462a880809187 0x1812462c33f0335 0x754463c4bb1172) (w 0x133232bc6570dbe 0x232e0f388c98726 0xe1c466c4290991 0x234627786ae919f))) (q (q (w 0xe2c469c1e70999 0x18d246bc63511ab 0x132a46cc4cd03ce 0x1ac1ff48db8846) (w 0x237e0ea84b891bb 0x238612182410e29 0x104438284490a39 0x238e31284ea8893)) (q (w 0xd0a472c23f0361 0xd02473c0370756 0x3840ca479b8f36 0x1840de48e98432) (w 0xc3618683fc91d7 0xdcc26448ed875a 0xc44236848e91df 0x90c27748f18886)))) (q (q (q (w 0x110c188882e91e7 0x23d645684b8905f 0x15ac0cc80311085 0x98c14548f7838a) (w 0x14fc14c829b0b26 0x184423988d9000a 0x13bc27582430482 0xc4447b85970c4a)) (q (w 0x1e0c266869f0d52 0x6041ac8373119a 0x652145c6ab01ca 0x3940ea856b0ee2) (w 0x60425c86050d5a 0xfbc327828b03aa 0x65635386670d5e 0x1a82145c0370c59))) (q (q (w 0x20742084299865a 0x20ec10b86270bb6 0x3942c9c6270ada 0xcb41d5880a8b2f) (w 0xdec31c86370ee3 0x7140e984cd06fe 0x165e31385ad0b2e 0x1a92405c32f0a2d)) (q (w 0xcb429c45978b2e 0x6042cb86c90dbe 0x1d543e645978c4e 0x236430b46df806e) (w 0x1d5626681c50dbe 0x18da36fc1d30dbd 0xdec36f863d0b56 0x16ae072875506fe)))))) (q (q (q (q (q (w 0x14ac1d081ff032d 0x1f342d485b30b1a 0xcb40c081d3006e 0xeac2d541ff8756) (w 0x6040fd86a1065a 0x1aac27782410486 0x14ae35685970d4a 0x90412181ff011d)) (q (w 0xcf4209408f89de 0x195c19ec19903ff 0x1dec25a818101ca 0x75425d86050ad6) (w 0x18343a485d3011e 0x75435084bb0c06 0x604474408f8c9e 0x14722d5c1d50b2f))) (q (q (w 0x14aa2d9c3c1077a 0x6541f7864f011e 0x22d2047c6a70d5e 0x23c33341958766) (w 0x14ae171827c811f 0x18f61a88355070e 0x1cac32bc02b0751 0x52c31e80ad0036)) (q (w 0x227231ec4e509c2 0x18f435046df85f6 0x4c2e583cc8eab 0x23c3aa86ac903b) (w 0x1d560728414811f 0x9a425d86050ef6 0x1aac11b80ad06aa 0x1394270814b0882)))) (q (q (q (w 0x394391883a916b 0x193c0fd88b491d3 0x23de0ea86aa916b 0x112245ac64f116a) (w 0x22d4350444988f2 0x23e6002829a916b 0x23ee0cb80910415 0x23e04788b50d59)) (q (w 0x60410d8039032d 0x23f61958360916b 0x1244247816b1149 0x24061c988cc91ff) (w 0x240e31a837f11b1 0x20c245ec56d1179 0x11b43544905806e 0x2332484c461120f))) (q (q (w 0x9d434f890b86f6 0x1052486c441082a 0xcac296490f84ea 0x1c7c0c0890d0d46) (w 0x85c41d85690ade 0x193c07284e109ca 0x176c07288ba921b 0x175c2da80749177)) (q (w 0x242420a80ad0156 0x9d427284e10882 0x22ec31384eb01ca 0x1a8c007869f0656) (w 0x18d448188d90726 0x173c40344158cfa 0x71c0e984148b6b 0x1056327890d038a))))) (q (q (q (q (w 0xd0245dc2ed07f9 0x22e2136c32f04da 0x1dec0c080e5067a 0x1aac25d86050ad6) (w 0xd12481c4150c9e 0xa44013490d84ea 0xdf4147836c9223 0x244e1f0802686fb)) (q (w 0x2456481841511ed 0x197248bc06106f9 0x10544818915115a 0x1fbe29687ee882b) (w 0x1aba481c32b0db1 0x1892047c08f082a 0x13ba20ac4ef1172 0x1c7c39949158c4a))) (q (q (w 0xcbc28d456f8ade 0x23e04786ac9233 0x146a48dc46d0dc9 0x19ca136c53104da) (w 0x23c333491d88da 0x14ec1368704811f 0x165c06d826d9176 0x90c10e883b116a)) (q (w 0x18642b685ad0482 0x18742e986130e92 0x247e47b83bf0c42 0x18840cb833b0a59) (w 0x181430187630ad6 0x12e40ea8181043a 0xcee48f86e703aa 0x19741df87b50c41)))) (q (q (q (w 0x17ea19dc33b0cb2 0x248630c891f8ada 0x66c2ed81ff0a71 0x15b40c0821d01ca) (w 0x7fe1df86210c32 0x1d2406f80e704d9 0x904121883b116a 0x66c06f891884db)) (q (w 0x15fc0ed80370f9a 0x60445d853b0e0a 0x174c0ff826d096a 0x18742d6856d0e92) (w 0xefc31086190c26 0x90411f8243043a 0x7fe179835c83b7 0x23c19d81db0d4d))) (q (q (w 0xd0c06d891883b7 0x1d2427740db8336 0xefc136c6210c26 0x12d60ea88e88677) (w 0x165c09887450ad1 0x13bc48f86268aff 0x76c19d86a68e8b 0x2cc1ff41db811e)) (q (w 0x76e0ed86ae91d3 0x248e17680cf0805 0x1c122d5c7230b55 0x189c2e885571246) (w 0x14842a980829247 0x147449140838b2e 0x12ec302856b0b2e 0x13aa491c2410486)))))))) (q (q (q (q (q (q (q (w 0x189c12082430a66 0x100a48fc921123e 0x155c38280cf060e 0x386070819a8aaf) (w 0x248604788f7123d 0x1842492c0e50335 0x248435081d311ae 0x235e0ed808f123e)) (q (w 0x193a186c3c30619 0x6042bf48d791ae 0x15b42c088fa8aff 0x160644986190c26) (w 0x100c03780050629 0x2d4057803d088a 0x20c2d18543003a 0x65c105851d0a6a))) (q (q (w 0x15342b685830ba6 0x13bc31386250c56 0x188426c83c30afe 0x160200ec181043a) (w 0x7600e8181043a 0x150c072803d0335 0x13641e181310a6a 0x60410e86211126)) (q (w 0x15b42c182090ec6 0x74c27786270c4a 0x193c0c0821d0e8a 0x1be0ed808f11ae) (w 0x20e1e585210b91 0x1be357806f0d4d 0x1552047c3af04d9 0xffc04bc53b012e)))) (q (q (q (w 0xebc35240b59176 0x76e1df888a8263 0x1362136c5390c31 0x150e10f83cb88ba) (w 0x22ec10f82d30e29 0x90c26d84d707fa 0x199a2a6c4ef0482 0x614472406f80de)) (q (w 0x90c12087048aab 0x16060ea85aa8aff 0x244a2d1c031101d 0x1840e080f907ca) (w 0x60410d87d08b57 0x60410d888e8b93 0x1f462d183508e8b 0x86c3a280b5032d))) (q (q (w 0x13bc12082430302 0x11dc07284488e8b 0x1dec2c0824309d6 0x754302856b0b92) (w 0x13aa2c0c4ef0f9e 0xb441ff47cf88ee 0x7c2ad80cf0806 0x174c3a289230f9e)) (q (w 0x181430687750ad6 0x754120824311be 0x22ec41542d189de 0x1604168455b87fe) (w 0x160606083a885a3 0xba168c2d10c9d 0xb4435547458182 0x1fe03f83a085a3))))) (q (q (q (q (w 0x1f3e3aa82170fc5 0x1c72168c2d10d4d 0x1c3435547e3847e 0x2072168c2d10e1b) (w 0x26c201480f85b2 0xfd204dc311100e 0x168c1aa481d85fe 0x15b418888f904d2)) (q (w 0x168e0e986270b32 0x1aa203fc3b100fd 0x223e283888b8fda 0x23e434f48d78d5a) (w 0xd441aa838704d2 0x139c10b81970062 0x229423688ff0882 0x22962cb81810b92))) (q (q (w 0x229431a838b0fa1 0x90c0c085070d52 0x16642b686ad0482 0x235c31485f10c4e) (w 0x382452c06f05a2 0x23fa070c1810432 0x85c10d84e70882 0x11b407080e50336)) (q (w 0x1aa41c583510062 0x90c0c085070c6a 0x17c445286ad03a6 0x235c31386290ada) (w 0x241a070c2d100de 0x1bc16888a58a0e 0x237e10b84e691af 0x74c3e848e59212)))) (q (q (q (w 0x201c407848e8fa3 0x1f441c3869f0622 0x6040e985c90b2e 0x66a2e4c39b066e) (w 0xc413480e50f9e 0x18d41c58351069a 0x17c42e986a90b92 0x18a431585db0ada)) (q (w 0x141c46b84ed0c4e 0x384168818100de 0xbd419340e18d5a 0x39446f883a8b93) (w 0x1f3e0e986270ada 0xc1415c82690ea9 0x11043e747d1891e 0x17c431385db0fa2))) (q (q (w 0xe1c21486a90c52 0x1f3c2d1869e8f9f 0x2c45286a90302 0xb442838069111e) (w 0x223c16845a380de 0x21f403d47cf80de 0x11c472819a8fa3 0x1a7c18887d10062)) (q (w 0x79c07285e9001e 0x79c2f440478716 0x39446f819a901f 0x123c3e884410062) (w 0x203c007869f0622 0xe2c2b681e7008e 0x1a8c1988538808f 0x1f46313873b0337)))))) (q (q (q (q (q (w 0x151420083ad0a41 0x86c03b803d0192 0x6040cc883b0062 0x1a7c18880e5009e) (w 0x165c02787d1001e 0x184433e81c70362 0x1a9431a838b008e 0x18a42f885790302)) (q (w 0x15b4354862b0ba6 0x1f3c19b85070c4e 0x11e168806f0b46 0x1ab21d6c58d0b99) (w 0x1a82023c0e1008e 0x1fb4313856d1166 0x3860c081d30d52 0x79c200c3930ba9))) (q (q (w 0x170a2eac6350b47 0x18d42d586a30656 0x60411e861103ce 0xcac20a45ab8c6a) (w 0x6c402787370d46 0x15e40c085d50cfa 0x85c10544158c4e 0x11042ab84e7015e)) (q (w 0x124c24785b302d6 0x1a7c18888070806 0x165c45a846d082a 0x160c313856d0302) (w 0x174c31485f10c4a 0xdfc03c44158c56 0x2c447e86a300c2 0x100c1e080c91056)))) (q (q (q (w 0x3c34f8311100e 0x18d423984750802 0x155e0e284008193 0x139c14d82171189) (w 0x123c08080ff0882 0x1a7c18888070926 0x71c33e80c90aae 0x6042d58415038a)) (q (w 0x16e42cc856d0c4a 0x174c31485f10c4e 0x1aa435086350c56 0x1fb2064c0e11116) (w 0x1a84352832d1162 0x141c06486a90302 0x386195835c8193 0x1bc02380c90d59))) (q (q (w 0x1e92023c64f05a2 0xc449240c9843a 0x207c1fe410186a2 0x124e1d784158c42) (w 0x155e0b684590921 0x247a199c33306b9 0x1d8c00e459983a6 0x166404784ef0c4a)) (q (w 0x133a00ec33703a6 0xe2c0f3808f8846 0x4022ccc6110c6a 0x189c2b686350716) (w 0x60400e859909de 0xb440378511043a 0x1f1a00ec04709a6 0x2d406d406f83a6))))) (q (q (q (q (w 0x174c03788bb0afe 0x18742d6856d0e92 0xefc31086190c26 0x60412182410d42) (w 0xcec350406f843a 0x193c023801d00de 0xdd41a8401d8d4e 0x1be1b8834c808f)) (q (w 0x1aba05ac2850665 0xcb41a040db803a 0xb4629785348203 0x199a19dc02b06a9) (w 0x38c20840db81b6 0x166616d827c8a5f 0x16e42d6883911f9 0x116622c84d88b57))) (q (q (w 0x88426d45b3843e 0x1d243f645d5878a 0x1e9625c86030c43 0x1f1e47b86a90d56) (w 0x1d523e7c6250fd9 0x13b2229c27708a6 0x9d43ea475588da 0x90423a84ec8fa3)) (q (w 0x203e2f8848e8483 0x114c40fc71f0a6d 0x6042cb88b50a3a 0x1f543c887ec88a7) (w 0xf6c1eb80268b2f 0x16862d083129073 0xd123e3c7c70c9d 0x394416487d8ea6)))) (q (q (q (w 0x103417b8324905b 0x138443589090156 0x142427588cd09ca 0x14240fd81d30b26) (w 0x71c45e459381ca 0x236430b867d0c4e 0x14240fd80e50b26 0xcac0c085388b27)) (q (w 0x9d443e8452911f 0x13bc27584730afe 0xdc195888f0c4e 0x1a84351869f03a6) (w 0xe0c1bc838d0c6a 0x1ab435485930722 0x2432229c7c701b6 0x8da2bfc32b006e))) (q (q (w 0xcac32945938296 0x132415483248f8f 0xd5c20682f705be 0x17742a0487d8a12) (w 0x114e229864e911f 0xe7a2c2c5850c3d 0x184a30fc6130b1a 0x188635480c90c42)) (q (w 0x114a452c54f0b7d 0xcac29444538c42 0x11cc14387a68a53 0x1e9e28584e48c43) (w 0xd32458c32d0741 0x79408b48b384d2 0x1d4c1a148bd81ee 0x1d4e10e83b5032e))))))) (q (q (q (q (q (q (w 0xf2a462c1830b85 0x37c38843cb8446 0x235e0c185388e23 0x21f246cc81f081d) (w 0x34a43ec0ab015a 0xb8405ec40d017a 0x13940a5887d0036 0x207c416487d89c2)) (q (w 0x17b63bd85ec903f 0x2252459c8b3081d 0x237e107821302ba 0x239624787470971) (w 0x23de107813d0429 0xd1247cc5c30aed 0x16c619580370b62 0x6a473c32d11cd))) (q (q (w 0x1384117823105c6 0x6a47fc4e511f7 0x11a2119c233046a 0x69200ac017002a) (w 0x39c20842358092 0x24361b783509213 0x1f3248fc2fb0751 0xcac38bc80d0e2e)) (q (w 0x9dc13787129243 0x39c06f80391247 0x39e21984ce8073 0x172615a85c90571) (w 0xcac01b88051019 0x16c613a85b0900b 0x1b22fec5fd032d 0x7bc26648a5914a)))) (q (q (q (w 0x1cca493c37f124b 0x15bc0cc492981ca 0x1d6430b456f81ca 0x75407285d89257) (w 0x1bfe19886fe83ab 0x24b6122814f09d9 0x1792497c7b509b1 0x37c28f4931843a)) (q (w 0x28404e87fa9267 0x24de2968602926b 0x89e2908587044d 0x136a02ac05506c1) (w 0x99416145878f6a 0x24e622385e484cb 0x83a49dc3c709ad 0x13bc1d0823d00fa))) (q (q (w 0x11661118458927b 0x149249fc4770a75 0xdc2b7452581ca 0x1c5e19687168adf) (w 0x10f24a0c43103e1 0x9bc28f49438882 0x251e21584ce928b 0x982143c28706b9)) (q (w 0x13ec11d494982ca 0x253607a84209297 0x253e19683b50685 0x136a4a8c5070f05) (w 0x8b40d44953876a 0x255e02988fc92ab 0x5ea14dc48d0535 0x2cc277448d82ae))))) (q (q (q (q (w 0x21dc24681108167 0x10ac45e495981ee 0x256e1df8808917b 0x24a24aec24f09f1) (w 0x13e22d7c2750b5e 0xdc2d7492989fa 0x257e1c688cc8b5f 0x60e06f81830331)) (q (w 0x258607180dd0e25 0x1c4613b826f0e21 0x12da4b1c4ff09c1 0x1eec3ea4937926e) (w 0x259e407860a92cb 0xcca01cc0390ff5 0xef41fe433384c6 0x1c943ea4969861e))) (q (q (w 0x26438a496b8972 0xc341fe83ff060e 0x9ce22d8272860f 0x1394270823108c1) (w 0x2dc04a855092db 0x170a04ac3a5073e 0x154c28f80810312 0x2440a8801f0a7e)) (q (w 0x22c427782f1016e 0x1cea00fc5c1073e 0xcd428f408180ba 0x15461b9834c8123) (w 0x154e0f581ed0015 0xa22458c42b0e99 0xbce275835d05e6 0x8a6114822b0035)))) (q (q (q (w 0x10da115c4b106b5 0x8b4106435b8886 0x25c60f284ca92df 0x1241a849738862) (w 0x1ec014807892eb 0x123c2f6840e80f3 0xea203dc31104ea 0x11443e245ed8116)) (q (w 0x25e6020839892ef 0x135a4bdc3b909ad 0x111c208497d88b6 0x2606045821292ff) (w 0x260e25b87250825 0x69a4c2c4ff09c9 0x110c3fb49878052 0x262e01b87f09313))) (q (q (w 0x1dbe2c487490edd 0x13b24c6c05106c1 0x1d424c7c475048a 0x79c26749918656) (w 0xf1c13883409327 0x26561e484da84e3 0xd82291c5230b6d 0x68a05cc4ef0172)) (q (w 0x1f6c208821701b2 0x148c1ae4997888e 0x23a291c32b077e 0x13140de49998716) (w 0x17ce0bf85f29337 0x16da4cec0d90fed 0xefc4bb499f8b86 0x5fc0d9497784ea)))))) (q (q (q (q (q (w 0x159e2b3816e8367 0x24ba4d0c0490351 0xe241a849a3842e 0x269e11684e6934b) (w 0x20324d4c32b0e05 0x87426c422b8456 0xdc0e481969357 0x26be10e85fc935b)) (q (w 0xa4d8c24f0375 0x724402400384ce 0x76274801c84cf 0x1d4a229c18b08a5) (w 0x112c48447538302 0x99e0bf8266900b 0x114a00ec18b0039 0xcb43a9445389d2))) (q (q (w 0x15be0e9856e8ea7 0x9a484c1db09ad 0xb7c140416382c6 0x8ea4d9c2b5056e) (w 0x3cc0dd49b5815a 0x1b141da86da936f 0x114435441db83b6 0x19324ddc4d71373)) (q (w 0x9b426b49bd81ca 0x198a4dfc32b04db 0x9a4e0c665030a 0xc0c1ef89c3890a) (w 0x208e41187c8938b 0x271e2e1862509e1 0x19ba3e2c3bf0f89 0xcac196866d07c6)))) (q (q (q (w 0x8fc0c281b68cdf 0x8fc0c2857a9393 0x272e0c285c28af7 0x70a054c0a901a5) (w 0x3143a240d380ca 0xd541c0827c8e8b 0x31c44b49cd86a2 0xac41c9800a912f)) (q (w 0x1f224e7c4290566 0xb8c1aa49d1877e 0x13e40b181c293a7 0x27561f4802682c7) (w 0x1bda4ebc1490351 0xa3421049d989de 0x2776212847d13b7 0x26924efc137044d))) (q (q (w 0xc0c01349a58082 0x25b24f0c4f902be 0x13f44b649e38a16 0x279e15e871493cb) (w 0x8c6118822f0035 0x10e24f4c48509f1 0x189429e85390402 0x11043f549eb8c4e)) (q (w 0x13943cf84e093db 0x9d43cd83fc8f3f 0x10bc432479b8756 0x74433e49ef870e) (w 0x79426741d18c6a 0x2a4f8c433070e 0x6fa4f9c1e703ca 0x11e449f49f581ee))))) (q (q (q (q (w 0x27de195883c927f 0x6ea4fcc1750951 0xd424fdc0f904aa 0xbd414949fd870a) (w 0x27fe216842085eb 0x1af2500c7631105 0x7744db4a038fb6 0x281e0ee8876940b)) (q (w 0x5e22aec55d0a69 0x51625684a5028a 0x282623e847f004d 0x9a505c0650e75) (w 0x1ab2506c24b049a 0x1d4e01b868d0ea6 0x276a02fc05f0381 0x101c1a641c18906))) (q (q (w 0x276e12b80268907 0x24a2507c0f30385 0x161410549298902 0x270a105c21d1356) (w 0x13e22c2c3eb07da 0xfb42c28847908e 0x9540b149c387d6 0x3e40694a11804e)) (q (w 0xfac50ac0271427 0x270e4e184f507da 0x85444b813d0255 0x16c0fc48978182) (w 0x286627e879e942f 0x10824ffc28f13fd 0xdd44ba4a1b886a 0x1c8e391819686eb)))) (q (q (q (w 0xea250ec3550062 0x247e48f8a1f913a 0x8ae2db85770455 0x2362510c2df0819) (w 0x1be44b54a238886 0x1be633a86630ce6 0x135c35083bf0d4d 0x17cc36a4a258ec6)) (q (w 0x181425b86870c86 0x111c51245778aee 0x15dc512c6ad0c87 0xefc3e145778df2) (w 0x19dc33a86730cd6 0x8c427347c38ce2 0x28a63ea86d2944f 0x165e37785970ded))) (q (q (w 0x103a515c51309c1 0x28b627787918f22 0x12dc517c7250c11 0x28ce37a86f71463) (w 0x1a4251ac6090de5 0x1b4a51bc6930656 0x1bba51cc6c70656 0x28ee3bd86090faa)) (q (w 0x1bd251ec1850cf9 0x1d2430584ef0972 0x234251fc5d70e3e 0x1c3427748d18e92) (w 0x29060e884b88e1b 0x290e22384430ddd 0xa4a3bec0050ef9 0x28b43574a4586ce))))))))) (q (q (q (q (q (q (q (q (w 0x6411c4a2d888e 0x182437b4239802e 0x291e212827e8c13 0x3b403b81a90aed) (w 0x6411c802b01aa 0x9a42168281002e 0x8413f82af0556 0x28ec3024577805a)) (q (w 0x10a42bb4a3b896e 0x8f412a83d307c6 0x28b42cb457784fe 0x15dc11e8a2d84d2) (w 0x15de52387c10752 0x1bc2523c4f509c1 0x71451f870d0faa 0xa04273886b0bee))) (q (q (w 0x8f42128269085a 0x15dc523802b04fe 0x9fc21487c10752 0x1bc44bb86ea8aef) (w 0x1c3636686bf0dee 0x15dc063871904bd 0x1dd425c8a348aef 0x28fc30484ef0c4e)) (q (w 0x28d637d86aa8e33 0x12e4468c8d10c05 0x17b2523c6ab147f 0xc8a2bbc5770f82) (w 0x692154c2a905be 0x25ac34b47c183d2 0x111c1054a498d32 0x28d452486ad0417)))) (q (q (q (w 0x1f02525c6f9108a 0xe6450d827d0472 0x292c1a884190556 0x1a32525c07d04d2) (w 0x199c42286ad0416 0xd44263842b0bee 0x954255807d1496 0x9c015823d02ae)) (q (w 0xf4c1f187850552 0x2fc1f384f709ea 0x752105c577123e 0x1a643268665088e) (w 0x247a27bc0db0d36 0x143c4218a4b8056 0xaa615483f70956 0x12ae20284070955))) (q (q (w 0x293648f802b06a1 0x55c01282a90956 0x31c105825f02ca 0x82c11e8a2d0aee) (w 0xaa64de86648417 0x5840df81c5148d 0x130427a825f04b6 0x13840158351005a)) (q (w 0x31c11e820b123e 0x22c48f420b8aee 0x962105c20b04b7 0x203431944ab804a) (w 0x19e22bbca370d26 0xbec2f6491d923a 0x61446c4a2d804e 0x1b2440486d4948f))))) (q (q (q (q (w 0x1c7c2ee860b096e 0x1eec2074a4f8bbe 0x294645686aa8f77 0xba529c21d0ccd) (w 0x69a52ac0c3017e 0x1d744044a5783be 0x1a4c02986328ebb 0x296e063802694b3)) (q (w 0x28a44c887d50dd9 0x1f543634991949e 0x1ba24c8ca4f1322 0x92c0134a5d89ae) (w 0x2986403869e94bf 0x298e096841b02cd 0x128c1f483e7004e 0x11ec13e84f90032))) (q (q (w 0x1ab2251c20b084a 0x299e3b18a658f92 0x8fe34d823f0d11 0x3b427b82390351) (w 0xea401584270032 0x128c212859904fa 0x29a607c81c289ef 0xf541d4802d004e)) (q (w 0x1d02535c3d1113a 0x1984345871f039e 0x8fa304c6f50c12 0x8fe38c84b9145e) (w 0x8fc44d89750395 0x1c663c887b08deb 0x1a643798687088e 0x1bd41c2889a8e83)))) (q (q (q (w 0x109c3048741047e 0x82c134827f14d6 0x8fe21284a309ee 0x1a1a27bc41b0385) (w 0x160c25f869910ea 0x185c31386250eea 0x109c2fc81c50d5e 0xb410b886b09ee)) (q (w 0x9fc1d484e700fa 0x128c105859904fa 0x270211fc425047e 0x285c0dd44a3908a) (w 0xa41b646098386 0x1bd606d868c8d0f 0x12143c8c51509f1 0x2272422c3d30e36))) (q (q (w 0x28c43a042fd85fa 0xb427b8a330b2e 0x82c4228269123e 0xb40e14597847e) (w 0x298a422c0f30e83 0x64216848502fa 0x5f6140827f004e 0x7a40b3810f034d)) (q (w 0x3d400c886b025a 0x13cc013827d086a 0xd4427082ab0732 0x227432b817d09ce) (w 0x8fc10583e707c6 0x8fc515410f8b2e 0x17da087c10f0b2e 0x102c11b807703ee)))))) (q (q (q (q (q (w 0xb427084e709ee 0x6415582af085a 0x5f6140827f002e 0x5f4526840709c1) (w 0xf4444e83a90cae 0x43e2cb820b021e 0x43a0bec5770cf5 0xf5428942af87d2)) (q (w 0x8fc08784e1055e 0x110c523410f8b2e 0x3a62ae80e8847f 0xabe36883bf0d81) (w 0x44600681f50221 0x102e1d483e71139 0x1a4227bc9030d99 0x157634d8695077e))) (q (q (w 0x1a822bbc38512e9 0x19ee35185978656 0x136c43aca530d19 0xabe15786d69137) (w 0x13e244ec1e10bed 0x195c1a884170982 0x82c214859904fe 0x114c333420b821e)) (q (w 0x1abc481c68d082f 0x43c214827e9383 0x285e313861684ff 0x6ea515c5990cad) (w 0x176c2074a2f81f2 0xd442148a2a9463 0x28ce087827f0706 0xfca526c65706a1)))) (q (q (q (w 0x131c2fb43f3804a 0x16642158a4d0696 0x28cc21586f50852 0x43e105810f04fe) (w 0x82e32f81d50ced 0x192a13fc17f103d 0x28ce0bf8685105a 0x2162087c25b021d)) (q (w 0x73c3274a638a02 0x59a535c67d039f 0x24fc2754a6d81e6 0x29c63a4888a94df) (w 0x6ca539c2290419 0x1e2c4ad4a7580a6 0x19ac072865294ef 0x29ee236807a94f3))) (q (q (w 0x1f4c31c4a7d8886 0x25ac35447d38d02 0x7e40de4a7f8d56 0x2a0e44586ae9503) (w 0x1af43658a7b0dd1 0x1a0c1df868094f7 0x2a1e1ea8026950b 0xc0c2434a8987a2)) (q (w 0x2a3629e872c9517 0x1bbe5218a7b0ddd 0x1f2253dc38b12e9 0x4f40b34a8f8ec6) (w 0x1b1418886b09523 0x184630886ae9527 0xe6254aca310c31 0x2a5e1a683550092))))) (q (q (q (q (w 0x2a6635883bf0d6d 0x203a54dc2c70bd9 0x21cc346480f8622 0x2a7e0228354953b) (w 0x185631289eb0c29 0x265a4f5c0e512fd 0x103a4cbc77b0ec6 0x3b2550c27708b6)) (q (w 0xf0c4be413b8276 0x2656112899492fb 0x139a16cc2d9081d 0x1041a74aa38466) (w 0x1c1418a87f8954b 0xc56009851d0b4e 0x19b228ec3bf0d41 0x1eda3fcc6930302))) (q (q (w 0xcf42e141938326 0xd5219ec77b0ad6 0x20fc0538aa7923e 0x2aa627284e108c2) (w 0x14b2094c1290419 0x5741074aab8302 0x139424e84e682bb 0x2abe1c48974955b)) (q (w 0x1ab2558c83f09c1 0x14f41ad4ab389ae 0x238a55ac2bb0c4a 0x159c2d348b99172) (w 0x169e525834c8acf 0xcac45c48e386a2 0x2ade02183549173 0x136255cc175004d)))) (q (q (q (w 0x1d8c3468a5394a6 0x294c3564abb8c0a 0x2afe4e886a6957b 0x95427c4ac18d42) (w 0x1b5a562c4811587 0x2b1e36086d113a2 0x17d2564c48109f1 0x1b2c36b86890656)) (q (w 0x2b2e30185f58d36 0x212216cc2d505b1 0xe44c44849828e 0x8e01184aa8073) (w 0x1a8a255c25d09cd 0x26243544acd8fea 0x18d2568c0d9159f 0x20563508667102a))) (q (q (w 0x25fa4dfc3bf137d 0x1f1c32a4ad381b2 0x2b561c887ac8f8f 0x17e2469c39111a5) (w 0x9d45234ad783da 0x5040a181a895b3 0x1b3413a86be95b7 0x2b7e01485f695bb)) (q (w 0x2362570c3830699 0x141c3cf4ae384ea 0x19842b7864695cb 0x193a573c6790d7e) (w 0x241431a4ae9903e 0x1c840d249058d3e 0x2bae0f784ce8e43 0x8e44244aed86fe))))))) (q (q (q (q (q (q (w 0x8e601581a5034e 0x212637b88b90dad 0x132a45cc1c90c69 0xcac2d74aef8a1a) (w 0xa0c18282b095e3 0x2bce4dc8a528563 0x132a57ac1e10995 0x7bc2684af783de)) (q (w 0x264e1c8899295f3 0x2bee1c881ed09a1 0x1b0257cc39115f1 0xbe419148819102) (w 0x110c03d42f9895e 0x1ae42b7865a80f7 0x133a57ec6730c82 0x1ec34f4aff86fe))) (q (q (w 0xb74233407b8d4e 0x18d44ab867c9603 0x2b3656686aa92af 0x2912132c2cb04c9) (w 0x62c51a42cb85fe 0x2c0e07c8910948b 0x26ba489c0f91225 0xeac1fe49af8302)) (q (w 0x225e0108896960b 0x1e6a43ec38310f9 0x11dc224479b8656 0x2c1e285879e8893) (w 0x72584c0c7112d 0x142443e401d87f6 0x1856222861490fb 0x7a299c4790a65)))) (q (q (q (w 0x10c457b401f865a 0x204433e4af78a0e 0x25c621989709617 0x129a564c5011591) (w 0x9a431c4ad10c6 0x25c40f284f5136e 0x1f5e3eb87f292e3 0x9b23f9c1851181)) (q (w 0x1a2c22383bf02fe 0x1b3437584f70dee 0x26de3d587da9183 0x10be1c9842f099d) (w 0x2baa586c50712d9 0x2c3e1c98aeb8866 0xf04066c0cd07fd 0x2c4e47b812a9623))) (q (q (w 0x4ec07681471301 0x2c5628088609303 0x14e41a081871289 0x223c3e649458b5a) (w 0x2c663c281be962f 0x132211dc14b0475 0x110c3424b1b8866 0x2c7e2218672963b)) (q (w 0x2b9a03dc07b0d51 0x1a7436686790302 0x1b943e886b69643 0x2c8e3a486168d6f) (w 0xc9a592c1ed15fd 0xad615b82b505be 0x25ca193c49b0231 0x1741b64b278a0e))))) (q (q (q (q (w 0x12940ac81789653 0x5741094159895e 0x2cae2188aec82bb 0x2cb60ba80f30231) (w 0x1840f38b1911d5 0x2cbe30b86ae9633 0x2b9a598c37b01cd 0x26b2573c68b02fe)) (q (w 0x55c25649ad82fe 0x14b42b488149667 0x14c31a48158656 0x2cde0a480ee966b) (w 0x5e409c81430419 0x197c57886448273 0x1b5c36586bd0cee 0x255e4ab86a28cbf))) (q (q (w 0x8b42724af18b72 0x252459982609673 0x14342188af89293 0x1cc60f6873095f3) (w 0x462599c07b0d41 0x18d2152c4cf054a 0x1a8c333867d04ce 0x246c3754b3b8d42)) (q (w 0x19842d786469237 0x2cf636686bf0cf2 0x1aa259fc17f0cf9 0xa344e74b418886) (w 0x121e0b284869687 0x19e25a2c7550d5d 0x5c44c48c19182 0x2d1e40f86509133)))) (q (q (q (w 0x1b025a4c9070d5d 0x11b436347d38fa6 0x196c2d786b89697 0x19cc3638a390c82) (w 0x1a2c2f98646969b 0x1afa5a7c6d90cf2 0x222c36686f10fa2 0x186430985db0e92)) (q (w 0x101420484c896a3 0x2c4e589821496a7 0x2d463568b5109b1 0x22625aac0211625) (w 0x1b7c16382b90aa6 0x9c04585ed02ba 0xe3426484cf0a12 0x1e525abcb5307a2))) (q (q (w 0x1e52545ca8b02be 0x9c2108b5982b6 0x121c2104a8b9516 0xa4c243ca8b0f0a) (w 0x2a2e1e783d116ae 0x121e24380251459 0x15b4519ca33032d 0x10dc58f8b5b8bb6)) (q (w 0x222c31386250a7a 0x2d745ad891c96bb 0xaec357888b0c4e 0x1342f68b1903de) (w 0xc40cf80ad038a 0x57401784cf042e 0xfdc045836b06ce 0x2a2c24382ff004e)))))) (q (q (q (q (q (w 0x8c439585ec809b 0x290c5a844878a12 0x57410b84871517 0x134214808b004e) (w 0x984589448787a2 0x2d6e4838b3296a3 0x2d6c3668ae70cf1 0x1cac260836d00ba)) (q (w 0x2a2c11682310bda 0x85c21484190856 0x22c5a883f302ba 0x28b2545c04d090e) (w 0x121e2438ae787e6 0x121c1f08a5f01a5 0x136026841b1516 0x9c3ca81530f79))) (q (q (w 0x2d4c28683d11292 0x2a069c04d0846 0x26cc1b684cf00e2 0x2a6a038c28f06f6) (w 0x67c26744879132 0xd9e1b58367005e 0xd9c210878516b1 0x11fc1f9815d090e)) (q (w 0x108c0458b51004a 0x34e069804d161a 0xa4c23f80f90841 0xf3c1e88b571512) (w 0x136069804d0846 0xf84013824b1429 0x13602680d315ce 0x13404480c716a9)))) (q (q (q (w 0x22612889e8809b 0x1862069c1eb0549 0xa9635687db15e2 0x1a821b3c1ed0801) (w 0xa4c1b382a5854a 0x13ec0ad84870842 0x9444f482170f2a 0x22c013815d090a)) (q (w 0xdae02683e707c6 0x252632880e50cd1 0x121c0d3803f0549 0x27a410b84fb0986) (w 0x9c4c0815d04a2 0xf9c1b5842b0116 0x121a152c04d07c6 0x9c27d89fb03c2))) (q (q (w 0x1e5410783e713c2 0x134152824f0116 0x133a152c04d07d2 0x1a821b5c4cb080e) (w 0x2b8c347495792ae 0x13224d9c691146e 0x118c08749e18a12 0x102e2058354942b)) (q (w 0x238a52fc3871635 0x14ac0874a89870e 0x2ae655c88629517 0x2b9e34689af0ccd) (w 0xea2578c3870ee5 0x8ac4504b1b8b32 0x8ae30c87630b72 0x29322a3c5470b95))))) (q (q (q (q (w 0x1dec45945cb8b32 0x2d5648f8a9e9167 0x2c4a5abc5ff0c9d 0x9544f44b59805a) (w 0xf9c260802716bb 0x28bc0134b5f87d2 0xfa45af84cb09ea 0x6f25b0c34d07ce)) (q (w 0xb45af84cb09ea 0x2d845258351123e 0x2d8612a8a6896bf 0x13141f38b5d13a9) (w 0x16642f64b63869a 0x9c2628b5c96cb 0x16641f383e9149a 0xd325afcb5f16c6))) (q (q (w 0xb2c2104b638716 0x13cc01380f516cf 0x2da621589470996 0x10c27c88f71295) (w 0xbc0ae848504a2 0xfa41f3808b004e 0x2da42fc8b5f0c46 0x10e5b183e707d2)) (q (w 0x199c52981c90455 0x1a8c356867d0c6a 0x2dae078894b8d1a 0x13ec2608a430842) (w 0x26ba5b6c48516be 0x19f431a86670392 0x1ab41aa80310d1a 0xa4c5b6863d1486)))) (q (q (q (w 0xf9c1f48b5f004e 0xfa45b480430bf2 0x10e1a68b6307ce 0x10c5b1c50111b5) (w 0x2db63f5869e8087 0x13ec50a4b6f8d4e 0x10a5b8c4cd099e 0x17dc4a54b7396ca)) (q (w 0x13cc521842101e2 0x2d8c5b484fb0982 0x285631e8a149297 0xf9c149894b0996) (w 0xe2c1a5858116e6 0x2d8c5af859916e2 0x215c01340438086 0xd2c242871a8697))) (q (q (w 0xd341f483e7098a 0x5845b3434b8086 0x215e27c83e904b2 0xf9c42b848513a9) (w 0x10c5af84c5098e 0x21921a5c34d0696 0x1404211847b10ae 0x27562618a149297)) (q (w 0x215a50acb650695 0x29342628027090a 0x16645af83e707d2 0x10c1a589d5142a) (w 0xf8c5af8a151296 0x39433a40439512 0x176c3ba84111156 0x19c40ea86588697)))))))) (q (q (q (q (q (q (q (w 0x1041aa41d58dce 0x111c37948578732 0xd544bc834c9157 0x1f241a586189297) (w 0xd2e379865d1156 0x1aa435387e90d3d 0x1aac25b860b0be2 0x215c471416982d2)) (q (w 0x1fa61e980431516 0x215e2218967096d 0x21a403a81c514fd 0x3c0168269010a) (w 0x10407a83550816 0xa4c3f484850842 0xf4c471839907ce 0x1082205c71b0086))) (q (q (w 0x1214434c0f50526 0x259e27e8aa891c7 0x9f429582df0951 0xa4c21081551296) (w 0x1fa4013804307a6 0x102c1f483e708f6 0x299c456875a8817 0xf8c20547e98d56)) (q (w 0x164e12e85928817 0x5dc08d81490951 0x5dc075811a9297 0x285602186aa92f3) (w 0x9ec16e833b0751 0x299e1f3840b1536 0x44a53fc08b0ed5 0x28cc3334113885a)))) (q (q (q (w 0x18143bd856b0226 0x70c0e881f51482 0xa4077858b02b6 0xd544d287950062) (w 0x85c118822f04f6 0x102c02189a709ce 0x1e42117ca6704a2 0x8be021822f04a2)) (q (w 0x1041a7c389069d 0xf9c11780268713 0x21ac273422f87d2 0x2d7455d8a4094cf) (w 0x299c52185150d5a 0xd5432b82c705ba 0x10c20589a507ce 0x3c453a862c9513))) (q (q (w 0x13d425a81670236 0x85c0a18147027a 0x110458e84e709c2 0x1dec2ba8a29081e) (w 0x1be430286031492 0x46e52081d103ea 0x9540de884503f1 0xf8c01680430236)) (q (w 0xaac156801b1476 0x292c48f8351010a 0x2694544826904f6 0x19da08dc22f0816) (w 0xff209ec69b1556 0x6a20a1c2d5059e 0x8cc4eb4147933a 0x21400d8a3b1546))))) (q (q (q (q (w 0x114134827b123e 0x9c205811b153e 0x82a08dc3e907ce 0x12ec302876309ae) (w 0x121408d41cb8396 0x46e1f483e7004e 0x85c2f3861b0fb5 0x47415d820f087a)) (q (w 0x82e3ca85ed0116 0x1c7208dc11b1429 0x94409441fd83fa 0x46e1e9811a8253) (w 0x1a32117c255141d 0x52440d42ad935e 0x5d453642cf8296 0x8be1178a80896b))) (q (q (w 0x1a8c31a820103f9 0x111c3ed843d0cfa 0x14f42ba86ad0d1a 0x74430286030ec6) (w 0xb1a0fec6ab1482 0x17b4128820f1132 0x80608d89670116 0x195c15d8b6103f9)) (q (w 0x46c4b383550052 0xe241f383e9004e 0x7f602183e30816 0x7f2117c255045d) (w 0xf9c1f480270402 0x8bc5b541fd953e 0x110409f84f502ce 0xa9c15588a3095a)))) (q (q (q (w 0x12041f189a5149a 0x80402189670dbe 0x21400d8173005a 0x102c0fe827b123e) (w 0x46c1f383e9004e 0x3d400481148087 0x5cc16788a28403 0x247c52680850036)) (q (w 0x120436f804304f6 0xf9c1f4802703fa 0x702021c40b0236 0x22c107411b81ee) (w 0x5ce12884f909be 0x2c740fec17f0e45 0x14f421e822f963e 0x1b42153c4b70c0a))) (q (q (w 0x1aa2155c6c511fa 0xff421e843f0916 0xc4017804f0556 0x1624302853d054e) (w 0x12dc30685d30c06 0x1adc36242a78df6 0x19ac0fe86808557 0x12c4388851883fb)) (q (w 0x19a20cec723033a 0x8bc0ce82cf8f96 0x15ac3bd81fd0782 0xf320cec4b70c0a) (w 0xf604f803d0a8e 0xf419f88fd1451 0x674018802f009e 0x44437d8069054e)))))) (q (q (q (q (q (w 0x1dec15586030b12 0x1aca01ec4b70c0a 0x1aa435088fd0fa2 0x162401e81c3009e) (w 0x12dc30286030ef6 0x85c50d80ef0d56 0x4742c5815b02ba 0xaec1d38293042a)) (q (w 0x289c00c82c905ca 0xf9c1cd8173021e 0x134c194804307c6 0xf6128879104a2) (w 0x1f4c3e889491311 0x1814301877b0aea 0x27e3558a51096e 0x1e54149815b0841))) (q (q (w 0xf412883e707c6 0x4fc096403d890a 0x11040b48167021f 0x44621a80f5090a) (w 0x21411b81711521 0x139c43582c70752 0xf421a811101ea 0x2d32042c3e7090a)) (q (w 0x12aa04fc4a3013e 0x27a088c0d50156 0x3e40f9811100f2 0xe54149842101e2) (w 0x121401e8043001e 0xf8c1f388e307d2 0x13942c984e0813f 0x27c04284f50223)))) (q (q (q (w 0x1fd43654085807a 0x26fc364409f9262 0x27e04f86e70de6 0x27c36a89310dad) (w 0x1f0c2518a431366 0x14545ae87c3148a 0xf8c01e8043010a 0x21654986c6807b)) (q (w 0x27e338882d0cb1 0xff421e848b087d 0x181429e86c5025b 0x19c209fc60d0ba6) (w 0x262201cc6d10072 0xe20b4c66d0e22 0x47415d813f025a 0x9444c887950bda))) (q (q (w 0x174c302853d0e9e 0x10c1f184b70c1a 0xd7414184208073 0x27c195842d01ea) (w 0x1624302877b0da2 0x22b4519412d8c06 0x18240ae82170cce 0x94419f808b0836)) (q (w 0x12dc302856b0ef6 0x259421680430d42 0xce41ae8168827f 0x5a40708a2882d3) (w 0x1e540ad84210506 0x1dec1288485027e 0x12dc30185890c0a 0x10c1f186a10782))))) (q (q (q (q (w 0x5a6216894c827f 0xe4350813f0259 0xf8c25b8485007a 0xe635586a90086) (w 0x20b44de87c71555 0x18143bd86031312 0x4fe07086a2825b 0x10b407a84210506)) (q (w 0x12dc3018589025a 0x13c5b084a2825b 0x19b433788fd0b86 0x181424286a1025a) (w 0x4b625b86030b12 0x28e43398aab0d2d 0xf8c25b8603025a 0x4b601c803d0086))) (q (q (w 0x20f432e828302d1 0x1b541958485103e 0x19d434c86c90302 0xf8c01c812d0dda) (w 0x145201cc03d0086 0x121412884f914fe 0x4b602186a0807b 0x2d8433e89cb0d19)) (q (w 0x181419588fd009e 0x4b425b86030b12 0xf8c3518039007a 0x10ac47140398d56) (w 0x5c60f089fa807b 0x128c195844315c5 0x128c574866682e7 0x5cc5a38668833b)))) (q (q (q (w 0x2af20b9c32b0946 0x1a343e8871f0c36 0x1a8a0fec69f1486 0x7f427d8b5d02e6) (w 0x27dc351403d807a 0x5a414189710946 0xcac0ce4173890a 0xcac1af419d8d46)) (q (w 0x19542ff86d683fb 0x20b4327422f8cda 0x16dc3bd8667054f 0x714027822f03fa) (w 0x13ec14189fb0386 0x3e412a8b5d0842 0x10a43468173033a 0x8fa01ec485007a))) (q (q (w 0xcac34f867d04ea 0x5ce0b8868d0d46 0xcac33e88110c69 0x7f63b18ac6833b) (w 0xd9c346819d0d45 0x4b401e817102e6 0xf8c1f383e9054a 0xe635480390086)) (q (w 0x83a01ec42711c5 0x1e406a80a30156 0xd2a007c00f072a 0x111c0ea83bf0396) (w 0x1a840f9800f0cbe 0x3c07c8608801f 0x2b32007c2511252 0xf8c03cc4a314a2))))))) (q (q (q (q (q (q (w 0x4f2051c0430d42 0x180c19587631582 0x1fa447a82af0c0a 0x28c12a89290d56) (w 0xf9c01e800f0d42 0x10c1f1803907d2 0x24a4243815c801f 0x129a051c2510116)) (q (w 0x3bc0b3814909ea 0x12a2096c481113e 0xa8c12a84b5021e 0x80408a811303ea) (w 0x5d407a8169025a 0x1e4350410f8902 0x3e412a860880f3 0x1094051810f00f2))) (q (q (w 0xf9c1f18043001e 0x2d44b0400f8072 0x1dec2c4883304e6 0x181430187750fee) (w 0x1a040e784bb088e 0x1b0435886530d96 0x280a03cc6c90d8a 0xc410b87b704ea)) (q (w 0x13c045802f041e 0x180c3b1858911fa 0x28e19584b70c0a 0x9d41df8a4f081d) (w 0x1b9c35d86f31156 0x94449480790146 0xf8c1f38039007a 0xf61f186a30086)))) (q (q (q (w 0x1e636489390d95 0x1bcc45582750f89 0x1812087c6e70d76 0x43c25d80a303fa) (w 0xb4107821700f2 0x3e44d881c516c2 0xe41288929007a 0x17d201ec04307c6)) (q (w 0x2b0447e804f16c2 0x180c3b185890d46 0x1a8408784b70c0a 0x286402183e3007a) (w 0x17b201ec039001e 0x8a418f84a905ba 0x22c3ca820f02a6 0x12da051c48104a2))) (q (q (w 0x1ed4560410f9596 0x162409f410f821e 0x71414184bb0c06 0x43c07c89fb0e86) (w 0x109405186a10d56 0xe40078a19007a 0x199a007c04307c6 0x226a01ec68d1556)) (q (w 0x1ac4154043877e 0xa843de40a38162 0x55c3c1842110c6 0x2b24280842302c2) (w 0xf9c01c8481001e 0xffc17580a2801f 0x1fec07088fd07fa 0x1d3c2c485d31066))))) (q (q (q (q (w 0x1814301860d0eea 0x3c38d4039877e 0x28e3e8869e801f 0x12dc302810f8ef6) (w 0x4f62378856825b 0x1a8c346832b1555 0x1a8433384bb0c06 0x54e47c871c827f)) (q (w 0x10ac3fe41678d46 0x24dc0c2868c82e7 0x115c49d419d8cfa 0x193c0ec86348397) (w 0x3e1e9800e839f 0x6ba0eac2a50d19 0x6140b341d99172 0x1aba0b3c67d0c6a))) (q (q (w 0x11b41ad41f3801e 0x7f6198880c83eb 0x8061b985cb0aa1 0x8be30b87ab1135) (w 0x8fe272849709cd 0x1032150c50909c1 0x1462157c4e105c2 0xb9627b86cd15ba)) (q (w 0x170c29a80910105 0x1f6c16c818f044a 0x37c40287630f92 0xaca0c7c77b12fe) (w 0x1b3a18bc28d062e 0xfda194c32d0656 0x12a219fc3f1001e 0xc7c18b847d05c6)))) (q (q (q (w 0x316062833e862f 0x1b2a18fc42b0995 0x76c37086e90756 0x3361d880cc83b7) (w 0xd421a5c38313c1 0xe2639d835f8052 0xe56218850711dd 0x123a1d3c42b11dd)) (q (w 0x8c410743b18886 0xf3600c80ee8783 0xd7c1b643d384fa 0x5ec20f811486bf) (w 0x9f400c83f50042 0x29341e9835f0522 0x1d341ca85510b32 0xdcc2848389001a))) (q (q (w 0x10ac57683a709f6 0x154458d86a482f7 0xf943524389875e 0x5d419a8027072b) (w 0x145c08a82ff0a72 0x6bc02780f106da 0x13bc31385790362 0x6be1b984cf038a)) (q (w 0x32c0d78245060d 0x1ab418683ff0a62 0x173a065c69f02f6 0xe2406581af951e) (w 0x65c01980d9026a 0x1a9c0bf81830332 0x199c35686350cfa 0xac288800d0d5e)))))) (q (q (q (q (q (w 0x133c0e288ef0062 0x136a019c17b06e6 0x1a9c4388389060e 0x9141e5867d0d3e) (w 0xac33389150cfa 0x15a43a4856b0d5e 0x15b430c85710ba6 0xd440bd86ad0066)) (q (w 0x24c4ef403386e6 0x24e26b84db059a 0xebc19883a1073e 0x32e30c85c50f62) (w 0x2ee05580bb01a9 0x35647b89b5041d 0x13220ccc4310e99 0x1a82122c50d06f2))) (q (q (w 0x21e2166c6ad076a 0x11f40a2430d8652 0x1b0c3f886b48713 0x1af21d3c6cf061a) (w 0x253c1a283d384ea 0xf9e22386e087c7 0x6d21f4c4470ded 0x1a220dac8a914b2)) (q (w 0x1f6c34d43f1888e 0x107e308868c8817 0x1a241f882750e01 0x291a1f8c6810cfe) (w 0x2b7427b869d07d2 0x10842358a9c886b 0x15f431381b501e2 0x107c0c284b30a72)))) (q (q (q (w 0x1a845438328836b 0x1b0221fc47d08fe 0x1ef2186c30d0652 0x108407d815516a6) (w 0x132c0e281b5087e 0x2bd41f8843515f6 0x1ff4264838d0706 0xca621182450a1a)) (q (w 0x102c22382751529 0xca434786910d36 0x14342648383071a 0x111c3f843298846) (w 0x1a3c348869b146e 0x1a8c195816687e3 0xfc4350841f0817 0xca410b81a90062))) (q (q (w 0xe0c1c6824515f6 0x2bd426581c50992 0x962194c4230a1a 0x13e421083df02c2) (w 0x2bd4583832908f6 0x108212cc4230a1a 0x108c23d8a6301f6 0x56c4448a728653)) (q (w 0x108407d815502c2 0x58606083f882ab 0x1b0c457873f09d9 0x1a0436086cd1102) (w 0xe9e1f383a687e3 0x1d2427683e905c9 0xfc41d383e30b52 0x8f4061802f0062))))) (q (q (q (q (w 0x11fc0b08b1316a2 0xca40aa846b08fa 0x2c1c12c82a5061a 0x1ff457a824515f6) (w 0x14342648383071a 0x941c441558846 0x107a0b0c29305ea 0x12ba12cc23d041a)) (q (w 0x3b456d814916a6 0x5840aa84cb0342 0x1ff412284c9071a 0x1a320aac4230a1a) (w 0x3c18641618816 0x1cfc07041a189ee 0x1a8420f86af09de 0x16e40da817c85cb))) (q (q (w 0x19f421a84ef0c4e 0x1a8c20f82e50506 0xe5c4a8808f038a 0x1a6a0bec1550846) (w 0x1d8c33e8ac10fe6 0x1abc20f84ef0c4a 0x5540be81ed0fbe 0x6d62dc895682fb)) (q (w 0x1abc27782e58c4e 0x5543534329883e 0x5f41b383288713 0x189c065417d8cf6) (w 0x1a944ab83a78b72 0x1ab433e86af0d46 0x2c340c580690712 0x32a1f1c17d054a)))) (q (q (q (w 0x256c2d485ad0e92 0x1a941b3869f04ea 0x19f435786a10d46 0x2c340c586ad0c6a) (w 0x1a9c1f1817d054a 0x147435640cb82aa 0xcbc4b0417d8712 0x1ccc1398341006a)) (q (w 0x1cdc34f82751062 0x6140e681b1009e 0x107c31a867d0c9e 0x1a842bc85ad0bb6) (w 0x29920d8c6ad0d1a 0xa940be81b10c32 0x32e21180cb164a 0x25143a488710a7d))) (q (q (w 0x11e430c861308ee 0x1a9419689d11046 0x5540ed867d0d42 0xe2406586ad0d5e) (w 0x76a0becae50197 0x5f400785010fae 0xb7c13e41b182aa 0x4c4356415982b2)) (q (w 0xb7e1aa81b084e7 0x56400c8adb05f1 0x132c0cf82df0a56 0x6c41c381550846) (w 0xb7e26285f882b3 0x2a7a0acc1b102b2 0xe1c076801904fa 0x6c40ac881b0362)))))))))) (q (q (q (q (w 0xfba0acc1b10e5e 0xc9c21041b18f46 0xc9e45080f10506 0x6142bc85b9036e) (w 0x107c30b868d0c4e 0x1a84578800d0362 0x1abc35183bf00a6 0x1a9c31186ad0c6a)) (q (w 0x2c540f587df10c2 0x6c6211815502b2 0x15e42dc83271391 0x1a3402987b10c4e) (w 0x6de31a86af0d46 0x1a220d8c1b10cf9 0xe2c28e4327950a 0x564211874d0362))) (q (q (w 0x1f7c35681550d4e 0x1ab20d8c15903d6 0xcbe0ac81eb0fbe 0x1d243d8851d0dd5) (w 0x15741978ac10c26 0xdcc0ed8327054a 0x2c543a687df0362 0x554211815903d6)) (q (w 0xda417d80c482b3 0x157a0d8c9f50752 0xfcc433832795be 0x244c0df432f83c2) (w 0x6c4197836907ca 0x2d8c21187970472 0x7843ef81db054a 0x219a11cc15502b2)))) (q (q (w 0x7840df855f01f2 0x276439f836281f3 0x13bc3c6432f8dae 0x85c141832f136e) (w 0x282451682130842 0x13c016825f0256 0x2cb44bc823d0186 0x55450380f713ea)) (w 0x1e5c1b987df16c6 0x26642f4800d0846 0xcbe0ac81e10472 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,41236518461474),(7,2089179),(9,224855228514332),(10,16913375389),(14,756674562896650293),(15,8458710629300250961646065736499221),(17,113812272791734),(25,345768261719115974557742138946056357224600),(28,13909408034862576345134),(30,227061634859090),(33,14020363264514386042965),(35,118211795427476),(38,1144051209248342203),(42,1540278906819895327),(47,7010591510957521100953),(55,118211795820740),(56,9187523502032635371688),(60,9298276022411072077880),(61,1080987069293903957),(63,12765583798204147130397),(64,118211795820697),(65,29017651170518961221894172),(66,8855446078258770772049),(68,140754602647727),(71,136905372663992),(72,218259165700130),(73,114852564963780600281858075),(74,856682013273496732589378453550),(75,2877899259225504415765),(77,1585329197751541789),(79,13135090685765053456480),(81,195726492442709),(82,112161730027669),(84,88521290481813),(89,210015244001311),(90,188022327418947),(92,14094852773211485650975),(93,123157987205275),(94,9445746394416664510616),(98,123159665295511),(100,1711436585461309493),(101,628949711471172934064762429608),(102,1585320401255505945),(105,616564264678144458866598158502),(106,9298014799895232462997),(109,1144037462735388731),(112,188022327517254),(115,1121515067961442473),(116,22971509232241996432949276),(124,9372067488018531262614),(128,1531274456948449348),(135,229261597089877),(136,1153060608935411892),(137,7416419876731041923236),(141,9408884426518365135017),(148,1148521271623278765),(150,109959283875925),(152,119855156830301),(156,855786745417285800),(157,11476992165),(158,66528037437519),(159,7896161328935352606776),(161,193520556679237),(162,77380144857964063808143528),(163,846776245681070188),(167,11437481256048577101871),(169,26297162121900239830269977),(170,136905372737717),(172,1121528810581696605),(174,103366643802266),(176,64684394357916781569884216),(177,77380661222659848177696918),(179,64684246648817718621855800),(180,1071967225521758377),(184,1148554806459539631),(185,140754199945385),(189,1139547609352544425),(190,76775977109561730594676904),(193,1387139475112747028),(199,1878069770533371957),(201,36573142359167619555549221),(202,1531273906789957709),(204,1121528812863398057),(205,231461559689266),(206,102266796187730),(208,117661972283475),(215,23690453084),(216,67707926549705805058613402),(217,11437233557519181594646),(218,1896133105095721112),(219,349852481072226094861989147866193546248247),(224,1148545462221480102),(229,1711436585461522509),(231,92369178271801),(232,100065759666233),(234,136903896236090),(236,93697359109585585767333926),(237,1135030266031145053),(249,1794174),(250,199020128378954),(254,1540281106178695193),(255,1540292101295194191),(256,1121516718168645832),(261,986392784549159020),(275,2804179850670448672796),(276,112162871140533),(277,14056810828124276441113),(279,6863008549516704981084),(280,139101912670395),(281,139101912670389),(282,959370087072440473),(284,1121528812594962525),(285,1135037410910306460),(287,139104396107964),(288,1720444884227678255),(290,1121528813937500375),(292,2877975834164675854366),(300,1144017671660322879),(301,14698455227),(302,16108069021),(306,1486237360290619461),(307,3210116307782828728345),(310,563009333223899186),(312,12544348966810664149065),(313,138553095626845),(319,508951841561026601),(323,1540278906820091977),(325,6198790602642570936341),(332,14227824723),(333,99136086663492746806173704),(336,139104932954337),(338,136903896236219),(339,195724344959029),(340,837768498012176421),(341,13135162767551300698208),(342,6862751804750760943636),(343,9445872500154570481824),(344,8560262138234816569415),(346,594281344819634416248291901576),(357,14564262087),(358,138552692940891),(359,13134982599369969803316),(360,145690391314460),(364,23891517517),(367,9482747969505232068776),(370,1724996319255642264),(374,210015244394575),(375,2804103275731411501080),(377,945889565199456721862931316802),(378,117661771563207),(380,633898146602654643219580125360),(382,16040681669),(384,77380144830929271837483184),(387,7139717694815054989658788267917342),(390,119861130461267),(394,58488303684595851873930635012559044633),(395,72846340853389445305860232),(399,140754199969961),(403,9187334333803909259432),(404,9371909876325425791128),(407,1121528810514489437),(409,188022327386179),(413,14295793819),(414,15384967394231975297060),(415,123159665295518),(421,1139547610493493461),(423,959377234703098004),(429,199019188830282),(431,118761685950662),(435,136902688022681),(437,136904768757944),(442,118211795656857),(446,118210990121110),(458,14429708378),(467,849265254956666550681956966452),(470,2892123),(472,202317723713616),(480,1139522868662984858),(485,208915598319661),(486,13758791845),(489,1135017065582338117),(499,138553095725146),(500,139654889193581),(503,139653010899158),(505,139653010866351),(512,136902688047257),(522,4612122918174146912309),(523,1080962877890748475),(527,139650460467263),(535,1121528811856789657),(548,107599083918620469085061148),(553,1080956278068961333),(556,1711436585461260333),(560,139104396091548),(561,16913400045),(562,3121521),(577,141302345408708),(582,131954214576300),(585,4612122917624391098421),(593,102266796671027),(651,26105888802),(652,486435494503677972),(653,26374324258),(654,116556621946973),(655,26642759714),(656,220457182003228),(657,4612172460519297032262),(658,563012082002731049),(659,3481897),(660,544983389372350486),(661,15906439365),(662,27716632626),(663,195720317870121),(664,213310356422684),(665,114852638899395476649844766),(666,217708402933788),(667,28454830130),(668,28253503538),(669,213860246470686),(670,3416427),(671,217708537167902),(672,28723265586),(673,208915598368813),(676,2877935295169348960279),(677,3350807),(678,7748821409414953153042148835680284),(679,3547417),(680,136903627808964),(681,136901614280841),(682,11437553315291949621270),(683,13577366650333440614441),(685,7748752016769568865132611423666200),(687,1121500773102297238),(688,3186987),(689,3219755),(691,1517740015546105896),(693,3416373),(694,3449141),(695,3136275284443835736089),(697,15975132598552018321428),(698,3383607),(699,123709353795737),(700,3449143),(701,12655038424156780027926),(702,3547447),(703,12544177830024219893785),(704,14698496159),(705,3416379),(706,17114718423),(707,68727597662268),(708,3383639),(709,16107577515),(710,3383643),(712,3252549),(715,14227791955),(716,13624737989),(717,3481929),(718,3187019),(720,14315105791298295660616),(721,136902688039065),(723,120411020501141),(725,15532572889063620878361),(726,3449173),(727,3136315827835799674905),(728,215427259202817860231529644057),(729,1711436585461309485),(730,1873559573903409225),(732,3449175),(734,3514711),(736,3416411),(737,27985068082),(739,3514715),(740,594281344819634415148780257416),(741,986407079945765061),(745,3514721),(746,1711436584387567645),(748,66527701696548),(749,3449189),(750,3514709),(753,3383659),(754,563016481123041336),(756,136903493492920),(757,1724940787072729168),(760,3481969),(761,11437373172956055117849),(763,101167217836180),(764,117110337872040),(765,11363757331797856657449),(766,37782916629923850497703956),(767,4612194957624632320041),(768,118210252177591),(771,563016481458847800),(772,9150440845106532909222),(775,210018935758907),(778,14130768972544727466043),(779,210019204644991),(783,1715922041670615114),(784,4685981949314378358857),(798,1153060609539662037),(801,229263208513661),(811,14698496149),(835,118761685827733),(879,1663173),(887,76171182081799896777613436),(890,1144037463138140328),(892,9150666024538144800820),(894,972895730301067417),(895,544985588529823794),(897,4612194975768520573001),(898,215509513912350),(899,351317057905901598),(900,1720444884026351671),(901,33852911673072115048103966),(902,76776087785529172307804286),(903,2809977),(905,342309858516942876),(906,2878034374362090684444),(907,27808651550417786673471513),(908,572016530867839031),(910,93694961032856553415655449),(911,3481957),(912,102765631471777038054629458),(913,4464382312605236477972),(914,3088741),(915,23892369444),(916,140201558532283),(917,140754468577483),(918,199019188830250),(919,14497259701),(920,1148554809278111897),(922,11363757331797856657444),(923,136903627710614),(924,136905372737752),(925,118211795820694),(926,179775386009630),(927,3137879),(928,104465886920859),(929,1148550409621127334),(930,1302676),(931,3088753),(932,3383679),(933,69827109044280),(934,1121523865061073065),(935,3416405),(936,544986138151632964),(937,76169189234391357053116441),(938,210015244656702),(939,100617462030486),(940,25703686200),(941,27918278712),(942,4464526444837890195512),(943,1153058408234655928),(944,1121523864994226360),(945,3416445),(946,3121529),(947,140754603090110),(948,1724940787072729136),(949,1139515171880214682),(950,210015244656719),(951,1860056470931521615),(952,1531277205727518793),(953,1121515067961417897),(954,3449209),(955,118761551667401),(956,1153058409979502793),(957,3416421),(958,13171335596735547645977),(959,69827109437496),(960,1153058408301519029),(961,140754200436952),(962,113262516822174),(963,69827109437502),(964,1148521271623344282),(965,3121493),(967,139650796044455),(969,23958904894),(971,1121523865061089461),(972,208915598811228),(973,3579078225700204445769),(974,1585329197751541792),(975,140754468872373),(976,120409073827988),(978,69827109462072),(979,139104395993276),(980,572004986935361598),(981,3137917),(982,1153058408301502617),(983,4685981961960507056201),(984,210015244214327),(985,8523817022),(986,3121273),(988,77380144857964063808151721),(989,8121057348),(990,9445818460806795624623),(991,8560118013149794607240),(992,846776247090618516),(996,25502392412),(997,195720318197833),(998,12544200348022960726041),(999,27918327921),(1000,195720653742153),(1002,23891681348),(1004,139104932995308),(1006,101167217803285),(1007,139104932995256),(1008,23891451981),(1009,767561210961707746907247755289),(1010,14295400517),(1011,139104396083425),(1013,13577312605488510935113),(1014,25636626545),(1015,59379131236388),(1016,486435494503718932),(1017,69824491774007),(1019,8121057316),(1020,963872586918969395),(1021,1531274456680013844),(1022,1153058409375244457),(1023,1121496923871953046),(1024,25637150847),(1025,8560226109437798056007),(1026,23891189805),(1027,1585329197751697481),(1028,1531274456680013892),(1029,213860716535842),(1030,1540278906819895321),(1031,15680241429891399819337),(1032,391858251517845529),(1033,3137847),(1034,524940983927085953178378059812),(1035,1121514518675529864),(1036,1153058408234393753),(1037,117110606307492),(1038,1144037465285779614),(1039,508951841426784297),(1040,563016481123303480),(1041,69827377872988),(1042,188029844250711),(1043,1603400228895096940),(1044,571989592027619350),(1045,2877899259225504448536),(1046,195720653479977),(1047,69826572460105),(1049,230905831235613),(1050,23019380846),(1051,4612194985665668808784),(1052,15101255854),(1053,11363464597822077575204),(1055,1139543212782231701),(1056,140202162634926),(1057,136903627808916),(1058,855784546259771547),(1059,9445881514499979534494),(1060,628949710179373871667087892533),(1061,1531274456948449353),(1062,1531333830643507285),(1063,1531343734302113884),(1064,17114521774),(1065,77380661380308926557708457),(1066,13422469189),(1068,1153061708514156719),(1069,8781695127462283305118),(1070,71939646533719967592341662),(1071,140204444623063),(1073,633898146676441619514552549552),(1074,1148554810352271576),(1075,139650796044462),(1076,71939646520204220505120937),(1077,112712626946228),(1078,1540278906820108367),(1079,38387564232380472663433271),(1080,210015244181535),(1081,1720475121737383995),(1082,102266662002749),(1083,104465954169001),(1085,199023081169006),(1086,9335174029560744943768),(1087,8560302678328850587844),(1089,1711436585126076507),(1090,1153058407294771353),(1091,1711436585461620827),(1093,25637552255),(1094,188022595969094),(1095,22884794418),(1096,28186763326),(1097,1711436584387518493),(1098,15906226347),(1099,12752216223),(1100,138552223965364),(1101,1711470125062791260),(1102,1121496924677275796),(1106,12654718649889257062408),(1107,1044953874698936456),(1110,98967321780281),(1111,188022595969046),(1112,136903694655657),(1113,229262671650924),(1114,11363577187812761837597),(1115,1531277205324841037),(1116,83566709366837),(1117,14094897809208430526543),(1118,1121496923871936648),(1119,140754468577477),(1120,628949710548714133189345837182),(1121,1153058409375260825),(1122,229253677752355),(1123,544980638848450613),(1124,1153058407294894233),(1125,1153058407294886041),(1126,140754200232137),(1127,140754200207561),(1128,25302122558),(1129,1153058408905498777),(1130,1153058408100192409),(1131,231452701007907),(1132,59379131383858),(1133,140754200436920),(1134,12986944727634592063509),(1135,130304745889946),(1136,38386272807148185243189276),(1138,4464621033075992297528),(1139,12544222869319833788441),(1140,1585320401322893343),(1141,968378385838825625),(1142,1585320401255899209),(1143,1153058409375523029),(1144,1657394489444802633),(1145,210015244214303),(1149,1153060606049755323),(1150,188022327517206),(1151,140754468511931),(1152,140754200109209),(1153,1080966177231274111),(1154,12544686773617027620917),(1155,16107167855),(1156,14020507397294648033377),(1157,140754200223945),(1158,123709488275604),(1159,1603340846676647972),(1160,118210856075422),(1161,986406528176414878),(1162,27918327870),(1163,118210990366873),(1164,216059739791394),(1165,1144046261780734048),(1166,1144046258827943988),(1167,14698455194),(1168,3394592769463074332697),(1169,382843904430719004),(1170,1153058408301404313),(1171,1153058408234295449),(1172,1148557009375183023),(1173,837769594772856888),(1174,115463853326510728799469615),(1175,68727597793340),(1177,218257487732773),(1178,1531271707766530077),(1179,8120844338),(1180,68727597400120),(1182,945890769034245210116815806546),(1183,213863535337502),(1184,75264524651094624347521176),(1185,199027510034474),(1187,136903694680233),(1189,596759038582046463027678879880),(1191,1531292598890307604),(1193,1711436583985127484),(1194,1139513522209980564),(1195,1540348734533451928),(1196,72542338402950176748896392),(1198,1153061708312830135),(1199,140754200305865),(1201,140204713017569),(1204,1585329197751640141),(1205,66528037339192),(1206,140754468872379),(1207,1139515171880214698),(1209,1153058409979240617),(1210,118761551470745),(1211,563012082338537545),(1212,72846340749793457857699976),(1213,1711436585126027341),(1214,208915598680141),(1215,23891779620),(1216,120409073975461),(1217,8120729636),(1218,140204712927420),(1219,101167217803415),(1220,8121098276),(1221,3984879570974465761305),(1222,1540278906819698713),(1223,1720444884227645487),(1225,1121523865665069209),(1226,1711436583582212125),(1227,229260523905149),(1228,1121528812662096025),(1229,9482747969503688581270),(1231,23019012146),(1232,959370086870974617),(1233,103912238424172),(1234,14295834777),(1235,139104060137653),(1236,4612194975768654815305),(1237,1711436585125765173),(1238,11363577188362450542617),(1239,4612172439626495467540),(1240,1148520721666203814),(1244,16107151469),(1245,208923316428892),(1247,4612172460519297032242),(1248,1144046259231162536),(1249,17114521783),(1250,17114718433),(1251,572017631319015474),(1254,123709353984148),(1255,9187415407944057520296),(1256,208915598680149),(1257,130306423758996),(1258,75264487757625170706604217),(1261,1148531167496429742),(1262,132505044328614),(1263,4021732515179359797276),(1264,1139547610493493464),(1265,139104395993275),(1266,140204713058491),(1267,27505940426103576187879452),(1268,140754602672303),(1269,195721458786345),(1270,13577871053491706536009),(1271,1148554810352115913),(1272,1121513418693992617),(1273,136901614297225),(1274,101167352062102),(1276,72846562344937562890952873),(1278,123709353566356),(1279,1071974922304430246),(1280,1878069771338784859),(1282,855784546662473897),(1283,104465887043753),(1284,16175194270),(1285,118211795820727),(1286,113262516986039),(1288,9445881496906249781398),(1289,118210252169391),(1291,230909925572735),(1292,140204713058485),(1294,64382531563124441716531250),(1295,120410349281434),(1296,9445746394416463519904),(1297,62127910453298),(1298,229265087660244),(1301,120409946628245),(1302,120409074024606),(1303,104465954169007),(1304,28253716548),(1306,136351657132089),(1310,12214296627),(1311,139646097408056),(1312,206720401080441),(1313,16913399917),(1317,14698455189),(1321,1711466822836781115),(1322,12819095700),(1323,824258248618221716),(1325,13825990830),(1326,14020660526277907447900),(1327,1153058408100339881),(1328,1585377027581288540),(1329,1148554810351902895),(1331,1139540461855654068),(1332,104465886994582),(1333,100066833408057),(1335,213880648228894),(1336,27717927039),(1339,14056981987452252758084),(1340,954862088324022309),(1341,136903493329049),(1342,572019281593278537),(1345,25637667056),(1349,128107803115717),(1350,229255758594090),(1351,27985420380),(1354,25569361988),(1355,74961665921339462379929781),(1356,8265096218102433816648),(1358,1720477324451766382),(1359,14295793845),(1360,195721459048525),(1362,118761551593625),(1363,120410818691220),(1364,1153060609002791125),(1365,227054654545973),(1366,139104396058812),(1367,117111478722713),(1368,1153060609002545301),(1369,208924121595996),(1370,210570100744302),(1371,14295793821),(1372,5192893617573409747063214485872798),(1374,1711506408946368571),(1375,208922242687061),(1376,208922243399805),(1377,1153061708312797359),(1378,1153061708514123951),(1383,16107118628),(1384,16107479161),(1385,23892107389),(1386,1153058408905482393),(1387,1121513417351692441),(1388,3984879570974465810487),(1390,1144030867007455301),(1391,101167217836183),(1392,136904298897604),(1393,486435494503718962),(1395,6862999512079604842516),(1397,1121515067961319577),(1398,1121523864993865881),(1399,1121528813937500344),(1400,1121513418693976233),(1401,1711499811876741179),(1402,1153058409375260853),(1403,1139547611097014425),(1404,1121528813467279513),(1406,594271671789547818253552361522),(1407,1121523864993988761),(1408,131957301797036),(1409,968383333573910686),(1410,1585320401255964752),(1411,139104395993269),(1412,1532063),(1413,819702966440648729),(1414,139104932995259),(1415,136902687924377),(1416,1585320400852852761),(1417,104466155421850),(1419,3394583760614417907737),(1420,9187446935889221238937),(1422,131953610039350),(1423,131953475821620),(1424,628937620404948152976848126078),(1425,227061634875519),(1427,1139547611097129129),(1428,118761685827737),(1429,1121528812796190873),(1430,72846340749794557503545480),(1431,210023768080566),(1432,1121514518205628585),(1433,1080987070099947630),(1434,83568722632727),(1435,15906275493),(1436,140754468430005),(1437,7896161326736329605180),(1438,628937620404921124780940181586),(1439,12214247475),(1440,1966189),(1441,9187415411242793730216),(1442,210023767482430),(1444,17047617647),(1445,1080980467325198420),(1446,594275904210652220758072426608),(1447,767599599042507517036168462398),(1448,9371788262642006868122),(1449,136904768757969),(1450,120410818912410),(1451,6198669020846197506101),(1452,104466155421847),(1453,1080987070099947647),(1454,140754602614959),(1457,140204444623032),(1459,1071984269227262118),(1462,13577704420305493917793),(1463,13577812554525507960940)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2451806,get4 s2451806 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2451806 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd8e35383af0d59 0x78411c832f0bf1 0xe9c406415982b2 0xcc435686350cfa) (w 0x46424d8b668473 0x23c21184cb01ee 0x17e44cc85e9001a 0x6be0ac81ae865f)) (q (w 0x8e4352808b16a9 0x277a1c4c18b0c2e 0xb4c33e81b703f6 0x1d8c26d84d70132) (w 0xffc1fe83890c4a 0x342fc818b035e 0xdcc19786a30bd2 0x1f7c04784cb1332))) (q (q (w 0x1abc211815916c6 0x1a9c3ef8b630d5a 0xa9450b409982aa 0x255c11c86a50b72) (w 0xd640c586a70d5e 0x21dc19341af8356 0x17343a484ef047a 0x153422d89de836f)) (q (w 0x189c169c4d709b6 0xffc58885ab0c32 0x19f435786a1036e 0x6bc356818b0c6a) (w 0x5645b187df0132 0x6be0aa86a702aa 0x1fea0dbc1590f91 0x1a8447483ff012e)))) (q (q (q (w 0x22ec27584ef02a2 0x18742d687490ba6 0x1a40db86190c26 0x56404c81af0d4e) (w 0x1ab45b186af02aa 0xa9435240978fbe 0x6bc3008616835f 0xd0419684ef047a)) (q (w 0x136c10b81a4835f 0x6bc01886250ec6 0x1ab41bd88550692 0x56404787df0132) (w 0xb4a047c0970d46 0x1d242e786191066 0x23c2d4874f0b5a 0x5643ef86ad0316))) (q (q (w 0x5543538b630d5e 0x184a047c0990d42 0x7840db80979646 0x111c1054099811e) (w 0x206a0d7c4ef047a 0x1d8c26d82171302 0x209a0d7c1af0c4a 0x8e435185db06e6)) (q (w 0x134c22387c90c32 0x7b40c580450d4a 0x13a40658099035e 0x23c0f081eb09a6) (w 0x2660aa86a702b2 0x135c1f4800f07cd 0x17442dc84d303fa 0x220a065c5cf0ec6))))) (q (q (q (q (w 0xc143b184a50882 0x1a9445783fd0b6e 0x140423d80530196 0x108c357867d001e) (w 0x26404781e102b2 0x23c0f686348197 0x23bc42740cb8196 0x18642d686a30ef2)) (q (w 0x32c3e48501001e 0x264357842302b2 0xc8c00c81788133 0x55404c86a68197) (w 0x5661c183508133 0x151401d81910b85 0x4dc04e82d70a42 0xcb44a984d70682))) (q (q (w 0x1a9201dc7630e9e 0x1c944bf4179801e 0x1943ab4191897a 0xc443be87d0835f) (w 0x7840be41b784ea 0x1d3c2da417d811e 0xeac19682750682 0x9bc00f84ea8417)) (q (w 0x32c0a2401f8686 0x40437040cb90c6 0xefc37b410187a6 0x7ac04742398d9a) (w 0x26140a5896285a7 0xc9e198881e8647 0x20d4457432f82fe 0x18c456c86328693)))) (q (q (q (w 0x28c35443898c72 0x8f427d84f908f6 0x6142aa871d0d5e 0x1a8c02986a10d1a) (w 0x16dc3bd86350cfa 0xe9e4ab85bf0afa 0x40c13a829b121d 0x2c3435441038d3e)) (q (w 0xe9c4aa80d90206 0x166c2a7806d0062 0x16fc029877b0a4e 0x255c35185b70b76) (w 0x140f0867d038a 0x18d435081eb0c9e 0x1d2449e406d8d3e 0xeac2e785cd0b82))) (q (q (w 0x131415c4103865a 0xc40d285530986 0xa6e1a0834304d2 0x16a43a4858d1279) (w 0x40c1fe83050536 0xeac196820b0d3e 0x40e15286a10d4a 0x10a414dc8a70569)) (q (w 0x19f215ac373051e 0xb7c39743a783fa 0x1abc28386a90206 0x8b428486a709f6) (w 0x7ac02281a485bf 0x141c354810305be 0x142435384fb0d5e 0x18da081cb39045a)))))) (q (q (q (q (q (w 0xc0c27c42df84ea 0x39440a40238046 0x27821e9c18b0d42 0x140c26443e386f2) (w 0xfa61ee802687cf 0xfc618883af106d 0xfe6211842b08a5 0x102e275815109dd)) (q (w 0x95412b811b004d 0x246413183448237 0x1cfc45742638a36 0x102c183443589de) (w 0x10fe0ef88ea860f 0xfb41478169004d 0x27cc45343ed87d6 0x16bc3604457899e))) (q (q (w 0x116e31d86550d66 0x1342237c3910e71 0xcc43d4447d86fe 0x12160a480ec8903) (w 0x220a243c44311c9 0x23f2245c3af0c3e 0x1f3431a4497914a 0x129e19686a48937)) (q (w 0x1ca41f589e91081 0x173c53044ab87d6 0x239a257c7cd0e9e 0x18d40bf832d111e) (w 0x1a9c33386a50cfa 0x12ce3508927164e 0x199c33e89210c69 0x2fc13044b58d46)))) (q (q (q (w 0x1ad205fc213041a 0x1b6c36e86e112ee 0x34c21044bd865a 0x3ac12f848d02ca) (w 0x281c07b89870186 0x34e04784330eae 0x59627c885914b5 0x294a261c32d0b5d)) (q (w 0x144226fc4ed0f56 0x132c26784f7871a 0x234a290c42d03ca 0x78c02f45278a12) (w 0xa8c59b84a880bf 0x9c0ba8b2d0226 0x3dc213842113ba 0x252c07781168227))) (q (q (w 0x16c08982f5001a 0x30c504842100ca 0x3dc213887713ea 0xa4c17a83008187) (w 0xa8e1ef80268227 0xcfa180c42b15d9 0xf7415143038606 0x7342bd880c8547)) (q (w 0xb7c31c454580a6 0x19a43e8866a85bf 0x129e25386a08a8f 0x18ca2a6c0c709f1) (w 0x153e0c086910b5e 0x18d432785af0d3d 0xca625983288aab 0x15320b3c1670d19))))) (q (q (q (q (w 0x141c011833f08f6 0xa8a2aec85f0967 0x2d4c42945719252 0x14ac1aa457b8546) (w 0x25cc2bd855c8b27 0x164a2aec50712da 0x1f6428384e5107e 0x1a84571869e8af7)) (q (w 0x11042bd84a30b37 0x141c4b689730f3e 0xe1c59d457b8fb2 0x1e7c10b857b06f6) (w 0x13944b98af70992 0x1ee4013457b8a0e 0xf445a985b59412 0xde41c1830d07aa))) (q (q (w 0x15ee2bd85070992 0xea42f3c2fb058d 0x117c05383290bdb 0x25cc57b855d0af6) (w 0x1e7c3ec846109ca 0x164a194c50712da 0x139441f832914be 0x20ea194c5070fb2)) (q (w 0x1a340728aab0ad2 0x1a8c19886670c9e 0x25b455483730d4a 0xca427282170f3e) (w 0x141c26484cb038a 0x199c26186a08abb 0x17b435244c38c6a 0x130e34f864f0986)))) (q (q (q (w 0x117c1e882c70751 0x1f6423084e5014e 0x16bc35042c78a0e 0x19222bdc6350cce) (w 0x18b432986550b62 0x604324457b8af6 0x230c26145938c9a 0x1e7c4b6845f083e)) (q (w 0x1f6423084e5014e 0x13a42ae85070652 0x2d423c87068987 0x1624278898d050e) (w 0x62420785d70e92 0x19ac332862f04ea 0xa1e3fc85930a9e 0x141c26482c7072d))) (q (q (w 0xa1c2bd42c78aba 0xb1c0e2869f061a 0x1f642ae896d0882 0x139410b879f0652) (w 0xa1e26185070996 0x128c2cd85ed0619 0x117c220828703ce 0x157423080a712da)) (q (w 0x132c272879f0fb2 0x6042b740a78a0e 0x18d433386a10d1a 0x29c1bf869f0c9e) (w 0x1324194879f12da 0x2c82053c55d0a0e 0x2b144ed428790be 0x2cf4163c3dd0ae2))))))) (q (q (q (q (q (q (w 0x7c414381a1072e 0x12cc35742878a0e 0xa1c1c8837f03ce 0xca43cf896d014e) (w 0x157428384c90996 0x1a340c083d2814f 0xe4c333864f0d46 0x7142ae80a706f6)) (q (w 0x1e7c19484cb0992 0x19b2053c50712da 0xcc4408428788b6 0x18c42d7867e8653) (w 0xf4e331864b0d02 0x116e2728ab106a1 0x1b8a053c423014d 0xd7a23cc6d90662))) (q (q (w 0x29c43e435f86e6 0x130e15f89e68967 0x1ab435080430d4d 0x29c08786a88087) (w 0x1c22087c6a106f6 0x1abc3468625120e 0x43e053867d021e 0x199a278c4fb0955)) (q (w 0x151c33945079172 0x199c3a986a48a8f 0x1a822a7c6a10c6a 0xdc16f449b8936) (w 0x133216fc3430682 0x193a2aec4c91282 0x74e31a866703a6 0xa922b7c1ef063d)))) (q (q (q (w 0x2ad43f645718c7a 0x241c35483550cae 0x15ee053800f0d5e 0xc4431485f10761) (w 0xd441c3869f0fda 0x1a9c483857b1496 0x29c00786a90d5e 0xfca1d8c63d0a12)) (q (w 0x257c1fb457b801e 0x6dc34743f79686 0x18cc34a86970c9a 0x2d2c437459b8d22) (w 0x1b1c36680850d02 0x16be3c980a2810b 0x191c35f81b70cc1 0x107c2d785b18dd6))) (q (q (w 0x1f2a2d7c59b010a 0x16bc37886b90f26 0x166e20f859b010a 0x11042cd83cf00d9) (w 0x2c0432b85f7113a 0x5cc27084e50296 0xec4007804d0222 0x242c1fb406d814e)) (q (w 0x160417182e100da 0x444580846702e6 0x29c1d8800f009a 0x1b627084e50296) (w 0x1342f382dd14cd 0x14e20a5c00f0762 0x1a8c44586270b2e 0x1a7a170c4a30d5e))))) (q (q (q (q (w 0x176c2f882ab11e2 0xfde44586270c52 0xb84357873716b5 0x29c1d8800f009a) (w 0x219c4cd845685c3 0x10a439b857b067e 0x7944a34457801e 0x165e1cb86f50af7)) (q (w 0x165c48987ff0de9 0x160401682e108ae 0x3c026814b0752 0x52e03685090762) (w 0x1d3207cc00f01f1 0x2b7c016842b0362 0x3c02681e101f2 0x1b342d886f081f3))) (q (q (w 0x1a820d8c6a907ee 0x1c426781c502c2 0x107c05381b10852 0x6c600783b1009a) (w 0x1c435782e51115 0x43e087839685c3 0x1340d884c105c2 0x14240a5800f01f2)) (q (w 0x6c61d880a700da 0x1b428480f9021d 0x6c4458800f009a 0x1d52087c3b10296) (w 0x7ac59886a905ca 0x107c0d8810f0d5e 0x1424053814b01f2 0x3c1d8804d00da)))) (q (q (q (w 0xd9c58786f480db 0x3e61d8800f009a 0x614087cadd1445 0x1bc434e81a10d16) (w 0x43e08786f08297 0x1a143418a7d0cfd 0x29f434741b18d02 0x61434886950d2e)) (q (w 0x1d245a241eb8362 0x1a42170c41f0bae 0x28c042c443010a 0x29c07c86a905c2) (w 0x3c1d8804d00da 0x6f43c781be81f3 0x1340f3800f00b6 0x3e403683b1001e))) (q (q (w 0xe443d6811081f3 0x13403680f90a12 0x1b605383b1001e 0x1acc3688a7d0da5) (w 0xb8628887fc81f3 0x1b400782d30856 0x22c421587fd080e 0x1a6c42486768763)) (q (w 0x137c34643f78d96 0x123a260c41f08af 0xaac34f8311120e 0x186430d85db0be2) (w 0x1abc356890b1582 0x290c00785110d52 0x146226fc3cf00da 0x9d435180370656)))))) (q (q (q (q (q (w 0x199c35086350d3e 0x137c0368a430762 0x1ab448384c089bf 0x137c29086af1486) (w 0xec4007804d00da 0x1a8c195803c8983 0x1ab456086130d42 0x137e1c68738807b)) (q (w 0x1304007804d007a 0x58201ec06d0762 0x107c350867d1172 0x50407741618cce) (w 0x79428cc8bd0f7e 0xf400681610a43 0xec4215800f009a 0x2cc40068518807b))) (q (q (w 0x199a0b0c42b03ca 0x18642bc867d03b2 0x3c412286ad1582 0x128c260842b00da) (w 0xec401e8161083e 0x24120ecc00f009a 0x1a9c33386a1077e 0x1ab456086190b5a)) (q (w 0x1304215806d048a 0x2822122c3b1007a 0x76412289ff07ca 0x1c2201ec4c1007a) (w 0x246c34a86e50c2a 0x3e607c89bf0656 0x6c407c80850d8d 0x1c343778a4303d6)))) (q (q (q (w 0x134036851108fa 0xe444a34085801e 0x7bc215808501f3 0x264c28841b1807a) (w 0x1b400781b1063e 0x6c601e81ef0856 0x3c07b886700bd 0x1d8c56083f680bf)) (q (w 0xf944608a9d0c4a 0xb4c23f8a0900be 0x1b423581b115f2 0x6c601e800f009a) (w 0x230420f8a251229 0x3e60f780f883b3 0xb4c036830103b1 0xf40f780f9010a))) (q (q (w 0x216007804d0856 0x3d421083010525 0x21da07cc42b004a 0x3e4042805f04be) (w 0x7bc007804d0362 0xf40f78401007a 0xe2c0f78946807b 0x17e2d38744809b)) (q (w 0x199c042c4470559 0xd4c018802b01aa 0x1ab402f82610b96 0x71403688b1001e) (w 0x3e601e894703ca 0x10ac00783cf0065 0x251c0f288b1009a 0x3e401288688363))))) (q (q (q (q (w 0x3e6215803d0362 0x564570802b143d 0x9407a89ff07e6 0x6c607c803d001e) (w 0x14420ecc05f004d 0x42c15b83190636 0x6c40ec828d0842 0x10ac264800f01f2)) (q (w 0x3e601e894700da 0x2b8401582fd0751 0x56607c803d02b2 0x3c288805f1411) (w 0xf407c84c900da 0x6ca02fc1590856 0x1a8c02984eb1026 0x3c33386af0c6a))) (q (q (w 0x3ba07cc67d06e6 0x45e08c811702ee 0x21c208cc5070cf9 0x6cc29985790c4e) (w 0x1a9c35180530456 0x3e433e86af0c6a 0xdcc1c186ad0232 0x3dc333800f00da)) (q (w 0x17c01e804d01e2 0x3e6215852081e3 0x10ac18f81170a21 0x1a9c48387ae822f) (w 0x290c35486af0d3e 0x6417c4159801e 0x3be0868b3701de 0x11ac21082f50949)))) (q (q (q (w 0x3c05f825908ae 0x195c4e9410d9132 0x4540ba810d05ba 0x9f455b410d801a) (w 0x5dc08681b18036 0x1082086c00d022a 0x160416581b39412 0x15b40cb866683b3)) (q (w 0x185c117862709aa 0x7642cc83550062 0x6c444c80bf0946 0x3c3568119021a) (w 0x4540ba81770256 0x3bc3578159001a 0x3e408b84c502b2 0x10ac036800f01e2))) (q (q (w 0xe1c006838306e6 0x3be01e804d00be 0xe0c07782d305c1 0x1b4007842b00be) (w 0x1444477405f807a 0x3c61b9819881df 0xd4448f827b0149 0x5ec07740a5869a)) (q (w 0x18040638b1881df 0x79c1bf86fd0522 0x45e20c8b28821b 0x132202ec05d06f9) (w 0x27ac32d412b89f6 0x5fc07287ee82b3 0x295a0bbc33102eb 0x1d2420541998092)))))))) (q (q (q (q (q (q (q (w 0x103a01cc6030072 0x1dba0d8c4d70672 0x5ac3b441d98656 0x1444480416b8482) (w 0x8ae11c86ea83d7 0x8e6129825107d1 0x18d432781cd0cf9 0x1a8c53b8882848b)) (q (w 0x1e2c24d42598d5a 0x94010833e84bf 0xab616686a484c3 0x1f8a0bec2d302f9) (w 0x13ec27c4185830a 0xa5e14b83408597 0xcf216ec3d70649 0xec4a742e18962))) (q (q (w 0x2cc1ff403b8e9e 0x1d7416b84d685eb 0x12ec3028763078e 0xa3c204829a85f3) (w 0x2c48588170852 0x243a17ec37b0ee6 0x70a18cc45501c6 0xb84462432581ee)) (q (w 0x3643ee42e181be 0xd445158ae08673 0xdf62808972867b 0x27821d8c3830e71) (w 0x6bc0b043d78722 0x6be28888cc82c3 0x253a1f2c50912bd 0x265204ec227013a)))) (q (q (q (w 0xa4a1f4c4b70eca 0xea149c34d053a 0x784047429d876a 0x95c17b8026811f) (w 0x2d7423d8767094a 0x216a12bc4230a02 0x3dc21043f79412 0x21641514401884e)) (q (w 0xbdc0b244098a0a 0x7c446d44558a02 0x11f61c5878288af 0x10c40788b2b0065) (w 0x3c60ef82348067 0x9b2218c3311319 0x14ca136c3af0662 0x11fe30c862710e2))) (q (q (w 0x140c044c0890545 0x140c4f482a2894b 0x132612a82a28983 0x8f427481a102cd) (w 0x18dc221838889ab 0xe0c0d0838d0722 0xe2625284e906f2 0xe0c1c881c509a9)) (q (w 0x135625284c106f2 0x19220a9c153050d 0xf4c0a981cd0392 0x135418f8b4d0712) (w 0x6841c683910a06 0x8f427483790706 0x54e25284a30982 0xe0c1c8800f0a9d))))) (q (q (q (q (w 0x2d8c0e280a7094a 0x54e26084c902a6 0x13a40d0824502cd 0x8f4252815302e6) (w 0xde41c183910982 0x132426041538a06 0x1cc157415382a6 0x1b72039c23106ae)) (q (w 0x5da0b3c6e10bfe 0x3c39c81671486 0x59e252868d02a6 0x140c0b380a70221) (w 0x199a0b3c667094a 0x1a8a0b3c167038e 0x193a0b3c16707b2 0x59c0a983e70856))) (q (q (w 0x153442341678cfa 0x140c0b381cd87ba 0x8e611c84f882cf 0x1a9431a83290d45) (w 0x1cc411c868d001e 0x1e0433e81670a06 0xf640b3850302a6 0x29c42eb4153938a)) (q (w 0x199c32780e512fe 0x1ab40a98aed0d5e 0x54c357416787c6 0x59c1bc81168473) (w 0x114413a8718822f 0x1a7c33e86ad0d42 0x1eb4284868d0d52 0x1abc08b810d06f2)))) (q (q (q (w 0xce41a3416782a6 0x1a7c2538275121e 0x135c30c85db0b5a 0xa941568451054a) (w 0x59c0f686a90d42 0x45c1bc87ad0a12 0xde43d685090d5a 0xde408b8975022e)) (q (w 0x59e022890c822f 0xb72143c0291219 0x2434054840d1442 0xf6c08b83790aa2) (w 0x1ab45218ae68153 0x24341bc8686855f 0x92c04286ac85bb 0x2162848b030386))) (q (q (w 0x2140f8841906d5 0x74c1ed890d0062 0xf6c48880a90cce 0x243408b81670052) (w 0x26bc33c408585ba 0x1d8c55e431f8dee 0x1a3418f888b0c4a 0x454246858b0422)) (q (w 0x15ec07a81191486 0xf6c48880850856 0x9f400c83cd1132 0x2434018802b05ba) (w 0x341bc81530aa2 0x59c0548509022e 0x22627f8088810b 0x2a627c825110a1)))))) (q (q (q (q (q (w 0x24da08ac8dd115d 0xac06a42118662 0xea417d802684a3 0x1a9c1b9851c85bb) (w 0x11444e42fb86f2 0x18742e98806863f 0x4c4352869f110e 0xce635381318d5a)) (q (w 0x149433343478852 0xd5e32782730d5a 0xd1c354436b8d4e 0xe260a98b48868f) (w 0x23844484347868e 0xf2454a85b31462 0xf2613a89a9078e 0xd1e1a3890703e5))) (q (q (w 0x54c1cb87810221 0x60419343cd89f6 0x1aa435286a30cce 0x1b41e6831f0c9e) (w 0xb2c127868d10a2 0x11ac21484fb1586 0x1a821e6c42b068e 0xf4e34f83110f36)) (q (w 0x1b021edc1530d4e 0x1a941ed86b30416 0x232c35488d50d4e 0x1b45618851079a) (w 0x1abc1a384fb02a6 0x40c011420b88d6 0x19c21edc4fb079b 0x1b6c32c8683065e)))) (q (q (q (w 0xcc40ba866687c7 0x24cc29f41758886 0x175c13580550822 0x150429688d90b7a) (w 0x110c0ba864902fe 0xb9c351833108e2 0x15342158153067e 0xd1c357846b09f6)) (q (w 0x1abc0bc820b0cfa 0x153419f820b079a 0x54c235834709f6 0x5dc33441758d5e) (w 0x194435984430cfe 0x1aa2173c6b90d6a 0xcfc1ed82e702ea 0x13ec2a6815300da))) (q (q (w 0x82c1a3846b0d5e 0x4420bac4290856 0x1abc0ba84fb0152 0x1a82054c34708d6) (w 0x193c3538635036e 0x206420c835f0d52 0x13ec21581530152 0x1a7c1a386af02ea)) (q (w 0x12ca054c9070852 0x133447f84e500e6 0xdb2039c3830a12 0x1624457417580ca) (w 0x3c0a9836a836f 0x1abc0f781ed0d52 0x4ac357420b920e 0x2a4483837f0416))))) (q (q (q (q (w 0x15341f5885c8417 0x1abc09584fb0596 0xd1e48380a908d6 0xaba143c2870e75) (w 0xac02284f501aa 0x2a447788430062 0xabe1a38b49038a 0x1aa417e81310555)) (q (w 0x54c00783470416 0x2972155c2af1692 0xaac38f81310c36 0x82c3548a4305fa) (w 0xd1c00782af03b6 0x1b2a155cb4902a6 0x1ba433b864511ce 0x177430d84d70dc2))) (q (q (w 0xd7e0ed85df0e3e 0xd7c3548357013d 0x54c15782ab1486 0x82c1a38b49001e) (w 0x16b430c8ab286af 0x1a8425e82de86d7 0xfb42a382df86d6 0x11ac521835f06ae)) (q (w 0x3c15781db0416 0xaac5a48153068e 0x290c0ed82de8417 0x290c1af85468557) (w 0xc456981a6855f 0xdac25e81010686 0xaac15781db0d42 0x2d2400784fb1486)))) (q (q (q (w 0x132c267837906f6 0x2a4105876115fe 0x1c7c30d8ab2834f 0x13ec0ed8a43034e) (w 0x133c1bc8b49001e 0x2a410587610996 0x6ec0a0848c834f 0x22f407b81e50f7e)) (q (w 0x6e417f84208283 0x95406384cb004e 0x4c20ddc2cb09f6 0x6ec3548b49001e) (w 0x1a9c23580a91692 0x15f42f9867c8263 0x82c2df83a68417 0x1a8c31a86a50cce))) (q (q (w 0x108408180fb0ade 0xcfc01282ff0046 0xb2c27d823d018e 0xc1ae420b801e) (w 0x122c30c81870b72 0xce212ac88304da 0x4c405481a70416 0x11ac3548b49001e)) (q (w 0xacc45f82808263 0x70417b80fb0216 0x132c19f802505fe 0xb2c27d8387018e) (w 0x4c43568b490256 0x31e23580a9034e 0x3ee007806d0ded 0x31c5a481bb0d59))))))) (q (q (q (q (q (q (w 0xd92063c0a908d6 0xcc412a410b8506 0x1a9433e82950257 0x241c0f980c70262) (w 0x1c7c30d88828377 0x199c007882d0d4a 0x17a41c381e1035e 0x42c4e741af89a6)) (q (w 0x2c141ff830500d6 0x16e42e982690ff6 0x187431a82590b5a 0x24242d186a10c32) (w 0x134c00786a504e6 0x6ec0d786af0342 0x69c09880c70c9e 0x111c35389070d52))) (q (q (w 0x79443b410b818e 0x4ac33e411b8236 0x1a9c14a84470d4a 0x42c08d800f018e) (w 0x241c35780a90262 0x31c0d386a2818f 0x24740bf810e818f 0xf941a580fb08f2)) (q (w 0x54c0d380a90dee 0x52a085c907018e 0xd2c0d3810b0206 0x241c37b83e50152) (w 0x42e0d580c702a6 0x1a2c57a81411679 0xd2c1f2800d0216 0x1bdc23c83d70a12)))) (q (q (q (w 0x31c0a980a901f6 0x31a054c1a7120e 0x1c1a063c9070472 0x1041a8405180a2) (w 0xff415880e081f7 0x1e5a085c80904d2 0x13aa087caf509ee 0x10a408786af05ca)) (q (w 0x1abc483836705fa 0x25e04b89ba821f 0x14b2095c30b0279 0x1d1c24a41318312) (w 0xe1c073413d896e 0x50657c8af281cf 0x62c2fd828b14f1 0x8740c081970e6a))) (q (q (w 0x1a8c2bf86348297 0xe341bc83910d3e 0x193c0a08634834f 0x7140cb85fb006e) (w 0x108c28681a709a2 0x10c35080c90d52 0x134c0c0818b03f6 0x15ac3b1874f043a)) (q (w 0x3260e488288087 0x5063b184471355 0xa4a0cbc1250879 0x63425d41a7880a) (w 0x6be3bb801a831b 0x1aa2003c2d1000d 0xab43cc41bb910e 0x18943b1814103aa))))) (q (q (q (q (w 0xa40d241c189d6 0x1d9a0e4c1dd0eae 0x55e21287bd02ae 0x156a0c3c1870a3d) (w 0x22ba0eac40b1066 0x1ec404941f3914a 0x186431383a1073e 0x17440ea40938b8a)) (q (w 0x22bc2dc809283ab 0x42a049c33100a6 0x1134298410b8ba6 0x934589420b889e) (w 0x8e60508082843b 0x1ba10ec21d004d 0x14ec2d0425584f6 0x3e44f8800c84b3))) (q (q (w 0x93c3a0878881f3 0x32c17b814484db 0x48426140cb8a02 0xeb406642818246) (w 0x16403b407f80fe 0x16e4085405981a2 0x1de30c861d0b5a 0x512068c47502d5)) (q (w 0x42e212847b02ae 0x5ae146831b056d 0xa2e0f1805b037d 0x1bc2146c58f04f1) (w 0x131c1a9429392d6 0xa9454580450bf2 0x1c12155c4290856 0x22d429842ad8ac6)))) (q (q (q (w 0x841298b12855f 0x11ec13080ca84a7 0x5a400540cb82a6 0x54c42882b509e6) (w 0x5ba0b4c28f0a02 0x10a45a9416f8aca 0x1c2a158c2b5102e 0x7c40442b385da)) (q (w 0x16dc2dc874f0c4e 0xad6288890a803f 0x1a8a15bc3e50d59 0x19f43278667065e) (w 0x1aa4492806d0d4a 0xe4456a81170a4e 0x262a08bc509014e 0x12cc35042d1865a))) (q (q (w 0x1a7c333844305a2 0x45c31a80a70d52 0xcc458542df8d4a 0x2141c186a30f02) (w 0x142405381170c6a 0xc2e090871285cb 0x1cb416082bd024a 0x175c01a85e303ea)) (q (w 0x129c35080a30fe2 0x1a7c357844305ca 0x1a9408b86350d52 0xb9605380c702a6) (w 0x62416082bd0615 0x178c29684370872 0x1a3417282de8617 0xb7e35682b700da)))))) (q (q (q (q (q (w 0x18d433382d10d41 0x1cc22086a50d3e 0xb7c08182a10ae2 0x1ab415b81170a12) (w 0x88611088e0822f 0x12d2150c4230195 0xade0c586a7077e 0x18d433e80930d45)) (q (w 0x10cc1df874d06f6 0x1a9c35786a5161e 0x2cba049c05f0cce 0xcdc34680430c4a) (w 0x97c4e840438126 0x24c35383bf00ba 0x10c15286a5065a 0x2c3c15b4043866e))) (q (q (w 0xa021c0430126 0x199c30c809391ae 0x38422387c90916 0xcac15286a5003e) (w 0xefc0be86a3045e 0x148a00fc6af066e 0x186424586670126 0x1a94186888708a2)) (q (w 0x43c15286a30d52 0xcdc1df801f012e 0xa5435386af09a6 0x10a4021833700e2) (w 0x189c2d6884c803f 0x5f44dd4043877e 0xcdc26d82a510ea 0x24c02186a48127)))) (q (q (q (w 0x10e1df86250ec6 0x136c0578137060d 0x18641d083ff09ae 0x1d3c2d6858d0b9e) (w 0xcb434f884b0b52 0x24e02186af077e 0xa9420f804309dd 0xcdc00f80930d4a)) (q (w 0x208a00fc6a70d5e 0x4340b04043818e 0x1abc1df80428127 0xbc412440af8d4e) (w 0x102c1cf83a1016e 0x1d242c684ef09d6 0x189405982ee816f 0x1a7c138803b07fe))) (q (q (w 0x126c44981e7085e 0xcb4057801f11ce 0x136c09b85cd0b52 0x1abc30984d7066e) (w 0x1c8201dc6a7077e 0xec33380b383c2 0x16a430984db042e 0x7c0d583bf016e)) (q (w 0xee35386af065a 0x136c44d82170165 0x1a9c1df85a90c26 0x814296401f803e) (w 0x1d242c684ef0742 0xcb401d81fb003e 0x7e35386af077e 0x5f4346803d01b5))))) (q (q (q (q (w 0xcdc00f86a5054a 0x25dc34f401f815e 0x2be353803b8d52 0xa0c214811b139d) (w 0x16e42d580e10c6e 0xcb42d6834104d2 0x1864188800f0d4a 0xff418283ff003e)) (q (w 0xefc30e85d30d46 0x42c1cb40b38d4e 0x1404211886506fa 0xc1400f80b30d52) (w 0xcdc30e85d307fa 0x95a059c6a7077e 0x1a92085c4d70882 0x2cc085800f0376))) (q (q (w 0x2ce35383bf003e 0x2ca085c17110a1 0x2db2059c01f1386 0x16c0de411b888e) (w 0xea0b0c0b303ce 0x58427a88c916c6 0x7c35380b303ce 0x1a9c480803a8167)) (q (w 0x21941bf80ca82c3 0x240400f81610846 0x119408d40cb8ade 0x586063811b8f92) (w 0x7c0658501015d 0x46e08d86a88197 0xefc35180770f91 0x1a9c06584290726)))) (q (q (q (w 0xa6a03bc0cb00ba 0x242c1bd828f0a02 0x217c05740cb8852 0x1dc00f800b0196) (w 0x242c27983ec815f 0x32c42f803a8197 0x7e05786a7003e 0xefc3e481b50c31)) (q (w 0xcdc00f80b30d4e 0x200c070401f80ee 0xee1fe86a3060a 0xa9435283b50085) (w 0x54c357833700ef 0x137c03b40af803e 0x7c0a986af066e 0x1a3422986ae80ef))) (q (q (w 0x114408c85fc8167 0x1aa40c080370af6 0x1a340598aeb0c6a 0xe34087807710ea) (w 0x134c19b801f02a6 0x7c0a9810f0cce 0x7c26f84d3066e 0x1a8c38b867c80ef)) (q (w 0x2ce3338635076a 0x28a065c50d0ab9 0x1e6430c85db00ee 0xf448140a38d52) (w 0x28c1da86a5054a 0xcdc1bc80cb0147 0x32e00f81530d5e 0x7c422983f915dd))))))))) (q (q (q (q (q (q (q (q (w 0xa9401e868d0cce 0x1abc06580b30d4a 0x11bc19b801f02a6 0x241c0e0403d803e) (w 0x54c357803d0d52 0x199c2698337003e 0x2ce31083c8807b 0x54c35780af1205)) (q (w 0x7c01e88d30a1a 0xf400f83910af6 0x1abc19b80a2815f 0x52a051c01f02a6) (w 0x176c2b682cf066e 0x7142238a530c32 0xcdc15288db0d1a 0x14344b980af00ee))) (q (q (w 0x32e051803d003e 0x1a9419680770aa9 0x7c2868973015e 0x199c06580a3007a) (w 0x1aa201ec01f02aa 0xf403b869f0e06 0x1a92051c3b5065a 0xcac05940af879e)) (q (w 0xf3c34f86a90d46 0x54c357803d088e 0x1a9419b82a50d1a 0x7e00f80770146) (w 0x1a8201ec03f0bed 0x9441a84077803e 0x180c3a482f48147 0xe7a059c60d0ba6)))) (q (q (q (w 0x5d2065c2bd0766 0x1d0a087c377051e 0x2cc0ea414b851e 0x13bc5a741558eea) (w 0x1dbc17c871482e3 0x23920bac4bb0c06 0x180c2c481ff10da 0x6d6151851482fb)) (q (w 0x8da0ddc02d0429 0x96409e41c184ba 0x79e060825283ab 0x1812102c2910365) (w 0x4d43894215951a 0x8be41085e5078a 0x8de27382171439 0x1f020a1c14304f1))) (q (q (w 0x99421d42538092 0x95e2b0859d024e 0x14fc03288f30d25 0x170c19880910386) (w 0x102c275823d08ee 0x181407b86af09de 0x193c59786030e92 0x180c3a480df01ca)) (q (w 0x2dbc354425f8976 0x176c5b6809e84e3 0x27e31485f10c4e 0x29c054811700f5) (w 0x1c213cc01f0d5a 0xea038c4290126 0x16e42e9880904d2 0x13ac313862b0b5a))))) (q (q (q (q (w 0x1a9c01dc6a30756 0x29c05481170016 0x1a8a141c01f0d5a 0x7944fa804f0692) (w 0x168c21480710506 0x2a4352833704f2 0x79600f86ad014e 0x1a8203bc0770d59)) (q (w 0xa9427886af03ca 0xa461d586a68507 0xc0a0f2c1e50d5d 0x93c0f3c4f903ce) (w 0x45c15281e509f6 0x1dc350828309a6 0x114445987ce83cb 0xe0c35783b10d52))) (q (q (w 0x5cc18f428383ca 0x134c0f2808f0a22 0xebc021408f8506 0xa0c35786a50d4e) (w 0x6e410280268087 0x7943b0824d0496 0x7941b980a30846 0x93644186a68373)) (q (w 0xebc3518331016d 0x6ac0fd81b90d4e 0x134c12686130086 0x1abc1418447011e) (w 0x20b433340438d4a 0xfba047c64f0d52 0x2c2440e40b7822e 0x45c1b9806506da)))) (q (q (q (w 0x3e20dcc04303ca 0xe2c07d40f9809a 0x10c0dc80b681f7 0x161458483028087) (w 0x2de12781530596 0x28c42184c503cd 0x54c2af81bd04a2 0x10c0f280b7049e)) (q (w 0x2de1308b128147 0x54c0518065005a 0x2c4a021c043049e 0x92c16e40a3945e) (w 0x10c584808b0146 0x2c241258a2c8147 0x22c02141b98086 0x7840dc8251154e))) (q (q (w 0x10c0f2806d0146 0xcc44cf83608087 0x6e62f882708147 0x10820f2c2910d41) (w 0x2d8c25682ff0212 0x298c0b28455028a 0x426211847b0a02 0x2c3c0a2cb170c69)) (q (w 0x199c0f2807b02fe 0x45c15286a5065a 0x19f405380c70206 0x1a8400f86ad0086) (w 0x1aa413f864e80f7 0xa94352832d0cce 0x7c3568103014e 0x1ec021867d0d42)))))) (q (q (q (q (q (w 0x5961f186d080f7 0x5fc051c0530145 0x19f433886d10c7e 0x14da0f3c6a50086) (w 0x1aa431b8443101e 0x29c19880a3018e 0x19f40bf806d0d4a 0x199c03d804d0086)) (q (w 0x13446781e70d46 0x1b403d817b00e6 0x5fc0cd86a480e7 0x13ac31380a38cce) (w 0x1abc05380c700da 0x1cc021867d09f6 0x1862039c07b02f6 0x1a94223824d0146))) (q (q (w 0x1cc021867d0d5a 0x47421c40a380be 0x85c1a8802b0426 0x1cc356844709b2) (w 0x189429e87630706 0x1ec1d880c709d6 0x28e05181530d5e 0x47634f87eb0d51)) (q (w 0x6e612681b90c35 0x4240b480c7088e 0x13400786a502a6 0x28c47780730d5a) (w 0x14420f3c07b0856 0x10ac47780430066 0xec4042403380f6 0x210a019c07b0066)))) (q (q (q (w 0x79c019873b0052 0xce03d80730146 0x1ce06381b90d49 0x1ab41c1844700be) (w 0x40c4588af105a6 0x18d2019c07b0066 0x16dc02fc6a303fa 0x19f417e84471402)) (q (w 0x10c019807b15ae 0x42400786a50d5a 0x46a051c6a70206 0x28c1d7811b818e) (w 0x3c35281090d4e 0x2802051c1030d5a 0x1abc4458625088e 0x40c05186ad0132))) (q (q (w 0x11403387a083cf 0x1a9458482ab11de 0x26428886a703ce 0xcc03d8ad70146) (w 0x19e08186ad0086 0x1ec03383830e5d 0x199c0c7862480cf 0xfec033833709d6)) (q (w 0x1ec1d880c7022e 0x7c2051c1530d5e 0x196a081c5e900ba 0x5de33986d302ee) (w 0x79e0bb83f102c9 0xcc275809f0d51 0x1abc06380a300ce 0x19c01980430206))))) (q (q (q (q (w 0x564339409f80f6 0x5a2081c6a716da 0x17c4081805d80ba 0x93430c861b0bb6) (w 0x27c27884ab0d5a 0x31c05180670066 0x27542a8409f80f6 0x1ec288875f11de)) (q (w 0x1a9400780a300da 0x17c4081409f813e 0x13ac31386290bb6 0x1ab403380c70d5e) (w 0xb9a081c0330146 0x40c00786a503ce 0x28c01980430cfa 0x19c356809f018e))) (q (q (w 0x199c0bf85388207 0x1a8c12683310c32 0x1ab403380430cfa 0x566352809f0146) (w 0x64005825b0b91 0x56400780a503d6 0x1ec08183870852 0x592052c0a30066)) (q (w 0x1a9417381770fd6 0x189c2ed808e8207 0x19c01986af09d6 0x1564067408f818e) (w 0x3ec31a40cf8a3e 0x40c2f785b903fa 0x23c27d88cf0d46 0x27c052806d0d4a)))) (q (q (q (w 0x1ec021867d018e 0x23e05180670066 0xd8a04fc3af0d4d 0x296051808f014e) (w 0xcc32789eb0ccd 0x29426b86190bb6 0x19c04780a70d5a 0x3ee23e8456814b)) (q (w 0x40e012808b16a1 0x22641f9808104f9 0x29c045815d154a 0x2c240848103004e) (w 0x7c403d80fb098a 0x28c021803300ce 0x1d8419f4081811e 0x1a9458481030102))) (q (q (w 0x108c051807b014a 0x10e021808f0212 0x176c58f82a70d51 0xcc03384eb0c4e) (w 0x13ec35780a7018e 0x111c356844109c2 0x61c29a40338086 0x19e15681268087)) (q (w 0x111c0a9800f00e5 0x1ee22281b880e7 0x2702039c0730d59 0xac2040c1530066) (w 0x183a047c0810aa6 0x18d40c285790c4e 0x7b433e808f0d46 0x1a340a986af03c2))))))) (q (q (q (q (q (q (w 0x2062f480810066 0x20604081c50bd1 0x105c53d831f0489 0xcc34681530d5e) (w 0xe0c19e86a4811f 0xe240c489c68147 0x120421a828500a2 0x54c35783310c42)) (q (w 0x7ca052c0330d1a 0x17dc2af8031009e 0x19f40f080a5047a 0x1405183310a8a) (w 0x105c0688a7b0c6a 0x1a8c34f864f08a2 0x1a34042808f0d52 0x54c35781170066))) (q (q (w 0x1c7431740058102 0x189c31285790282 0x107c25181c509de 0x3e44a3804d0cfa) (w 0x1abc08b80330d1a 0x22c4002838302a6 0x212002c383000a 0xec400286a3050e)) (q (w 0x1608b801f0d42 0x50431240818d4e 0x23e04c86ac810b 0xca431a4099814e) (w 0xcc34680a38cfa 0x1ab2052c31f0d4a 0x1abc27d86a9110e 0x5cc16980c709d6)))) (q (q (q (w 0x16e43b18627014a 0x1a9404088af0b6e 0x29459a867c814b 0x3443ab831e81a3) (w 0x29653d80a5009e 0x233c31485f10239 0x290c063851109d6 0x3c357808100da)) (q (w 0x29604c80a5000a 0x294068c06d00ed 0x2941e9808081f7 0xd9c081c0fb0d4a) (w 0xea084c0a70d52 0x29c26983590152 0x28a01dc0810852 0xec35784fb15ea))) (q (q (w 0x10a408480330d1a 0x19f201dc0fb0d4a 0x13ec35780d30fe6 0xec2a9800b0996) (w 0xcc34680fb061a 0x40c21483590212 0x1aa405286a1014a 0xee0528077014e)) (q (w 0x26417e40a38d46 0x46c04cc3670146 0x3c35283af011e 0x25a052c6ad0102) (w 0xcc04086a5075e 0x1d243d840978d5e 0x19f4019868d0c26 0x2a41008ac08153))))) (q (q (q (q (w 0x1405286af012e 0x25e04780990d5a 0x1d7c17d81610d8d 0x7c04085110f02) (w 0x1404b81e10d5a 0x25c0858099011e 0x10da01dc03b0d46 0x210a047c4390502)) (q (w 0x2db204bc0a3008a 0x1459940998886 0x28c05382fd012e 0x17c404c40978076) (w 0x19f435787090c52 0x20641b3810d09f6 0x204019868d012e 0x29c35480a30076))) (q (q (w 0xec05380c70076 0x25e27d80768077 0x290c00f83f10d61 0x183a04cc0c70d5a) (w 0xcc3468667010a 0x1abc05386ad0076 0x7c350803b01f2 0x1406d80a70d5a)) (q (w 0x216019868d0076 0x111c26e819b0c31 0xec01988750946 0x20400786a5075e) (w 0x108c042850111de 0xa82051c0a70d5a 0x27bc47780a306fa 0x1a8404285010846)))) (q (q (q (w 0x21605386ad003e 0xcc088807380e6 0x1ca051c03b010a 0x442039c0a309f6) (w 0x2d5c33340a389f6 0x74c27d86ad0d52 0x1a3403985a3119e 0x1ce042803b0066)) (q (w 0x1a34002803b01b5 0x1ce03980a58066 0x1a9427d84930d59 0x29e019868d001e) (w 0x1ce039803b01f1 0x512054c03b0ccd 0xcc34680a90302 0x168c039839b061a))) (q (q (w 0x140f280730d42 0x34435240a980e6 0x1a8413c80730152 0x1cc35040a980e6) (w 0xcb4257863480e7 0x2bf2068c0810756 0x1c406886730302 0x2a40868093066e)) (q (w 0x1a3401d808500e6 0x1b435240718066 0x1cc00f86ad00e2 0xad2038c03b0cce) (w 0x24542e184a700da 0xcc357841f0946 0x1c401d8085000a 0x1421980ee80db)))))) (q (q (q (q (q (w 0x1a3406d806d010a 0x1b601d80050066 0x7c35684fb1215 0x233a00fc06d0d42) (w 0x7e036801f00ba 0x210c2f080310ae5 0xcc25182a701ca 0x193c0e380850d52)) (q (w 0x1c433e803b0cce 0x1a94063807a80bb 0x10ac35680ef001e 0x14354805d02f6) (w 0x28a02ec01f010a 0x1dc042803b0066 0x11b4439406d80ba 0x1abc019868d0e92))) (q (q (w 0x864157407380e2 0x26b40c183bd1016 0x16a42b48905068a 0x18d413a803700e6) (w 0x46435086670d3e 0x1a3403683010d52 0x1c433e80850102 0x17400f803b0066)) (q (w 0xcc051809880db 0x7c042803b0102 0x29400786a500ba 0x7e042806d0d52) (w 0x199c35183270c9d 0x7c03886a90946 0x3c35280850076 0x105202ec0a50066)))) (q (q (q (w 0xcc34686ad04e6 0x1aa4188803b0cce 0x15ba036c081010a 0x3c02e806d09f6) (w 0x2214073809680e7 0x1740f780730d3e 0x86408f820880e7 0x15431082ef1056)) (q (w 0x1a4251832b12d2 0x160c31385b9083e 0x1a7c18884030136 0xec3338625161e) (w 0x174c04286a900ba 0x1cc35787b10c56 0x7c35180330d1a 0x156038867d0102))) (q (q (w 0x17402a804d0d41 0x11ac4f684e0809b 0x8c2f8833f0a9a 0x29c03688af0b76) (w 0x324357800f0d4a 0x1433380330d1a 0x1c433e80530076 0x7c351804d0c6a)) (q (w 0x21435480810622 0x86c0038496800b 0x248401b83bd0432 0x16da003c05304ce) (w 0x13ec45786ad0282 0x324357800f0d4a 0x1a7c00386a114be 0x46431a8053000a))))) (q (q (q (q (w 0x3f433386a3009a 0x1c433e801f00ba 0xcc34680810076 0xd0c01a8922800b) (w 0x11ec0e640078682 0x140da84f8803f 0xd600286aa8067 0xbdc01981390951)) (q (w 0x106c20e8897004e 0x402019c24f0386 0x171c2d6861d09b2 0x76c03c83a10b8a) (w 0x2c4e983170342 0xcfc0ef819f0452 0x8ec10b8b0910a2 0x1d9c106849d093e))) (q (q (w 0x13a4589889500fa 0x6f40e2800f0d4a 0x102400a8441049e 0x3dc002803308c6) (w 0x180a005c24f0386 0x2d640054015836e 0x57c0dd400b849e 0x94127895d02c6)) (q (w 0x56c30440218042 0x14005824f0376 0x179429486d68067 0x85c1a8803780f2) (w 0xcc422820f01aa 0x56c4d881c5009e 0x10245218021080e 0x2c12781bb04c2)))) (q (q (q (w 0x85c01b4033800a 0x13c019872f04da 0x101c0ad89b1038a 0x9842048a430042) (w 0x14005824f0376 0x29a403280050d56 0x932005c24f0016 0x7443554021888e)) (q (w 0x8443514033800a 0xee0028398806f 0x143a026c0050d75 0x143764053800a) (w 0x176002851280ab 0x7e2036c0050dcd 0x140fb4071800a 0x1de00286f880e7))) (q (q (w 0x28d203cc005152d 0x234425b4005800a 0x22b40e280c280f7 0x1844fa4081800a) (w 0x1a340c0893680c3 0x3c35289b10662 0x18435187ed0d5e 0x1aa425b86030e92)) (q (w 0x75c31a80f70102 0x22b400281c50cce 0x20627e82c6801f 0x182042c4ff0399) (w 0x10940b5406183c6 0x25e19680ca8127 0x116a04cc381035d 0xbdc0d340a38a16)))))))) (q (q (q (q (q (q (w 0x29e10f8220814b 0x1a92054c2c50d49 0xf4435240c787c2 0x32e1ea86a48193) (w 0x1a92043c0870d49 0xea4352408b8116 0x34e1cd83ee81a3 0xfd2046c39b0119)) (q (w 0xcac49b40d58736 0x28a073c6a30d42 0x3dc10240ef870a 0x3d40d940f9884e) (w 0x10f410383a281eb 0x3ee29e85c10962 0xa242ca854b00ad 0x27d401e405785d6))) (q (q (w 0x87201ec1df00b6 0x40650980c70116 0x9a081c02b01a1 0x13b2084c395018e) (w 0x77409d410b927e 0x1dac01581a50352 0x19a086c22d12de 0x11043f34067829a)) (q (w 0xc4c28f85a48223 0xbcc0ff873c822f 0xcc4275840b0172 0x1d241d781548233) (w 0x17ac3b6411b8c06 0xb0a08ec30908e6 0x47e21e843908ee 0x6c1a880ad09cd)))) (q (q (q (w 0x101c1a840ad88ce 0x34416d8482824f 0x104209cc1270056 0x176c3ba8539031a) (w 0x51625b80348283 0x1eca0a6c22d0469 0x5562748153883e 0xcc0e2814d006a)) (q (w 0x5e40d6803682b3 0xcc1ba86af0cfa 0x540bc403782b2 0x55435786a3028a) (w 0xdd40e2814d006e 0x42200ac0350066 0x71403281bf01e6 0x9ec1194033802a))) (q (q (w 0x139201bc1a506aa 0x3ac0e740f380ba 0x6940d1804b0036 0x540e2823301e2) (w 0x2c1c4ac40eb806a 0xd40e78099001a 0x5c00c81c5002a 0x2c1c01a8ad101d6)) (q (w 0x7142fb400d8aee 0x9ec1a740198092 0x53638788ae8133 0x2ec03a81070515) (w 0x3c400c805b005e 0x540e281990092 0xec1a84019801a 0xec3974037806e))))) (q (q (q (q (w 0x1d60a686a280b7 0x1d408180a90189 0x1ec11e81bd009e 0x6400680eb006e) (w 0x1d60e28015006a 0x269c272846100b9 0x3400b807b845a 0x295404640a981d6)) (q (w 0x1140328601005e 0xd40e780170066 0x2a403a8015038a 0x544e1801901d6) (w 0x540228036802b 0x360e2800d0032 0x25ba00ac12910a1 0x26200bc53d10f6))) (q (q (w 0x1d2454140198092 0xce25f802f8c06 0xa4c01bc7591115 0x1d607187f680cb) (w 0x2a7a046ca3d126d 0x18d204cc4e70a56 0x2cc2758449019a 0x180c3a486050ef6)) (q (w 0x51a054c60d0ba6 0x223435140bb9682 0x40c36f834c818b 0x34583803281c7) (w 0x118427340eb806a 0x12c075810381e6 0x3ae1c083508097 0x3ca083c6df01a1)))) (q (q (q (w 0x41421040eb81d6 0xa7c0d481a500e6 0x1212039c35106aa 0x1cc0d481a503ba) (w 0x3ac273823f155a 0x262025c0990096 0x2ea025c04b155e 0x12c50c8035008a)) (q (w 0x180c2c4805e8097 0x22fa02fc67d097e 0xd42039c355024e 0x107c51f409981c6) (w 0xd4025822d0177 0x1143f240eb801a 0x286401a8b410f76 0x11403940eb81d6))) (q (q (w 0x16c039c04b0466 0x8f4509810880b7 0xd435787b301e7 0x1d202dc0eb00b6) (w 0x281c470864f0896 0x1dfc11e80cd08ee 0x18d4353868d09de 0x18343a485d30d5e)) (q (w 0x3402d84bb0c06 0x8cc164822d006a 0x16e03980eb0096 0x8cc02d827b153d) (w 0xa41aa405b8096 0xb8c1ee83df1422 0xa611984ff12c6 0x23c199847100a1)))))) (q (q (q (q (q (w 0x1aa45a0817d0faa 0x14f43bd83310262 0x180c2c484310c0a 0x162445781790976) (w 0x12ec198860300fe 0x18d4353868d0d46 0x5e41168035001a 0x3ac02d80291432)) (q (w 0x3ac02d89c30096 0x36439383548053 0x18143bd80eb0332 0xd40148049097e) (w 0x1d54354400d801a 0x15d43a48b4f0053 0x1cb2025ca410c06 0x21c408e804b00ce))) (q (q (w 0x19f448385d901be 0x199c357869f0d52 0x1d24302853d000a 0x11040fd8a410c06) (w 0x16e09c8467025e 0x139c02d841f0095 0x12e00680af09ca 0x1cac47d833b01a1)) (q (w 0x1aba02dc2310272 0x12c02d841f0052 0xa652086030e92 0x1a2c36c817f0dfd) (w 0x1d24002888b0cf2 0x103a025ca410c06 0x85c391817f163a 0x14ac134807709ce)))) (q (q (q (w 0x24341b78031069a 0x2904302877b0096 0xd4014800d000a 0x1d242ba81708053) (w 0x3400284bb0c06 0xdbc051405b883e 0x1cc02d803480e7 0x41a014c02913c6)) (q (w 0x26202dc3510056 0xa41c0800d0096 0x9a400280648097 0xa4025800d00de) (w 0x2ac3d3404b806a 0x142c19080bd081a 0xa601483810096 0xd400680050065))) (q (q (w 0xcc07780288067 0x19f40bf8a1c8053 0xc8c002846705c6 0x85c006866712c6) (w 0xce01a8029130a 0x261441f845f1399 0xa6014803312c6 0x27f2017c02f096d)) (q (w 0xbc01a40338082 0x1dd400784ba805f 0x34025c88b0c4e 0x12c35740658d5e) (w 0x199c0c1805080e7 0x1dbc34f80b50816 0x15ac1988635115e 0x180c2c487490c0a))))) (w 0x28c00f0976 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,41236518461474),(2,12215287865),(3,102762089251004093663821849),(5,140204645507255),(6,16980287669),(7,12080586809),(9,224855228514332),(10,1148536115097460909),(11,126039851603113134181458030),(12,959379434062127257),(14,756674562896650293),(15,1153061708514468023),(16,208922242687067),(17,1153061706232447158),(20,139103322153142),(23,2081008),(25,15101239449),(26,120),(27,131949919150136),(28,13909417057455664980053),(29,1008925627905540248),(30,12282405017),(33,2804202367019250974748),(35,118211795427476),(37,131953475969145),(38,13422755912),(40,495230422984416990359452311572),(41,141304291885280),(42,16107110512),(43,200568049648719593589793030167),(44,8302007698110253531272),(45,118761551601754),(46,141304291786976),(47,7896026202250874150968),(48,118209782292633),(50,1144053409680892025),(51,23576378033471526839533598),(54,15033368672),(55,118211795820740),(56,101716906541208),(57,139654084329593),(60,8265105232453548146869),(61,9372085523308030107804),(64,1148557009375469751),(65,29017651170518961221894172),(66,1148557009174143159),(67,102814874558554),(68,140204712927419),(69,12550627418),(70,100063678971963),(72,218259165700130),(73,1085486271345270920),(74,856682013273496732589378453550),(75,190221619208269),(76,14497259610),(77,1585329197751541789),(78,6896328777757587974243245244186668),(79,123153691680859),(82,1013427578198433991),(83,38388006810105460289937467),(84,933452733488231977652301692964),(86,9335133483969153695916),(87,15101255770),(89,1697926885017354271),(90,188022327418947),(91,1008923977027379354),(92,14094852773211485650975),(93,1144016572148293688),(95,9371792768990950310058),(97,1085468677548441769),(98,188030850392134),(99,14430101594),(100,15101190234),(101,15100797018),(102,1585320401255505945),(103,2435123358260946763800),(104,13557252186),(105,139653010866267),(106,1144037464480137307),(109,1144037462735388731),(112,188022327517254),(113,118761551208538),(115,117661972242482),(116,22971509232241996432949276),(120,959370087005331609),(121,118209781645375),(122,8892375587504950419614),(124,8892299031259624317086),(125,126034501605926211189956659),(128,968378386040152154),(129,1144053408606945436),(131,13221707866),(132,14429831258),(133,1752110270291361822),(134,1139515171880231093),(135,123709488177335),(136,139104395993197),(137,77380144830932569902604464),(138,871613154393567495822409670677),(139,29017208394613598349443106),(140,115465033918150689811923010),(141,13909417057455665012760),(143,896368329508692958898985386026),(149,66528037576783),(150,109959283875925),(152,227054654545955),(157,11476992165),(158,544997684567212080),(159,7896161328935352606776),(160,1896081970824888373),(161,106397426053142479339298882),(162,376),(165,1148550410560676006),(167,11437481256048577101871),(169,1144016572148342905),(171,9445881516149381341359),(179,123709488275637),(183,1783452393560965160),(186,172884214037657868051295385091934167220252),(188,2089050),(193,1387139475112747028),(199,1878069770533371957),(200,68727597367332),(201,36573142359167619555549221),(202,1531273906789957709),(203,1630362443702558755),(206,102266796187730),(208,117661972283475),(216,14021128846213328314451),(224,8855504612408604131500),(228,103366375415977),(229,1711436585461522509),(231,92369178271801),(234,20106865615956130799775266960549724190),(236,1860056470931546191),(242,123159530152027),(250,199020128378954),(261,213313645289500),(266,207265526038570),(275,2804179850670448672796),(276,112162871140533),(277,9372081019710080008285),(279,2535600814590542005275078691168290),(280,139101912670395),(282,959370087072440473),(283,626468994360955429671710138418),(284,29017651170518961222033452),(288,1720444884227678255),(292,2877975834164675854366),(294,1711491012092592219),(297,959370086871015577),(298,118211795853513),(299,529539512727121995246138119391803208990754),(300,29017208394613598349279262),(302,16108069021),(303,628929759472107184099063906341),(304,15034138799),(305,14500672112543022727188),(306,1486237360290619461),(326,14315051745353585434690),(331,102762089251004096147169351),(332,14227824723),(334,1878069770197835800),(337,17114603694),(339,195724344959029),(340,837768498012176421),(345,945824577541238800366258470942),(358,138552692940891),(364,23891517517),(368,1878047777616207907),(374,210015244394575),(385,131406673658014),(389,124825649645345471428255772),(394,58488303684595851873930635012559044633),(396,13134590733973237112873),(401,140204712927405),(402,104465886945430),(409,188022327386179),(415,123159665295518),(429,199019188830282),(442,118211795656857),(458,14429708378),(480,1139522868662984858),(485,208915598319661),(500,563016479579480093),(507,8892375591904540614814),(512,1085498365369049257),(516,140203907621051),(517,25636626479),(527,139650460467263),(543,968378385771700377),(548,107599083918620469085061148),(556,1711436585461260333),(560,139104396091548),(575,126941897095541768396922933),(579,544997684701429816),(589,12544740816812556042293),(593,102266796671027),(651,26105888802),(653,26374324258),(655,26642759714),(663,195720317870121),(664,213310356422684),(666,217708402933788),(670,3416427),(673,208915598368813),(676,2877935295169348960279),(678,140754603065503),(683,13577366650333440614441),(691,1517740015546105896),(693,3416373),(698,3383607),(699,123709353795737),(707,68727597662268),(708,3383639),(712,3252549),(713,837768498012119080),(718,3187019),(730,77380144830929271770128542),(736,3416411),(737,27985068082),(745,3514721),(746,1711436584387567645),(749,3449189),(754,563016481123041336),(760,3481969),(763,101167217836180),(771,563016481458847800),(779,210019204644991),(801,229263208513661),(895,544985588529823794),(898,215509513912350),(906,2878034374362090684444),(918,199019188830250),(919,14497259701),(925,118211795820694),(932,3383679),(933,69827109044280),(935,3416405),(936,544986138151632964),(938,210015244656702),(940,25703686200),(941,27918278712),(945,3416445),(947,140754603090110),(950,210015244656719),(951,1860056470931521615),(952,1531277205727518793),(954,3449209),(957,3416421),(959,69827109437496),(962,113262516822174),(963,69827109437502),(974,1585329197751541792),(978,69827109462072),(979,139104395993276),(985,8523817022),(986,3121273),(989,8121057348),(996,25502392412),(997,195720318197833),(1000,195720653742153),(1002,23891681348),(1008,23891451981),(1011,139104396083425),(1014,25636626545),(1019,8121057316),(1024,25637150847),(1026,23891189805),(1029,213860716535842),(1040,563016481123303480),(1042,188029844250711),(1046,195720653479977),(1047,69826572460105),(1052,15101255854),(1053,11363464597822077575204),(1055,1139543212782231701),(1065,77380661380308926557708457),(1077,112712626946228),(1080,210015244181535),(1082,102266662002749),(1087,8560302678328850587844),(1089,1711436585126076507),(1094,188022595969094),(1110,98967321780281),(1111,188022595969046),(1113,229262671650924),(1115,1531277205324841037),(1122,229253677752355),(1123,544980638848450613),(1135,130304745889946),(1138,4464621033075992297528),(1141,968378385838825625),(1142,1585320401255899209),(1145,210015244214303),(1150,188022327517206),(1155,16107167855),(1163,118210990366873),(1164,216059739791394),(1169,382843904430719004),(1173,837769594772856888),(1174,115463853326510728799469615),(1175,68727597793340),(1178,1531271707766530077),(1179,8120844338),(1180,68727597400120),(1183,213863535337502),(1185,199027510034474),(1193,1711436583985127484),(1194,1139513522209980564),(1201,140204713017569),(1205,66528037339192),(1212,72846340749793457857699976),(1213,1711436585126027341),(1214,208915598680141),(1215,23891779620),(1217,8120729636),(1218,140204712927420),(1220,8121098276),(1223,1720444884227645487),(1227,229260523905149),(1232,959370086870974617),(1233,103912238424172),(1234,14295834777),(1235,139104060137653),(1244,16107151469),(1249,17114521783),(1265,139104395993275),(1266,140204713058491),(1269,195721458786345),(1276,72846562344937562890952873),(1282,855784546662473897),(1283,104465887043753),(1284,16175194270),(1285,118211795820727),(1286,113262516986039),(1292,140204713058485),(1294,64382531563124441716531250),(1312,206720401080441),(1323,824258248618221716),(1332,104465886994582),(1333,100066833408057),(1335,213880648228894),(1351,27985420380),(1356,8265096218102433816648),(1358,1720477324451766382),(1360,195721459048525),(1365,227054654545973),(1367,117111478722713),(1372,5192893617573409747063214485872798),(1375,208922242687061),(1383,16107118628),(1410,1585320401255964752),(1411,139104395993269),(1412,1532063),(1417,104466155421850),(1436,140754468430005),(1439,12214247475),(1440,1966189)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2451806 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xd543d3883f0fcd 0x164c37f4075805e 0x44420740778caa 0x12ec302877b005e) (w 0x34007807504d2 0x7044b1402f806a 0x2044c280890646 0xa60068029005e)) (q (w 0x13402a882f00d9 0x13602886a2805f 0xa43578065005d 0x10401d80e2805f) (w 0x22c08340518052 0x34c028805586aa 0xaa420940518052 0x185c17f840101b6))) (q (q (w 0x41c060833f0606 0x1d24020835504d2 0x12ec30286030ef6 0xec017800d001e) (w 0xd401480510132 0x10402640658d5e 0x19400680350062 0x1dc0f180c2809b)) (q (w 0xec134841301ca 0x112201dc35106aa 0x13401d406d8142 0x18143bd8617005e) (w 0x12ec30187490cce 0x340328035001e 0xbe35780510052 0x91c11b80671285)))) (q (q (q (w 0x7ec402867d02fe 0x13bc302853d0ef6 0x180c3a484eb08ee 0x60c006800f0976) (w 0x41c06882bb0202 0x8f4302856b0056 0x12ec301874909de 0x199c018800d001e)) (q (w 0xd402a802f001a 0x91c38a403b8d5e 0x201431a867d019a 0x199c34f847711da) (w 0x102c2e986050ef6 0x180c3a484eb09de 0x13600784bb0c1a 0x2c24589802501a9))) (q (q (w 0x70c07b8070804b 0x8f41a88369037a 0x12ec301874909de 0x94015800d001e) (w 0x13bc11e86a7009a 0xbc25d86030e92 0x34014800f0076 0xee0208046804b)) (q (w 0x1abc01a802f004a 0x10601a8153004b 0x1d24277823d14d1 0x2641b484bb0c06) (w 0x104006800f0212 0x24aa020c035005e 0x1b40544047801e 0x97c03088051076))))) (q (q (q (q (w 0x1dec3bf801d0302 0x1ecc12186050ad6 0x11c333868d028a 0x34014800f0d4e) (w 0xd40208025005e 0x21c107401d8d5e 0xac05b40258206 0x94118827b06aa)) (q (w 0x12ec30187491002 0xa400e800d001e 0xdc402d806e804b 0x252012c01d004a) (w 0x1dbc19881190582 0x7414a86a30662 0x162430285c103f6 0x1d2427784eb02a2))) (q (q (w 0x3400784bb0c06 0xb41e04025804a 0x13bc11e82550e76 0x3c3ac801d004a) (w 0x963578035001a 0x36c20088250649 0x11ac34686a3120e 0x13bc2758617047a)) (q (w 0x1d242c48029001a 0x3c25d80250c06 0x282c30b402d801a 0x34007802d0eb2) (w 0x1abc01a8025003a 0x17c03480ce803b 0x3dc15340258162 0x13c012824f0386)))) (q (q (q (w 0x2d43ce809b118a 0x1a9c3548331115e 0x199c0bc86a30d3e 0x180c2c486050ef6) (w 0x279425c860d0ba6 0x34014800f003a 0xc1d24025806a 0x5e41278b1300fa)) (q (w 0xb459f8936805b 0x18142e08295118a 0x180c2c4833106ba 0x9413081790976) (w 0x34007801d0cce 0x9601a86a30052 0x37c048814f02dd 0x20b44028487027a))) (q (q (w 0x1dec5a08989126e 0x12e430185750c0a 0xc44016c17f0d52 0x1a7c35386a90cfa) (w 0x3c4f2866702f2 0x944e1800d0052 0x54056402f803a 0x954118837113ca)) (q (w 0xd400e8025005e 0xcc4555868c802b 0x5400e866702f2 0x3400784bb0c06) (w 0xc4414640258d46 0x37c0168517061e 0x1aa4567867d12d6 0x128c49b83350d4e)))))) (q (q (q (q (q (w 0x199c0bc8337001e 0x52c13e8a1c805b 0x153410b886b0f0a 0x1d9c23d84e507d6) (w 0x128c007866709fa 0x54006801d1386 0x7401289c3005a 0xd40068029002a)) (q (w 0x5601588de801b 0x4b400ec00d0d41 0x3c3d240258d52 0x9601280348053) (w 0x146a015c32d0329 0x162419580b50262 0xbe4838786805b 0x12dc11e80170c09))) (q (q (w 0x1abc48386a9005e 0x544aa4017806a 0x1fb2020c22d002b 0x199c19581410c4e) (w 0x1b4a023c6a90d42 0xd435780470052 0x5e00b800d1682 0xb8c43f842d01d9)) (q (w 0x9740a4801b063a 0x8b44d38015134e 0x96200ac025002e 0x23944b582ed04ee) (w 0x1aa40148034802f 0x85200ac6af002a 0x39c34684b70406 0x34354846d005e)))) (q (q (q (w 0x6e3578035002a 0x5c0e78a051071 0x90411e8243087e 0xa541fd8a9d0eaa) (w 0xc4c07f8566802f 0x124417481230242 0x12e40fa872d091e 0x14f42f887e10822)) (q (w 0x189431485db0eea 0x2d0434680170c4e 0xfec35089070d52 0xd4357804b052a) (w 0x9400680150036 0x5e0648026802b 0x16d200dcb070029 0x9628580c90196))) (q (q (w 0x1d2a014c9e30029 0x543578b07000a 0x1601a8029083e 0x126425081130841) (w 0x142c27080250642 0x4fa012c0f7084e 0x2c1c0068025115a 0x231a012c0af13c6)) (q (w 0x199c346800f065a 0x278c006801b0d42 0xd400a8005004a 0x138a00ac07b000b) (w 0x54039401b845a 0x6c039401584ba 0x56002805d002a 0x24da00dc26503e9))))) (q (q (q (q (w 0x80c09287051232 0x1cb4479824109da 0x1814301853d0e92 0x1aa4346812b096e) (w 0x1abc35086a7120e 0x560068005002a 0x14f43bd801b0fa9 0x5600a80348037)) (q (w 0x8b4230808711bd 0x3cc2774025934e 0x170c17089188053 0x94007866702fe) (w 0x185c43884770e0a 0x180c3a484eb0816 0x3435080150c0a 0x100a012c4b70cfa))) (q (q (w 0x152413182b300d6 0x1c141248189005a 0x23f407085c3116e 0x16243a7832b0172) (w 0x1a8a016c7490816 0x13ac23b802d0052 0x18343a485d309de 0x5424486050c06)) (q (w 0x14353800d0d42 0x9625b80250356 0x1dc41fe80b30565 0x1a8435381e5012e) (w 0x17043a485d30816 0x1814301860d0e9e 0x542448005001a 0x14ba002c4b7004a)))) (q (q (q (w 0x1435740158896 0x13fc59c4005806a 0x74196819d004b 0x295a014c00502f2) (w 0x1fdc018864101b2 0x441db8343000e 0x1d3c19681310616 0xafc08b400782f2)) (q (w 0x1f443ea835b04de 0x4c40158007091e 0x1dec3a7853d0be2 0x12dc302860b0c06) (w 0x11ac0bc86a1065a 0x943468029010a 0x110458383fb001a 0x269a003c00512c6))) (q (q (w 0x1aa44c480d90082 0xcb404640118d1a 0x140bc801d0022 0x432008c0051432) (w 0x312012c005049e 0x3ec09880031386 0x170c3e581e50d1a 0x16243bd832d1682)) (q (w 0x1a8425b86050c06 0x340028a1902f2 0xe0038011004a 0x454199829700ad) (w 0xd0c44688af160a 0x1e05883ab0682 0x231a001c0030069 0x5e41968667001e))))))) (q (q (q (q (q (q (w 0x74044868d0006 0x170a008c035000a 0x3c25d8605167e 0x340bc82990cce) (w 0x682012c003000a 0x22ba014c4e91386 0x245c35183ff000e 0x79424d87710d3e)) (q (w 0x1d3c2c485d30d4e 0x12ec30286030c1a 0x6ac007866702f2 0x9400180110052) (w 0xd400e800d000a 0x1623b877e8007 0x1812003c0030d59 0x55c151400d853a))) (q (q (w 0x3600684b68023 0x24dc49181931305 0xfa455085311016 0x18143b183cb0ef6) (w 0x12fc30282e1096e 0x1a843338007001e 0x4d4041401d806a 0x96050841105b2)) (q (w 0x25fa014c74914dd 0x4d4208402b826a 0xcc405c8028805b 0x63a014c5890e92) (w 0x841fd801d066e 0x1c33386050ec6 0x63c302402f8972 0xcdc1fd80318972)))) (q (q (q (w 0xccc0a14041803a 0xb5411c85350b22 0x37c11740478142 0x1dec11c80b50822) (w 0x135c1e586030b12 0x12ec302876309b2 0x18c07a81088097 0x136213828f0e76)) (q (w 0x1a8c35383c30095 0x1dec4f5864e8097 0x199c00384b90c0a 0x14643a8938809f) (w 0x103a020c0410ccd 0x1f242f286a3008e 0x180c2c4877b088e 0x1d8c1e5860d0ba6))) (q (q (w 0x134023c4bb0c0a 0x2082026c337052a 0x11e22380470096 0xe5450480f91571) (w 0x95c298404b884e 0x5fc496847f01be 0x25fc4be87bb000a 0x14f43a485750cfa)) (q (w 0x88c112877b0ec6 0xc430286030eea 0x11c02584bb0bca 0x740268337088e) (w 0x104029805103f6 0x13c0178667000e 0xbe35786a90006 0x181a020c041000d))))) (q (q (q (q (w 0xbc0208007013e 0x4c2cf801a808f 0x1d8c3a484590eda 0xf0c3028603078a) (w 0xcdc30384b90062 0x199c0178047000e 0x5e2009c6af003a 0x12e430287630042)) (q (w 0x10400380130037 0x214c05283f68027 0x8c1ec82a307be 0x1024213801f0ece) (w 0x117401684d8803b 0x860018468803f 0x8aa011c0030599 0xc005402d8006))) (q (q (w 0x82c4bd85308007 0xbe01c86a28017 0x5a005c0290015 0xed436240178196) (w 0x4a014c88309ae 0x62c007c035001e 0x4c04e89528027 0x3c1c0872e8063)) (q (w 0x7e00f82268073 0x106223809f1041 0x11e0bc80231041 0x14c2025c00d0d8d) (w 0x25f42ea877f127e 0x18cc31f88f30a86 0x1d2430287630c8e 0x17da026c4bb0c06)))) (q (q (q (w 0xc52027c04903be 0x13ac1e1840b08ee 0x1a3410f86af0d4e 0x1f2422384d90142) (w 0x1d242e989a5009a 0x1814301860d0ec6 0x13624482950976 0x14625d86430c09)) (q (w 0x5d200dc01b009a 0x1a84479832b0816 0x1d24346821f0d46 0x179405084bb0c06) (w 0x43c22387c90d5e 0xe425d86050ec6 0x27e401340398036 0xfc02c40279412))) (q (q (w 0xe3c0048093004e 0x9e0078321084a 0x25e415c82e30041 0xc841c781e90012) (w 0xe405d4009801e 0xe601184d68043 0xc8401085050021 0x4635780370036)) (q (w 0x10430283811165 0x111c00881790972 0x111c02380108037 0x29c08540118036) (w 0x25f400288f30a62 0x1a3410f86af0d4e 0x136405086030e92 0x208425c86050ec6)))))) (q (q (q (q (q (w 0x1e2002c0af088e 0x103c012826907f6 0x1f2400dc00f066e 0x1794302877b0ec6) (w 0x111c00880050976 0x3c0b38040800b 0x2c3514021800a 0x1364346821f0d5e)) (q (w 0x181430183bb0ec6 0x1422384b91042 0x1f2c35040058042 0x111c3bd869f0017) (w 0x4400280218eb6 0xde1ce8196800b 0x5e402085050039 0x44010401d800a))) (q (q (w 0x9ac28f401d803a 0x14d44bf840f01ba 0x1a3410f869f0c9e 0xee43bd876309b2) (w 0x12e441086050776 0x440028179088e 0x4c200ec01d0023 0x87c56780e9006e)) (q (w 0x4429e80fd0d1a 0x28430286030772 0x7449c84b91042 0x4c223800502f2) (w 0xf40074005800e 0x763da80288023 0x262138009004d 0x8622387b50499)))) (q (q (q (w 0x1812013c7b50071 0x140e284b7132e 0x89a002c00f000e 0x1d8c01840298056) (w 0x2abc350402b8e9e 0x1d8c55f4031801e 0xc601884b70c0a 0xde007804900a9)) (q (w 0x1d8c3e4800b1531 0x111c25b86050ef6 0xc400280370017 0x85c223892e806f) (w 0xe600781e9046a 0x24018c0310016 0x19fc02189368013 0x25fc13a826f026a))) (q (q (w 0x24bc050840f0362 0x1d8c3e48025078e 0x24bc25b86050ef6 0x44004844707f6) (w 0x1a82004c0070062 0x27c2c34031801a 0x3c0f48235042e 0xc60348030807b)) (q (w 0x1a8201ec009007a 0x3401fc00f0aee 0x1c004803d00d2 0x23ac0638a0c8013) (w 0x1a9a006c00f03be 0x12dc350800d005e 0x142006c005134a 0xb6400f402f94d6))))) (q (q (q (q (w 0x135c050800503f6 0x34017401f8026 0x8a2006c009134a 0x3c00280f10032) (w 0x46c35340198062 0x6453580690972 0x363578009001a 0x208200cc04f001d)) (q (w 0xdd422384d90036 0x1dec3b1801914d6 0x2400684b70c0a 0x84006800b001e) (w 0x36223801e8017 0x1d8c3bd84470bca 0x6e53584bb0c0a 0x7e25b8a8f0c09))) (q (q (w 0x4c00281fb0051 0x13640508025078e 0x1dec1fd801f088e 0x7e25b86050ec6) (w 0x64018400b8016 0x2400d80090016 0x268c1294009800e 0x3640c8400b801e)) (q (w 0x29ac2f282171342 0x111c00280030016 0x111c00e800f0012 0x1024003800902f2) (w 0x3a001c009000a 0x4c1134009940e 0x4e00980e88017 0x3a00cc045001d)))) (q (q (q (w 0x2684007401b8392 0x4ec13080be801f 0x2d044978217001e 0xe400281790076) (w 0x2d02007c0030022 0x18143b1824d0006 0x4401c8a6b0972 0x3e01b8031001e)) (q (w 0x2bc00740118066 0x1a4228804a803b 0x86008801d0006 0x8400e8011004d) (w 0x8600189b8803b 0x5a001c0030d51 0x1400780090496 0x5e01f800e8013))) (q (q (w 0x75200ec01d0d45 0x103c4c7813304ea 0x140fd867d0016 0x7643bd800f07f6) (w 0x72c497874f126a 0x1d2405c86050ec6 0xcac25b86030b12 0xc00b86af003a)) (q (w 0x2600481790042 0x155c09e847504b1 0x193c005831902da 0x3c1fd800503f6) (w 0x76430585f10ef6 0x72c497874f126a 0x1d2405c86050ec6 0x12dc30185890656)))))))) (q (q (q (q (w 0x5c0018009003a 0x5e400184510d5e 0xc00880308007 0xb5c0154003800e) (w 0x161c3a88605026e 0xed400281fb096e 0x1d8c1da84d7065a 0x2635084b70c0a)) (q (w 0x2a007c2d90015 0x1dec006400b802a 0xc52086050ec6 0x111c49782170036) (w 0x1400c8054801b 0x2e005864e8023 0x136405080110772 0x2084302877b0ec6))) (q (q (w 0x7ec00681cf0972 0xe2238003000a 0x167400080d7023d 0x4d416c85310026) (w 0x284223802d12fe 0x14f407e801f0003 0x18143b187c90ef6 0x111c001892f096e)) (q (w 0x400a800e801b 0x1dec29e800503f6 0x18143b187c90142 0x111c001892f096e) (w 0x941e3800a8003 0x7ec006800107f6 0x1f24050877b000a 0x24bc25b86050ec6)))) (q (w 0x1d8c3e48023088e 0x600184b70c0a 0xc000800902f1 0x35000e) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h50 h52 h58 h59 h61 h64 h96 h105 h110 h111 h113 h114 h115 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u47 := (R u111 Z2382 111)
  have u49 := (R u113 Z2488 113)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u117 := (R u121 (R u115 (R u113 Z2525 113) 115) 121)
  have u97 := (R u121 (R u115 (R u113 Z2528 113) 115) 121)
  have u81 := (R u121 (R u115 (R u113 Z2529 113) 115) 121)
  have u53 := (R (R (R Z4097 u32 32) u96 96) u117 117)
  have u73 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81) u97 97)
  have u9 := (R u73 Z368 73)
  have good : Claims4 f s2451806 := ⟨⟨⟨⟨⟨(R u1 Z17 1),Z1433,(R (R Z2459 u47 47) u64 64),Z3854⟩,⟨(R (R Z601 u5 5) u9 9),(R (R (R Z1744 u66 66) u97 97) u114 114),Z2841,Z4066⟩,⟨Z968,(R u71 Z2003 71),Z3295,Z968⟩,⟨(R u57 Z1223 57),Z2260,Z3589,(R u57 Z1223 57)⟩⟩,⟨⟨(R u71 Z311 71),Z1491,(R (R u115 Z2645 115) u123 123),Z3880⟩,⟨(R u6 Z653 6),Z1830,Z2901,(R (R Z4091 u32 32) u96 96)⟩,⟨(R u53 Z1013 53),Z2054,Z3327,(R u53 Z1013 53)⟩,⟨Z1309,(R (R Z2299 u47 47) u61 61),Z3689,Z1309⟩⟩,⟨⟨(R u73 Z451 73),Z1549,Z2753,Z4028⟩,⟨(R u111 (R u71 Z727 71) 111),(R u53 Z1869 53),Z3095,Z4113⟩,⟨(R u70 Z1095 70),(R (R Z2138 u44 44) u58 58),Z3386,(R u70 Z1095 70)⟩,⟨(R Z1373 u123 123),Z2342,Z3733,(R Z1373 u123 123)⟩⟩,⟨⟨Z510,(R Z1585 u96 96),Z2794,Z4047⟩,⟨Z856,(R u70 Z1947 70),(R (R (R Z3205 u110 110) u122 122) u125 125),Z4138⟩,⟨(R u71 Z1153 71),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3517,(R u71 Z1153 71)⟩,⟨Z1405,(R u111 Z2419 111),Z3783,Z1405⟩⟩⟩,⟨⟨⟨Z187,(R Z1450 u61 61),(R u111 Z2469 111),Z3861⟩,⟨Z622,(R (R Z1769 u3 3) u51 51),Z2859,Z4075⟩,⟨Z982,Z2017,Z3302,Z982⟩,⟨(R u57 Z1234 57),Z2264,Z3610,(R u57 Z1234 57)⟩⟩,⟨⟨(R u73 (R u65 Z396 65) 73),Z1512,(R u115 Z2681 115),Z3884⟩,⟨(R u70 Z670 70),Z1837,Z2908,(R (R Z4098 u32 32) u96 96)⟩,⟨Z1032,(R Z2062 u72 72),Z3337,Z1032⟩,⟨(R (R Z1320 u89 89) u122 122),(R (R (R Z2327 u105 105) u110 110) u125 125),Z3707,(R (R Z1320 u89 89) u122 122)⟩⟩,⟨⟨Z463,(R Z1555 u32 32),(R u53 (R u50 Z2759 50) 53),Z4032⟩,⟨Z739,Z1905,(R (R Z3099 u122 122) u123 123),Z4120⟩,⟨(R u70 Z1102 70),(R (R Z2143 u44 44) u58 58),Z3427,(R u70 Z1102 70)⟩,⟨Z1378,Z2348,Z3746,Z1378⟩⟩,⟨⟨Z527,Z1693,(R (R Z2804 u114 114) u117 117),Z4051⟩,⟨(R Z866 u2 2),(R u7 Z1962 7),Z3211,Z4145⟩,⟨Z1163,(R u111 Z2203 111),Z3563,Z1163⟩,⟨Z1415,(R u111 Z2424 111),Z3823,Z1415⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z1478 u125 125),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3868⟩,⟨(R u6 Z638 6),(R u115 Z1789 115),(R (R Z2881 u52 52) u64 64),Z4079⟩,⟨Z998,Z2028,(R Z3314 u96 96),Z998⟩,⟨Z1275,Z2268,Z3635,Z1275⟩⟩,⟨⟨Z421,Z1517,Z2691,Z4017⟩,⟨(R u7 Z691 7),Z1846,(R u57 Z2928 57),Z4102⟩,⟨(R u6 Z1067 6),(R u57 Z2076 57),Z3372,(R u6 Z1067 6)⟩,⟨(R Z1345 u59 59),Z2333,Z3713,(R Z1345 u59 59)⟩⟩,⟨⟨Z481,Z1575,(R u50 Z2764 50),Z4036⟩,⟨Z772,(R u6 Z1920 6),(R Z3103 u123 123),Z4124⟩,⟨(R u7 Z1130 7),(R (R (R Z2166 u105 105) u110 110) u122 122),Z3443,(R u7 Z1130 7)⟩,⟨Z1385,(R u111 Z2410 111),Z3760,Z1385⟩⟩,⟨⟨Z561,Z1704,(R u53 Z2810 53),Z4055⟩,⟨Z898,(R u7 Z1974 7),(R (R (R Z3237 u47 47) u59 59) u61 61),Z4164⟩,⟨Z1190,Z2251,Z3569,Z1190⟩,⟨(R Z1422 u96 96),(R u111 Z2430 111),Z3829,(R Z1422 u96 96)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1486,(R u115 (R u113 Z2623 113) 115),Z3876⟩,⟨(R u6 Z647 6),(R (R Z1824 u44 44) u52 52),Z2888,Z4087⟩,⟨Z1002,Z2042,Z3318,Z1002⟩,⟨(R Z1293 u58 58),Z2274,Z3654,(R Z1293 u58 58)⟩⟩,⟨⟨Z440,(R Z1531 u96 96),(R (R u53 (R Z2722 u49 49) 53) u61 61),Z4021⟩,⟨(R u7 Z703 7),Z1851,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4109⟩,⟨(R u70 Z1086 70),Z2122,Z3380,(R u70 Z1086 70)⟩,⟨Z1353,Z2337,Z3719,Z1353⟩⟩,⟨⟨(R u73 Z501 73),(R Z1581 u96 96),Z2768,Z4040⟩,⟨Z845,(R u6 Z1925 6),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4131⟩,⟨(R u71 Z1146 71),Z2170,Z3471,(R u71 Z1146 71)⟩,⟨Z1395,(R u111 Z2414 111),Z3776,Z1395⟩⟩,⟨⟨Z578,(R Z1715 u2 2),(R u53 Z2821 53),Z4062⟩,⟨(R u115 Z942 115),(R u71 Z1994 71),(R (R Z3259 u123 123) u125 125),(R u115 Z942 115)⟩,⟨(R (R Z1210 u72 72) u96 96),Z2255,Z3575,(R (R Z1210 u72 72) u96 96)⟩,⟨(R Z1427 u96 96),(R u111 Z2434 111),Z3837,(R Z1427 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),Z1439,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3858⟩,⟨(R (R Z602 u5 5) u9 9),Z1746,(R u115 Z2849 115),Z4069⟩,⟨(R Z977 u52 52),(R u111 (R u71 Z2004 71) 111),Z3296,(R Z977 u52 52)⟩,⟨(R u57 Z1225 57),Z2261,Z3591,(R u57 Z1225 57)⟩⟩,⟨⟨(R u71 Z312 71),Z1499,(R u115 Z2678 115),Z3881⟩,⟨(R u70 Z661 70),Z1832,Z2903,(R (R Z4092 u32 32) u96 96)⟩,⟨(R u53 Z1019 53),(R Z2059 u72 72),Z3331,(R u53 Z1019 53)⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z2301 u61 61),Z3690,(R (R Z1317 u89 89) u122 122)⟩⟩,⟨⟨(R u73 Z454 73),Z1550,(R u53 (R u50 Z2754 50) 53),Z4029⟩,⟨(R u71 Z729 71),(R Z1874 u5 5),Z3096,Z4114⟩,⟨(R u70 Z1097 70),(R (R Z2140 u44 44) u58 58),Z3415,(R u70 Z1097 70)⟩,⟨(R (R Z1374 u89 89) u123 123),Z2343,Z3735,(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨(R u73 Z513 73),(R u1 Z1644 1),(R (R Z2800 u114 114) u117 117),Z4048⟩,⟨(R u50 Z858 50),(R u70 Z1950 70),(R (R Z3206 u122 122) u125 125),Z4139⟩,⟨(R u71 Z1155 71),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3519,(R u71 Z1155 71)⟩,⟨Z1409,(R u111 Z2420 111),Z3801,Z1409⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R Z1451 u61 61),(R u111 Z2471 111),Z3862⟩,⟨(R u73 Z625 73),(R (R Z1772 u3 3) u51 51),Z2862,Z4076⟩,⟨Z985,Z2019,Z3304,Z985⟩,⟨Z1269,Z2265,Z3613,Z1269⟩⟩,⟨⟨(R u73 (R u65 Z399 65) 73),Z1513,(R u115 Z2682 115),Z3885⟩,⟨(R u70 Z673 70),Z1839,Z2909,(R (R Z4099 u32 32) u96 96)⟩,⟨(R (R (R Z1053 u69 69) u81 81) u117 117),(R u57 Z2067 57),Z3339,(R (R (R Z1053 u69 69) u81 81) u117 117)⟩,⟨Z1322,Z2330,Z3708,Z1322⟩⟩,⟨⟨Z466,Z1571,(R u53 (R u50 Z2760 50) 53),Z4033⟩,⟨Z746,(R u6 Z1912 6),(R (R Z3100 u122 122) u123 123),Z4121⟩,⟨(R u70 Z1103 70),Z2158,Z3430,(R u70 Z1103 70)⟩,⟨Z1379,Z2351,Z3749,Z1379⟩⟩,⟨⟨Z528,(R u50 Z1696 50),Z2806,Z4052⟩,⟨Z882,(R u7 Z1965 7),(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64),Z4146⟩,⟨Z1170,(R u111 Z2214 111),Z3564,Z1170⟩,⟨Z1416,(R u111 Z2425 111),Z3826,Z1416⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z1479 u89 89) u125 125),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3873⟩,⟨(R u6 Z641 6),(R (R Z1794 u67 67) u97 97),(R (R Z2884 u52 52) u64 64),Z4080⟩,⟨Z999,(R Z2033 u8 8),(R Z3315 u96 96),Z999⟩,⟨Z1277,Z2269,Z3645,Z1277⟩⟩,⟨⟨Z433,Z1525,Z2693,Z4018⟩,⟨(R u7 Z694 7),Z1848,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61),Z4103⟩,⟨(R u6 Z1071 6),(R u57 Z2078 57),Z3373,(R u6 Z1071 6)⟩,⟨(R Z1346 u59 59),Z2334,Z3715,(R Z1346 u59 59)⟩⟩,⟨⟨Z484,Z1576,(R u50 Z2765 50),Z4037⟩,⟨(R (R Z786 u72 72) u96 96),(R u6 Z1921 6),Z3158,Z4128⟩,⟨(R u71 Z1139 71),(R (R Z2167 u105 105) u122 122),Z3446,(R u71 Z1139 71)⟩,⟨Z1389,(R u111 Z2411 111),Z3762,Z1389⟩⟩,⟨⟨Z565,(R u50 Z1705 50),Z2814,Z4059⟩,⟨Z929,(R u7 Z1977 7),(R u111 Z3245 111),Z4165⟩,⟨Z1193,Z2252,Z3570,Z1193⟩,⟨(R Z1423 u96 96),(R u111 Z2431 111),Z3830,(R Z1423 u96 96)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1487,(R u115 (R u113 Z2624 113) 115),Z3877⟩,⟨(R u6 Z648 6),(R (R Z1825 u44 44) u52 52),Z2894,Z4088⟩,⟨Z1003,Z2043,Z3319,Z1003⟩,⟨(R Z1294 u58 58),Z2276,Z3656,(R Z1294 u58 58)⟩⟩,⟨⟨(R (R Z442 u2 2) u9 9),(R Z1533 u96 96),(R (R u53 Z2724 53) u61 61),Z4022⟩,⟨(R u71 Z714 71),Z1852,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4110⟩,⟨(R u70 Z1089 70),Z2124,Z3382,(R u70 Z1089 70)⟩,⟨(R (R Z1370 u89 89) u123 123),Z2339,Z3721,(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨(R u73 Z503 73),(R Z1582 u96 96),(R u50 Z2770 50),Z4044⟩,⟨Z847,(R u70 Z1938 70),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4132⟩,⟨(R u71 Z1148 71),Z2185,Z3472,(R u71 Z1148 71)⟩,⟨(R Z1400 u32 32),(R u111 Z2415 111),Z3778,(R Z1400 u32 32)⟩⟩,⟨⟨Z579,Z1730,(R u115 Z2837 115),Z4063⟩,⟨(R (R Z945 u67 67) u81 81),(R u111 (R u71 Z1999 71) 111),Z3291,(R (R Z945 u67 67) u81 81)⟩,⟨(R (R Z1213 u72 72) u96 96),Z2257,Z3578,(R (R Z1213 u72 72) u96 96)⟩,⟨Z1428,Z2435,Z3839,Z1428⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z1440,(R u111 Z2466 111),Z3859⟩,⟨(R u73 Z613 73),Z1748,(R u115 Z2850 115),Z4073⟩,⟨Z979,Z2011,Z3298,Z979⟩,⟨(R u57 Z1229 57),Z2262,Z3596,(R u57 Z1229 57)⟩⟩,⟨⟨(R u71 Z313 71),Z1500,(R u115 Z2679 115),Z3882⟩,⟨(R u70 Z664 70),Z1834,Z2906,(R (R Z4093 u32 32) u96 96)⟩,⟨(R u53 Z1022 53),(R Z2060 u72 72),Z3333,(R u53 Z1022 53)⟩,⟨(R (R Z1318 u89 89) u122 122),(R (R Z2302 u47 47) u61 61),Z3691,(R (R Z1318 u89 89) u122 122)⟩⟩,⟨⟨(R u73 Z457 73),Z1552,(R u53 Z2755 53),Z4030⟩,⟨(R u111 (R u71 Z730 71) 111),Z1880,Z3097,Z4115⟩,⟨(R u70 Z1099 70),(R (R Z2141 u44 44) u58 58),Z3417,(R u70 Z1099 70)⟩,⟨Z1375,Z2345,Z3737,Z1375⟩⟩,⟨⟨(R u73 Z516 73),(R u1 Z1647 1),(R (R Z2801 u114 114) u117 117),Z4049⟩,⟨(R u50 Z860 50),(R Z1952 u110 110),(R (R (R Z3207 u110 110) u122 122) u125 125),Z4143⟩,⟨(R u71 Z1156 71),(R (R Z2196 u47 47) u59 59),Z3547,(R u71 Z1156 71)⟩,⟨Z1410,(R u111 Z2421 111),Z3803,Z1410⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R Z1476 u89 89) u125 125),(R Z2487 u110 110),Z3863⟩,⟨(R Z630 u69 69),(R u115 Z1778 115),Z2875,(R (R Z4077 u32 32) u96 96)⟩,⟨Z988,Z2022,Z3307,Z988⟩,⟨Z1271,Z2266,Z3620,Z1271⟩⟩,⟨⟨(R u73 (R u65 Z405 65) 73),Z1514,(R u115 Z2683 115),Z4015⟩,⟨(R u70 Z676 70),Z1840,Z2910,(R (R Z4100 u32 32) u96 96)⟩,⟨(R (R (R Z1055 u69 69) u81 81) u117 117),(R u57 Z2070 57),Z3341,(R (R (R Z1055 u69 69) u81 81) u117 117)⟩,⟨Z1325,Z2331,Z3710,Z1325⟩⟩,⟨⟨(R Z473 u66 66),Z1572,(R u53 Z2761 53),Z4034⟩,⟨Z752,(R u6 Z1915 6),(R (R Z3101 u122 122) u123 123),Z4122⟩,⟨(R u7 Z1124 7),(R (R (R Z2164 u105 105) u110 110) u122 122),Z3434,(R u7 Z1124 7)⟩,⟨Z1383,Z2354,Z3758,Z1383⟩⟩,⟨⟨(R Z551 u44 44),Z1698,(R u53 Z2808 53),Z4053⟩,⟨(R (R (R Z894 u66 66) u81 81) u114 114),(R u7 Z1968 7),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4162⟩,⟨Z1176,(R (R Z2220 u105 105) u123 123),Z3566,Z1176⟩,⟨Z1417,(R u111 Z2427 111),Z3827,Z1417⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z1480 u89 89) u125 125),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3874⟩,⟨(R u6 Z642 6),Z1799,(R (R Z2885 u52 52) u64 64),Z4082⟩,⟨Z1000,(R Z2034 u8 8),(R Z3316 u96 96),Z1000⟩,⟨(R Z1291 u58 58),Z2270,Z3651,(R Z1291 u58 58)⟩⟩,⟨⟨Z434,Z1526,(R Z2699 u114 114),(R (R Z4019 u32 32) u96 96)⟩,⟨(R u7 Z697 7),Z1849,Z3052,Z4104⟩,⟨(R u6 Z1074 6),(R u57 Z2081 57),Z3375,(R u6 Z1074 6)⟩,⟨(R Z1347 u59 59),Z2335,Z3716,(R Z1347 u59 59)⟩⟩,⟨⟨Z493,Z1578,(R u50 Z2766 50),Z4038⟩,⟨(R (R Z789 u72 72) u96 96),(R u6 Z1923 6),Z3178,Z4129⟩,⟨(R u71 Z1142 71),(R (R (R Z2168 u105 105) u110 110) u122 122),Z3469,(R u71 Z1142 71)⟩,⟨Z1390,(R u111 Z2412 111),Z3763,Z1390⟩⟩,⟨⟨Z574,(R u50 Z1707 50),Z2815,Z4060⟩,⟨(R u115 Z931 115),(R u71 Z1991 71),(R u111 Z3247 111),Z4166⟩,⟨Z1196,Z2253,Z3572,Z1196⟩,⟨(R Z1424 u96 96),(R u111 Z2432 111),Z3833,(R Z1424 u96 96)⟩⟩⟩,⟨⟨⟨(R u7 Z296 7),Z1488,(R u115 (R u113 Z2633 113) 115),Z3878⟩,⟨(R u6 Z650 6),Z1826,Z2896,Z4089⟩,⟨Z1004,Z2048,Z3320,Z1004⟩,⟨(R Z1295 u58 58),Z2281,Z3661,(R Z1295 u58 58)⟩⟩,⟨⟨(R (R Z443 u2 2) u9 9),Z1534,(R (R u53 (R Z2725 u49 49) 53) u61 61),Z4023⟩,⟨(R u111 (R u71 Z721 71) 111),(R u53 Z1860 53),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z4111⟩,⟨(R u70 Z1091 70),Z2126,Z3384,(R u70 Z1091 70)⟩,⟨(R (R Z1371 u89 89) u123 123),Z2340,Z3722,(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨(R u73 Z504 73),(R Z1583 u96 96),(R u50 Z2771 50),Z4045⟩,⟨(R u50 Z849 50),(R u70 Z1941 70),(R (R Z3183 u58 58) u61 61),Z4136⟩,⟨(R u71 Z1150 71),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3491,(R u71 Z1150 71)⟩,⟨Z1403,(R u111 Z2416 111),Z3780,Z1403⟩⟩,⟨⟨Z580,(R (R (R Z1742 u66 66) u97 97) u114 114),(R u115 Z2838 115),(R (R Z4064 u32 32) u96 96)⟩,⟨Z951,(R u71 Z2000 71),Z3292,Z951⟩,⟨(R (R Z1215 u72 72) u96 96),Z2258,Z3579,(R (R Z1215 u72 72) u96 96)⟩,⟨Z1430,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3840,Z1430⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z1445,(R u111 Z2467 111),Z3860⟩,⟨Z616,Z1751,(R Z2856 u117 117),Z4074⟩,⟨Z980,Z2016,Z3301,Z980⟩,⟨(R u57 Z1231 57),Z2263,Z3602,(R u57 Z1231 57)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z1502 u32 32),(R u115 Z2680 115),Z3883⟩,⟨(R u70 Z667 70),Z1836,Z2907,(R (R Z4094 u32 32) u96 96)⟩,⟨(R Z1025 u5 5),(R Z2061 u72 72),Z3335,(R Z1025 u5 5)⟩,⟨(R (R Z1319 u89 89) u122 122),(R u111 Z2317 111),Z3696,(R (R Z1319 u89 89) u122 122)⟩⟩,⟨⟨Z460,Z1553,(R u53 (R u50 Z2758 50) 53),Z4031⟩,⟨(R u111 (R u71 Z732 71) 111),(R (R (R Z1901 u69 69) u97 97) u117 117),Z3098,Z4119⟩,⟨(R u70 Z1100 70),(R Z2142 u58 58),Z3420,(R u70 Z1100 70)⟩,⟨Z1377,Z2346,Z3739,Z1377⟩⟩,⟨⟨(R Z525 u67 67),(R u1 Z1653 1),(R (R Z2802 u114 114) u117 117),(R (R Z4050 u32 32) u96 96)⟩,⟨(R u50 Z863 50),Z1958,(R (R (R Z3209 u110 110) u122 122) u125 125),Z4144⟩,⟨Z1158,(R u111 Z2201 111),Z3551,Z1158⟩,⟨Z1411,(R u111 Z2422 111),Z3806,Z1411⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R Z1477 u89 89) u125 125),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3866⟩,⟨(R u6 Z635 6),(R u115 Z1780 115),(R (R Z2880 u52 52) u64 64),Z4078⟩,⟨Z990,Z2025,(R Z3313 u96 96),Z990⟩,⟨Z1274,Z2267,Z3632,Z1274⟩⟩,⟨⟨(R (R (R u73 Z417 73) u89 89) u105 105),Z1516,Z2690,Z4016⟩,⟨(R u7 Z688 7),Z1841,Z2911,(R (R Z4101 u32 32) u96 96)⟩,⟨Z1057,(R u57 Z2072 57),Z3353,Z1057⟩,⟨(R Z1344 u59 59),Z2332,Z3712,(R Z1344 u59 59)⟩⟩,⟨⟨Z474,Z1573,(R u53 Z2762 53),(R (R Z4035 u32 32) u96 96)⟩,⟨(R (R Z760 u8 8) u32 32),(R u6 Z1918 6),(R (R Z3102 u122 122) u123 123),Z4123⟩,⟨(R u7 Z1129 7),(R (R Z2165 u105 105) u110 110),Z3439,(R u7 Z1129 7)⟩,⟨Z1384,(R u111 Z2409 111),Z3759,Z1384⟩⟩,⟨⟨(R Z552 u44 44),(R u50 Z1701 50),(R u53 Z2809 53),Z4054⟩,⟨(R (R (R Z896 u66 66) u81 81) u114 114),(R u7 Z1971 7),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64),Z4163⟩,⟨(R (R Z1184 u8 8) u32 32),Z2250,Z3568,(R (R Z1184 u8 8) u32 32)⟩,⟨Z1421,(R u111 Z2429 111),Z3828,Z1421⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1481,(R u115 (R u113 Z2621 113) 115),Z3875⟩,⟨(R u6 Z644 6),Z1800,Z2887,Z4086⟩,⟨Z1001,Z2038,Z3317,Z1001⟩,⟨(R Z1292 u58 58),Z2271,Z3653,(R Z1292 u58 58)⟩⟩,⟨⟨Z437,(R Z1528 u96 96),(R (R u53 (R Z2721 u49 49) 53) u61 61),Z4020⟩,⟨(R u7 Z700 7),Z1850,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4105⟩,⟨(R u6 Z1077 6),Z2117,Z3376,(R u6 Z1077 6)⟩,⟨(R Z1348 u59 59),Z2336,Z3718,(R Z1348 u59 59)⟩⟩,⟨⟨(R (R Z495 u3 3) u9 9),Z1579,Z2767,Z4039⟩,⟨(R u1 Z798 1),(R u6 Z1924 6),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4130⟩,⟨(R u71 Z1144 71),(R (R Z2169 u110 110) u122 122),Z3470,(R u71 Z1144 71)⟩,⟨Z1391,(R u111 Z2413 111),Z3775,Z1391⟩⟩,⟨⟨Z575,(R u50 Z1710 50),(R u53 Z2820 53),Z4061⟩,⟨(R u115 Z933 115),(R u111 (R u71 Z1993 71) 111),(R u111 Z3257 111),Z4167⟩,⟨Z1202,Z2254,Z3574,Z1202⟩,⟨(R Z1426 u96 96),(R u111 Z2433 111),Z3835,(R Z1426 u96 96)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1490,(R u115 (R u113 Z2636 113) 115),Z3879⟩,⟨(R u6 Z651 6),Z1827,Z2900,(R (R Z4090 u32 32) u96 96)⟩,⟨Z1006,Z2049,Z3321,Z1006⟩,⟨Z1307,(R (R Z2297 u47 47) u61 61),Z3670,Z1307⟩⟩,⟨⟨(R u73 Z450 73),Z1547,(R (R u53 (R Z2726 u49 49) 53) u61 61),Z4024⟩,⟨(R u71 Z726 71),(R u53 Z1866 53),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z4112⟩,⟨(R u70 Z1093 70),Z2135,Z3385,(R u70 Z1093 70)⟩,⟨(R (R Z1372 u89 89) u123 123),Z2341,Z3724,(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨Z506,(R Z1584 u96 96),Z2793,Z4046⟩,⟨(R u50 Z854 50),(R u70 Z1944 70),Z3199,Z4137⟩,⟨(R u71 Z1152 71),(R (R Z2192 u44 44) u47 47),Z3512,(R u71 Z1152 71)⟩,⟨Z1404,(R u111 Z2418 111),Z3782,Z1404⟩⟩,⟨⟨Z590,(R (R (R Z1743 u66 66) u97 97) u114 114),(R u115 Z2839 115),Z4065⟩,⟨Z962,(R u111 (R u71 Z2002 71) 111),Z3293,Z962⟩,⟨(R u57 Z1220 57),Z2259,Z3581,(R u57 Z1220 57)⟩,⟨Z1431,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3841,Z1431⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
