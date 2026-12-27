import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2475463 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3547567) (lf 286725) (lf 286725)) (node (lf 100617059360931) (lf 139654889193596) (lf 100617059360931) (lf 100617059360931)) (lf 12685090977) (lf 1612349146651181126)) (node (node (lf 927837191354318982) (lf 3473779) (lf 927837191354318982) (lf 927837191354318982)) (lf 8707709976289488486564) (lf 5436448837) (lf 139104396091597)) (node (node (lf 119307280507029) (lf 15436144742) (lf 119307280507029) (lf 119307280507029)) (lf 11363446580124630417428) (lf 14765555860) (lf 1859763)) (node (node (lf 8191210140627843104918) (lf 102266661453876) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399648923) (lf 53332690034767) (lf 3227925))) (node (node (node (lf 73733) (lf 3293515) (lf 73733) (lf 73733)) (lf 97318121824421) (lf 13624729795) (lf 136905372803303)) (node (node (lf 5570256915) (lf 3441023) (lf 5570256915) (lf 5570256915)) (lf 11745452199) (lf 1695823) (lf 69826572574767)) (node (node (lf 102814874558611) (lf 12080783412) (lf 102814874558611) (lf 102814874558611)) (lf 11437260579666835947542) (lf 15101272217) (lf 16980476124)) (node (node (lf 2885984291) (lf 131953610063926) (lf 2885984291) (lf 2885984291)) (lf 68723570860061) (lf 17114587355) (lf 3211553))) (node (node (node (lf 40134926082057) (lf 3440993) (lf 40134926082057) (lf 40134926082057)) (lf 102815948431523) (lf 15503777987) (lf 131407546245291)) (node (node (lf 10268876947) (lf 1089608) (lf 10268876947) (lf 10268876947)) (lf 132503030849705) (lf 14966972619) (lf 140203907735759)) (node (node (lf 6241361941) (lf 16107315312) (lf 6241361941) (lf 6241361941)) (lf 31339638497305) (lf 122610245001371) (lf 140203706269886)) (node (node (lf 2751766563) (lf 15704342600) (lf 2751766563) (lf 2751766563)) (lf 16980091037) (lf 1585320401323032608) (lf 3162411))) (node (node (node (lf 918828892453732484) (lf 3359083) (lf 918828892453732484) (lf 918828892453732484)) (lf 3288703013) (lf 12175328513094859710530) (lf 7315742797)) (node (node (lf 12282175639) (lf 139271) (lf 12282175639) (lf 12282175639)) (lf 12550840499) (lf 132506252353743) (lf 1657386792661942320)) (node (node (lf 4228128799) (lf 16644243480) (lf 4228128799) (lf 4228128799)) (lf 101716973658265) (lf 123709890977997) (lf 3383707)) (node (node (lf 30239321546787) (lf 138553498501216) (lf 30239321546787) (lf 30239321546787)) (lf 17114325179) (lf 6913024067) (lf 3408183)))) (node (node (node (node (lf 548899) (lf 3342661) (lf 548899) (lf 548899)) (lf 6715398561535624495238) (lf 104466222612640) (lf 128108608643271)) (node (node (lf 663569) (lf 3187075) (lf 663569) (lf 663569)) (lf 4228259887) (lf 7315628109) (lf 1080994218401956012)) (node (node (lf 7969822186296669536392) (lf 16107233392) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 99517816152213) (lf 14899937478) (lf 16712007864)) (node (node (lf 53328528777241) (lf 126455917625396) (lf 53328528777241) (lf 53328528777241)) (lf 105015911211163) (lf 69825498701855) (lf 3408153))) (node (node (node (lf 1122437) (lf 3211601) (lf 1122437) (lf 1122437)) (lf 8560081976655523119240) (lf 4899512387) (lf 136355549880550)) (node (node (lf 12013707411) (lf 139269) (lf 12013707411) (lf 12013707411)) (lf 16040452263) (lf 7449747535) (lf 69826438324271)) (node (node (lf 120407194820755) (lf 12483436602) (lf 120407194820755) (lf 120407194820755)) (lf 101717107859607) (lf 52233044189211) (lf 139104060407996)) (node (node (lf 87650737709102135901454371) (lf 12482838586) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 11658900734477227884572) (lf 17114587343) (lf 3424547))) (node (node (node (lf 237585) (lf 3375461) (lf 237585) (lf 237585)) (lf 129204361715875) (lf 44535120437257) (lf 129207851638955)) (node (node (lf 10537345173) (lf 15033475168) (lf 10537345173) (lf 10537345173)) (lf 16174686381) (lf 16040845519) (lf 131407411994799)) (node (node (lf 10537361557) (lf 16912621692) (lf 10537361557) (lf 10537361557)) (lf 101717107974313) (lf 120960977551514) (lf 3187075)) (node (node (lf 3557105701) (lf 17046683720) (lf 3557105701) (lf 3557105701)) (lf 1564735) (lf 1013431976714764496) (lf 3309867))) (node (node (node (lf 385055) (lf 3285391) (lf 385055) (lf 385055)) (lf 7315234853) (lf 129206375243971) (lf 8389533805)) (node (node (lf 6715326495144419672198) (lf 11274616839) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12282388643) (lf 1080987069898653840) (lf 132507192074449)) (node (node (lf 6375596055) (lf 100066832859176) (lf 6375596055) (lf 6375596055)) (lf 16711622825) (lf 14832853149) (lf 3244301)) (node (node (lf 56628540153895) (lf 16644882534) (lf 56628540153895) (lf 56628540153895)) (lf 17114325167) (lf 15504007363) (lf 3211577)))) (node (node (node (node (lf 1597573) (lf 3375433) (lf 1597573) (lf 1597573)) (lf 26940786663461) (lf 1597507) (lf 128108608413863)) (node (node (lf 1712273) (lf 3416479) (lf 1712273) (lf 1712273)) (lf 7449468971) (lf 15906480331) (lf 62129856929895)) (node (node (lf 50029859676187) (lf 16912539772) (lf 50029859676187) (lf 50029859676187)) (lf 846777897163571348) (lf 14899789974) (lf 136904768684216)) (node (node (lf 123705863954585) (lf 138550545711156) (lf 123705863954585) (lf 123705863954585)) (lf 855787295844155546) (lf 15101321435) (lf 3522841))) (node (node (node (lf 73735) (lf 3342675) (lf 73735) (lf 73735)) (lf 1400875) (lf 13758931139) (lf 1925227)) (node (node (lf 801725406134829203) (lf 11274616837) (lf 801725406134829203) (lf 801725406134829203)) (lf 62125695688745) (lf 6375989319) (lf 110621361574202983892762670)) (node (node (lf 981871590655615122) (lf 14630920282) (lf 981871590655615122) (lf 981871590655615122)) (lf 855785096552530070) (lf 52232909905947) (lf 210015244632126)) (node (node (lf 11476983971) (lf 128655343566906) (lf 11476983971) (lf 11476983971)) (lf 16980091067) (lf 53332690051153) (lf 3211559))) (node (node (node (lf 630829) (lf 3506533) (lf 630829) (lf 630829)) (lf 1053937981860438178) (lf 1477224663142137864) (lf 1062978719843958954)) (node (node (lf 1237015) (lf 16107044869) (lf 1237015) (lf 1237015)) (lf 3691421747) (lf 62128917192783) (lf 140203773452463)) (node (node (lf 12684894365) (lf 98966247473176) (lf 12684894365) (lf 12684894365)) (lf 12416639129) (lf 68725987057755) (lf 3260675)) (node (node (lf 99517145063587) (lf 131956025983066) (lf 99517145063587) (lf 99517145063587)) (lf 69823216705583) (lf 1013431976446263456) (lf 3309873))) (node (node (node (lf 1433745) (lf 3408241) (lf 1433745) (lf 1433745)) (lf 12684992683) (lf 129207314800843) (lf 68727060930605)) (node (node (lf 31338296188951) (lf 12214255623) (lf 31338296188951) (lf 31338296188951)) (lf 6863008549520194945170) (lf 14832836805) (lf 8892402629997261095088)) (node (node (lf 12819112095) (lf 123156577386536) (lf 12819112095) (lf 12819112095)) (lf 33539064487979) (lf 16980386013) (lf 3162383)) (node (node (lf 88859811084653856798556166) (lf 16644915306) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 140200551866551) (lf 1053968771877191842) (lf 3440955)))) (node (node (node (node (lf 1335443) (lf 3490121) (lf 1335443) (lf 1335443)) (lf 10920688686960707141640) (lf 5570650179) (lf 1071984270166999206)) (node (node (lf 5570207763) (lf 3539325) (lf 5570207763) (lf 5570207763)) (lf 11879702699) (lf 14832738501) (lf 69826572574823)) (node (node (lf 10404224882845128286226) (lf 10201735192) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1499191) (lf 16711950553) (lf 208915598770236)) (node (node (lf 15100813465) (lf 119858981978166) (lf 15100813465) (lf 15100813465)) (lf 33539064504365) (lf 15101321375) (lf 3277083))) (node (node (node (lf 1122439) (lf 3277151) (lf 1122439) (lf 1122439)) (lf 10994736874783114616866) (lf 56630151028807) (lf 13355938164705535475754)) (node (node (lf 29139004497941) (lf 12214255621) (lf 29139004497941) (lf 29139004497941)) (lf 11216124826914660876304) (lf 14027448519) (lf 132507192090799)) (node (node (lf 6241361947) (lf 15436226662) (lf 6241361947) (lf 6241361947)) (lf 1515577) (lf 12765561280206010400794) (lf 140203773386943)) (node (node (lf 15235113123) (lf 139650460008506) (lf 15235113123) (lf 15235113123)) (lf 12685058221) (lf 12986944728738600452128) (lf 3424553))) (node (node (node (lf 1679505) (lf 3424615) (lf 1679505) (lf 1679505)) (lf 3288703019) (lf 58829174300739) (lf 68727060930667)) (node (node (lf 10256632915856606773254) (lf 16912449541) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 3959873587) (lf 62128917192777) (lf 1657386792662171728)) (node (node (lf 14832607389) (lf 119856968712216) (lf 14832607389) (lf 14832607389)) (lf 136901614297241) (lf 68725987057741) (lf 3449251)) (node (node (lf 810740302977712260) (lf 126458870415456) (lf 810740302977712260) (lf 810740302977712260)) (lf 11732412989545260630046) (lf 876643) (lf 3473717))) (node (node (node (lf 1695879) (lf 3506545) (lf 1695879) (lf 1695879)) (lf 15906250925) (lf 1053962173398221003) (lf 132507057873101)) (node (node (lf 10330428900450345598984) (lf 1105992) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 33538930286629) (lf 14765719748) (lf 811091)) (node (node (lf 14966579355) (lf 16644374568) (lf 14966579355) (lf 14966579355)) (lf 11584825526706189451290) (lf 16980353229) (lf 3293455)) (node (node (lf 127004935774371) (lf 138554572243056) (lf 127004935774371) (lf 127004935774371)) (lf 140200551833759) (lf 195720318304292) (lf 3277117))))) (node (node (node (node (node (lf 155655) (lf 3178821) (lf 155655) (lf 155655)) (lf 127005338427555) (lf 12685025441) (lf 1612349146651181094)) (node (node (lf 139273) (lf 3539315) (lf 139273) (lf 139273)) (lf 1433647) (lf 6241787981) (lf 139104396091565)) (node (node (lf 119309428007063) (lf 15704342535) (lf 119309428007063) (lf 119309428007063)) (lf 11363464594523139899412) (lf 120960776175764) (lf 1851570)) (node (node (lf 1318945) (lf 12080185396) (lf 1318945) (lf 1318945)) (lf 103916399583387) (lf 69825498701915) (lf 3277077))) (node (node (node (lf 172037) (lf 3342667) (lf 172037) (lf 172037)) (lf 128105521225897) (lf 15235342531) (lf 132506789404841)) (node (node (lf 82814444134824463330082835) (lf 3473791) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819226795) (lf 5436465227) (lf 69826438324327)) (node (node (lf 120407060603027) (lf 12214255633) (lf 120407060603027) (lf 120407060603027)) (lf 11437233557518980268054) (lf 16711884953) (lf 16980476092)) (node (node (lf 3422855203) (lf 16644489270) (lf 3422855203) (lf 3422855203)) (lf 68723570810925) (lf 14967070879) (lf 3277089))) (node (node (node (lf 79790579942186610048679940) (lf 3473761) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 129204227498147) (lf 15503843527) (lf 130307900334251)) (node (node (lf 10537312403) (lf 14630469637) (lf 10537312403) (lf 10537312403)) (lf 16174686383) (lf 16040714443) (lf 140203907735727)) (node (node (lf 6241624093) (lf 2031633) (lf 6241624093) (lf 6241624093)) (lf 1405154423445192728) (lf 122060556427466) (lf 140203706269886)) (node (node (lf 3557072931) (lf 16107044936) (lf 3557072931) (lf 3557072931)) (lf 139100905971885) (lf 123710025212065) (lf 3195179))) (node (node (node (lf 253969) (lf 3391851) (lf 253969) (lf 253969)) (lf 4094042157) (lf 120410416455883) (lf 7315742765)) (node (node (lf 10671546515) (lf 1187975) (lf 10671546515) (lf 10671546515)) (lf 12148170915) (lf 132506252353741) (lf 1657386792527724592)) (node (node (lf 2080595991) (lf 138548666662936) (lf 2080595991) (lf 2080595991)) (lf 136901614280873) (lf 139103322218715) (lf 3227913)) (node (node (lf 56627600613411) (lf 139653010145376) (lf 56627600613411) (lf 56627600613411)) (lf 12819292335) (lf 6913024035) (lf 3424567)))) (node (node (node (node (lf 9518817198302440767492) (lf 3211591) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8486285992611741450374) (lf 104466222547104) (lf 128108608643239)) (node (node (lf 1187977) (lf 3219847) (lf 1187977) (lf 1187977)) (lf 7449485359) (lf 14027432139) (lf 1135037413930401964)) (node (node (lf 7969822190145161576584) (lf 2031623) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916265447573) (lf 14899937430) (lf 16711876792)) (node (node (lf 10625473221738958618640) (lf 128654940913716) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 102816351084699) (lf 69825364451407) (lf 3424537))) (node (node (node (lf 1220741) (lf 3162451) (lf 1220741) (lf 1220741)) (lf 8560118005452542083208) (lf 5167947843) (lf 131957033582760)) (node (node (lf 10403111059) (lf 1187973) (lf 10403111059) (lf 10403111059)) (lf 16040583343) (lf 5302214727) (lf 69826438291535)) (node (node (lf 120409073901723) (lf 589841) (lf 120409073901723) (lf 120409073901723)) (lf 105015642841239) (lf 51133398278219) (lf 2089087)) (node (node (lf 11208532131) (lf 119859250413626) (lf 11208532131) (lf 11208532131)) (lf 12685107381) (lf 17114587295) (lf 3522851))) (node (node (node (lf 368657) (lf 3391845) (lf 368657) (lf 368657)) (lf 129205167055019) (lf 1477224663142154308) (lf 1071986469458690250)) (node (node (lf 12147957909) (lf 15436128358) (lf 12147957909) (lf 12147957909)) (lf 16174686377) (lf 1712209) (lf 140203773485263)) (node (node (lf 12684861595) (lf 17046683665) (lf 12684861595) (lf 12684861595)) (lf 101717107974297) (lf 122060489179290) (lf 3195139)) (node (node (lf 3557138469) (lf 123159932829786) (lf 3557138469) (lf 3557138469)) (lf 34638576148527) (lf 8302034753247350751392) (lf 3178801))) (node (node (node (lf 647199) (lf 3309935) (lf 647199) (lf 647199)) (lf 7315365933) (lf 129207314784459) (lf 7584194637)) (node (node (lf 1253401) (lf 11275395112) (lf 1253401) (lf 1253401)) (lf 12282388627) (lf 6107586627) (lf 132507057856689)) (node (node (lf 6375858207) (lf 102265856147496) (lf 6375858207) (lf 6375858207)) (lf 16711622809) (lf 139103053766861) (lf 3260685)) (node (node (lf 56628540137507) (lf 138553901154406) (lf 56628540137507) (lf 56628540137507)) (lf 17114325151) (lf 15504007331) (lf 3277113)))) (node (node (node (node (lf 1204359) (lf 3408201) (lf 1204359) (lf 1204359)) (lf 31339370061861) (lf 4765294659) (lf 131407143526567)) (node (node (lf 1204243) (lf 3441021) (lf 1204243) (lf 1204243)) (lf 4228243495) (lf 14027432133) (lf 69826572574827)) (node (node (lf 50031738724379) (lf 17046683655) (lf 50031738724379) (lf 50031738724379)) (lf 828761849185206420) (lf 1843417) (lf 2072701)) (node (node (lf 15100813471) (lf 139650057355316) (lf 15100813471) (lf 15100813471)) (lf 846779546229620890) (lf 123710025195679) (lf 3162395))) (node (node (node (lf 188423) (lf 3359067) (lf 188423) (lf 188423)) (lf 58827831894059) (lf 112163408068740) (lf 61030211084363)) (node (node (lf 1220629) (lf 11275378728) (lf 1220629) (lf 1220629)) (lf 62125695672361) (lf 7449731143) (lf 132507192090855)) (node (node (lf 1286173) (lf 15033171985) (lf 1286173) (lf 1286173)) (lf 828762948696850582) (lf 12765570287955625001034) (lf 210015244501054)) (node (node (lf 12013854883) (lf 131953878499386) (lf 12013854883) (lf 12013854883)) (lf 103916399665325) (lf 53332690051105) (lf 3227943))) (node (node (node (lf 9887797121271134814212) (lf 3539301) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1053944578930204834) (lf 1663051) (lf 1071985919098699946)) (node (node (lf 30238247673875) (lf 16107217008) (lf 30238247673875) (lf 30238247673875)) (lf 3959857203) (lf 53331750395977) (lf 8855513644349823500462)) (node (node (lf 14832378013) (lf 100065759117336) (lf 14832378013) (lf 14832378013)) (lf 16711622839) (lf 53332555816989) (lf 3326211)) (node (node (lf 99517413499043) (lf 16644784218) (lf 99517413499043) (lf 99517413499043)) (lf 69823216705567) (lf 1013430876934635680) (lf 3375413))) (node (node (node (lf 1695889) (lf 3441009) (lf 1695889) (lf 1695889)) (lf 15906218155) (lf 129207314768067) (lf 8389501005)) (node (node (lf 31338296188949) (lf 12214919222) (lf 31338296188949) (lf 31338296188949)) (lf 1482805) (lf 14832836757) (lf 1085498367919390896)) (node (node (lf 14966595743) (lf 126455112319016) (lf 14966595743) (lf 14966595743)) (lf 34638576115739) (lf 15101304989) (lf 3211535)) (node (node (lf 88859811120685952352403462) (lf 138554169589866) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 140200551866543) (lf 7315677221) (lf 3522875)))) (node (node (node (node (lf 1597587) (lf 3539273) (lf 1597587) (lf 1597587)) (lf 10920724715757726105608) (lf 13356277955) (lf 1044962122311188646)) (node (node (lf 1812127763) (lf 3359103) (lf 1812127763) (lf 1812127763)) (lf 11879702695) (lf 15906480325) (lf 62129856897103)) (node (node (lf 10404368998033204142098) (lf 11274616849) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638441930791) (lf 15101272217) (lf 208915598639164)) (node (node (lf 8264866511433774596240) (lf 123157516910646) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 33539064504349) (lf 140202833862863) (lf 3490077))) (node (node (node (lf 1237127) (lf 3318163) (lf 1237127) (lf 1237127)) (lf 10994736881380318609451) (lf 12027628456416746422278) (lf 13355929156955920744490)) (node (node (lf 10182728842672787832836) (lf 12214902838) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 11879702701) (lf 14966989007) (lf 140203907735783)) (node (node (lf 4093911069) (lf 15704342545) (lf 4093911069) (lf 4093911069)) (lf 31339772813353) (lf 12765570287405265141786) (lf 17114710238)) (node (node (lf 8338730055520019054755) (lf 14630469704) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12685058205) (lf 1585320401457348640) (lf 3457321))) (node (node (node (lf 1417373) (lf 3457383) (lf 1417373) (lf 1417373)) (lf 3020251173) (lf 58829979639883) (lf 62129722712141)) (node (node (lf 10268893331) (lf 16912523388) (lf 10268893331) (lf 10268893331)) (lf 3691405347) (lf 101553310987325458780586000) (lf 1657386792662171696)) (node (node (lf 8117414157133615939732) (lf 123155503644696) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12416622761) (lf 68725987057693) (lf 3482023)) (node (node (lf 810742502000967812) (lf 128657893703776) (lf 810742502000967812) (lf 810742502000967812)) (lf 12819325111) (lf 811075) (lf 3506485))) (node (node (node (lf 1433759) (lf 3359091) (lf 1433759) (lf 1433759)) (lf 12684992677) (lf 1679437) (lf 132507057873069)) (node (node (lf 10330428900450345582600) (lf 14630469639) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 33538930286613) (lf 120960776175764) (lf 811059)) (node (node (lf 12819095703) (lf 138549740404776) (lf 12819095703) (lf 12819095703)) (lf 11584834533905444192282) (lf 16980353181) (lf 3326223)) (node (node (lf 100617059377319) (lf 139654083887216) (lf 100617059377319) (lf 100617059377319)) (lf 9371806279240076607646) (lf 195719646969892) (lf 3309885))))) (node (node (node (node (node (lf 548871) (lf 3195205) (lf 548871) (lf 548871)) (lf 127005875298467) (lf 855787295642878112) (lf 1612345298024710182)) (node (node (lf 270353) (lf 3252619) (lf 270353) (lf 270353)) (lf 3288719403) (lf 7315529805) (lf 1135039063399416012)) (node (node (lf 119307817394325) (lf 15704580202) (lf 119307817394325) (lf 119307817394325)) (lf 11363464596172608667668) (lf 14967054535) (lf 136904835801273)) (node (node (lf 53328528793629) (lf 119858847760436) (lf 53328528793629) (lf 53328528793629)) (lf 105015911276715) (lf 53332690034719) (lf 3227927))) (node (node (node (lf 303109) (lf 3457359) (lf 303109) (lf 303109)) (lf 6789194545579406164104) (lf 1017924579749298371) (lf 136904835915945)) (node (node (lf 10134659219) (lf 3506559) (lf 10134659219) (lf 10134659219)) (lf 16040452267) (lf 5436465223) (lf 61030076833871)) (node (node (lf 120409073885339) (lf 12215001142) (lf 120409073885339) (lf 120409073885339)) (lf 11437260579116744491030) (lf 1794139) (lf 16980345020)) (node (node (lf 2886000675) (lf 138550679928886) (lf 2886000675) (lf 2886000675)) (lf 68723570810909) (lf 140202699612367) (lf 3359011))) (node (node (node (lf 684626317392527492) (lf 3490145) (lf 684626317392527492) (lf 684626317392527492)) (lf 129205167038635) (lf 1035941177349128326) (lf 131407411962059)) (node (node (lf 12147925139) (lf 14630821978) (lf 12147925139) (lf 12147925139)) (lf 11879686313) (lf 14966972615) (lf 140203773485287)) (node (node (lf 85837127663781805736280084) (lf 2031761) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1405154423310975000) (lf 122060556427418) (lf 140203706269886)) (node (node (lf 29140078370853) (lf 2031688) (lf 29140078370853) (lf 29140078370853)) (lf 139100905971869) (lf 123710025113761) (lf 3244331))) (node (node (node (lf 385041) (lf 3441003) (lf 385041) (lf 385041)) (lf 7315267629) (lf 129206509478091) (lf 68726792478797)) (node (node (lf 12282159251) (lf 10200743943) (lf 12282159251) (lf 12282159251)) (lf 12148170899) (lf 1008921229322190992) (lf 132507192107241)) (node (node (lf 4228112411) (lf 139648178307096) (lf 4228112411) (lf 4228112411)) (lf 136901614280857) (lf 14832853197) (lf 3178765)) (node (node (lf 30239724216359) (lf 128658296356966) (lf 30239724216359) (lf 30239724216359)) (lf 12819292319) (lf 7181459523) (lf 3473719)))) (node (node (node (node (lf 1204357) (lf 3227975) (lf 1204357) (lf 1204357)) (lf 8486322024707295297670) (lf 104465954111648) (lf 131407277777095)) (node (node (lf 1319057) (lf 3375485) (lf 1319057) (lf 1319057)) (lf 3154468903) (lf 13758980293) (lf 1135039063399170220)) (node (node (lf 7969822190145161560200) (lf 2031751) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103915996881045) (lf 14497136790) (lf 136904768684216)) (node (node (lf 10805829789) (lf 131953475846196) (lf 10805829789) (lf 10805829789)) (lf 855787295844221098) (lf 69825364451359) (lf 3473689))) (node (node (node (lf 1351813) (lf 3227987) (lf 1351813) (lf 1351813)) (lf 8560118009301034123400) (lf 5167980613) (lf 136355080093864)) (node (node (lf 12013723795) (lf 10200743941) (lf 12013723795) (lf 12013723795)) (lf 8781505959783715651750) (lf 6375989323) (lf 69826438291503)) (node (node (lf 120409073868947) (lf 1187912) (lf 120409073868947) (lf 120409073868947)) (lf 100617327796375) (lf 51133398278171) (lf 69826438225983)) (node (node (lf 11476967587) (lf 123157785346106) (lf 11476967587) (lf 11476967587)) (lf 12685107373) (lf 9371954918371161129118) (lf 3227941))) (node (node (node (lf 630801) (lf 3424613) (lf 630801) (lf 630801)) (lf 129205167022243) (lf 1477220814650114056) (lf 1071986469458690218)) (node (node (lf 12147990677) (lf 15704342533) (lf 12147990677) (lf 12147990677)) (lf 8855234388183685070992) (lf 53331750412361) (lf 140203773485231)) (node (node (lf 14832345243) (lf 17046839422) (lf 14832345243) (lf 14832345243)) (lf 136901614297269) (lf 1810525) (lf 3219847)) (node (node (lf 88253503491431971867082756) (lf 126458467762266) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 34638576148511) (lf 1013431976714764448) (lf 3211569))) (node (node (node (lf 9961593105864873607174) (lf 3342703) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879686315) (lf 120410416439491) (lf 7584194605)) (node (node (lf 18143619768341) (lf 12080021511) (lf 18143619768341) (lf 18143619768341)) (lf 12550824099) (lf 6107586579) (lf 1085498367919587536)) (node (node (lf 10805829787) (lf 11274879016) (lf 10805829787) (lf 10805829787)) (lf 136901614182553) (lf 139103053766813) (lf 3293453)) (node (node (lf 56628540203047) (lf 139653412798566) (lf 56628540203047) (lf 56628540203047)) (lf 105015911309487) (lf 15772442819) (lf 3359035)))) (node (node (node (node (lf 1335431) (lf 3424585) (lf 1335431) (lf 1335431)) (lf 26940786647049) (lf 5033730115) (lf 131407143297191)) (node (node (lf 1543675923) (lf 3473789) (lf 1543675923) (lf 1543675923)) (lf 7449468967) (lf 14832771277) (lf 62129856929871)) (node (node (lf 50031738740763) (lf 17046757502) (lf 50031738740763) (lf 50031738740763)) (lf 846776247694688404) (lf 2040025) (lf 68726792364093)) (node (node (lf 10805813401) (lf 102266795671606) (lf 10805813401) (lf 10805813401)) (lf 855786745484361882) (lf 15101321423) (lf 3195163))) (node (node (node (lf 319495) (lf 3391835) (lf 319495) (lf 319495)) (lf 58827831861283) (lf 1630279) (lf 61030076801067)) (node (node (lf 29138736029715) (lf 12080021509) (lf 29138736029715) (lf 29138736029715)) (lf 11215841098488869093392) (lf 7449862223) (lf 140203907735787)) (node (node (lf 2214830107) (lf 15033573472) (lf 2214830107) (lf 2214830107)) (lf 855785096552431766) (lf 12765570287955625000986) (lf 1720444884026638398)) (node (node (lf 15235080355) (lf 16644522042) (lf 15235080355) (lf 15235080355)) (lf 103916399665309) (lf 53332555735073) (lf 3375401))) (node (node (node (lf 1286289) (lf 3359079) (lf 1286289) (lf 1286289)) (lf 1053944579064422562) (lf 50032947060803) (lf 1941613)) (node (node (lf 30238650343447) (lf 2031621) (lf 30238650343447) (lf 30238650343447)) (lf 3557187619) (lf 62127843418185) (lf 9372026984762097385646)) (node (node (lf 12684861589) (lf 102264782405656) (lf 12684861589) (lf 12684861589)) (lf 101717107875993) (lf 68725718605901) (lf 3350935)) (node (node (lf 99517413531813) (lf 138553095848026) (lf 99517413531813) (lf 99517413531813)) (lf 69823216672815) (lf 1859683) (lf 3391797))) (node (node (node (lf 1302663) (lf 3457393) (lf 1302663) (lf 1302663)) (lf 11879686309) (lf 981897982156300482) (lf 8389500973)) (node (node (lf 10330428900450345598996) (lf 12482723847) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 33538661834789) (lf 14564237461) (lf 1085498367650955440)) (node (node (lf 10671579287) (lf 128654135607336) (lf 10671579287) (lf 10671579287)) (lf 11584834534455804051498) (lf 139103322218701) (lf 3244303)) (node (node (lf 96218610196643) (lf 139653681234026) (lf 96218610196643) (lf 96218610196643)) (lf 140200551866527) (lf 7315431461) (lf 3178813)))) (node (node (node (node (lf 1597603) (lf 3162443) (lf 1597603) (lf 1597603)) (lf 10920724719606218145800) (lf 13624713411) (lf 1071984270166769830)) (node (node (lf 5570224147) (lf 3383707) (lf 5570224147) (lf 5570224147)) (lf 12819243183) (lf 15906611405) (lf 62129856897071)) (node (node (lf 102815008792731) (lf 11275477032) (lf 102815008792731) (lf 102815008792731)) (lf 34638441930775) (lf 16711884953) (lf 1711436585126035516)) (node (node (lf 1335331) (lf 126456051843126) (lf 1335331) (lf 1335331)) (lf 68723570860085) (lf 140202833862815) (lf 3522845))) (node (node (node (lf 1368199) (lf 3375457) (lf 1368199) (lf 1368199)) (lf 102816082665643) (lf 12027736546106338197510) (lf 131407546245347)) (node (node (lf 10182836931262867980292) (lf 12482723845) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 132503030849709) (lf 16040730831) (lf 132507192058063)) (node (node (lf 6241394717) (lf 15704662122) (lf 6241394717) (lf 6241394717)) (lf 31339772813337) (lf 122610379350219) (lf 17114710206)) (node (node (lf 1351717) (lf 15033172040) (lf 1351717) (lf 1351717)) (lf 16980091061) (lf 12986944728738600452128) (lf 3506473))) (node (node (node (lf 1679517) (lf 3506535) (lf 1679517) (lf 1679517)) (lf 4094009387) (lf 58829979607107) (lf 62129722712109)) (node (node (lf 100615985504407) (lf 17046683653) (lf 100615985504407) (lf 100615985504407)) (lf 3691405331) (lf 101553901283135817486237712) (lf 13577312605488510795824)) (node (node (lf 1302559) (lf 128653061865496) (lf 1302559) (lf 1302559)) (lf 12416622745) (lf 12839366271999406604316) (lf 3514795)) (node (node (lf 810742502202318980) (lf 131956428636256) (lf 810742502202318980) (lf 810742502202318980)) (lf 12819325103) (lf 811043) (lf 3522869))) (node (node (node (lf 1695903) (lf 3391859) (lf 1695903) (lf 1695903)) (lf 15906218149) (lf 5167996997) (lf 139104127639757)) (node (node (lf 88520954929301) (lf 15033491552) (lf 88520954929301) (lf 88520954929301)) (lf 11363464596172608782372) (lf 14765719700) (lf 679987)) (node (node (lf 14966579351) (lf 139649252048936) (lf 14966579351) (lf 14966579351)) (lf 105016045559963) (lf 9298167940976811278492) (lf 3473683)) (node (node (lf 127005338443943) (lf 16913465468) (lf 127005338443943) (lf 127005338443943)) (lf 12819341497) (lf 195720318058532) (lf 3277119))))) (node (node (node (node (node (lf 286739) (lf 3227973) (lf 286739) (lf 286739)) (lf 127005875364007) (lf 104466222612656) (lf 1612349146650951718)) (node (node (lf 401425) (lf 3449251) (lf 401425) (lf 401425)) (lf 3288719399) (lf 6241755205) (lf 1135039063399415980)) (node (node (lf 7969822190145161576596) (lf 16107044871) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103915996995749) (lf 14966907031) (lf 16712007896)) (node (node (lf 53328528793625) (lf 123157382692916) (lf 53328528793625) (lf 53328528793625)) (lf 105015911276699) (lf 69825498701903) (lf 3277079))) (node (node (node (lf 565253) (lf 3178833) (lf 565253) (lf 565253)) (lf 8560118009301034123428) (lf 1613893) (lf 136905372803241)) (node (node (lf 10403094675) (lf 3539327) (lf 10403094675) (lf 10403094675)) (lf 12819226791) (lf 6376005711) (lf 69826438324303)) (node (node (lf 102815008776339) (lf 12482723857) (lf 102815008776339) (lf 102815008776339)) (lf 101717107957911) (lf 52233044189267) (lf 139104060407996)) (node (node (lf 6644129827) (lf 139650191573046) (lf 6644129827) (lf 6644129827)) (lf 11658617006051033448476) (lf 140202699612319) (lf 3391779))) (node (node (node (lf 756683911430455428) (lf 3514795) (lf 756683911430455428) (lf 756683911430455428)) (lf 102816082649251) (lf 44535120453701) (lf 131407411962027)) (node (node (lf 99516339658901) (lf 15033171973) (lf 99516339658901) (lf 99516339658901)) (lf 132503030833321) (lf 16040714439) (lf 131407411994831)) (node (node (lf 10805813403) (lf 16912449553) (lf 10805813403) (lf 10805813403)) (lf 12416639157) (lf 999920078253801626) (lf 3162371)) (node (node (lf 3020234789) (lf 16912449608) (lf 3020234789) (lf 3020234789)) (lf 9298010295745849426076) (lf 123709890896033) (lf 3260715))) (node (node (node (lf 647185) (lf 3457387) (lf 647185) (lf 647185)) (lf 4094009381) (lf 120410282221763) (lf 68726792478765)) (node (node (lf 12282224791) (lf 10201653272) (lf 12282224791) (lf 12282224791)) (lf 12550856883) (lf 1080978823360118928) (lf 132507192107217)) (node (node (lf 6375596059) (lf 98967321215016) (lf 6375596059) (lf 6375596059)) (lf 12416524441) (lf 16980353243) (lf 3195149)) (node (node (lf 56628003282983) (lf 131956831289446) (lf 56628003282983) (lf 56628003282983)) (lf 17114325175) (lf 15772475619) (lf 3522871)))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 1335429) (lf 1335429)) (lf 1384489) (lf 103366442483872) (lf 131407277777063)) (node (node (lf 1450129) (lf 3391869) (lf 1450129) (lf 1450129)) (lf 4228243499) (lf 14832738507) (lf 1957999)) (node (node (lf 1269787) (lf 16912449543) (lf 1269787) (lf 1269787)) (lf 846777897163571364) (lf 122060287819926) (lf 136904768684216)) (node (node (lf 10805829785) (lf 16644472884) (lf 10805829785) (lf 10805829785)) (lf 855787295844221082) (lf 12913153249393756454942) (lf 3490073))) (node (node (node (lf 1613957) (lf 3277139) (lf 1613957) (lf 1613957)) (lf 8560118009301034107016) (lf 11953832472922519257092) (lf 136355549880488)) (node (node (lf 12013756563) (lf 10201636888) (lf 12013756563) (lf 12013756563)) (lf 1450033) (lf 7449731147) (lf 110620845065368920025317422)) (node (node (lf 837756402579759250) (lf 14630469649) (lf 837756402579759250) (lf 837756402579759250)) (lf 855785096552530086) (lf 52232909905995) (lf 210015244632158)) (node (node (lf 15235063971) (lf 126456320278586) (lf 15235063971) (lf 15235063971)) (lf 12685107357) (lf 1843297) (lf 3162407))) (node (node (node (lf 368669) (lf 3457381) (lf 368669) (lf 368669)) (lf 837765199746654370) (lf 1477224663142154248) (lf 1071986469458493610)) (node (node (lf 6641530511650192507012) (lf 15704563818) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1466419) (lf 62127843434569) (lf 140203773452495)) (node (node (lf 10805813397) (lf 92369177608216) (lf 10805813397) (lf 10805813397)) (lf 12416639145) (lf 53332555817037) (lf 3227907)) (node (node (lf 95119098552483) (lf 128657491050586) (lf 95119098552483) (lf 95119098552483)) (lf 69823216705591) (lf 1013431976714698912) (lf 3244337))) (node (node (node (lf 1302673) (lf 3375473) (lf 1302673) (lf 1302673)) (lf 11611234469) (lf 129206509461699) (lf 68727060930637)) (node (node (lf 13745439023113) (lf 12080701492) (lf 13745439023113) (lf 13745439023113)) (lf 12550824083) (lf 1522266157645053970) (lf 1085498367919587504)) (node (node (lf 10805829783) (lf 119858042454056) (lf 10805829783) (lf 10805829783)) (lf 1531963) (lf 15101305037) (lf 3326221)) (node (node (lf 88858040197222780681601030) (lf 131957099724906) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 105015911309471) (lf 15772442787) (lf 3391803)))) (node (node (node (node (lf 1597575) (lf 3457353) (lf 1597575) (lf 1597575)) (lf 10920724719606218145828) (lf 5570601027) (lf 1071984270166999238)) (node (node (lf 1812111379) (lf 3506557) (lf 1812111379) (lf 1812111379)) (lf 7449600047) (lf 15906513101) (lf 62129856929839)) (node (node (lf 50031738707987) (lf 10200743953) (lf 50031738707987) (lf 50031738707987)) (lf 846777897163456660) (lf 1777817) (lf 208915598770268)) (node (node (lf 15100813469) (lf 12214403126) (lf 15100813469) (lf 15100813469)) (lf 1548349) (lf 17114603743) (lf 3244315))) (node (node (node (lf 581639) (lf 3277149) (lf 581639) (lf 581639)) (lf 10994520702001000833058) (lf 56629748359235) (lf 13355938164705535475786)) (node (node (lf 29139004465171) (lf 12080685108) (lf 29139004465171) (lf 29139004465171)) (lf 11216124826914795126800) (lf 100949364644900102929465414) (lf 132507192090831)) (node (node (lf 1946378261) (lf 15435874321) (lf 1946378261) (lf 1946378261)) (lf 855784546461073558) (lf 12765570287955624935450) (lf 1720444884026638398)) (node (node (lf 12013887651) (lf 138550948364346) (lf 12013887651) (lf 12013887651)) (lf 139100906021045) (lf 1585320401457348688) (lf 3408169))) (node (node (node (lf 1417361) (lf 3408231) (lf 1417361) (lf 1417361)) (lf 1417261) (lf 58829979623499) (lf 7584194667)) (node (node (lf 10256524826167014998022) (lf 2031749) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 3557187603) (lf 62128917192781) (lf 1974385)) (node (node (lf 14832345237) (lf 10201137176) (lf 14832345237) (lf 14832345237)) (lf 136901614297257) (lf 68725718605853) (lf 3416479)) (node (node (lf 774711505958748292) (lf 139652607492186) (lf 774711505958748292) (lf 774711505958748292)) (lf 69823216672799) (lf 843875) (lf 3424565))) (node (node (node (lf 1433735) (lf 3482023) (lf 1433735) (lf 1433735)) (lf 12685025453) (lf 1053955576194228418) (lf 139104396091627)) (node (node (lf 10330428896601853558792) (lf 589831) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 33538661834773) (lf 14832672917) (lf 1085497268139327664)) (node (node (lf 12819095707) (lf 131952670539816) (lf 12819095707) (lf 12819095707)) (lf 11584834534455804051482) (lf 139103322218653) (lf 3260687)) (node (node (lf 100616656707747) (lf 16644964464) (lf 100616656707747) (lf 100616656707747)) (lf 140200551833775) (lf 195720318304324) (lf 3244349)))) (node (node (node (node (lf 873787397950718084) (lf 3195211) (lf 873787397950718084) (lf 873787397950718084)) (lf 10920724719606218129416) (lf 15235326147) (lf 1071983720075411622)) (node (node (lf 3422773267) (lf 3408255) (lf 3422773267) (lf 3422773267)) (lf 16040468655) (lf 8707854109071898132676) (lf 69826572574799)) (node (node (lf 120407194837147) (lf 12080021521) (lf 120407194837147) (lf 120407194837147)) (lf 11437260579666835947558) (lf 16711950553) (lf 139104127525053)) (node (node (lf 2617548835) (lf 128655075131446) (lf 2617548835) (lf 2617548835)) (lf 68723570860077) (lf 14967070927) (lf 3178785))) (node (node (node (lf 1630343) (lf 3408225) (lf 1630343) (lf 1630343)) (lf 129204361732267) (lf 13893165251) (lf 131407546245323)) (node (node (lf 86321931657363) (lf 589829) (lf 86321931657363) (lf 86321931657363)) (lf 11879702697) (lf 13893198023) (lf 132507192058031)) (node (node (lf 4093878293) (lf 16107044881) (lf 4093878293) (lf 4093878293)) (lf 31339772715033) (lf 122610379350171) (lf 17114579134)) (node (node (lf 29139809902627) (lf 15435874376) (lf 29139809902627) (lf 29139809902627)) (lf 16980091053) (lf 1585320401457250336) (lf 3522857))) (node (node (node (lf 1679533) (lf 3539303) (lf 1679533) (lf 1679533)) (lf 7315234859) (lf 12175256455500821782594) (lf 8389501035)) (node (node (lf 10671562903) (lf 17046741118) (lf 10671562903) (lf 10671562903)) (lf 12282405043) (lf 132505178595533) (lf 13577312605488510795824)) (node (node (lf 2214846491) (lf 131951596797976) (lf 2214846491) (lf 2214846491)) (lf 16711622837) (lf 15101305051) (lf 3547567)) (node (node (lf 1368103) (lf 16644833376) (lf 1368103) (lf 1368103)) (lf 12819325087) (lf 7181492323) (lf 3359031))) (node (node (node (lf 1695919) (lf 3424627) (lf 1695919) (lf 1695919)) (lf 15906349229) (lf 6241755211) (lf 139104127639725)) (node (node (lf 101715094462613) (lf 15435874311) (lf 101715094462613) (lf 101715094462613)) (lf 11363464596172608782356) (lf 14497120404) (lf 203416228479026)) (node (node (lf 14966841503) (lf 100067638165556) (lf 14966841503) (lf 14966841503)) (lf 103916399648939) (lf 1826911) (lf 3195157)) (node (node (lf 127005875314855) (lf 17047683198) (lf 127005875314855) (lf 127005875314855)) (lf 12819308705) (lf 1892455) (lf 3350935))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x524097806f00c1 0x13fa501c02b014e 0x3842864a058196 0x107c20e864a940f) (w 0x282e3ac88929413 0x1dcc0364a0d8e2e 0x1d2c4458772941f 0x7b4508c00b00da)) (q (w 0xf3c3984a1383d6 0x11c42d28542942b 0x19fc33e8060942f 0x286e44e87de9433) (w 0x14c3a388890ec9 0x11cc3284a1d8016 0x1d1c0054a1f8bda 0x288634886028e8f))) (q (q (w 0x14c511c74d0ecd 0x182513c773144b 0x1934329827f0922 0xbb4177801e9453) (w 0x15ae2b580609457 0xbfa516c5e70e05 0xc7a517c7570faa 0x1d6c4274a3183d2)) (q (w 0x28ce0968544909f 0x216a51ac0b30601 0x1b0439d4a3790ee 0x28e624887208d83) (w 0x20251dc5eb003d 0x22744304a3d8556 0x18da520c88d147f 0x194a521c5d90cbe)))) (q (q (q (w 0x195c31c4a458d66 0x9343294a478bb2 0x1b4426380809493 0x28f62638a3c9497) (w 0x293640e88891005 0xc82527c285046d 0x145428540ed81da 0x1d2c2ed800a94a3)) (q (w 0x123c51c474d8e9a 0x294e2eb85f89473 0x1f4c52ac89d10a9 0xb4c1ce82fc94af) (w 0x1f1e43487c694b3 0x1c1a52dc3bd0e45 0xd341994a5d8c42 0xef42074a5f85be))) (q (q (w 0x2036442880c94c3 0xd7c3844a638eea 0x299e44388a094cb 0x22d23aec75d1031) (w 0x1c2a40cc35f0602 0x8c1804a6986a6 0x1d843f64a6b804a 0x1c22536c3750fdb)) (q (w 0x22143d94a6f86a6 0x29c62eb85fa8f67 0x1c6a539c4390c01 0x16842884a758aa2) (w 0x29e644e889a94ef 0x1c2253dc84f0fb1 0xefc0304a7d86d2 0x1f763af87dc94ff))))) (q (q (q (q (w 0x22fa540c55f0a89 0xb2c20748bf889a 0x2a162d185109507 0x144c543c5970a15) (w 0xb7c1a383309513 0x2a362bf850a9517 0x215a543c519150d 0x2a3e42586030eae)) (q (w 0x86a548ca1b0fa5 0x2a4e3ef87610f6a 0x1c2a54ac34d0e15 0x2a661a98a978a2a) (w 0x1c3254dc5150a19 0x14643834a9d8a2a 0x2a86448888e953f 0x2a5a551c5790e41))) (q (q (w 0x226c3974aa586be 0x189453e4aa78ec2 0x2aae21884f89553 0x167c556c4710a95) (w 0x1eee3ad87ba955f 0x2ac616f834d0661 0x1032559c2e70661 0x226c3994ab58596)) (q (w 0x294a55bc7d30ec2 0x222c3ca4ab98cd2 0x1b408d87730f2b 0x2af6170838e9577) (w 0x2afe39984b50e61 0x1cc23c9c8890f25 0x211c3c74a6794ce 0x2b0634180608f1f)))) (q (q (q (w 0x204c425c8911095 0x8c40c870a9587 0x16442854819804a 0x2b1e44887d4958b) (w 0x1cba564c35f0e15 0x145454a4acb8952 0x2b361538080952b 0x1e22567c339152d)) (q (w 0x3ec1828ad1958e 0x2b4e01280230042 0x1cbc56aca791079 0x2b66367873a95af) (w 0x212c3db4adb8b52 0x2b7e0ff861895bb 0x180a559c3db1565 0x1812570c5d70d32))) (q (q (w 0x175c3004ae38bae 0x282c3eb4ae58d32 0x2ba63408ac095cf 0x2bae013802514e1) (w 0x1c6a39ac5870e69 0x29e44244aed95ce 0x1ee644387b895df 0x1efa578c6ab0e5d)) (q (w 0x1364228475f8ebe 0x2bce33487168f7f 0x22fa57ac41b0889 0x10d40138021102e) (w 0x1f6440c48bf8a1a 0x22e416888bf0eb6 0x1d6e56488b514d2 0x1d6a2dac5b508a1)))))) (q (q (q (q (q (w 0x1c2a3adc51501a2 0x2b0c22848198672 0x1d6e567875a917f 0xdda561c7010c99) (w 0x1d543bd4acf873a 0xb2c202475580da 0xeac187477b86b6 0x843df4af785c2)) (q (w 0xafc20247bf804e 0x2a0e1ad8a8295f3 0x2b2a57dc35b1569 0x1d6c46a4acb894e) (w 0x2bf633487188eb7 0xf643bb88690ff9 0x295442443d980da 0x2bfe44e88488ffb))) (q (q (w 0x2232580c8910f6d 0x2c1638b8b0394f2 0x185a583c3650e15 0x21dc40b4b098d7a) (w 0x2c2e162822e902f 0x2b060a9849d1581 0x1722586c68f0e5d 0x145c2864b0f8b2a)) (q (w 0x2c0658087d49623 0x1cfa589c3bd0621 0x1b0c3a14b1587ce 0x14bc37f474387d2) (w 0x1d84430887b0c6e 0x15ae2b6856a90c3 0x15b61a0804101f5 0x1c8439183bf0ad5)))) (q (q (q (w 0x1841e08724962f 0x2c5c34186810ad6 0x1a0e2218b088ad7 0x1cec39f83eb1479) (w 0x65c2bb85cc9613 0x2c6e1a7832e9633 0x8b253fc3c114fd 0x2b40744b1d83fe)) (q (w 0x1d8444d8a14815b 0x2ba258fc71b111a 0x2c8639287230af6 0x2c8453f86811545) (w 0x2076444881c9547 0x1abc3bc883b10d5 0x28344264b2180da 0x1c5a591c5f7141b))) (q (q (w 0x1d243a34b258cbe 0x1d263b280528e8f 0x1cf23b2c57f0a89 0x14544a24b2787ce) (w 0x2cae05c82fe9653 0x1d2a513ca2700d9 0x195c2fb474b9116 0x299c3f14b2d8bb2)) (q (w 0x197c38c4a67863e 0x2cc60f48604965f 0x17da599c65f0e39 0x1a8c3014b35885a) (w 0x102c1d88928966f 0x1b8a59cc3c9079e 0x136436c4b3b89b2 0x282e505884c967b))))) (q (q (q (q (w 0xc82108c2110db5 0x282c5974b3f85b2 0x1d6442685f89683 0x18025a2c8931687) (w 0x21242fc4b478d46 0x2d2e44d87611693 0x152a5a6c5f10e05 0x17642fc4b4f88ee)) (q (w 0x1a4c5a5872e96a3 0x2d561a9892496a7 0x2d4e2ec865716a5 0x16da5abc5670a85) (w 0x1a4c3974b598a9a 0x2a46548832096b7 0x1bca5aec68f0c01 0x24404786b50cee))) (q (q (w 0x6e60dc870296bf 0x1c6a5b0c35f1241 0x17a451d4b63872e 0x17c251dc8e31156) (w 0x1bfa5b2c0190036 0x93a43dc76110f6 0x15c39e8653070a 0x180a5b3c70100e2)) (q (w 0x42a5b4c5d703d6 0x179c3254b6b81c2 0x2dbe443885896db 0x221c3f14b719142) (w 0x16da5bac8a116e7 0x7a43014b7789b2 0x298e531806c96f3 0x1cba5bdc6550bed)))) (q (q (q (w 0x2df642c87591142 0x24404786210de9 0x24404786f496ff 0x24e45bf89449703) (w 0x2c1e28e8b0696ff 0x180a323c6470729 0x7240f482fd14ae 0x189c1a9891d124a)) (q (w 0x248416989450672 0xef42ef86f71252 0x24e41cb871f0762 0x1ce435d840d0816) (w 0x244047808d0d1e 0x165c2be8b5f127a 0x295e2d0805500b2 0xc7c2fc8aff0fbd))) (q (q (w 0x247449081e90392 0xce44a2862706be 0x24a45bf82d90bb2 0xf9c1f0840f124a) (w 0x1cf432a871f0792 0x23452b8b810de6 0x2d7c49e8091011e 0x168402a85970afa)) (q (w 0x72452947df80b2 0x295e21384fe927b 0xc5257fc0e11621 0x2cc52b4b5f818a) (w 0x2054180845114af 0x21043ab87590faa 0x745b34b7f907e 0x1ce4219841d145a))))))) (q (q (q (q (q (q (w 0x1c8c20584ff0d12 0xbf418083970166 0x23402c80571156 0x2940674739811e) (w 0x109c21a84ff0a1a 0x1d5c4098451089e 0xb4402087390faa 0x249449089190392)) (q (w 0x13641a98ac906d6 0x24d402a88ab125a 0x1c2c19c89410b2e 0x10d45ae47398a2a) (w 0x24b6173838c8fab 0x1ce4107862b0e0d 0x10cc27f47398a2a 0x22ac074801b014a))) (q (q (w 0x2d7603788e300b2 0x111427f801b019d 0x18945ae850d15ea 0x24741b6836306ae) (w 0x145438587070e72 0x1cc47180551156 0x29262f78a488e73 0x2d9e34885df0c01)) (q (w 0x16842be87391289 0x1f7c02a80590b2e 0x159c2b885ac8e73 0x1c323efc07300de) (w 0x2a8441f4b8186a6 0x2e162dd871b1707 0x1c5c5c3cb030e5d 0x2e2e581871a9713)))) (q (q (q (w 0x4325c6ca991289 0x22744374b8f8196 0x1b645c9c89b1723 0x22643ee82fc972b) (w 0xe5c48e871b0392 0x1ccc1e4840b06d2 0xb4419c808f011a 0x3fc05280e8972f)) (q (w 0x2d725ccc06f11c6 0x2cc25aec51506d6 0x247449c8b318bae 0x19a44a086270c42) (w 0x1d6444688590e2e 0x1d6644d88a10ec2 0x10d43ac8b9716c1 0x14543838b5d0a1a))) (q (q (w 0x15fc2a68945124a 0x1ce43ef8949129a 0x2a5c4a24739971a 0x223c38b47398e72) (w 0x223438b47578eae 0x1c6a3acc8550ec2 0x2bb417e4761873a 0x216652086388fbf)) (q (w 0x226e00d812d169d 0x2112520c6590e2d 0x2dd41904845908e 0x2bb61e782d90e66) (w 0x1c0a56acad50b75 0x1e8c0c54b5d85be 0x2d86036877710d2 0x216e43b885b0c01))))) (q (q (q (q (w 0x29823bac77500d9 0x2986047808d06be 0x1c0a5cbc65716a1 0x28ac1274b9b85ca) (w 0x21d643b8874973b 0x2e7e3498b9516b5 0x2e860f480410435 0x15f25d1c1f90c31)) (q (w 0x23402a80590ba2 0x2e9659487390122 0x2ce6047808d1671 0xc845d3c0d114a1) (w 0x1ccc45088870fc6 0xd4c49282d11672 0x2984490870b0672 0x1032530c9310b06))) (q (q (w 0x2341e48b3916aa 0x298449a4b39811e 0x2ca45d287390ae2 0x2d561fe872294c3) (w 0x15c02c86c50d12 0x2eae1b4862a9753 0x1c2c5d487070e16 0x2d525d4c73b0e7e)) (q (w 0x1c1c39d8ba90dca 0x29844a6873f0e16 0x29865d28b290e72 0x25125aac4350a11) (w 0x2bc0974a6194c2 0x2ea63248394974b 0x2eb62a586490725 0x2d3a5d7c6690db1)))) (q (q (q (w 0x2e725a7c01b0156 0x192c3268473036e 0x20043f341b78e06 0x2ec60628310973b) (w 0x20525d9c13b0b75 0x113c4498815910e 0x19a43ac8ae4976b 0x1c0c324854a8eb3)) (q (w 0xf3c494889b072a 0x191439d4bb78792 0x19163818b4f0a96 0x19125a7cac91289) (w 0x2eda322c50b0156 0x6da5dbc07300b2 0xe5c347889b175a 0x1c6c39889290caa))) (q (q (w 0x223c45387610e2e 0x1f843f388911002 0x19144a68bb70642 0x2464074833d0156) (w 0x22ac471807300b2 0x344038806f00ae 0x249449082d10a16 0x28ec2118444836f)) (q (w 0x1cc0db80db0e06 0x142c5a7850911c6 0x29844a48b8d0e72 0x2e6420240738a9a) (w 0x152c27f8381070e 0x238c51584210836 0x1424047808d1156 0x6de53087390a16)))))) (q (q (q (q (q (w 0xfec19083390809 0x1c4037872b079e 0x2494168808f011a 0x1d8444988870fc6) (w 0x2064190406f9252 0x1cfa211c2d100e3 0x1bc4a684230792 0x1d8444988870fc6)) (q (w 0x1cc0db8929078e 0x142c0688b4f1242 0x1ce402b80550a9a 0x2e344928949128a) (w 0x216c45140579652 0x29842b3805680df 0x1ce443878a80af 0x1c5a0dbc8871099))) (q (q (w 0xb9c3814423968a 0x1b643ab88708c8b 0x1e2e16982fc8eaf 0x14023f1c3e10e89) (w 0x17da3f3c02b005e 0x11da3fec6010ffa 0x29ec17e484d883a 0x1dc6444877090b7)) (q (w 0x2792455c14b0a91 0x1442471c5d70bb2 0x2434040492982f6 0x72442d893c9293) (w 0x28ae28a870690b7 0x1c9251dc5ab0e7d 0x145427e4a618762 0xb4c16889949653)))) (q (q (q (w 0x2e3656882fe969f 0x2a5a5ccc62714f9 0xbc27f43fd87fa 0xfa439e4bad8056) (w 0x1b025dcc6c3176f 0xfcc39e4bbb8b52 0xf45664bbd8d86 0x2efe22385b6959b)) (q (w 0x1b6243ec87d0dfd 0x2f0626c86910cb2 0x15d62ba857700c1 0x2f0e2bd857900c1) (w 0x1c6a5cacb951429 0x224c420855b1766 0x5ec0bf8a509767 0x52c51c8060978b))) (q (q (w 0x2f1e2a2854304fe 0x1a225e4c5670e4a 0xcda5e5c05d00b6 0xf3c1bb4bcd840a) (w 0x7fc1974bcf85b2 0x1a1402f868697a3 0xe340a58a288d0b 0x2a844384687872a)) (q (w 0x2f5636d8bd38e32 0x10925ebc5d70c05 0x2e4442a4bd988de 0x5b40a3819a90ab) (w 0x2f6e2d087449723 0x1cba5eec24d0719 0x1b143a24bdf8d46 0x2f8e137838c97c3))))) (q (q (q (q (w 0x1c5a5f2cb030e31 0x6b40ed4be78aa2 0x2fae1d8872297d3 0xbfa402c88b1009) (w 0x22144034bed8166 0x14c2178769100f 0x2b0e561838c97df 0x288e0298a230f99)) (q (w 0x15445204bf1856a 0x1d2e3a5800a97e7 0x1c2a5e9cbd30db1 0x125c37a4bf58a32) (w 0x196438c4bf78dde 0x22444478afc97f3 0x14c41d876c911f 0x2fee3348b3a8edb))) (q (q (w 0xbfa5fec14105fd 0x1cca5ffc0b9074a 0x300e1eb8c018b12 0xe941d1855900a5) (w 0x1c6a602c7190e2e 0x30262ad8c07874a 0x302e20281830b81 0x1b2606c5970e7d)) (q (w 0x286439147718ee2 0x19e433d8060981f 0x1c8c56087249823 0x304e05a80f49583) (w 0x3014333866500a5 0x1b43b9888b0ece 0x1022332cc090d4e 0x22444314667828e)))) (q (q (q (w 0x1dce44387d68ecf 0x219a3ebc57f0b95 0x1b1c325486390ee 0x1b62433c4710bce) (w 0x12f437b4c05888e 0x12ec37a4c158dde 0x6542074c178992 0xec4560840e9833)) (q (w 0x306e2ca85d09583 0x2f4260ec4430c3d 0x12344264c1f85ce 0x2e460468b90909b) (w 0x75a0ecc02d03b1 0xb40ed41d7805a 0x10ce017843283b7 0x832105c03d0415))) (q (q (w 0xb40ee420d807a 0x82601e820883bb 0x28f2074c03b01d1 0x2340cd4a3d807e) (w 0x293e12c8a4e8337 0xb32022c0390089 0xac067408f811e 0xb3604884e6819f)) (q (w 0x13a2272c09109c9 0xe402344e78122 0x111601f8444808f 0x2bd2056c03b0159) (w 0xd7c57b44e9807e 0x2fa61378be895eb 0x10a26ec08909b9 0x22426d40438042)))))))) (q (q (q (q (q (q (q (w 0x10be013842e89b7 0x10ea21ec0370879 0xd40f9443b806e 0x7be01a81ee83e7) (w 0x3620f8c03503e1 0x940e640d98066 0xad604382b4839b 0x2ea05ec0230179)) (q (w 0x2140c540bb8046 0xae604382b88317 0xada522c5e71489 0xcc06b42b7810e) (w 0x292e01f8a4a81af 0x2c225e6c2e91799 0xd45094b09807e 0x1ff62eb87fc9427))) (q (q (w 0x2a211c6690845 0x1d44005474f8e9e 0x2e3a9800a8ea3 0x14a3a9c76b00a5) (w 0x1dbc02947698ed2 0x1dae3bb806c80a7 0x28a036c77900d9 0x1e6c0a240a38efa)) (q (w 0x5163ce81448edf 0x6a23bbc7a50351 0x1ea40d447798f56 0x6a63d381a88efb) (w 0x13ba25bc825096d 0x20c4277479b905a 0x1e9641584ee8f3b 0x1bfa277c82f09dd)))) (q (q (q (w 0x21fc37f47a79102 0x1bfe44186fe8f53 0x1dba25bc877096d 0x20043c8476f908e) (w 0x1eae40087f28f23 0x1de20a2c8010289 0x227441947799002 0x1dde44e87768fe7)) (q (w 0x20d23f7c8910fdd 0x22440d448019122 0x2096448887c8353 0x1ea23bec8870ef9) (w 0x22243d747a9910e 0x1f0644487c08f5f 0x1dfa3d2c8890f49 0x222c3e1477f9116))) (q (q (w 0x207e445881e8f87 0x1e023b1c8850ec5 0x22143c24781910a 0x1eb644287ac8f0b) (w 0x1e6a3a7c8850e9d 0x21a43a8479b910a 0x1d4e43487528ea3 0x20823b5c8690ed5)) (q (w 0x20ec03648219076 0x2e3ff800a80db 0x7a029c7ff00a5 0x1e400f403b8076) (w 0xe601c801e80f3 0x7a01ec03d003d 0x1d400f403f807e 0x1de03b801e80eb))))) (q (q (q (q (w 0x7a3ffc8eb003d 0x239c00f482b9202 0x20be477801e905b 0x7a418c8f9003d) (w 0x245400f4833920a 0x20ee486801e906b 0x7a423c8fd003d 0x23cc00f48699222)) (q (w 0x7e484801e90ef 0x202009c0130101 0x5c0404015802a 0x20c0188042802f) (w 0x11601480448087 0x2fa2023c029008d 0xa401c402d805a 0xe645987fe8053))) (q (q (w 0x20b2040c8cb1055 0x22dc41747ff915e 0x20b646088309057 0x20d2417c8cf1065) (w 0x235c41d483191be 0x20d646488469067 0x21da41dc8db10d1 0x234c00f48479176)) (q (w 0x21a60e38a52803f 0x21de32582730ca5 0x75a43ec4730849 0x21fe189831104f6) (w 0x1a32440c1c914b1 0x187a441c64b10ee 0x1c62442c03f007a 0x19a4440888795ce)))) (q (q (q (w 0x10c44414889873a 0x394198488b883a 0x13fc0ab84f89123 0x22742be84f8913b) (w 0x26d4444898e915f 0x11c08648c192f2 0x22e0458046919f 0xc4418b82e303ad)) (q (w 0x239e2f4861691b7 0x1c0a475c5ed0e05 0x1432477c5ef05c6 0x1ec0be86d50c1a) (w 0x269a479c4c90b5a 0x23e64be89ed1662 0x23f626c8041089d 0x25944f1897d1392))) (q (q (w 0x24161e787329203 0x2426334865f13dd 0x20bc486c5d90bed 0x245632f85f69223) (w 0x24344fa4b3191c6 0x30860bc812e97d3 0x267a611c6910c6d 0x309648289a116b6)) (q (w 0x2fa65f4865f13e9 0x143259bc5df166d 0x1092613c03f0076 0x93a614c4c50982) (w 0x192a615c65310ee 0x30443264c2d9822 0x80c30f4c2f849a 0x30ce0b9819a9863)))))) (q (q (q (q (q (w 0x30d64f1855113ad 0xc4261bc65f133d 0x289a61cc0cd0776 0x1a1a61dc4d709a2) (w 0x16ac00b4687849a 0x15444e94c3d8b52 0x106c2864c3f93be 0x8fc3274c4189fe)) (q (w 0x310e16c831e847f 0x283a622c5dd1421 0x176c6224c478f2a 0x62c3a987a2988b) (w 0x2414412889e8f47 0x312e174820a9893 0x1c8439283c11431 0x311e6238118989b))) (q (q (w 0xc7a627c36b0e15 0x29fc3914c51973a 0x31342bd85791432 0x22404285be98a7) (w 0x22ec4928c5298ab 0x253462989f498af 0x315c4cf48df91be 0x13642274c57879e)) (q (w 0x316e3c0876898b3 0x2872627c523189d 0x314c4c54c5d822e 0x2634310898898bf) (w 0x31863978b5b0d46 0x318e29183590e15 0xd4c4e686210e11 0x2d6c4cc86a313a2)))) (q (q (q (w 0xada632c9050e5e 0x319e1438a239446 0x87a3a8c7510f05 0x27c2633c21b18ce) (w 0x31a646b894518a6 0x289a635c7010661 0x1b82636c3d307a2 0x12e42724c6f8562)) (q (w 0x24e462989e498e3 0xd4c61248cb9196 0x31ce1e783209273 0x310a388c36b0e21) (w 0xf3c19d81e916ea 0x31d64d28b75920a 0x29be4828a6f12fd 0x31de34c8ad716ed))) (q (q (w 0x270263cc81d0e91 0x284263dc9ef09b2 0x31f627684eb022a 0xbf263fc1e9166d) (w 0xcc2640c399038a 0x134c2db4c8381c2 0x321e28b84f8990b 0x1794644c4eb1049)) (q (w 0x3236070850a9917 0x295c1804c8f8a2e 0x295e4258ac70bf6 0x313c4d38ba112c9) (w 0x176452b87b706a6 0x724169870b0672 0x2cc5ac8b289743 0x17e442987dd0602))))) (q (q (q (q (w 0x18844fd865709b2 0x295c41f8ba113da 0x1c1c38583390bb2 0x27240e482d30a2a) (w 0x28044be89ff11be 0x313c4804b599326 0xd4c47c8a5d13f6 0x295c40988570e16)) (q (w 0x1c2c2848339086a 0x7242ec89ff0a2a 0x15fc46f82d312fa 0x237e500899316b2) (w 0x1d22480c1c914ad 0x66c20547a58f4a 0x268c12a807b07c6 0x6a40ec81e10502))) (q (q (w 0x1d3c164819d046a 0x1ca43b4857b1786 0x2514485894313ee 0x145c1cb839b11ae) (w 0xdbc52b878b0a2a 0x1954563863105a6 0x9c2fc86630cc2 0x7242ec884b0bf6)) (q (w 0x251455189f68e53 0xce454b8b5991ae 0xc0404c87289743 0x20942fd84171742) (w 0x1764169884b158e 0x1bca394c1c916a6 0x24e45748c918592 0x14240be85ad0976)))) (q (q (q (w 0x2f0c219841b1882 0x1c2c2bd857900ae 0x14545948bad09fe 0xb4c18080b316b2) (w 0x2e865d0872f0d1e 0x44c49b88ff144d 0x24e4632853714ba 0x145427c870b0a9a)) (q (w 0x18cc013842716b2 0x17e42fd86610cc6 0x1f643e9884f0fe6 0x7242ec86311742) (w 0x1a9c39983d107a6 0x1ca444f872f0d46 0x1b62319c1c916a6 0x195c330c4d90d26))) (q (q (w 0x273452e89bb13a2 0x295c42b8871168e 0x142438584350672 0x274c2ec81c90a2a) (w 0xb4c319857f0b06 0x27ac1a98c748c67 0x27f428a8a5d0e16 0x1ca60e48b5313f2)) (q (w 0x237c31989d50b06 0x31cc1a989688c67 0x180421a850d01a2 0x1cbc4508b7316de) (w 0x14542ec82d30d46 0x13645cf49398672 0x25b44bb8b598cae 0x1c2c49c897314ba))))))) (q (q (q (q (q (q (w 0x25bc2c189790a2a 0x25d2319c8df0c66 0x25ec48e88b318a6 0xd4c62b49398c66) (w 0x295c5cfc89f0e66 0xb4c28a870b0672 0x2e8663485d70392 0x2e844fe8a991349)) (q (w 0xca41044b7596ea 0x23cc2d6861f00fe 0x106c620850902fa 0x13fc2bc8433003a) (w 0xc042ea80b31652 0xce428a8ac714ae 0x23ce209843c8653 0x1dd42278451101a))) (q (q (w 0xca45cf4ba18082 0x14545158a5d0e16 0x31a446581c905a6 0x1dcc51a8b288653) (w 0x2dfc2db88a10a9a 0x269426c8041120a 0x271c4fc833912c6 0x29743858c4f06a6)) (q (w 0xca44fe89eb0a2a 0xca60e482d316ea 0x24c44ea8c53139d 0x24e41948583118a) (w 0x2d1a194c8df0c66 0x26244c1854d177e 0x2634213862109f2 0x14542ec8b530bf6)))) (q (q (q (w 0x13644c646339456 0x116c35384b71306 0x26243ba843514ba 0x7a40f2874f0a1a) (w 0x322c06880d501a6 0xb641e783211886 0x313c1a9895112fe 0x2dbc42286330382)) (q (w 0x228c45281b716e6 0x318419c88a1113e 0x22d428a870b1456 0x12de2c1891f11da) (w 0x263a319c4ed0e9d 0x261462f8967096e 0xca445b89211322 0x15fc5d3432991be))) (q (q (w 0x266c48283cf0642 0x295c3f0889f06a6 0x25c40e489e30bb2 0x12de19c851505a6) (w 0x1c2c25b8c5313b5 0x277c49a88c90a2a 0xca619489e1130e 0x1e2c1cd839918cd)) (q (w 0x1e321ccc7730f72 0xb4c64044b7902e 0x23163d588a68f1b 0x185a464c6931429) (w 0x2ce455b48cb8d66 0x126c19c806105fe 0x13e438580b302aa 0xe5c3f385151652))))) (q (q (q (q (w 0x107445548df84fe 0x140424d843300c2 0x22ae13f85670fce 0x1524498c0a71841) (w 0x22ac0aa80611472 0x1c8413f87e71792 0x2132455c5670e4a 0x280c3b249398982)) (q (w 0x22ac02c8b2911be 0x159c392872104fe 0x1c823b2c2d306de 0x2aea46fc725178e) (w 0x25344554a038522 0xc023b2c36f0eca 0x2dcc42285bf01da 0x228445284d90ee6))) (q (q (w 0x24141e789f9138e 0xd4c4f589a50c42 0x1c2c5ba89630672 0x14545158729189e) (w 0x3b64bd81c905a6 0xd044d28c6312c5 0x31cc4d247298676 0xb4c4508b7306a6)) (q (w 0x188435089f8929b 0x2d43a589eb141e 0xc042ed85dd0bae 0xc843f08ac714ae) (w 0x258c4d283cf142a 0xb4c0e48c4f06a6 0x1ca446c8947121e 0x1c2c068894d0e16)))) (q (q (q (w 0x161c28a8a2b14a2 0x1ca4076857f0b12 0xca43b2897b1402 0x1524498850081db) (w 0xf0453f8a390936 0xdbc48e872991be 0x159c39287210fce 0x243e0e485fc8ecb)) (q (w 0x15fc4fb81c916a5 0x251463488df0ad6 0x1d962b387e70eca 0x135e33584d70db1) (w 0x187a3b2c76513fd 0x10422847e78882 0xde404b811a9263 0x25363ca87c30472))) (q (q (w 0x28d617f813706ed 0x28e600b80130079 0x27f255bc1730815 0x3b619480ed0eca) (w 0x1d962f782430c99 0x1b6c36c82b11875 0x2ce608785449577 0x257a5bacc4f12b9)) (q (w 0x2b2c2db4b7f989e 0xa2c14a8216973f 0x2f1e0f98216974f 0x87a5e4c5d913e1) (w 0x2d2261dc083010e 0x3445464b4990f6 0x227c1908733151b 0x6c41274c578fc2)))))) (q (q (q (q (q (w 0x15b62da856c98bf 0x276a06cc09b01b1 0x22aa2dac9dd0d26 0xdbc07689e1126a) (w 0x17740f940ed8652 0x1d362ee874c926b 0x31964c586931319 0x159c39087290e49)) (q (w 0x3b445b89211322 0x2e7a076c36f0652 0x4cc0c543298b0e 0x1dc413b879f078e) (w 0x60c2548409081a 0x12a62dd872f0b6e 0x224c394c7731101 0x323245bc7610f3f))) (q (q (w 0x29b43e949218a3a 0x1fc2536c78d04be 0xe7414883750e52 0x62c2df4b9f85a6) (w 0x15fc647418b9596 0x1e840c58a0e98cf 0x13ba0c5c8a11082 0x28923d0c0070012)) (q (w 0x319c0c58c758cea 0xe7438c87610ab2 0x268c1e983d11812 0x1e6408d4c81879e) (w 0x1e3417f8753012e 0x7245e34c8b85a6 0x1a7c08d82b7000e 0x1f34507879915e2)))) (q (q (q (w 0x1ec651287530f62 0x258446a890b1901 0x8e4332872e978f 0xde450787c90b0e) (w 0x322c0df8a250eda 0xb4c1ce878b0f1a 0x156460483d107a6 0x320645087f10ec2)) (q (w 0x289412f8b3906f1 0x15fc2c38a0f1673 0xf441e982d3073a 0x8c43d883789927) (w 0x2bc44f485e70c9a 0x14941698a25141e 0x19541e883cf07a6 0x2284397868f0fe2))) (q (q (w 0x1cbc33289f10cea 0x30241e883d31926 0x1c643b085590a9a 0x1eec45087f1073a) (w 0x242c2928c810fb2 0x1f6c3c780f68f63 0x843ad8a6b1903 0xb4c5e387b10046)) (q (w 0x2f1e28b89608f63 0x1ec64a187290f61 0x25c3d4863506f1 0x1e0c4a680bb0132) (w 0x1ec24a6c76b141e 0x2cc59447b18f3e 0x325616982ff1927 0x224c3b0854d073a))))) (q (q (q (q (w 0x326662788ac992f 0x15fc2c38a0f1672 0xf441e982d3073a 0x1c646048c749673) (w 0x31d63b08559073a 0xf4c59c818b1932 0x1c6460487f107a2 0x1d842ac854d073a)) (q (w 0x313c472418b9126 0x304a0c5c18b1673 0x97c1bc811b01b2 0x2b4c3cc8787144a) (w 0x161c2d9876b141e 0xf441e783d305a6 0xf4c63a8a0e81b3 0x24d42fd478787a2))) (q (q (w 0x145427c8427042e 0x1ebc3e882b70392 0xf3c33a87490eda 0x11ac27247af87a2) (w 0x2bc434f87ae926b 0x15642a68c090f0e 0x1cbc1ce87190ec2 0x843ad80f68f0f)) (q (w 0x3643c340218046 0xe7438c8c090a4a 0x8601087610ab2 0xcc0188c9301ed) (w 0x1eec3c7818b0042 0x325c3ec87db109e 0x224c45087610a9a 0x1e8c2df40218fe2)))) (q (q (q (w 0x161c1948acb0ab2 0x86394802081b3 0xf3c0108a991245 0x106c01e40218f62) (w 0xcd417482eb09f2 0x62e07083311622 0xd044b088d70672 0x1ebe26685be8f0f)) (q (w 0xd043c3cbc70f0d 0x268c1e487610a9a 0x15343c347b1879e 0x225c53c88450952) (w 0xf2438987b1111a 0x242c19c83d107a6 0xd044b08c671286 0xdbc01083cf1346))) (q (q (w 0x1a8c4f4478781da 0x1e0c00380ba8f63 0x283a4a6c76b129a 0x1c6206cca2501b2) (w 0x313c4a94b119416 0x1e1c1e783411532 0x62a010c0ed0042 0x1564642418b8a2e)) (q (w 0x2f1e0e583028f0f 0x304e44b88450b75 0x31d64b48a9912f1 0x2ea010c3cf0042) (w 0xb4c5364c5b98b6 0x1fbc645837694db 0x1cc4450889f0ee6 0x29b45128a0f173e))))))))) (q (q (q (q (q (q (q (q (w 0xe743b087190ab2 0x2e7e2c3858905a6 0xdd439880b51405 0x1fb453c82ff06ee) (w 0x2e7c449888d0ee6 0x161c2c482d3073a 0x1dcc3f68a34990b 0x28d66048893111a)) (q (w 0x22b264bc90b173d 0x1372569cad3191e 0x32662df80f90082 0x326264bc8d5192d) (w 0x57c05d82390cb2 0x1f24034806b02c6 0x322e64588290f02 0x1da43b681bf012e))) (q (q (w 0xbfc1bb8375144a 0x1fbc4228a6b0f16 0x227c45280730ee6 0x250c64b87331142) (w 0x1d8438c855914da 0x325e29282d3073a 0x1e6c00289431909 0x2ec11c86350f52)) (q (w 0x1e5c3cc87810f8e 0x25c14885890236 0xdd43988733037e 0x1e2c3c682ff06ee) (w 0x1dcc3f68a7914d6 0xe7464b8893111a 0x28d2002c52505a6 0x1fc2148c2d3073a)))) (q (q (q (w 0x23941bb80f900e6 0xc43cc8c8f0236 0x2e7c3a980030066 0x29b42ac829105a6) (w 0x16242bf839d0e32 0x3e231ac7610b66 0x245c05980d1171a 0x20c6478b2914a2)) (q (w 0xb4c1ce8ad30c6a 0x1d842d9857f0a9a 0x1f843f783768c6b 0x23c43cc83210236) (w 0x2e7c3a980030066 0x1d842ac829105a6 0x16241ce871914da 0x29ac54888b88f37))) (q (q (w 0x2cc517475b8eb6 0x248c28a8b2918ae 0xe7431a875b0f36 0x18d63b0854d05a6) (w 0x28943b4876d1915 0xdd40df809718aa 0x29ac3c582ff06ee 0x1cc3b987ef108a)) (q (w 0x1ccc450889f114a 0x1c642ac8a6d0c6a 0xa44169839d0ec2 0x149414880050f3e) (w 0x268c6338960800b 0x20ca31aca97037f 0x25c05d475b802a 0x1da43c081c90606))))) (q (q (q (q (w 0x97c54b88d51286 0x1d8460487190ab2 0xdd455082d3073a 0x227c3b987ef06ee) (w 0xd0431a87331142 0xe7400283390676 0x205c225400585a6 0x10d417f896d0fb2)) (q (w 0x13e428480b3084e 0x16c44bc85151652 0xb4c1ce87610a9a 0x25c501479b8afe) (w 0xbfc1bb83750e62 0x22343b987ed14f2 0x16242c3879b1126 0x23a448d82d3073a))) (q (q (w 0x1a411c479b8522 0x1f243cc811b165e 0x25c2ac876d0ea6 0xddc1ba825b0342) (w 0x1fbc3c582ff0ec2 0x228444f87731542 0xe74148879b0e66 0x1e6e458891b05a6)) (q (w 0xce43e3ca9712f1 0x280e00a803892db 0x84002896d0f35 0x87a002c52501da) (w 0x7143c682651602 0x15743a988368043 0x2ffc56880fa838b 0x840e2813d0282)))) (q (q (q (w 0xe743b087190912 0x26f4020879f05a6 0x231c4ef8c4f12b6 0x313c4ad40219266) (w 0x86010834113be 0x1e6e17f87730fe1 0x71409c814106ee 0x1d8438c848914da)) (q (w 0x25c24b6c2d3073a 0x149407680050042 0x862a68c94800b 0x109c4e480410ad9) (w 0x153427e84f90166 0x1e3c62789650a2a 0x843ec87db102e 0x25f44ff839d0ec2))) (q (q (w 0x25f44f180ed0f3e 0x26c08d4021800a 0x318c4b2409b82c6 0xcec1a089a713fe) (w 0x144be802102c7 0x862a888b6800b 0x160c3b08b030e65 0x844e9456d8aa2)) (q (w 0x154454c89988043 0x22043ee88990ec2 0x1cca010c3cf0042 0x1f7453c8899173e) (w 0x23ec49788810fa6 0x84148856d1186 0x277a010c00501da 0xa461e7899b1532)))))) (q (q (q (q (q (w 0xddc39985290ec1 0x1f743f68a791132 0x272c14888810fa6 0xb4c076839d0042) (w 0xf3c63a4021800a 0x844b8896f0ada 0x2562010c00501da 0x2114254429198c6)) (q (w 0x1d84446889714f2 0x1c4c61f890b1286 0xf441e983c906de 0xd0407680050c6a) (w 0x23ee01083390676 0x12a24dec2911331 0xf24389836f18aa 0x223453c83d107a6))) (q (q (w 0x15443b08897108a 0x18d447d8b39137a 0xcec19c800501da 0x256a254c0210682) (w 0x18d64cd89df18c6 0x841a0833b0952 0x266414889d28953 0xd0425486350ada)) (q (w 0x8400280ed0676 0x8601083390f8e 0x58c4be8c35116d 0x3b4002802112fa) (w 0x283c3398a24800b 0x1bb434189348043 0x26342f386210c96 0x1aa435089891316)))) (q (q (q (w 0x22d4010868f0d5a 0x162432a891f11da 0x315a010c9870b0e 0x248428e897f05b2) (w 0xe7c1d0802082c7 0x1ea2010c71b0e2e 0x45c1b984af188a 0x22343f985350a66)) (q (w 0x19d438c42919126 0x289a31ac39f0953 0x16dc194839f090a 0xf441e9871b0e2e) (w 0x144c747c78e66 0x2a8440c8162916f 0x241450a857f0042 0x318c291897f079e))) (q (q (w 0x1454534897e82c7 0x860108a1511f7 0x283c3108af11311 0x19cc5798a25131a) (w 0x1ccc53783d307a2 0x1c5c1cf83a10042 0x247c47688b50e36 0x248616c8c728043)) (q (w 0x34419c835312fe 0x15fc28a8a510e16 0x21a633a8868926b 0x2ddc4358a250d5e) (w 0x283c036818909a6 0xca42dd85b71306 0x29bc1e983d118c2 0x211449a87330e5e))))) (q (q (q (q (w 0x224c44b81b716e6 0x259c0b189510042 0x247c47688b5130e 0x3d425b844a8043) (w 0x3fc21389511306 0x34405984350672 0x2ca4284870b09f2 0x16cc2d8851514a2)) (q (w 0x23ea07ac54d0afe 0x8407a8163920a 0x3b44c988b7130e 0x313c4a84021800a) (w 0x2974579898c81eb 0xf3c62181e91312 0x1c2c19c835312fe 0x283a194caa10a2a))) (q (q (w 0x31ba225c3d307a2 0x97c1ba44b78d42 0x18da12fc39f0e32 0x8e42f286a708b2) (w 0xdec3a38a0f0e2a 0x26c0f081e506ee 0xc8462180d501a6 0x1e4c3e080f5067e)) (q (w 0xf3c12f8a250e92 0x156c54c897f05b2 0x1fbc3b383290ab2 0x228444f8b731542) (w 0x259c29288b70042 0x247c47688b5130e 0x8600280ed1326 0x261c4c2858302c5)))) (q (q (q (w 0x227c5b9832881eb 0x15444c780f51142 0x259c4c38021130a 0x1607680051326) (w 0x86169839b1655 0x2ff2076c435089d 0x20e42c740f58736 0xb4c07a41638ed6)) (q (w 0xc462c88f681eb 0x23cc228425f806e 0x315a194c041089e 0x29c067437b958e) (w 0x72410d44598292 0x1522269c031006a 0x118429d458f82f2 0x1abe08985348bcb))) (q (q (w 0xba441cc5ef0e05 0x135432d86d890d7 0x1abe2a986ae8cb7 0x150a45ac2eb0e05) (w 0x106c219458f8b1e 0x23ce2bf8b54916f 0x10ea47bc187144d 0xe7457e480b9016)) (q (w 0x24d62a8876091f7 0x259e3b08b830b6d 0x262601180250605 0x1aac21c806f15e1) (w 0x26f657382fe80df 0x227a517cae70ec1 0xe74447c733111e 0xddc059879a946b))))))) (q (q (q (q (q (q (w 0xb4c2a685291652 0x29b642285bc8f37 0x16f2537cc130ec1 0x11642804a919706) (w 0x2b4e246843295a3 0x2bce27c8ae7883a 0x78e2f181e30c05 0xadc132839f0e31)) (q (w 0x19a41088a528bc7 0x19c438c421195c2 0x1b8a580c39f15fb 0x156c47b4b2b8566) (w 0x13645bb87870b7e 0x156c1d0871a8b7f 0x2d560d2823891ef 0x6641a8851b16d5))) (q (q (w 0x2e362138b2c96d7 0x87c10d8287056d 0x2ff63498730973f 0x1742609c5710e49) (w 0x15d2622c08d0122 0xefe6268c0f077e 0x174a62cc57109f9 0x23604680910e72)) (q (w 0xac01785710a05 0xbe0468c448057 0xcec4b08b6b1345 0x2d4c634408d8682) (w 0xd4420440918392 0x72461d47398332 0x2dae350873096a7 0x21c3704c4587a2)))) (q (q (q (w 0x6c2194c618112 0x13e40cc80cf0926 0x2c642e685c918b2 0x2442bf85710a26) (w 0x2464fb89fd000a 0x2cb458ccaef16b5 0x31342bb83be965b 0x2460488978877f)) (q (w 0x17641cc842d0bf5 0x309445081b70392 0x1c2c1a0804106a6 0x27bc627851912be) (w 0x250446989c3077e 0xd4e4fc88d1127e 0x1cbc5ad869913c9 0x15de28c8a688733))) (q (q (w 0xba469c51f0055 0x234e46983bf0a3e 0x2e5a4a0c5771849 0x2cc62c495f8392) (w 0x267c0e4833b0602 0xb4c4af8b9794d2 0x6dc3b9851f11a6 0x234e46989411142)) (q (w 0x13fc620856f0865 0xc8405980d11652 0x22843b98b730602 0x26941e7833b120a) (w 0x14640e482d314d2 0x244002835311a6 0x174c25d82cc86a7 0xe5c60948d38b9a))))) (q (q (q (q (w 0xf3c169837b0f16 0xcec0e48a691342 0x250628c8a691342 0x1c942e4849714fd) (w 0x22ec4cc8563162e 0x21844244b17805e 0x1a4c2ec865712be 0x22ec58b83bf133e)) (q (w 0xefa430c02f0afe 0x22ee0178b970056 0x286c19080d10a15 0x285434988bb0fa6) (w 0x29a443083cf0afe 0x257c45d4b1785a6 0x2c5c45081b70ee6 0x29a4430833b05a6))) (q (q (w 0x6dc4af486185a6 0x250428c88609177 0x25062af84fc90c3 0x2ca427f856f116d) (w 0x2e5e0598509162f 0xf3c5cb837b0601 0x29a438589a50672 0x14640e4857f05a6)) (q (w 0x244002835310c2 0x15c45c684f886a7 0x25d45ad88a1036e 0x1464459891d077e) (w 0x12ec24982cc86f7 0x15c428185d30b9a 0xdee1bd89768a07 0x1c2430c1990b99)))) (q (q (q (w 0x1cc44508b73151a 0x25d44b48693079e 0x247416983bf14d2 0x25dc1bd85191166) (w 0x14048835312f6 0x45c08980ba80e3 0xd4e1b788c08123 0x14ca1bdc7ab1131)) (q (w 0x232459c88d0fe6 0x27dc1a98945008e 0x2582023c071000a 0x229c622408d8a36) (w 0xddc51287ab141e 0x2c0429485550aae 0x162c1ce82d30ec2 0x29a44d043538b1a))) (q (q (w 0xd045bf48a7879e 0x1ccc45087291183 0x112410c4729914e 0x144159842f0dc6) (w 0x1ecc05b81f3129a 0x283c3ba88050e9a 0xb4c18189890f72 0x176c2ee890f0ee6)) (q (w 0x1460db81c90bf2 0xa4404884870bc9 0x283c028877f103e 0x1fcc3f6889510ea) (w 0xb4c1818989111a 0x176c37c890f0ee6 0x224c0db81c90bf2 0x22404386e280a3)))))) (q (q (q (q (q (w 0xe743348b3900a2 0xd041e883cf07a6 0x2d6c44a88751112 0x29e4397869f0d32) (w 0x14639488fb111a 0x21c048c6690dc5 0x14444741f38112 0x14628c839d0e52)) (q (w 0x25b2148c519114d 0x23441ce87610f36 0x23042d7879f127e 0x2224148c0510522) (w 0x289405b874c8893 0x1b6456584810896 0x17e448789890606 0x6dc3b9887514f2))) (q (q (w 0x224c44a888d0566 0x724334871917aa 0x2ce4396839d05a6 0x318c49144818682) (w 0x11241a08481122e 0x11261e7829100a2 0xddc33781390389 0x1d8438c8b0106a6)) (q (w 0xe741698aa10fde 0x59c04b8a1086a7 0xdd41bb81a70bb6 0x1dcc3f685f90606) (w 0x1c64449888d036e 0x311455f81c90cd2 0xb4c2d78353113e 0x22e20d3cb39073a)))) (q (q (q (w 0x245a240c8ad18c6 0xcec24081a7189e 0xa4422488890682 0x1c4002804700a2) (w 0x25a42bb8978808f 0x96c11c4051879e 0x206452c41a78342 0x59c03687c9034e)) (q (w 0x1dcc3f6837506ee 0x1a4c47d8893111a 0x227c6228731157e 0x16bc4bc8a3506a6) (w 0x22c448d839d05a6 0x14644bc429191d2 0x11c4bb80510522 0x33a028c00500e2))) (q (q (w 0x2a8c4fe4071814a 0xa4602888d7128a 0x233a1a9c4e30ba5 0x103413b83c702aa) (w 0x24aa224c19906a2 0x1206044808308a2 0x1464015802f1545 0xf3c2bb89a48057)) (q (w 0x14400282910056 0x143426284e88057 0x17962708b0e8523 0x1ca64d1873912c1) (w 0x289409c8b5506f1 0x178c3e587cd0f82 0x2cbc33a821b043e 0x250c4e280410392))))) (q (q (q (q (w 0x1d8438c848911aa 0x1f743dd87ed1132 0xe7416987d90fa6 0x1b5c1a088810682) (w 0x14401585e387a2 0xf3c1e487290e73 0x1acc30c4729800a 0x1ce422489608eff)) (q (w 0xf3c1e4802f1346 0xdbc01587130e52 0x5c01d402f800a 0x178c0464449802a) (w 0xac0288005005e 0xbe3808c2a8057 0xbfa046c5df1441 0x8aa2f1c0b505ae))) (q (q (w 0x283a394c1ff06ae 0x1e6e258873982d6 0x1d123cfc17501d1 0x1b6a3e9c5a90d9e) (w 0xa4c1448ae110aa 0x289240cc6990cd2 0x20643cd814304c6 0x225439887170e32)) (q (w 0x17dc424884f14f2 0x1b6436d84d5088e 0xdc34c85d70cd2 0x215628984f8888f) (w 0x50c40c8a250f35 0x1c643988267085a 0x294c2fb8aeb0e2e 0x21bc0db8aa114f2)))) (q (q (q (w 0x175c334887310e2 0x17223cdc0370d32 0x1c5c46a854d0a32 0x2bac463884f112a) (w 0x1b6422384cb09b2 0x15fc34c86690f36 0x1e6e28a8508888f 0x10d42bf84471286)) (q (w 0x21d460285f6888f 0x1cbc45088a3036e 0x1a642eb8669088e 0xa1c0a18bf0888f) (w 0x318436d8267090e 0x2b8410887170e32 0x21d452985f715d6 0x228c0db8b6f1542))) (q (q (w 0x175c33488a1113e 0x104c21d42118d32 0x16c426d443b8962 0x213c44a87170906) (w 0x209c407843b0bee 0x318436c87710eaa 0x20640b585d70cd2 0x12c422380370e62)) (q (w 0x10ee34c82110e5e 0x10ba241c34d065d 0x104c4058487100a 0x6dc55085f70e2e) (w 0x12c421d887310e2 0x1cbc2eb8669088e 0x242a21dc6990422 0x84c05e80f71672)))))))) (q (q (q (q (q (q (q (w 0xc0198031127a 0x1f443c08771056a 0x1db43b487491596 0x1b6436d814304ce) (w 0x21cc529871918c2 0x121c4258aa10f1e 0x215c42e8b6f004e 0x10ec30087fd0eb2)) (q (w 0x1cc4397816b1032 0x19a42eb86990422 0x8461d184a88007 0x1ea221dc5e71195) (w 0x10ba223c5dd05aa 0x55428144a988fa 0x10042e944db82a2 0x9fc26d8061092e))) (q (q (w 0x10062b887210e4a 0x1dcc2fc86fb05f9 0x212c43844db836e 0xa340d282368a07) (w 0xa360f48a8e834b 0x9c61c782710729 0x1822d8c1250a91 0x1a2a1e1c3c3078a)) (q (w 0xc423acc05d00b6 0x72c5a848058196 0x203e28984fc9017 0x152240cc5151759) (w 0x21ec446488f8982 0x22b61f0873e914f 0x16e2458c6c50e79 0x320418045b98306)))) (q (q (q (w 0x231e44987189183 0x1c42443c88705fd 0xce438447118a3a 0x233e1b6870a9197) (w 0x235e2ed85dd0e8d 0x2b2248ec81508a1 0xb2c117494d8a32 0x3440c883292db)) (q (w 0x1702006c011001e 0xfac51d400f8312 0x2066125864c8023 0x26260fd83e30669) (w 0x7f4510c2bf0559 0x1cd634f8734946b 0xe3251dc3d31801 0xd7c1894a8f8756))) (q (q (w 0xfac2ce873e95d7 0x1d4c3fc83a6961f 0x1fe620a845e874f 0x3561eb80d50641) (w 0x46257ec3a315f9 0x121c38b4b51812e 0x1cca5aac673121e 0x2e361eb832102d2)) (q (w 0x58a5cbc6a70ee1 0x1c320b1c733157e 0xfcc1ca4bad8c4a 0x1ecc0f84c018496) (w 0x3016258860083e3 0x1b82615c24b0729 0x64c2e54c4189b2 0x319e1f8874498b3))))) (q (q (q (q (w 0x31a61a880e11565 0x31be2a184c90c95 0x192a394c6250e51 0x17ea639c4710d6e) (w 0x1cc263ac4290bb6 0x39c1984c818d46 0x322e001801e990b 0xc161d280b90609)) (q (w 0xcda64ac6b50e79 0x16343994c9781ce 0x326e22285109933 0x206264ec6e70b9d) (w 0x296264fc5e70d92 0x189c3874a2f945e 0x32861a783348e1f 0x328e0e182d50601))) (q (q (w 0x307e1a783db183d 0x28760e381c11439 0x187a1dfc00d077d 0x1ce2652c5e70d8a) (w 0x54c0cd4739894e 0x32a60a7840a994f 0x32ae1de81530e49 0x187a656c26f049d)) (q (w 0x52c0974caf8d1e 0x3428a8c269963 0x10ca65ac8331967 0x15645f74cb78936) (w 0x209438b8c09082e 0x5341c84bef9542 0x3450c4cb982b2 0x28a60068a289433)))) (q (q (q (w 0x15aa030c00d00c1 0x3453f456b801a 0x2a8e0068aa294ff 0x3042574c00d15d1) (w 0x342ba4c11801a 0x2f0e0068bc28aeb 0x2212560c00d1581 0x3401f4885801a)) (q (w 0x309e0068c26807f 0x1e201ec00d0079 0x3401d4079801a 0x1d600680748077) (w 0x1da616c00d1859 0x343434077801a 0x30be0068c2e8d0f 0x28e2626c00d1899))) (q (q (w 0x340c54a39801a 0x237e00688de8317 0x314a200c00d0801 0x346074c53801a) (w 0x11260068448981f 0x1ffa006c00d0785 0x246400a80170026 0x223e44785448787)) (q (w 0x9e01380250bf9 0x82448cc6230d19 0x124421086170c3e 0x221416f82e1005e) (w 0x32ee17285e705c6 0x540098017108d 0x1b445db4925924a 0x32fe1f5873e997b)))))) (q (q (q (q (q (w 0x16ec266813b144d 0x2cd209dc7870b6e 0x7f430c44cd8ce6 0x28641e287249983) (w 0x59409c8c46878b 0x18ca623c53b0a66 0x564030463389d6 0x145427c4cc3893a)) (q (w 0x168c0948544998b 0x33262f98824998f 0x21b25b5c28916d5 0xed403047558eaa) (w 0xb8418783b58766 0x332e126865090db 0x18da569ca0915a5 0xd5c3844ccd8cae))) (q (q (w 0xf0450c47098c4e 0x333e16586ee8783 0x33462fd86fb0601 0x1c0a669c0cb09f9) (w 0x107c65b4cd585c2 0x336620f843299af 0x2c8a66dc12d0a91 0x20a426e4b238cd2)) (q (w 0x1c041a783309053 0x337e339871699bb 0xe4a670c65f0bf1 0xd6c1124ce3825a) (w 0x339e0c385ba99cb 0x1b62674c4730a85 0x86a25ac4a7096a 0x1ab43984ceb837a)))) (q (q (q (w 0x33be1a78bd099db 0x19c438c82630db5 0x33c61ea873084c7 0x312c19a4cf38d42) (w 0x10842224c4b8662 0x33de1c5870299eb 0xc3a336c66d0e91 0x2cbc2fc8397037a)) (q (w 0x120a67cc65f0bb2 0x160c397448385be 0x1ebe2c387ae99f7 0x3a267ecb8b0e61) (w 0x33a67fca69189e 0x2b242198d018036 0x2ca428a8cc5189e 0x15602b805500b2))) (q (q (w 0x251202bca930645 0xa4c5eb405580aa 0x1c9a02cc6ad0e62 0x1d5435843b18762) (w 0x17740cf85f88d63 0x1d561f388b0833f 0x1cf24a2c2d10645 0x7dc1974a9387c2)) (q (w 0x3416126864c9a07 0x75a1dbc3b70e4d 0x6cc1044d07835a 0x342e1ad830e9a13) (w 0x2bc2686c39d0e31 0xe744434d0f8b0e 0x344e00c80ce9a23 0xb7c070834b0665))))) (q (q (q (q (w 0x160c2a885b69a2b 0x34661e78c429a2f 0x2b3251cc0151471 0x7fc4f44acd80aa) (w 0x544424d1b92f2 0x221602a8013002e 0x5400980170101 0x2ac3cf4d1d80aa)) (q (w 0x32b60d68cac8f3f 0x317a67ac4bf19e9 0x10542544c5f8542 0x12a61a78988882b) (w 0x30c24c4c5ef1995 0x22439c4c318bd6 0x2d1e2ef8b468e73 0x222a665c5d91999))) (q (q (w 0x2145b0488b883e 0x3336395800496c3 0x2872028c2f300a1 0x1cac0234a1d804a) (w 0xae107802a808f 0x347e02a814900c1 0x202a448c2eb1121 0x18c459846638cc6)) (q (w 0x2cc61798ccc9017 0x11a028c72b00a1 0xbcc0154047841e 0x28e602a8a388057) (w 0x28e2666c0e70a15 0x5ec51e4d218552 0x5c009883a9a47 0x1742692c055002a)))) (q (q (q (w 0xaac3694d278332 0x34ae366873c9a53 0x1b2e2d486cb0e75 0x34aa5dbc6cd176d) (w 0x175c2fb4d2b87ee 0x15400984489a5b 0x1cfc691873a8893 0x2ac0974d2f80aa)) (q (w 0x34ce33489b29a63 0x152c2a1814d025d 0x34de0e4896a9a6b 0x11da453c8a70e2d) (w 0xb644bf4d39891e 0x176448a4d3b9302 0xa5c2578b20922b 0x1fcc399872f0a66))) (q (q (w 0x114c52144af94f2 0x34f65c38b249643 0x46269fc5190a11 0x7ec58d409f813e) (w 0x65c60886f28233 0xc922e2c0550b8a 0x285258dc3cf05b2 0x38c03a4d41913e)) (q (w 0x35160ef8bd69a87 0x14e4299816716a1 0x16242c6855c96a3 0x1d4c5128837141e) (w 0x17e4266814304ce 0x2cbc32f8b250d52 0x5d4698455d8bb2 0x34c63688744906f))))))) (q (q (q (q (q (q (w 0x9426a3c0e5066d 0x11d26a4c01d08de 0x1c3a6a5c4bf0842 0xda4385470f86d2) (w 0x1541e287209a9b 0x17bc151824e878b 0x93a6a7c64b0c9e 0x93e328864b054a)) (q (w 0x2f5a6a8c5650a91 0x15cc0304d5396e2 0x14026aac0550ade 0xaa41044d578866) (w 0x356e05280e89ab3 0x150c6aec14d106d 0x357e261854b14ee 0xccc30d8d230c31))) (q (q (w 0x5c5014d2380aa 0xd7446d4a0380aa 0x9f418b40c7818e 0x1541da48db84fe) (w 0x174424a82cc876b 0x12742804d618b9a 0x30f44194d638936 0x1542d585a9002a)) (q (w 0x16ac2d480129acb 0x25226b2c0551aca 0x252602a85a50b4e 0x1d6e02a80170eb5) (w 0x359e2f585e91065 0x13fa670c5d919c1 0x15940304d698a2e 0x18726b5c0550ad2)))) (q (q (q (w 0x4c00b8015007e 0xe9a30ec0551472 0x15450c4d6d84d6 0x28a602a8a289433) (w 0x28f2030c05500c1 0x1540224a3d80aa 0x292e02a8a4a808b 0x29fa2b5c0550ad5)) (q (w 0x1545844a7f80aa 0x2a8e02a8aa29613 0x3042574c05515d1 0x1542ba4c1180aa) (w 0x2f0e02a8bc28aeb 0x30f2560c0551581 0x15400b4c3d80aa 0x4e02a8012802f))) (q (q (w 0x30b200ac0550029 0x1543434c2d80aa 0x30be02a8c2e8d0f 0x22aa626c0551899) (w 0x15446f48ab80aa 0x100602a840091bf 0x303a629c05518a5 0x1540064c0f80aa)) (q (w 0xefe02a83be801b 0x330a436c05510d9 0x1541e04cc380aa 0x1adc35c801280ab) (w 0x35be120838c8783 0x1764597865f10b1 0x35c622b8a2690b3 0x35ce1d783ad00c1))))) (q (q (q (q (w 0x526bac6d10e79 0xdc431c4d778492 0x228444f87670f52 0x35e60e8830e86e3) (w 0x2df63518b7d166d 0x3253dca7b1101 0x11ac030400d8af2 0x35ee2a28543024a)) (q (w 0x33140aa849b00c1 0xee40304d7d9652 0x7fc1994d7f8776 0x2e5e3548b969b03) (w 0x1024162815300c1 0x9426c1c369080e 0xa64176808f0cee 0x1840a68cb9071e))) (q (q (w 0x4c233bc49d04f2 0x2e440b682ef0ac6 0x1841398391071a 0x102c203815306d6) (w 0x16f22b1c49d0cee 0x1b44224467795ae 0x355427e4ad78d9e 0x2a845f34d858a42)) (q (w 0x17ac2f4803a9b0f 0x53c16685ca9b13 0x18242884d8b80ba 0xfa6c6c61d110a) (w 0x363e22084430026 0x11223d6c7ad0ed1 0xcca6c8c6c90d8e 0xb7c1a383e30892)))) (q (q (q (w 0x14426c9c3e5159a 0x5c4184d9581ca 0xa743794d978026 0x366e0728d889b33) (w 0x1da26cec3db071d 0xf9419b480d901a 0xfe464b4d9f81ce 0x36243f3803a87f3)) (q (w 0xcdc6a38ad7192f 0x110401f43f987f2 0x3686239864a95af 0xcd26d1c2bf0449) (w 0x323c1aa8c3d03f6 0x22740674da581c2 0x7ec19b4da789fe 0x36ae02282249b53))) (q (q (w 0x1cf26d6c39d17f1 0xdec1bb4daf8d86 0x351a6d8c39d1a1a 0x351e1758013040e) (w 0xcdc1fc85071861 0x2b5c30f43f9840e 0x81c1fc870105d2 0xfe62d585a91a8e)) (q (w 0x258c4fc88fd13c1 0x351e153820891fb 0x35a262ec11318b9 0x37c2244d698196) (w 0x36ce284850b0886 0x334a6dac1d5062d 0xb8c56b4db78a2e 0x38c2884db985ca)))))) (q (q (q (q (q (w 0x36ee095854481c7 0x36f6447884d0a91 0x36fe16586230459 0xafc6e0c3e30819) (w 0x365e00a8d969b87 0x61c2dd816901f1 0xf2c1e68a0e82d3 0x17402f83c68797)) (q (w 0x371e2b48b289b8b 0x37260bd81750729 0x372e030846b1859 0x150a6e6c2e108b1) (w 0x2bbc2fb4dcf8b3e 0x17ac3814dd18e66 0x1ec63d889f09ba7 0x27f46408aef1015))) (q (q (w 0x20126eac9f113d2 0x24544fe4dd786ba 0x12346e7491593e2 0x27fa6e7c01d0866) (w 0xd1c1874dd59baa 0x180a6edcd7f1bb3 0xb4c5674ddd8bbe 0x5260a4812e9bbf)) (q (w 0x27fa6f0c0031365 0x378e4248a790e66 0x263a6f2c7ef159d 0xa8c3264de7808e) (w 0xf7400a4de98556 0x27cc32b89f89bd7 0xfd400a4ded9212 0x91c0dd4def87e6)))) (q (q (q (w 0x37ce2f78de89be3 0x36f245fc041117d 0x64219805d025e 0x37ce6f9807b003a) (w 0x37d60bf81770a89 0x373c6fa8df30029 0x1bcc24984329be7 0x373c6fa8dea9bef)) (q (w 0x124c3794dcf9be6 0x2fa65f48a009bd7 0x1c626f9c00313ed 0x1eac37f4df99212) (w 0x29c0a447ab959e 0x2b3e1a3887e8293 0x23248acde31229 0x4c3ad408d83d2))) (q (q (w 0x378e57385428eb7 0x10ca6fdc49309c9 0x5c009812f00ba 0x5dc6f185a507d2) (w 0x1a8c4f54dfd9b7a 0x144da4dff93e6 0x1fc42685429c03 0x2ca40a48dbc9c07)) (q (w 0x26cc688898c9c0b 0x39421f803e9c0f 0x382628585090892 0x382e2bf86211229) (w 0x167c00b8013184d 0x382c5348dd49c1b 0x167c28a875a9c17 0x378c7058e0f87c6))))) (q (q (q (q (w 0x37f46fa83c9084e 0xa746fd86f29c17 0x382c1fd807f0556 0x374214ecdfd1bea) (w 0x349441785d90cbe 0xfec2c88e029ba3 0x37f46fa829d1c16 0x27dc6d6898e853b)) (q (w 0x2a844da89f113fa 0x1a3c4ff8731113e 0x20dc6c4861f1872 0xd3c0ff85470656) (w 0x18bc57385111b2a 0xf247048d8f0a2a 0x18a2195c3e31bea 0x37d41958e090a2a))) (q (q (w 0x144c704432b87c6 0xf8c7078e0c9b13 0x34de69b89809b2b 0x36526d6c2df0625) (w 0x2452195c32b1bea 0x15fc6cac4270792 0x2452702cdf51c0a 0x380a705c4270afe)) (q (w 0xa7419583fb1c0a 0x1c846fa8dcf1bfa 0x213420e8078853b 0x365c00b8dd08657) (w 0x1cde35187369ba3 0xf842bf859f1ba1 0x1c9c195854307ba 0xa746de812d06fa)))) (q (q (q (w 0x373c1e484271bea 0x263c1698376853b 0x35fc18a437d936a 0x25ec02389909ba3) (w 0x319663289929bfb 0x25e26fecdfd136d 0x379e4da89ff1bce 0x2d7a701c2d31b61)) (q (w 0x336a5afcd7f05ca 0x150a702c0130982 0x353a195ca330656 0x353a11fc2ab047e) (w 0x37cc4f44d4f80be 0x8fa6f9c9ff13fa 0x383614e82ab15a6 0x2b4e5698d4f0865))) (q (q (w 0x17402d8cd9049d 0x37d45738549025e 0x2b4a6a7cdcf053a 0x353c00d80130992) (w 0x383414e8df51bc6 0x353e009883295a7 0x383632783890a91 0x353a707c3dd15a5)) (q (w 0x383426480171966 0x373c6fa8e0515ce 0x2b4c6f18e0f053a 0x2b4e1da8314853b) (w 0x5360a68177025d 0x17462e883ff0e15 0x152a0a6c14d0a95 0x353e03e8177109a)))))))))) (q (q (q (q (w 0xa746e7c4990865 0x6c20e814c9c1b 0x16840a6c29d1c1a 0x384603f83fa9c1f) (w 0x126445b84f10a11 0xaac6cc4e13853a 0xa742b38d949b33 0x3656709857f1c1e)) (q (w 0x157c6fd8c911ad5 0x13c428684490556 0x5fc14e8499116e 0xc5a707ce130b3e) (w 0xbc41b481d51afe 0x1c0c00d801d0c56 0x22dc66c84330c3e 0x38566bf831085e3))) (q (q (w 0xaac70783e305e1 0x167c566850d0892 0x13c427b8499116e 0x384c0bf829d1ad6) (w 0x5c21942f19b2a 0x5fc29e859f047e 0xbc414e8499029a 0x8fe16f8ace829b)) (q (w 0x36b2178c4c9002d 0xb7c6ed4acf8696 0x376e03e8e109b2b 0x223453c873113fd) (w 0x38462cf80149c1f 0x384e4da8761131d 0x2b4a70bc17b0891 0x16842844ad385c2)))) (q (q (w 0xbbc1768c269c33 0x5fc6a74e1b8e06 0x38762cf84489a9f 0x1c0a70fc2450ca1) (w 0xf84705854b070e 0x107c20e814d0792 0x387c706829d0ace 0x10740a6829d1ad6)) (w 0xbc2705ce0d083e 0x28241c4854b02fe 0x107c20e86511bd2 0x5e3))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,69827377897575),(2,1144037462735388731),(5,15089733908562725355524),(6,139103053521077),(7,12986944727638283100185),(8,2089119),(9,113261375897747),(10,113261375938718),(11,113262785314974),(15,1080970574069645424),(16,11363460092572981239833),(19,23891640325),(20,106663500726409),(21,76775939702581303783628841),(22,12080996517),(23,71939757146614470708412578),(28,873790697559441448),(29,106663500767378),(30,106663836401810),(31,109414427410578),(33,145138219417609),(34,1245321),(35,8855247873136459685929),(40,1080956278068961333),(41,15089778950057228369924),(42,139104127639741),(43,138665908974841367788668502024),(44,1720571878760570927),(48,13691617436),(54,14942214005766452543494),(55,4685936919366223913033),(56,810733705035440277),(57,3449113),(58,106663500832914),(59,106664373272722),(60,113812473921682),(64,1035934577795940454),(69,1376393),(70,13208377722364716572713),(71,1080961229026328744),(72,1657393389933035568),(77,1270064574820999191),(79,10404224894390134603803),(81,128149162370373057381564435),(86,819753549076562071),(93,1243008891927830546),(94,1243022086335799314),(99,6936791017816621031577),(103,810733705035423890),(106,93696436745360302324047897),(107,1252017190694215698),(108,285878490688016073626736040033316445072090396727754756),(113,122059079540883),(116,819742003801809042),(118,1477290084553793544),(122,11363613216609780801565),(140,855784546461147305),(157,32154429949899951024864450106951626647544935792644),(162,130869614444426742494085140),(164,102265185853589),(166,8707912661913830940858),(177,7748194934382456952470509958856710),(180,871594416043363449824990142472),(197,990896383975678105),(205,1008894837821505688),(207,195720317820963),(210,1342104577746755623),(211,1342130966160039973),(212,126034132481866612198375459),(219,3449189),(220,11946778787),(223,136345817628696),(226,237712598388855283939478208516),(230,10773132750418941878306),(235,94569275629730),(236,98967322140834),(237,98967590576290),(238,98967590600869),(241,1612349146650714147),(247,10846928735012546469922),(248,14647174186978827886626),(249,202318529044497),(260,819750800968704162),(261,1035923583082487970),(262,1035927981531652258),(264,208915598319661),(287,824258248886730900),(295,71335294344902343740719266),(303,180327491051527),(305,14021182889409192509485),(312,855786745484386458),(326,13171470721219056558121),(328,1035950524338839702),(334,8707912662465063198911),(346,1369121227842879528),(347,1369155862660497452),(348,1369155862660481064),(358,131955422773452),(376,71335294313374398174191803),(386,93091900048575592447320089),(404,812187196989004174504354979865),(405,70730351792736861527957666),(425,8892344074404938490016),(440,948295319537619351837998555195),(445,3121467),(446,94909827262577441050689562),(460,14094366441079263076446),(467,188185324230183448801647394820),(472,139104060407995),(474,112162871140533),(475,1139540462862295221),(479,16980467937),(480,1085498917607686291),(481,927837191354384408),(482,139103993299125),(485,118477608298068373619736582),(492,193137688850243785514731831302),(508,77077802691065817855353007),(510,16711671997),(512,1139542662221332665),(522,178125917454405),(529,563012082405703716),(535,1459208065542299714),(537,13691822274),(541,1085496718383702214),(542,1468229558850871362),(546,126457663250626),(547,231452701007907),(548,113261375897751),(549,118479416146543790858043398),(556,98966449619093),(576,22012264465),(577,1121500773102297254),(596,100617059377302),(599,4605276765550311644441555680910001317462802438),(602,1657386792527847503),(603,13577375657530682105897),(614,1603350193397932105),(617,1333096279584350215),(619,1657386792662081613),(621,15532644931812305838116),(622,12396716465226540220488),(626,123159329751244),(627,131956429430988),(628,126457663250629),(631,1801489334542024722),(641,3023205),(686,4237626170915343822404785250656909279457492996),(689,626472924255425520687281299624),(693,16980517083),(694,38388006895682099480059957),(698,139103322218668),(699,16711950519),(711,120960977551519),(728,990912328102273181),(730,8855491120847215517792),(732,12987232960764153921616),(735,32154429971678521008880133346533593942607945318404),(738,72846562340430115979526305),(744,9187491980683802968255),(753,11363464596172608577555),(754,1085491220020134095),(782,8781695141206715383966),(793,14647124667723489001476),(794,208915598368813),(802,15168135351),(803,72241988714110318246510746),(813,13577312605488443662409),(816,111225861386506745001287753),(817,195720250826797),(818,4237314471934653280185028529401894961879760900),(819,855787295642722459),(822,117269973957713831009583108),(827,38387453493361539474391072),(833,1085495069049110735),(834,138554573168874),(835,71939757254703061325463715),(855,104575662488404121520398365),(856,2555858464789129534723152861593606),(864,140203907596495),(869,17114685647),(895,237501088940082),(900,136905372393641),(903,136905372663977),(904,16712007833),(916,9187518980837935972488),(922,14093884491595690663998),(923,14093884488297558556734),(924,14462675240287337824262),(929,140203907596463),(931,14351864145614343290884),(932,14315015698961427202052),(933,14499438098204019703812),(934,1769969080590188548),(935,14647012050793696116740),(936,10219793473103403728900),(937,14794631044877875544068),(938,140203505017015),(939,4612194985665668808784),(940,138554371817629),(941,136353267695774),(942,3514697),(943,3547433),(944,1711436584052023349),(945,3252489),(946,1071986469458256035),(947,3416427),(948,14610163604140780027908),(949,14794640053176776130566),(950,14942204997467551956996),(951,129660688624812113319378964),(952,14351918195407746891782),(953,3449141),(954,14610172612439680614406),(955,124825206662251983023669283),(956,130869835760325128897200163),(957,8892186430823445373088),(958,127243058301481241373081635),(959,8892389116999288766630),(960,3252501),(962,3252503),(963,12987070831177568460873),(965,11363464597822077575204),(966,11363460092572981370921),(967,3514649),(968,3547417),(969,3186971),(970,3219739),(973,16711925958),(974,1837518131560988690),(975,100065961246871),(976,219908366032931),(977,188180185373013794954013704196),(978,1825622385347197452350347825774596),(979,233103042428978),(980,231453774987314),(981,309514631529470910843974991898),(982,10810134324956612395012),(983,12987079838375816536096),(984,1117021365884412015),(985,3252519),(988,3449129),(989,3481897),(991,1477242806694649861),(992,3186987),(993,3219755),(995,34897589212001704645165698500718249831840373325828),(1001,140203236384958),(1002,1612420071593664610),(1003,8302025743848535490655),(1006,3547445),(1007,37782326334113491792052260),(1009,140203706269883),(1011,1071983720075387046),(1014,3383611),(1015,3416379),(1017,3383643),(1020,12175256455500821782597),(1022,495455339551440964),(1023,873787398353469464),(1024,3416411),(1026,846777897163571353),(1027,3252549),(1029,1603407919570575428),(1030,12064512921968861904900),(1031,15101296788),(1034,3449161),(1035,3481929),(1036,8781713157805590405295),(1038,3187019),(1039,3219787),(1040,3318091),(1042,229254751731762),(1044,14462751801482010001480),(1045,873797294629208116),(1046,106663500726344),(1047,1053948976305422442),(1048,1144020968852832382),(1049,136352462291090),(1050,1008912980031717472),(1051,102265051635863),(1052,15772041379),(1053,1135013769598091388),(1058,3514721),(1059,873798394140835894),(1061,3416421),(1062,128656686538949),(1063,3481957),(1066,15101296836),(1068,563010433741979690),(1069,32644797429120939409686569),(1072,1013431976714764441),(1073,3481963),(1075,1062978720179642575),(1076,1603350193733214249),(1077,15772082339),(1078,918837140670292132),(1082,3481969),(1083,1071985919098699949),(1085,227055728476210),(1086,8670987648569087393987),(1087,6789217068525479542932),(1088,11363757331797856657449),(1089,76171182144862937689981130),(1090,8781690634858308944030),(1091,37782916629923850497703956),(1092,4612194957624632320041),(1093,9298240007917838835907),(1095,120960977592474),(1096,104465954168979),(1101,70730351788226115544768659),(1102,14497120413),(1107,4612172461069388365874),(1109,16980336826),(1110,17114579131),(1111,9298167939327409619140),(1112,140203505017022),(1113,14056842373115293614154),(1114,15168102547),(1115,13691838661),(1117,1896077572711030825),(1119,13171335596735547645977),(1120,138665304511909035328179175432),(1122,3137851),(1123,230905831325756),(1124,14093884491596361588791),(1125,16712007737),(1127,136903694557337),(1129,8855450586257519378592),(1131,1751954682080706564),(1133,1067454278904684692),(1135,139103120883931),(1137,15705358435),(1139,1071984270166769859),(1141,15772180658),(1143,15772065955),(1145,14496292935),(1147,1711436584387567645),(1148,108208232837426736717086790),(1149,1711436585461309493),(1150,6653254344321361733551337922674729),(1152,126038486129648487354482729),(1154,1720444882952609847),(1156,131957099831405),(1158,195720318378052),(1159,1603340845535633449),(1160,107603031895715890569510980),(1162,76776087821563458964979774),(1164,76171071441878296795906217),(1166,1896059428487593992),(1168,11437553315291949621270),(1170,927841590474686518),(1172,122059079803039),(1174,855787295844262058),(1176,12101424440460393652249),(1178,14020088499305101877301),(1180,128657827389637),(1182,1603340847884443689),(1184,123709756735636),(1186,11437233557519181594646),(1188,1148554259388391598),(1190,16711950517),(1199,1603343596931948585),(1203,37782510954696409239478325),(1206,8892375579807966331016),(1220,1062978718233223331),(1246,14056689230934203318292),(1281,7600842277073078861864),(1282,118760410620057),(1283,118760544854169),(1284,1071986469458452675),(1285,3121509),(1286,196271215050844),(1287,14462598659850004201478),(1288,1582191371073917402547305542893572),(1289,2089281327771555914135819929124868),(1290,1720444884026351671),(1291,1148547112361484495),(1292,139104127639708),(1293,3383607),(1294,188186834760201105790816354310),(1295,1062978719374139562),(1296,8781505959233624285350),(1297,277321540198485968529253335044),(1298,14499483139698522718212),(1299,1582216129875072045039775274549252),(1300,8781708649255677542556),(1301,2040040),(1302,15772475570),(1303,4612100382032457539620),(1304,93695551328666912121307177),(1305,999920078253678739),(1306,8781690615065019236521),(1307,3481959),(1308,113261375971486),(1309,1720444883153936415),(1310,131404995747998),(1311,3383659),(1312,1711436585461702748),(1313,1630371791967707210),(1314,1085496718316355754),(1315,1630365194897940522),(1316,1071985917487964323),(1317,1148549312122773662),(1318,2711877),(1319,1342104578082299938),(1320,16711925910),(1321,195720318345252),(1322,3383655),(1323,126038486129648487354482724),(1324,11363757331797856657444),(1325,16980476085),(1326,136905372786904),(1327,1121496924677259414),(1328,16980345019),(1329,12064521930267762491398),(1330,16712007861),(1331,38387453335714659312222246),(1332,16711876791),(1333,1387139475112869893),(1334,15827743316089871400992),(1335,37782510954696407830143008),(1336,195719982514212),(1337,13208364209366475857993),(1338,1711436584387829820),(1339,140202431004822),(1340,3383679),(1341,13171538251021392715817),(1342,16712007849),(1343,16980213949),(1344,123709958086810),(1345,1085470876437389472),(1346,120409812099222),(1347,140204444491926),(1348,17114603670),(1349,104465887043734),(1350,14496292887),(1351,855786745685754026),(1352,14056855885013754445856),(1353,17114710203),(1354,16711606453),(1355,2039992),(1356,2039991),(1357,16711729302),(1358,16712007864),(1359,16712007905),(1360,3416445),(1361,2072817),(1362,2039989),(1363,227057674862686),(1364,16711999657),(1365,120960776249539),(1366,1058467972921286810),(1367,129207314800794),(1368,1121500773102297238),(1369,102816686727318),(1370,1085471976150343840),(1371,1004407183126167711),(1372,1603350194404778020),(1373,4103490942438558604681512558470662736918396932),(1374,855787295844245658),(1375,210015244378174),(1376,1139543209426747568),(1377,71939794188723605458084010),(1378,123709756735638),(1379,3416373),(1380,16711876789),(1381,210015244394575),(1382,113262516822174),(1383,824258248618221716),(1384,990899682241896600),(1385,918837140468826260),(1386,1724931989905834016),(1387,127006948999314),(1388,140203236507855),(1389,17114652879),(1390,2924841),(1391,8781695141208057634985),(1392,1612358493171146790),(1393,196819494158374),(1394,1612358493171146822),(1395,1663173),(1396,139104396091548),(1397,1121495824964288660),(1398,4685896365526550503446),(1399,3137893),(1400,1720444883556876367),(1401,14765719755),(1402,136901748498596),(1403,102816686710948),(1404,7010609525906390458528),(1405,1085471975949017248),(1406,1711436585461260333),(1407,13289054361),(1408,1711436585461309485),(1409,3137917),(1410,210564866211932),(1411,16711590041),(1412,17114579143),(1413,8560118007651766665352),(1414,210022760964190),(1415,17114603679),(1416,196271215050812),(1417,1139511872942653588),(1418,17114579127),(1419,1121520016770523284),(1420,1607854893543809118),(1421,11437553315291882373142),(1422,70126220762173494508462216),(1423,38388006954229444257472567),(1424,1630414673927848043),(1425,563012082405703748),(1426,208915598762076),(1427,17114710199),(1428,16711909524),(1429,13577312604387119833129),(1430,572019282264440900),(1431,208915598762044),(1432,1008898684031033397),(1433,1711436585058926652),(1434,1603340847549096009),(1435,1612358492768493606),(1436,16710303751),(1437,13577312604388260913200),(1438,13577312605488510935113),(1439,11437260581316170539030),(1440,196271215042620),(1441,231454446207012),(1442,209464213651492),(1443,1612358492768493638),(1444,486442641329111076),(1445,210563725279268),(1446,1053968769662468258),(1447,102266795630643),(1448,7018411948854286449054533474811925),(1449,1333096279584350225),(1450,14021128846211247677481),(1451,139103120875722),(1452,4685981960310501392457),(1453,1720444884228071518),(1454,15168102581),(1455,112162334081171),(1456,23575750731575332442406918),(1457,208919893876828),(1458,128658297348243),(1459,1612350796187099206),(1460,1612349146650828835),(1461,1720444884227596335),(1462,1071986469458731210),(1463,3449191),(1464,3137895),(1465,3449143),(1466,136904902000664),(1467,12987016787982040137801),(1468,13208364209366475661353),(1469,195728975347780),(1470,572015983461122086),(1471,136905304703000),(1472,136904768684215),(1473,3121505),(1474,4612122919274463854624),(1475,209465488818270),(1476,4686036005156035477596),(1477,210564866080828),(1478,115463853326510728799469599),(1479,7969822201690503454856),(1480,123156108107928),(1481,3137905),(1482,38387564232380472663433271),(1483,117572721930475793989894150),(1484,16712081577),(1485,15168086163),(1486,3547447),(1487,752757008528485587979675664392),(1488,446467414680003430744182654815005625679878),(1489,8781695141208057520291),(1490,837767947586076827),(1491,10920972421984172711972),(1492,71032767638504118662086810),(1493,1121528264248836281),(1494,1121523315305283753),(1495,1657393389933281360),(1496,846777897163571347),(1497,1891580569482674205),(1498,1715915443392790536),(1499,17114685615),(1500,17114734767),(1501,17114734799),(1502,140203907309743),(1503,106389051217826614434390085),(1504,111225787599529900138831945),(1505,16980353196),(1506,16711671967),(1507,11363464594523139973140),(1508,16644915299),(1509,131957302050973),(1510,1040435979809480854),(1511,11585127268431583174682),(1512,8523251547150365376681),(1513,4612194985665668710460),(1514,4612194985665668546608),(1515,196819964190758),(1516,8670987641972017627331),(1517,140203706245310),(1518,8670825501939333480611),(1519,1720444883825385566),(1520,1148547113099706558),(1521,7010609527555859259557),(1522,210564866211900),(1523,1711436585126076507),(1524,13135225833340722462788),(1525,16980476091),(1526,11363865418738669363250),(1527,4649875533023661253661581927060078501000511492),(1528,188181697009966716149051817988),(1529,14020088508102268952667),(1530,16711950520),(1531,1085498367650930864),(1532,1711436585461702716),(1533,13577366650332568428592),(1534,1720444884228071486),(1535,93091900048575593386844185),(1536,9408897926320587399322),(1537,1720444883153903647),(1538,13208364209366475989071),(1539,1711436584051974173),(1540,1711436584387518493),(1541,871567218570143939224543133776),(1542,17114603710),(1543,139103993036956),(1544,132507057873052),(1545,16980385980),(1546,1085497268139319472),(1547,1085495068512084144),(1548,846777896827855001),(1549,1013428677374501024),(1550,1071983720075485350),(1551,127006143865001),(1552,1004404981955256466),(1553,109411956125732189210689610),(1554,115461271264294843655635003),(1555,118760276246674),(1556,1017936125225369795),(1557,8670825501388973662362),(1558,8892402629447102578844),(1559,72846562340430663319314588),(1560,1071983718196175011),(1561,1008928922883293336),(1562,9371954915616207380573),(1563,1053942376752324662),(1564,101167217918109),(1565,1333096278779002897),(1566,140202699415726),(1567,1117015867520950365),(1568,13577312605487772540976),(1569,11437260581316170539046),(1570,1720444884227678255),(1571,3858156880637391879129872562009310750438457350),(1572,38387010757986372278476850),(1573,69520245219352135603650710),(1574,16980467932),(1575,2039961),(1576,15975159621799385645094),(1577,2072811),(1578,193520556818449),(1579,125736254805352517990801458),(1580,8302034753247350751391),(1581,188180185188519328770460614660),(1582,15121510078609214046209153087049875460),(1583,102266125508775),(1584,202317723713553),(1585,16711606425),(1586,9372026982009962094644),(1587,1148548761762881719),(1588,12550856857),(1589,1022421581367271574),(1590,21103076649220553042591711637287256068),(1591,71335294344912241560248522),(1592,123159329734855),(1593,8892393622247847977167),(1594,195717969240100),(1595,38387564200849228897681481),(1596,12212086874558538317828),(1597,1080992560543703121),(1598,15121652085187000624538223610226065412),(1599,13208440772759499759657),(1600,1720444883825385534),(1601,855785096552530073),(1602,855785096552530079),(1603,14765555865),(1604,1878054926790713394),(1605,72542707243241762295095399),(1606,122060287697049),(1607,14899667097),(1608,1085498367919390893),(1609,16711909397),(1610,140203907702974),(1611,8781690601870007132306),(1612,1720444882751307807),(1613,1035949973911912598),(1614,72846599242925462586622112),(1615,1062978720179380399),(1616,855784545857093782),(1617,1387139475112747028),(1618,1148547113099509926),(1619,1008927823371681944),(1620,855787295105851541),(1621,139100368937117),(1622,102266259726501),(1623,1040455772025438319),(1624,851282594758877330),(1625,136902218104978),(1626,13020446866),(1627,15906414786),(1628,995399983804268701),(1629,5111756551216446610158013136617644),(1630,17114652847),(1631,17114579103),(1632,8781695141208057569449),(1633,130306960498860),(1634,16711909572),(1635,120960977199251),(1636,1878060973500547109),(1637,1630365194897940554),(1638,122060287697055),(1639,1085498367919587497),(1640,107605761446326966176481300),(1641,120960776052889),(1642,15168135349),(1643,15906660549),(1644,15235383493),(1645,990912328102273171),(1646,1022421581300048022),(1647,208915598639181),(1648,195721459228708),(1649,8080520683831013228691),(1650,6678514081137148854408),(1651,12986944728738600050713),(1652,1058467972988494019),(1653,10921215616363648040968),(1654,1720444883556614191),(1655,1040435979809603753),(1656,1720444884026318895),(1657,1720444884227645487),(1658,15436701895),(1659,124257364697243),(1660,114861087773932101982724203),(1661,1720444884026663003),(1662,4686036005154961473596),(1663,1121515065075490962),(1664,878300893853974677),(1665,7010591510958326489251),(1666,8781713157805590405283),(1667,94569476980901),(1668,819753550150434983),(1669,846776247694729380),(1670,1711436585125765173),(1671,1720444883556900943),(1672,37782916625420250870333460),(1673,810737553594581141),(1674,100617462005913),(1675,12987079853770187432016),(1676,11437553315291949621286),(1677,1116993324109840424),(1678,1035941175671111782),(1679,112161730027669),(1680,131405465313438),(1681,574474002033287802400930152614),(1682,1135020367473262716),(1683,1013431976446263449),(1684,8855513644349823500479),(1685,140203504623791),(1686,195720318345284),(1687,140202632339607),(1688,1148544913472209071),(1689,1080966173539803194),(1690,8191340768108593004690),(1691,837768498012176421),(1692,1053963822665654466),(1693,837769598329061427),(1694,4686036005155968368732),(1695,136904298971334),(1696,1873567271356948535),(1697,106663500832919),(1698,196823789453415),(1699,860287595661549730),(1700,7637866384454172639403),(1701,119860459299015),(1702,16711876777),(1703,1053962722549948575),(1704,120410282213530),(1705,210563859537958),(1706,15101305004),(1707,120959970853012),(1708,1076460377775333538),(1709,819742003801809045),(1710,121508518387863),(1711,77077839544019370745839802),(1712,8855450587357031022752),(1713,15906480276),(1714,140204377366702),(1715,136354945851538),(1716,13154820249),(1717,14832853164),(1718,269893900405549592242462785540),(1719,7010609527555859259555),(1720,145655974592827369775372087065332959723524),(1721,13691756731),(1722,140203236245679),(1723,1058459173606678686),(1724,6936804533563976655011),(1725,8670969634721742938284),(1726,1121526614108643500),(1727,13691756725),(1728,8523224525002509721750),(1729,9187473956387943841961),(1730,123706602102932),(1731,1878069771338784859),(1732,8302034732903566688414),(1733,594279229125681134248800788629),(1734,71939609662744868360011926),(1735,1040440927007817886),(1736,1076489519061254295),(1737,113262516953269),(1738,112162468438180),(1739,1144027566728003710),(1740,1085497266528575663),(1741,127008828219543),(1742,846779546565230746),(1743,100617260679327),(1744,8781713157805590667459),(1745,6789190041979778793608),(1746,9408717783985095516313),(1747,972885283732390034),(1748,7010587004609718722710),(1749,6789194545579406164120),(1750,828762948898160788),(1751,140203907334319),(1752,37782916638932699019886618),(1753,1040453574210207897),(1754,6936804533563641110676),(1755,14765432985),(1756,127006949154995),(1757,999920078253678751),(1758,1053963273782206618),(1759,8892371076208338976904),(1760,828762948562706592),(1761,828762948495548576),(1762,1135019818724311220),(1763,136903895785620),(1764,842270998262964375),(1765,72846562340430665466871964),(1766,842271547012087957),(1767,14832672962),(1768,918833841732616340),(1769,15503605923),(1770,76776087821563468091785278),(1771,103366241173657),(1772,846777347407757476),(1773,1144028117624897718),(1774,1612349146919657510),(1775,11585118262331840045082),(1776,8855274894738653503546),(1777,122060556427461),(1778,126035128660099134898192410),(1779,9372063014105919160488),(1780,1062978719843868847),(1781,8892402629995449065648),(1782,138554573144173),(1783,1148531167496462499),(1784,68311208692247067823997091),(1785,1144052860462170342),(1786,120960977461407),(1787,8892402629994912170160),(1788,1711499815500619836),(1789,123159329751237),(1790,76171181910645516604006524),(1791,9298212981914779746415),(1792,9372063005309826138280),(1793,4612172441275964235802),(1794,67405731997299143102152851),(1795,4868238872977289136348878684438548),(1796,8191327246863545155742),(1797,9150648038179800129727),(1798,8707912661913830965439),(1799,1716011112648785982),(1800,1004423125105139870),(1801,14020642490993509113948),(1802,918835491201499284),(1803,113262516879511),(1804,140202431152326),(1805,124259311042747),(1806,1004423125105098903),(1807,8707921672961711890605)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475463,get4 s2475463 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475463 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe263cd8e1d0a19 0x382c14e84f107ba 0x38341788d4f0836 0x1a8c4f7414d829a) (w 0x1a4c4f2429d93ce 0x4ba14ec29d0d32 0xb0c379412f8026 0x353e0e4899085e3)) (q (w 0x53439f8daf1291 0x268c1e78dd49c17 0x12642a14dd5936a 0x2b12706cae70866) (w 0x282c5924ac58a26 0x2fa64fa8a0117d2 0x26d44d183cf1229 0x2e6c700491593fe))) (q (q (w 0x245431683370c16 0x4bc6d48dd49c3b 0x2bc70e86230b3e 0x3544610883702f2) (w 0x2b9c21989ff00ba 0x382c0a6857f084e 0x2bbc4864da99c1a 0x27f44d1865f120a)) (q (w 0x36a26eac9b513e2 0xcda6d4ce0d0b22 0x36a2305c7030c16 0x5e40a44da99546) (w 0xec10084489c17 0x34ea70ec331065e 0x1d9403a4b4f969e 0x1ad40a6873c9a77)))) (q (q (q (w 0x1acc5b64e219b52 0x1522711cae70c5a 0xea712c5431c16 0x143438180e50bde) (w 0x4a469d80609c4f 0x35dc3264129823e 0x2946134d3b8bde 0x388c6d44e298a1a)) (q (w 0x17ec57789049c47 0x2bbe4ff89b51346 0xdd2715c39d06f1 0xf3c482839d118a) (w 0x27f44d189ff131e 0x8941ad8b4f136a 0x145c0228aef037a 0x175466e823118be))) (q (q (w 0x641e0824f0c9e 0x15fc61080ab09fa 0x123470685491c4a 0x10cc165805d00be) (w 0x36a40a684271c46 0x2b9c2c743c19c42 0xd7465343c18782 0xf02462c40b080e)) (q (w 0x5221e0c56b1b9e 0x378c6de84fd0b4e 0x2e94305891495df 0x130c426460b906e) (w 0x329e1718dd2909b 0x288266ec3c10c5d 0x7f402f8c3104a6 0x252421986290da2))))) (q (q (q (q (w 0x373c6f18aef0a0a 0x141600189a084a7 0xc3a577c5910a11 0x1743054c3183aa) (w 0x15fc0bc84330c52 0x94c2138de31b7a 0xf040a68cdd1b9e 0x1d14426854284a7)) (q (w 0x1b440fe861e8c17 0x182e2d0860a909b 0x1743648179025d 0x10cc706864b1aa2) (w 0x337643385e715ce 0x94c66e83c10c51 0xf0603d86d484a7 0x365a0ddc1cf0375))) (q (q (w 0x349468e80151916 0xa9432846d58026 0xd6c1894c8b8c96 0x94c2b3872099bb) (w 0x3496052803a84a7 0x7326d4c2d91345 0xd9c5c841cd8f5a 0x24ca3d6c4070816)) (q (w 0x5546544e2198aa 0x199e0a586669953 0xde41bb828f0471 0x1b8413286d89c47) (w 0x9de13b83c684cb 0x38b601d803d1941 0x31ba15dc2bb0501 0x88c2054c6f88e2)))) (q (q (q (w 0x51c5d242238812 0x5b437485ce9c5f 0x4a62c985450252 0x151a2c9cb5b1365) (w 0x5d4288454782ea 0x151e0be85469c63 0x262a719c0ab0075 0x26c271ac9b100a2)) (q (w 0x342a2c9cc250b26 0x196436d4c259afe 0x38de26284449a17 0x2c5271cc5910a85) (w 0x2e9271dc3511866 0x21fa71ec5490b1e 0xd346d68703035e 0x81c19741af85be))) (q (q (w 0x1e403a86d49b5b 0x389427e46d580ee 0x1012720c5151c7f 0x126472040fd81fa) (w 0x94e1298ae70866 0x52720c6b51b95 0x151c70e4df19be2 0x202a2a3cab1069a)) (q (w 0x9044194ab19682 0x2d061da8061071a 0xb041c6830b0449 0x74400a824703ea) (w 0x2b9c71c430b85c2 0x2d061708b409c3b 0x18b431483ab0ef5 0x2d042468d511722)))))) (q (q (q (q (q (w 0x13f406680c51c3a 0x2d06129814d19a6 0x335270ec2e11ba5 0x13f40628b411ace) (w 0x33743164b4184a6 0x33740e8883299bb 0x375a66ec2e10c5a 0x2a3a6b3c2e10756)) (q (w 0x28b470e807704a2 0x10cc66d805f19ba 0x5345a084f515ce 0x25345a0c25305c2) (w 0x151c3cf850c99bb 0x38346a8859f088a 0xb840a68ae70866 0x31466982531682))) (q (q (w 0x22fc488454789fa 0x20d43ff866909b2 0xe42f3882d1076 0x18943818dd3003e) (w 0x334c06285470c42 0xedc170842709fa 0x145466e82531682 0x2f8c56943b79682)) (q (w 0x126427b8d6b076a 0x94c0a682e1076e 0xede1268394876b 0x18e227bc3ad1add) (w 0x1a4c50045478ece 0x353c4bd47ff93f2 0x26844af8968905b 0x2cb4418483585a2)))) (q (q (q (w 0x5245fc01f105e 0xbb42f58df10406 0x15fc45f49118b3e 0x187a45fc4270656) (w 0x1c0a5a0c4c50992 0x22fc5f1c5eb05da 0x5346de812d0c16 0x774488460b84a6)) (q (w 0x336c419843300be 0x2b9c2c783b50c46 0x776129860b1c1a 0x182e0a686c517b5) (w 0x179c41982ef0e05 0x20ca45fc1dd04a6 0x4ac1ca491199b6 0xbb4126801519bb))) (q (q (w 0x7744338c9f117e 0x1820eec253029a 0x150c2a2848d024a 0xcac49c8910917f) (w 0x2ac44fe4d4f84a6 0x13dc45f4ab193e2 0xe341238e1089ef 0xbb40a684f69adf)) (q (w 0x2ac227bc2531a9e 0x7742138dbd872e 0x353c176814d1ade 0x94c27b89390b1e) (w 0x7741d8825283bb 0x7d60fa82ac83bb 0xeb41c682ed1065 0x5345198d7b048a))))) (q (q (q (q (w 0x381227bc1dd04a6 0x169c177812d1802 0xede17683b69803 0x353e2a483830ca1) (w 0x2f726b7c2ef1065 0x2c346cb4bdd85da 0x2442586ce411b96 0x5345ee8433091a)) (q (w 0x1826cbc1dd04a6 0x35bc1ca8245075e 0x353c2468d4f0a82 0x1c042a08ba8891b) (w 0x123624689111753 0x15064c48541076d 0x94c0ee84f7091a 0x37da0eecd97029a))) (q (q (w 0x7a419d8217055e 0x1c043478337108e 0x5344188b0d0e5e 0x163c219805f00ba) (w 0xec01e8e0d0afe 0x212453c807900ee 0x72453888530ebe 0x20421383b51056)) (q (w 0x336c31380390c42 0xe60ee825315ce 0x5341298bdd192a 0x179c67b865080ef) (w 0x2b9c66d85490daa 0x1dc0a6825317ba 0x12361c5865080ef 0x1c9c6f185a100ed)))) (q (q (q (w 0x193c35a803880ef 0x94c57385490706 0x179c36a403980ee 0x15045738cdb1a9e) (w 0x17da1c1c14d04a6 0x20ec2eb86691622 0x182c6008081003e 0x1dc1cb84270706)) (q (w 0x53412985410072 0x2ca201ccde30e42 0x49466d8c4f019e 0xed40ee89390a92) (w 0xe6706803904a6 0x163c6378c8b002d 0xa946f5806080ef 0x35cc1404081847a))) (q (q (w 0x12ec26486f2819f 0x5c16087ac83bb 0x36f4316814d0b3e 0x163c20f8077084e) (w 0x164401c841d0a92 0xb9c6848b408707 0x5c0ee826d071a 0xaf4040828083bb)) (q (w 0x2d021dac41f03ba 0x13de00e80170412 0x1afc379829b0c3d 0x184249864509ee) (w 0x76420f841b076a 0x188c0a68d73003a 0x10742c78549024a 0xbc214dc3830072))))))) (q (q (q (q (q (q (w 0x5c35f829b0926 0xe420e858f0b3e 0x774128429b8706 0xa6404041dd803a) (w 0xeac20f838d03ba 0xe0c311829b05c2 0x1524092858f029a 0xe420e841f00ee)) (q (w 0x7760e489788103 0xaea14dc1fb0559 0x243215dc3ad047a 0xbc64f889f71632) (w 0x18bc15f85910f59 0xe0e2cf8017029a 0x107c1c183810e05 0x10742a4858f0102))) (q (q (w 0x195c17840818072 0x187a178c9f113ee 0x2021c1c2a1054a 0xd3c48a40818762) (w 0xec631682cb080a 0xd1c4868a7b131d 0x27c44bc8dd50cbe 0x188c4ff89b513fa)) (q (w 0x15fc20483390762 0x51c2c78cb1084e 0x1dc2a4801b1842 0xe4040841d083e) (w 0x88c31743b1829a 0x6c61081471962 0x2042c7814d0762 0x168401c841d0a92)))) (q (q (q (w 0x163c65887268447 0x6c04082230a92 0x1012040c039083a 0x27ca111c2cb069e) (w 0x2042a143b18bb2 0x1432040c039083a 0x106c1dac01b19fe 0x20401c841d0b1e)) (q (w 0x14745c8840889ef 0x13dc38183810e0a 0x107c20e814d0a92 0xe062c880810072) (w 0x1c142a486671841 0x107404083811c7e 0x2060a680390036 0xe221c0c2c30815))) (q (q (w 0x168c00b43898a2a 0x2042a144f78b3e 0x309a01cc039083a 0x9041ca408185de) (w 0x204138424185da 0x14fc2788d6b0482 0x20601c814d04a6 0xe429e8c8b09ed)) (q (w 0xe42120c081083e 0x13dc11e82539ae6 0x14fc6b584990102 0x27fa11ec14d0072) (w 0x21344a442f185e2 0x18a4317857f05e2 0x26d41ce8ab085e3 0x88a2a0c98f13fa))))) (q (q (q (q (w 0x30cc700822504f6 0x1c0c193832d008a 0x109c48a850d01c2 0x2d7448a43278afe) (w 0x386427b82bd064e 0x106c2bf814d084e 0x13c40408241083e 0x157c2b38d6b0ad2)) (q (w 0x109c178823d0072 0x904040841f0836 0x22dc1da84328103 0x13c404085a30932) (w 0xb2406740818072 0xfc01d850e819f 0x126445b8508829b 0xe601c84f10102))) (q (q (w 0x152a040c5c70815 0x27c211ec0170256 0x5a120c9e9168e 0x1f2c15b42bd88da) (w 0x9c46b542b78ee2 0xc9e356877085e3 0xe02196c3a30e35 0x112464d438187ba)) (q (w 0x33d428843b5802e 0x13c628d8d26883f 0x2fe227bc6b91031 0xbc451945c79542) (w 0x10d45b3460b825a 0x49423380608dab 0x1402382c5450a86 0x2c1439847279ad6)))) (q (q (q (w 0x20661778ce28f5b 0x1512360c5a50d81 0xb9c6ce482b9ad6 0x112e40f844a9063) (w 0x207e1ce82d306e9 0x2b42393c0cd0e4d 0x2d1a41dc82b1ad6 0x12d4258887316de)) (q (w 0x211e43188a2896b 0x27bc4ed8c7b0db1 0x245606285009223 0x171a4c4cd930661) (w 0x150a1b8c89f06e2 0x2a84592854d1642 0x72467045c78ece 0xb7c1a3832e94f7))) (q (q (w 0x212c5508cf89563 0x12ac63c87f895a3 0x290c24382670286 0x34f4670880b165e) (w 0x1d9c55088a1036e 0x1fe2582c72f113e 0x9bc6834b0d895a 0x109c5bd80389623)) (q (w 0x2d062ac8cde9643 0xde01b80350c09 0x17da5b3c24500c1 0x1ab45eb4b7b8912) (w 0x17b443e41e783ce 0xe340928b6690fb 0x17142054b67871e 0x2fe635c82c307ba)))))) (q (q (q (q (q (w 0x31b226ec82709b9 0x1294300482791ee 0x280e0098a02894b 0x35ea600c72700c1) (w 0xf7c3ad4c219ad6 0x77c1974c2787ba 0x2dbc16f834717ae 0x209c1e788931346)) (q (w 0x242c46a83c90e5a 0x182a619c5871286 0xbb43434c6f85de 0x92c00946878bde) (w 0x182c55783950b46 0x3682305c12d05de 0x31e634388330bda 0x2c143978b710481))) (q (q (w 0x27c4351894311aa 0x5842de4b0593d2 0x2dc60ea828082c3 0x31ee1d982c7048a) (w 0x1d940dd868f1a89 0x31cc27b823c8377 0x144211ec5ed08e6 0xf467244f78076)) (q (w 0x36c28540298052 0x11cc43b414d829a 0x6642074c958bda 0xa02658c3671937) (w 0xa40e7c1cf0486 0x355a014c1d516c6 0x2a0467481290292 0x30b2094c05f0abe)))) (q (q (q (w 0x17b423984250faa 0x5435c8d3a96c7 0x1d22639c5ef18e6 0xb846124cdb8422) (w 0x26fa66fc05f03aa 0x1a9c49b88ff0aba 0x197c2e380270d46 0x1576550884b0afe)) (q (w 0x20ca42ac55f10a9 0x73e1228819039e 0x209c3a483270e61 0xc9e2c3858911ee) (w 0x73a40cc67b18f5 0x20646104937875a 0x8941a489a298f7 0x1ab45eb81df03da))) (q (q (w 0x1d24450877116de 0x250c48588d5064e 0x2d0447b85890b0e 0x1dc43568e0e8693) (w 0x20ca671c74918da 0x339602f876516be 0x3392619cc331c1d 0x13345b18c330d1e)) (q (w 0xd2444981b716de 0xe44ef8d69008a 0x19ec163812903aa 0x175c4e2825700b6) (w 0x31ec4da89fd13d2 0x30021a4c62d0afe 0x33a42a18e0d08d6 0xd262bf83491ad6))))) (q (q (q (q (w 0x19ec163823d126d 0x227a11ec57f1842 0x209c193810f1bca 0x384c2a685590a8a) (w 0x250c48588d50afe 0x161c4c789b505a6 0xc0c3e481a6864f 0x207c356813700da)) (q (w 0xe741e78b1f179e 0x38c419493785a6 0x7ec0fb8a3919ea 0x43c112854b155e) (w 0xce4181876f037a 0x2ffc05c8189008a 0x24dc4d181bf191e 0x242c46a857f19c6))) (q (q (w 0xe7431889e91286 0x16242c3825705a6 0x224c3b9889713be 0x338a071c88d0fda) (w 0x13345b180e30ab6 0xc9c44981b716de 0xe44ef85870b12 0x16c33d82c70252)) (q (w 0x242c46a857f04ae 0x175c31689c51286 0x38e4da898f13d2 0x31cc1e486551b61) (w 0x1ae4160824903ea 0x47c091875b1066 0x43c235847100c2 0x35ac4158ce90a86)))) (q (q (q (w 0x8f44da82d301c6 0x15fc3168349131e 0x118c18540e393fa 0x20cc6b48d1f008a) (w 0x22fc2a185010256 0x337c6b5882b0e0a 0x227c39883c918de 0x1a8c4fe857f0aba)) (q (w 0xb7c197412393d2 0x28540ef83c91346 0x215c44f8b370e62 0x48c4da835b0b8e) (w 0x27a435189fd0afe 0x1d240db84cc8247 0x216431c83a510ca 0x842094c65f034a))) (q (q (w 0x4a20fac6631416 0x5ac03687710f92 0x2cdc39884b10526 0x157442b889f0482) (w 0x250c48588d506de 0x27a435185d7138a 0x117a094c9f103ea 0x18dc39884b10896)) (q (w 0x2dbc4318a790482 0x10a44498895111a 0x26d42a08d0d085a 0x1a8c091898f0252) (w 0x175c07189f10cbe 0x250c4f489c513fa 0x38e31685251216 0xb2c1ad8d7f080d)))))))) (q (q (q (q (q (q (q (w 0x4a631a88268247 0x2d9a11ec1c31c45 0x90617383db1ae6 0x2d8c09285690a91) (w 0x2b346f8424988e6 0x308452985a3037a 0x1934238805b0caa 0x93452482ed185e)) (q (w 0x4ac639430b8bde 0x2152193c3b70dca 0x157c71c834995ce 0x11cc6b585b08897) (w 0x31e4419867b1822 0xf2430585418d0e 0x38c39787330d1e 0xb1c1cb81ce8abb))) (q (q (w 0x15346b5871b0cf6 0x4b45578c26839f 0x2c84124830b1066 0x175c4508b6f036e) (w 0x36ea185c55d13d2 0x1adc35c875b02fe 0x2c8412481cf0616 0x175c4508b6f036e)) (q (w 0x157444f8aa113d2 0x15020e7c62d13fa 0x73c3058833064e 0x2dbc0db8b210492) (w 0x27a42eb855d1142 0x17b42398c2c839f 0x1d941a788911066 0x241434783c91346)))) (q (q (q (w 0x92633d872f0e66 0x384c0ea8b5f0051 0x227c5b78aa116c6 0xb1c01c82491142) (w 0x35ac2b285690cf6 0x4a2014c9b50a9a 0x9264258aa1099a 0x2d8a185c2e91a05)) (q (w 0x11cc2a486671642 0x224c0db830b1066 0x20fc42b87870252 0x268c1a788910492) (w 0x235439989050792 0x175c03789431216 0xc9e4ef89c513d2 0x13bc03480090471))) (q (q (w 0x207c3d480a10236 0x15063cc82d31bbe 0x90c2f782e30375 0x11ac0308c111066) (w 0x24540668e2516c6 0x1f242a0898f0a02 0x18d447b876d0ea6 0x1fbc1248b21099a)) (q (w 0x227c0db8b6f1542 0x149401483271142 0x250c48588d50c62 0x27f44f485d700de) (w 0x277c31689c501c6 0xa60e789b50896 0x38c0148b0513f9 0x2142e040298a4a))))) (q (q (q (q (w 0x224471640e38112 0xa20ddc34f0616 0x20dc28840298ad6 0xd6c0ea8224839f) (w 0xb0c35c85c48493 0x112e169887a864f 0xe4a2a0c17f156d 0xa44ff455d85da)) (q (w 0x15ae04c80ba8053 0x53e0a781510621 0x35aa2d8c00313b9 0xbd45f745c591b6) (w 0x2cda305caa10e32 0x6c4106466796de 0xa431446a38542 0x2f5c14386da8053))) (q (q (w 0x1b9651b88750d3a 0x1cea01dc0db0075 0x16c39347058b42 0x17b423980768e4f) (w 0x5dc20f854a80ef 0x1cf220fc5a102f6 0xed23b2c6c307ee 0x1b0439f86c3083e)) (q (w 0x1dbe2d086c38e0a 0xbc2413c1c91235 0x1dbc01442f18a7e 0xfa4360875a8053) (w 0x524280476f87d6 0x123c2a548338a8a 0x5b40a3812e90ab 0x20ca097c5450b9e)))) (q (q (q (w 0x34cc38b41479bc6 0x22fe16284048b9f 0xc5a49bc35b1c29 0x42a51cc35b03a2) (w 0x1d12557c17102f6 0x11c443b4ab787ce 0x2c7e2ef8c22960b 0x1b4a5afc4c71abd)) (q (w 0x2dea5b1c07d00f6 0x130c23b4487890e 0xfa41f5875a96cf 0xa6014862896f7) (w 0x2fbe2a18d5d0a95 0x263a5afcb5f1a51 0x2d7c39f4c018676 0x159c46f4b5f8e76))) (q (q (w 0x308e67a8bee91bf 0x1e6a613c01b01d1 0x308e0148a511846 0x1d5a619cde11371) (w 0x15842a14c6f8cd2 0x349443f456188d6 0x1b2c15583b498f3 0x1cfc5af873b083e)) (q (w 0x157c28f84f8883f 0xa7434889f496bf 0x337e24e868c98f7 0x28021e0c07d0781) (w 0x832671c9f90d32 0xd044a94ce5854e 0x2d9c2a54cf78676 0xdb43864cf98036)))))) (q (q (q (q (q (w 0x16c44f14cff8a3a 0x19422d8c9e113b2 0x107a4eccc8b195a 0x3054272441f8d86) (w 0x25c71146c38dee 0x340e34d8a0e812f 0x38ba661c27f1985 0x11f43fc4d0782da)) (q (w 0x342603f8d488ff3 0x30ba586c47d1619 0xd3c6e14c2f8bde 0x34a613f8d7c9a4f) (w 0x38aa577c51315dd 0x17fc63d4d3b85a6 0x926162824898f7 0x33a688c2d31a21))) (q (q (w 0xbcc02340cf80be 0x31e02d80c6808f 0x362a2b1c71f0ac5 0x11246c6415782ae) (w 0xfe636883f88e3f 0x100215bc087056d 0x1cac01544018a3e 0x2aee6308aba8057)) (q (w 0x1f1a09dcc550275 0x12446a547c798aa 0x221415186531bd2 0x1cec2d58acd0c3e) (w 0x1c142f388b115b6 0x330c69448b18d8a 0x31ee36b8c7a98ab 0x2faa063c3bb018d)))) (q (q (q (w 0xfdc1fc45638ac6 0xdc632c837087f3 0x182a332c6a90cc9 0x189c67f460b804a) (w 0x2c0e581890499ff 0x1cfa5c1cb8316ed 0x2dec6d7476f8ede 0x1dbe3b786c11292)) (q (w 0x175c4a4c2d91891 0x141628289a49893 0x16ea694c4730ca5 0xfd439f45bb8312) (w 0x3516173832e87eb 0x15226a4c27104a1 0x360c2b14d4f88e2 0x26f64de871a9abb))) (q (q (w 0x152a6afcacd0665 0x34e42a24d6f8f3e 0x33d46b74d398a96 0x20e26b7c5090a16) (w 0xb04116483985da 0x112607384489af7 0x8b26bec65f1315 0x320a6c1c2c103f6)) (q (w 0x357e07083591abe 0x13da2b1c56314c1 0x24ec51344f7807e 0x1a32466c8cd1206) (w 0x8ba6c5c05d00b6 0x2f943994d8d808a 0x364e2ef863897cb 0x131e30c84c70c35))))) (q (q (q (q (w 0x365e26184bf0c2d 0x367630d8d210c2d 0x80c0d88cdd0c39 0x16d44f1461d8c32) (w 0x17a42f584f68b6b 0x5c00a84f699bb 0x3674210803e9b43 0x36be2a185450256)) (q (w 0x36c601e803f0c35 0x211e31b88470e61 0x36ee34986570bb2 0x36745668a3d0c31) (w 0x28cc42a889a9b7b 0x1a4c4e04855825a 0x19ec326489b9386 0x4ac69c467b848a))) (q (q (w 0x372e19d899e9b87 0x18626eac621153d 0xe5230cc2a1054a 0x13643ab4d499a92) (w 0x2e2e5c5872e9baf 0x1ec03a82ef1a91 0xfce1f98d3080eb 0x546f786d10c39)) (q (w 0x22b230ec5eb05da 0x1b243294de18b42 0x365c2108d9c9bc7 0x33063648cc09b2f) (w 0x17c22d3c5a7197d 0xe222f8c017002a 0x5c0098de5807e 0x1b045dc8de9802a)))) (q (q (q (w 0xf2462846c18b4e 0x1cf40f4833f10be 0x249400f882f011a 0x5c1e18d1d0da6) (w 0x140c36c401f9406 0x1cfa1e1c4d912be 0x7c369c3e90b42 0xb3c36085a7189e)) (q (w 0xda454b401f8e06 0x2c5200fc01f059f 0x5c65946c18b42 0x169c360801f176e) (w 0x11b44568d34803f 0x169c00f85a500f2 0x4c2d28aac803f 0x168469c4079976e))) (q (q (w 0x1c0c05780790036 0x33e2360c5a7003e 0x1694447873b0aca 0x7c05780790d82) (w 0x34d200fc7030b4e 0x169403cc73b0986 0x6417686d3002a 0x7e2d38703003e)) (q (w 0x17bc2f68bb71bc9 0x17c2057c01f0b4e 0x2bc00f85a70da6 0x16944568078815f) (w 0x2d9203cc5a7015e 0x7c2d38013176e 0x22b420f401f80f2 0x37a200fc01f0b4a))))))) (q (q (q (q (q (q (w 0x1e600f8cbd0b4e 0x7c03c85a515b1 0x1e629188ce803f 0x2be5738cd70ca5) (w 0x1c3220fcae70c9e 0x148c1b28a050072 0x334c06583650b8a 0x2b9c71f43658a46)) (q (w 0x16963488bd28987 0x2f022d3c1b71571 0x374a2e2c5c710e2 0x17a438145c785d2) (w 0xecc13783928be3 0x20da1d9c2e115a6 0x2fbc23b8d3900ba 0x27c432f89fc88ef))) (q (q (w 0x27dc6eb89fc8d83 0x37b4369c9c513be 0x22b61f48d30905f 0x27f2467c39d17a5) (w 0x2212492c9f70846 0x285c2a288ad02ee 0x280e5f086c50bce 0x2c1445683eb1109)) (q (w 0x1b145f085e71ad6 0x1b3c3f148859406 0x4ac15e84f7002a 0x15142a183f31466) (w 0x1e7c28842bd8b42 0x1c7c27d84430a2e 0x2f6c0bb83e70292 0x51a0a4c5a10a8a)))) (q (q (q (w 0x22b40a4860d1c62 0x150c2a28ae7057a 0x1a3c36941478b42 0x159c6f687050293) (w 0x51e00f81470a9a 0xfc23b8def17b5 0x5d422184411496 0x2b145408aef0156)) (q (w 0x16843f140ab8b42 0x36bc095861c857b 0x159c41743f38a8a 0x215466e83f30a9a) (w 0x7c15e868f0d9e 0x51e05581470b42 0x20ea15ec5a111bd 0x2d9c02f870305c6))) (q (q (w 0x142c220803f0a2e 0x331c0ba8cdd150a 0x150c2a28ae71066 0xfe38281470b42) (w 0x37b4382854d0291 0xfc2b3801f0156 0xfc35d8704807f 0xfc2d08884807f)) (q (w 0x102413b840c807f 0x51e06583168157 0x8ba0a4c0450451 0x1b6213bc2c703aa) (w 0x1712163c4d90d22 0x27f43b789f70d22 0x27c44ef89e9057a 0x168401f801f138a))))) (q (q (q (q (w 0xfce2908860857b 0xaf42af83490a85 0x195432742bd8b42 0x1b341f487448693) (w 0x13de26c8bae88ef 0x1514222817514ed 0x1b2c1da45c599d2 0xed615e85a1007e)) (q (w 0x1d6a097c07b025d 0x7c2d082bd08ee 0x187403f83b48c3b 0x16842e282bc876b) (w 0x171601f83b500fa 0x69c1d0813506f1 0x1f0c51285c105b2 0x211455b8a0f1346))) (q (q (w 0x1a3c34d869d0fda 0x1d5c216888d112e 0x19a459189250e2e 0x35ac2b3825713fa) (w 0x18c42eb85c50a9a 0x242c46a85a1057a 0x27a46f089b51286 0x27dc4ef84d9007e)) (q (w 0xed40ae801f138a 0xb3409783b4807f 0x37842b0855f142e 0x1dbc2d0803f057a) (w 0x29343fc401f803e 0xe744d9403f882a 0x34e2097c9f9131a 0x27aa15ec4bf0842)))) (q (q (q (w 0xde64f989f9163e 0x246a14dc2c10535 0xcda160c91f16a6 0x8061fb820105d2) (w 0x25c215ec2bd0a95 0xed64ed898712be 0x35fc13f8151078d 0x546203840d1ae6)) (q (w 0x9421fbc1ed17ad 0x17ac43f426f84de 0x15860d88208897f 0x36821fbc69d07ed) (w 0x9fc20545a18026 0xfc59645c584f2 0x195c36c84d109b2 0x1d9c66588a310ea))) (q (q (w 0x277c3498b5b113e 0x27fc4fb857f0a4a 0x18762c889f1003e 0x263a369c6931995) (w 0x3312382c9b51a22 0x34fa261c5150986 0x18238fca871a5e 0xc4443680cd04fa)) (q (w 0x37c2d0476f85c2 0x36c64b45a18a16 0x27642ea85fa81b7 0x18cc0e2479f837a) (w 0xbd41d288250ed2 0x17645928b2f090e 0x33840e186631542 0x36d403046639096)))))) (q (q (q (q (q (w 0x1c0421247e39afe 0x8ac16281da8ff3 0x18cc3ba422d845a 0x16ee2a985ba905f) (w 0x251410d80ef0601 0x214c50d875f0fba 0x2842077c2d11092 0x19b221cc4370872)) (q (w 0x1f5464a466d8cd6 0x38dc28647d590fa 0x369c052801b14a2 0x15e421940a589fe) (w 0x356c07484fd0036 0x5f4274879a9067 0x1454419883b80fa 0xa461488a5090ab))) (q (q (w 0xd8c1ab80a510aa 0x28ac38580790c4a 0x145414840798a2a 0x26a45bb89b28523) (w 0x30c40304855935a 0x21b62a68cc490c3 0x20ca43ec83b1ab5 0x20ce286850902fa)) (q (w 0x21fe5008ce30e5d 0xa44274807d1ab5 0x22b661b89a4910b 0x3e246fc62114c9) (w 0x30d450049258f22 0x28042c189d49407 0xdd61198374940b 0x231a50bc05b0af9)))) (q (q (q (w 0x18ac51548c789b6 0x269c34c8cfa9497 0x1a9431b4a4d933a 0x356430d46a588b6) (w 0x197632e8b2a94ef 0x2a06283817d1b39 0x2a1627f84991651 0x5c00a80131965)) (q (w 0x1200ac75b0027 0x12c430340179516 0x2f9a258caf10d56 0x4400946078cd2) (w 0x1d6e5db86cb0023 0x13e427e849b1a3d 0x2a2e0668a18950f 0x1d5a556c49b09f1))) (q (q (w 0x2ad255bc4d90aa2 0xa5c3994ab586ce 0x251447842978e5e 0x52562c033006a) (w 0x316a2d4c5ab0b52 0x1c65182fd027e 0x2a34490413f8386 0x1d3c22e8c469243)) (q (w 0x4ea16ec2db05ba 0xd2c6414a8d852e 0x38946e6854895a7 0x23e136808e95b3) (w 0x2bbe4fe8b8b13fd 0x523bfc5e70efd 0x102a35fc6bf0d7a 0x1522595cd7307be))))) (q (q (q (q (w 0x122c325411f823e 0x1acc2f386790de2 0x2d9624d85008917 0xd6c46d8cdf0d1a) (w 0x10125b3cc530c46 0x34840c6815b02ee 0x2bc30d86c70442 0x32d465685010836)) (q (w 0xc5c51c876f05ca 0x15433e8bc31626 0xd6c46d85e71432 0x1acc65d40af96ce) (w 0xd6c46d89370d1a 0x24dc6618b64831b 0x632110c35b0622 0x2d9c66080af1ac6))) (q (q (w 0x11411540af8bce 0x124465d84250c2a 0x6362f38cc100be 0x184115c0451615) (w 0x185a30dc49b0c2b 0x63430a463f8c7e 0x179c1ad8db10c36 0x33450c80cb018a)) (q (w 0x636057830905c6 0x54207817102a1 0x184401e87f908de 0x114162824903fa) (w 0x3340658a1900c2 0xb94171835b015e 0x30a439d403d9afe 0x1856380801f08f2)))) (q (q (q (w 0x151233ecddb080d 0x11e430e8567039e 0x183c3fc86150cfa 0x32c02282490c22) (w 0x1a2465a87e3058a 0x35fc01e86851796 0xb7c17082e306b6 0xf6312862305ca)) (q (w 0x32d40e7cad70849 0x124417282e30e02 0x92201ec03d0c23 0x2bc30780cb008a) (w 0x188c34289191116 0x2ba30ac49b0866 0x13d441940af9516 0x2bc5e587e30196))) (q (q (w 0xf424d88b70c2a 0xf616f835b0c46 0x1f8c13e80cb0c35 0xd6c24d8bcb0d12) (w 0x32c1158688815f 0x184434487e304fa 0xd6c55180af1796 0x9da057c03d031a)) (q (w 0x1f8c03080cb008a 0x634342875906b6 0x3632115c0af007a 0x127428080cb0612) (w 0xd6c34282cb0456 0x8ae057803d031a 0x1f8c06583090c35 0x2bc115849b0eb2))))))))) (q (q (q (q (q (q (q (q (w 0xf61ad803d031a 0xd6c61c8d7f10c1 0x32d401e85f0815f 0xc4418780c503a2) (w 0x1a120c6c03d06b6 0x188c4b6422b945a 0x32c18680450456 0x63401e835b0442)) (q (w 0x188c1658226831b 0x8ae34989f68443 0x74465a85e9039d 0x24540c683bd061e) (w 0x2bc24d8491093a 0x24a201ec35b007a 0x187c566818d82fe 0xf7c00a41cf95ae))) (q (q (w 0x9f61ef838c84ef 0x10922f8c5831605 0x352c31f44258882 0x2572308c5e70922) (w 0x13f230ac9650d26 0x142230dc0cd0ae6 0x14242ca850d1502 0x316230ec5e90882)) (q (w 0x1b24156463f8b32 0x80e00a82031aee 0xab61f583e90029 0x2f9a2f0c5e11911) (w 0x157233ec5511166 0x53c0cd455d849a 0x1d6643f89ea829f 0x1dbe6748a331969)))) (q (q (q (w 0x32d2430cd73071d 0x160c5c440c38186 0x236e6b98d5c90ff 0x1cfc6ba85ab0029) (w 0x24561f085ab95b6 0x270c4e38003137d 0x24a61f68c2a9233 0x11d249bc34f1565)) (q (w 0x25b632686530922 0x216a4dfc6c71839 0x10ac5124a33873a 0x129436c4a398e96) (w 0x1ae400a44a58d36 0x25405e469b8d6e 0x269a05ec0f901f6 0x2a0619e89ff0e12))) (q (q (w 0x2f446c08d9b1a45 0x32d2545c1ff0c46 0x167400a42ef85de 0xb9465a459b8b36) (w 0x29dc30b459d85c6 0x29de3498b948c2f 0x3702559c59b1629 0x197c4ba4b038586)) (q (w 0x16ac1f580149617 0x2c4e5a188728b57 0x2084036858d1619 0x12b625682370f92) (w 0x32d239bc3cf0e6d 0x17a46cb40b18162 0x2c366ad84fe9043 0x1424286883302fa))))) (q (q (q (q (w 0x147c200870a9067 0x116c6b844019546 0x136439a8ba09687 0x185a39ac89f1026) (w 0xb9616f82e515ae 0x358230bc659156d 0x2d9603e81930b32 0x1cea5b3c3cf0ad9)) (q (w 0x127446d4b898b2e 0x2e865308beb07c2 0x22ae455856714c1 0x32d2473c44111cd) (w 0xb925e0c5e90bd6 0x76a172c70105c6 0x76e3948b1d04ea 0x148c13ac36d1759))) (q (q (w 0x18941ab81da86db 0x256c19e899a83b7 0x1c045d88bc08e53 0x15fc21a879a975b) (w 0x1b6426c803e9763 0x1d9c439803f86f2 0x2b943fe885716de 0x15fc25a879b086a)) (q (w 0x28046ff89f30a4a 0x22ac4fc89eb003e 0x21d4252803e86f3 0x227c4518b6f0ece) (w 0x27cc1cc8b2d1142 0xde44fc89eb1bfe 0x22ac00f8a010a4a 0x22ac2d88ded11c6)))) (q (q (q (w 0x2ec45a3403f803e 0x2cf44f3837997be 0x37b414e89191222 0x27b416389c88733) (w 0x29e41cc89f513f6 0x22544468b6f10ea 0x33142a687171126 0x2d7c2d88ded007e)) (q (w 0x29f401c801f1156 0xfe55488ab0d0a 0xb842a684531c79 0x197c5688b250c6e) (w 0x1c3a163c7671542 0x13b435743998a3e 0x1d1c0298a4f0b0a 0x200c40487c10ee2))) (q (q (w 0x2b5c2838bcc896b 0xba417581ce8c6f 0x32340bf8d5f147a 0x73e28e8a070886) (w 0x357a31bc8910c6d 0x18dc0bf81cf0e02 0x14746468a070886 0x7245a441cf86b2)) (q (w 0x15ec607463785a2 0x454513457b8e4a 0x79c25882b68d5f 0x215c44f8217171a) (w 0x85e0f487b70fc2 0xb442eb833b1201 0x222c65b864a8963 0x1ff62a8887e8f83)))))) (q (q (q (q (q (w 0x1c323e0cae70f81 0x32c56748038a46 0x3242b484fc9013 0x54c13c806090ff) (w 0x224624e8409080e 0x32d2176c2ed05dd 0x32d2177c8b510d6 0x4a45acb9b11d6)) (q (w 0x1422009c5a907ea 0x65c46943f5987a 0x1d66502875891a7 0x3a2471cd2b1565) (w 0x6409840e98032 0x6e00d81308033 0x32d2049c0931969 0x29c65a413185d6))) (q (q (w 0x2a60548cb4814f 0x32d2096c12d1969 0x2fc65a40c18182 0x3960728cb4817f) (w 0x32d2093c1271969 0x31465a41218242 0x4c61748130818b 0x2b4a174c6c516d9)) (q (w 0xb9c49442eb85be 0x236e46d8a609203 0x1a9203ac12700e9 0x167463c46a58bbe) (w 0x24a60988e269223 0x3ba252c5d70949 0x13644fc40ef867e 0x146c64649e793c2)))) (q (q (q (w 0x12e42ca8508940f 0x5f46c844b9859a 0x1dd41e58374947b 0xdd616c874f0e96) (w 0x34341bdc37b103d 0x59c0b5837c8797 0x17dc0e18a388e97 0x339a51cc74d0bf2)) (q (w 0x32bc3974a4f8b12 0x1cfa283c57f0a0e 0x1032559c59b055a 0x26a21a8c19906a2) (w 0x314c4d88657167a 0x160c39788a310ea 0x30cc4db89b30d32 0x26b2567c9b9135e))) (q (q (w 0x30cc4db8acf0802 0x22ac4d54acf935e 0x26bc61989b7159e 0xce40208056959f) (w 0x1c2c4aa8b4f1a6e 0x83c28a8c4f1592 0x26bc4ca81e91352 0x12c4564898095a7)) (q (w 0x143421a8ae310ae 0x7a428a8ad301a2 0x2e644b589af132a 0x2b3e28a8a69159e) (w 0x24f2569c4270149 0x34dc32f81e901de 0x2b244d889951302 0x26dc28a875b14d2))))) (q (q (q (q (w 0x313c4aa896b1546 0x26be4d78acf1496 0x362bd800d0789 0x26ba1e2cd2f0f35) (w 0x394148457b859e 0x20de0cb8836935f 0x15ea525c59d0e05 0x15342614acf9552)) (q (w 0x130e4d685511356 0x26ac2c18aa71021 0x109c6624aa78d26 0x26a426c8aa71262) (w 0x31344d88acf12d6 0x25544d688ab0a9a 0x130e26189b7189e 0x26dc3908c550e49))) (q (q (w 0x153400f89ab0aa2 0x130c4dc4aa7935a 0x29742bd44c3954e 0x130e28a84c31366) (w 0x26c433483bf136d 0x1f64427895f121e 0x331405984270602 0x26045a78d37101e)) (q (w 0xce452e89b30a9a 0x1c1c312896b0e16 0x2b242bd84c30a3e 0x3121dfc4c30a3e) (w 0x15dc1df47d991de 0x17a406243bf8986 0x130e16f85c70e06 0x21542e3c72d0e69)))) (q (q (q (w 0x1a84039884502d2 0x1d5c44988971542 0x23d44db8d330b9e 0xefc2bd85ff124e) (w 0x1044d989ad09b2 0x26c22e7c9b91352 0x108c2ec85cf0eaa 0x26dc1df857b0aee)) (q (w 0x25ac1a08d370dae 0x313c4aa8aa51302 0x1d2421689a88b9f 0x17e418080b511ae) (w 0xe940db87730bfa 0x1c5c3ef88930746 0xefc45e892711ea 0x26041a089b70cd2))) (q (q (w 0x2d3c6278955154a 0x2a944b58d370b9e 0x28aa2e7c57b1552 0x173c4d987358c42) (w 0x11545a845cf8af6 0x1e4c3a3876d0c66 0xea43fa87fb0fee 0xbf418080b9016a)) (q (w 0x23d44ca8b4f03c2 0x26041a088bd124e 0x86c10f82b31532 0x214c3f9875f0fba) (w 0xd0469b895f1092 0x26c44d4896b0082 0x314c4d98aa91356 0x173c3898aa31156))))))) (q (q (q (q (q (q (w 0x2a944c083bf0af6 0xbba1d4cc4f12aa 0x16a439f42ef8bce 0x66455a43bf855a) (w 0x15ee3118cce88ab 0x17ea2e7c6ab14e5 0xea44da47558386 0x1fd62bf8ce88f27)) (q (w 0x1fde57886ab1809 0x1d2433681cb0bf9 0x1fee22185088cdb 0x5d400d48558a26) (w 0x5d400c48bd9c66 0x1aec54948bd917a 0x65c16480608d77 0x23d66bf8409080e))) (q (q (w 0xcfc4aac65f12b9 0xcfc4b1495d9616 0x1b024aec95d12f6 0x25764ae88ad1532) (w 0x524b5c2df1311 0x1b024c0c3e307ca 0x27024aec95d189e 0x74411049898cbe)) (q (w 0x26a61648d54932b 0x27924d6c56f1651 0x167c00a49b18cbe 0x166400a49b38b46) (w 0x166c39d49b78b2a 0x1c4c39a86c093cb 0x2eec0084a739212 0x35541f940119772)))) (q (q (q (w 0x26c653989b0954f 0x142255ac557180d 0x2b240524acf8a2e 0x1c4c55286c095af) (w 0x15e0e48056965b 0x294020829101a2 0x7a41688c4f12aa 0x29a4585895d115a)) (q (w 0x24244d88a730e1e 0x2cb46be87130d82 0x1c4c36085151312 0x255601c8b5e915b) (w 0x4e5de8bbb0025 0x14221a5c34b1009 0xa5430048059a5e 0x126466c42958c0a))) (q (q (w 0x25762cc8ccc8c0b 0x1c5c4c4c42710d9 0x26c64258aa10bee 0x26c2539c57f0f35) (w 0x215c1bc4b0b8bb2 0xce45194379913e 0x1c2c1d48b4f12fe 0x4e28a8013154a)) (q (w 0x2c2c0098379134d 0x2e644b44013933a 0x22b44cf87350026 0xde61ed8d448027) (w 0x1992519ca990025 0x199644988a11806 0x1d82585c5e70c89 0xcfc4bf437b86f6))))) (q (q (q (q (w 0x1c7a4a8ccf712a2 0xaac70b471f8b2e 0x20d4168899e965b 0x13e241ac1b70f52) (w 0x1846aa85c90926 0x1a7634e8d029693 0x386a5afc1550721 0x10cc27f4b6d8bce)) (q (w 0x16645cdcd5b184e 0x2ec628c8d3f0a1a 0x1824525c4411495 0x344c0548702977b) (w 0x227430484411783 0x28ac4a68c4f014a 0x18245e04bc38a32 0x106c45b888500ba))) (q (q (w 0x28ac4a68c4f1786 0x2c5e28c8b169783 0x2c5e58b85771781 0x15dc5d88d5b1359) (w 0x2c5c69f850d0b32 0xcb24d6cc4f0a32 0x61c5a1432d8aa2 0x2c5e07b80f90172)) (q (w 0x1e05d8007012d 0x1b8c130828b17e1 0x165400a40978db2 0x3844ae8c8f0952) (w 0x23445464bb18a42 0x293c2c18b77120e 0x247648e8840951b 0x1c6c38b826b1519)))) (q (q (q (w 0x9ae42088931142 0x223c00a8df51751 0x1dbc09689010a92 0x27aa3b7c64510d6) (w 0x23ac3b7490199c6 0x21ac4d7476f85ce 0x371a546ccc505de 0x23ac2398e3d15b2)) (q (w 0x2942546cc4f151a 0x4bc5c5857f17de 0x11cc64a82df0d1e 0x27e400f89fb11d6) (w 0x24a471b8a50825f 0xbbc435851501ca 0x15342b38d6b025e 0x1594120412f951a))) (q (q (w 0x6ba097c12f0ede 0x283467041af8986 0xbbe6f689ef13f2 0x31ec0d7829d13d9) (w 0x15946ca81bd05de 0x1c3401c84f90a9a 0x22ac1a68685007e 0xa8c60541af803e)) (q (w 0xc3c14082e304aa 0xee4157835f15ee 0x21d44228c651676 0x225444b81bd0392) (w 0x16d459284d90846 0x1a142a689551ad6 0x25f44558a011bda 0x27244fa85d9007e)))))) (q (q (q (q (q (w 0x3312140c01f13f6 0xa0445586850072 0xb8e167862a8503 0x298a261cc7b13d9) (w 0x5a4531476f8b0a 0x85410989650652 0x21146328b3b1ad2 0x724039881510ea)) (q (w 0x224c44a8897084e 0x2c945f4842309b2 0x1a5c4d68c350b6a 0x252c4be89c90d2a) (w 0x18942ff89fb1226 0x5a617185d91bda 0x133452785bb144d 0x225c0db81c7108a))) (q (q (w 0x2f9c2c1826b05de 0x241c6f685b50aa2 0x27444d6893f11a2 0x1a9c5bf89c312ee) (w 0x17640b486930d52 0x10f20b4c2e30c4a 0x2ddc07184130ede 0x2114227893104be)) (q (w 0x29044498897102a 0x38e02084d90aa2 0x1cec109ccbd0b51 0x5a4171868f042b) (w 0x257c552899082d3 0x203212fc97b036e 0xca4010c021085a 0x214c40987dd1262)))) (q (q (q (w 0x2d3c4a8895f14ae 0x2b245348991105a 0x251c46c865d0a2a 0x313c4b183a912f6) (w 0x2a4c4f3825f10e6 0x271c3ff86950e3e 0x1a3c0b489f90762 0x5a617186250bfe)) (q (w 0x154438b85831705 0x9ac4d689da84d7 0x22241d48a9313ea 0x1a3c552898b0682) (w 0x2dd44f789cf1382 0x18940b489f312ea 0xc020b4c2e31bda 0x175437d86451b96))) (q (q (w 0x72405984231c6a 0xd94291898b09fe 0x1dcc00f89f512ea 0x9ae4f787171126) (w 0x18545bb8a4f0b8d 0x225c550884504d6 0x25d449d89030e2e 0x27bc00f89f50d42)) (q (w 0xe46f685ff10da 0x27cc31289c10d0a 0x276a135c16905c6 0x5a4342826b12aa) (w 0x2254436871684d7 0x1a1401c8ded109e 0x9ac0b4801f0ffe 0x1dc40c4874885df))))) (q (q (q (q (w 0x227c19f8c0301f6 0x26c405989a10f12 0x14542da84ff035e 0x13344c681c712aa) (w 0x1041778a7b19c2 0x24fc5bf89c312ee 0x1aa4353890711a2 0xe46f686250d26)) (q (w 0x9ac3ff85d90d0a 0xa041718169003e 0x104076416982d2 0x1d7462789651066) (w 0x2a944c9895f10a2 0x272426c897d0a2a 0x130c31281690b6a 0x5a2076c9f513f6))) (q (q (w 0x3b654c80ed0802 0x24c4194878d0041 0x2144429875d0fba 0x16a2010c4d912be) (w 0x1a3c39e873b07d2 0x1a4c4e740ed81da 0x78441741af93a2 0x86c53489a101aa)) (q (w 0xd0452b87b70fc2 0x14545528c650392 0x24fc5bf89770082 0x1aa4353890711a2) (w 0x226c39586250d26 0x6bc37e86f9053a 0x9ae07681691156 0x38d422086091c35)))) (q (q (q (w 0x313c5348ac91066 0x9ac140c5150c4a 0x9ae0b480ed053a 0x19544508beb0b25) (w 0x26846328637106a 0x160c28a8a691592 0x25dc2ec84010b6a 0x6bc395862513de)) (q (w 0xa7413581691156 0xa0414e41af81da 0x6bc349816901da 0x19c459d40ed81da) (w 0x17ac06241698566 0x1a3c54941af8bd2 0xa066e784fe84d7 0x1454594860509fd))) (q (q (w 0x3b60768a2a853b 0x17ac2f480c5097d 0x31418842e38e02 0xca61ac880285df) (w 0x6dc4af8aa51325 0x66a1acc97d13f6 0x101c20781711956 0x2a6a0b8c35f077a)) (q (w 0x2c5c22780d1086a 0x257c428878f0eba 0xacc0b889930682 0x332c36e82af0562) (w 0x1041ac886510e6 0x136432b8c4f12ca 0x28ac312897d1392 0x244c4fa89fb01da)))))))) (q (q (q (q (q (q (q (w 0x275c4f1894b11ba 0x12c442b41719156 0x29a44d3808d0563 0x2b244c989ed0a2a) (w 0x27d403c897d0a2a 0xb1a046c17113f6 0x264c213835f0e4e 0x21c40db895f121a)) (q (w 0x176432c8b3d10e6 0x275c01f897d1392 0x28044f180ed0c0e 0x26b44fa89fb011a) (w 0x27ec59e89e282e3 0x225443a80ed1392 0x27ec500865902e2 0x2320b8c9ad13ea))) (q (q (w 0x52046c1710802 0x5c61c683ef07da 0x13f2159c1931655 0xac447c42c78182) (w 0x2a944c98a5d13da 0x10d44be89a70a2a 0x142c2bf8b768563 0x13fc05980f701a2)) (q (w 0x210c47c84410866 0x206c40b8a550f22 0x27ec26c844f1022 0x26b44f184350562) (w 0xcfc28a89c90082 0xac64be8965134e 0x1e6c286817d1735 0x22dc66243598a2a)))) (q (q (q (w 0xac61ac82b10a9a 0x386c7128c4d1405 0x106c52e808d0bce 0x33145948ae7110a) (w 0x27ea046c5150a9a 0x142c2bf8a5d16ee 0x1e4442180f701a2 0x206c40b80b3110a)) (q (w 0x109c24c844d1652 0x14544f189c912ca 0x2ed430340f7886a 0x297456b43b189b2) (w 0xec44fd84138a2a 0x15e42b28a0113ae 0x10d404680f7198a 0x272402089ad13c6))) (q (q (w 0x25f44b289a7067e 0x356c542408d8562 0x2343cd850d02fa 0x264a046c5150562) (w 0x2a6404640f78ec2 0x18ac5c0408d989e 0xc0405a874e8563 0x1bec2ee842d0ed2)) (q (w 0x17e448781691812 0x225c43c87db18ea 0x19a40e4834110a2 0x19cc33a8a228763) (w 0x18843bf443d850e 0x1d5c3478882889b 0x224a258c54d0aca 0xbb438144c38b4e))))) (q (q (q (q (w 0x130e26186068b27 0x169e4e8858313b9 0x160c50280031399 0x1822d3c5b10b4e) (w 0x26e213dc27b02aa 0x30427f40f781ee 0x261402389aa8b6b 0x11cc058404792de)) (q (w 0x47e0ac8155023e 0x556501871b1401 0x388a2ddc2df1bb1 0x16042db439b8736) (w 0x188c01444d189a2 0xcac49c85488b8f 0x175c0de84228657 0x76c16289ed045e))) (q (q (w 0xca44358a01008a 0xd5c2a685671ad6 0x7c046803f13f6 0x75416f8c2483b7) (w 0x2346b5856503b6 0x23ac06241db803e 0x75416f83130653 0x308c2bf89668c0b)) (q (w 0x15942a682411372 0x278c26c85671402 0x264c4fd89c90abe 0x18946b5886b0c0a) (w 0x2341ab803f03b6 0x7c0468709003e 0x7c5cc808c83b7 0x7c554808c8483)))) (q (q (q (w 0x21045b787d48c0b 0x167c45b85b7088a 0x35bc1ac84d90afe 0x278c01f85151392) (w 0x18144fd89ed0bae 0x9046b585650abe 0x7c046854d03b6 0x325420f85b483b7)) (q (w 0x20e44e48b3d0d1e 0x21cc44980f7048a 0x278c6b5803f0a9a 0x159c50086690abe) (w 0x2340ed83650a46 0x3de00f824113f6 0x308c26c853d0961 0x278c53e88391392))) (q (q (w 0x1f542da85ef0abe 0x109c5b785d71ad6 0x19a407b81b71a5a 0x27ec1b689ed1402) (w 0xfc0ed85230ace 0x3de00f808d0482 0x326c2068cc31b31 0x34320edc2c30332)) (q (w 0x2edc4f242418caa 0x388a1b2cb0f0d36 0xd0448d436d8f8a 0x12c66278b99122e) (w 0x24fc29ecaa111f5 0xb2c2918d8c8c13 0x1856387862706d2 0x12c452c81bd104e)))))) (q (q (q (q (q (w 0x12c64a18ac70c12 0x2fb2304c6311159 0x189638684fd0672 0x19760d380690235) (w 0xcf440f8a590bc6 0x1e644d08bcf079e 0x1db43a9812f0f92 0x234453a855b13a2)) (q (w 0x2cbc6fc89dd16fe 0x1c6c24488fb0422 0x2b1c550839d1a1a 0x2bb2097c4b10fde) (w 0x18544b44693867a 0x207c050865c8e1b 0x207a32ec3cf1292 0x46c03483d30472))) (q (q (w 0x1974386886b0126 0x388c08785450afe 0x1db43a987c90f32 0x940e481c30be6) (w 0x12c43f782d3037a 0x18c42448c0914ea 0x1c6c2a680770422 0x2a846868655073a)) (q (w 0x197464983028cbb 0x15340978ac705a6 0x3434456839d0e36 0x1c244b7465d9542) (w 0x1c19e83411332 0xe74169878b0606 0x25ba386c7ef158e 0x1c340de81c90c2a)))) (q (q (q (w 0x1db43a987c90f06 0x12c4108865d1186 0x12246048a75025e 0x22b4318839d0e36) (w 0x25c232ecaa11a1a 0x1c360de81c90c2a 0xcec4ad8c631335 0x1c4439447278682)) (q (w 0x1c9c4b886270e12 0x4bc32e870d0f16 0x253a097cac7073a 0xbcc4a88969067a) (w 0x1554339871c8cbb 0x207c12d81a118ba 0x25bc5e783cf0bc2 0x2a844b488e912e6))) (q (q (w 0x296453584b10fde 0x2b1c1ce82d30cba 0xbfc05989411102 0x15dc3878c4f0cba) (w 0x147c563839d05a6 0x14232ec12f1baa 0x197428f870b06d2 0x24d44e84051825e)) (q (w 0x6f430a412f93ba 0x25940468a8114b2 0x23ec4fd46158a46 0x1445638aa10c2a) (w 0x13e459086248c2b 0xb4c4f685d70c2a 0x3dc563884b073a 0x1443028051003e))))) (q (q (q (q (w 0x19a41cc89fa81ef 0x1c4c0468d0d02aa 0x3dc0288aa1073a 0x8c420f8cc480a3) (w 0x1ad439e83c9103e 0x554334812e82ab 0x1fbc1ce871b0a9a 0x343445680f70e3e)) (q (w 0x1c6a028c0511542 0x144550839d187e 0x1b2c15640f7803e 0x34ea097c6b50e7a) (w 0x55629686330342 0x377c11981130d5d 0x242c25887ef103e 0x3da119c05111aa))) (q (q (w 0xab602889f106ca 0xe6648588d51421 0x165c28988051511 0x343430482ac8c0b) (w 0x2edc6fc42ad9542 0x18261ce8aa1055a 0xe7455082ad1bf1 0x18563658ab2855b)) (q (w 0x3de07b8609055a 0x1852156c6c51711 0x207a23bc59708ee 0x5546644609834e) (w 0x1c6c68687ef05a6 0x27da0aacaa1073a 0x1a30ac53d00a2 0x1d4c3b687830f92)))) (q (q (q (w 0x12c43f782d30422 0x50468684890046 0xc0c550839d0e36 0x22b43188ac7073a) (w 0x1e1698aa11a1a 0x2d448588d719b5 0x1442588825000e 0x50468684890046)) (q (w 0xe741818aa10e36 0x1d4a003cac705a6 0x122425887830422 0x2a841ce871b1a1a) (w 0x5407284a88c4b 0x57403b888f18e6 0x43c296811b13a6 0x19763a987990a9a))) (q (q (w 0x1e94292880f187d 0x1f2432e8e230012 0x268c4bc82110eda 0x189405d833d0682) (w 0x22b431880070132 0x1e2c02884b10fde 0x195430a80b30046 0x5042a68d0d0912)) (q (w 0xe741818aa10e36 0x3272003cac705a6 0x305437a8c171986 0x1146c1400989c2) (w 0x26042068193002a 0x2464d40238596 0x1adc45640098332 0x2a8468686550dda))))))) (q (q (q (q (w 0x219c45640bb89c2 0x25e2014c6550052 0x1a6c0e486f30596 0x155c636823313e2) (w 0x1224134802913a6 0xe74686871b0caa 0x1c01284b11542 0x14448584a100fa)) (q (w 0x772014c4e10176 0x72400340bb8b8e 0x388c2ab8b328283 0x18cc62e87c50ed2) (w 0x17842eb8825099a 0x27144f481cb0386 0x274c0a089790c46 0xe74169890b0176))) (q (q (w 0x12c43f78aa11096 0x506003802500a2 0x1d3c41284eb0235 0x1d4c3b485f30f32) (w 0x34840ae8673004a 0x195466780450452 0x25e4165890b037a 0x1d3c2088d5683bb)) (q (w 0x522119c90b004a 0x228439b89e903fa 0x35400a81a716e6 0x46c0ae80690e96) (w 0x155411987970f8a 0x6f4179836f08f6 0x153405989790596 0x68412d81dd0e3a)))) (q (q (q (w 0x268c5e783cf103e 0x2ffc2f182ff0fde 0xa40a08ac712c2 0xb4c2588051000e) (w 0x20920a4caa1073a 0x7143a7852d0bb6 0x77438e81490ed2 0xf3c40f81a104b6)) (q (w 0x1fbc55089a3179e 0x16bc00380250962 0x2ffc48581410052 0x2b1c1ce82d30bc6) (w 0x8a0a4c05112c2 0xcf40a44023869e 0xa44bc80231346 0x72402889610282))) (w 0x23800e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,69827377897575),(2,1144037462735388731),(3,1878069768050090020),(4,72846340934455336969306265),(5,15089733908562725355524),(6,16980467893),(7,12986944727638283100185),(8,17114800369),(9,9187564044872628281398),(10,13825851550),(11,76775054542658520262819899),(12,981874339568910491),(13,981891931754954907),(15,2089179),(16,10323048542368947423552087654290205959806508990468),(17,1032514838846358380813681647669),(19,23891640325),(21,9150157052351189786665),(22,12080996517),(23,71939757146614470708412578),(27,196819494387719),(28,129758010237125),(29,106663500783767),(30,130307631521961),(31,1121528264315855017),(33,145138219417609),(34,1245321),(35,72543592795062385859616858),(40,1878137942200246325),(41,15089778950057228369924),(42,139104127639741),(43,138665909085562366276973805576),(44,1720571878760570927),(48,13691617436),(54,14942214005766452543494),(55,4685936919366223913033),(56,810733705035440277),(57,3449113),(58,8633950029289935356063),(59,1062978719441445059),(60,16980582569),(64,8302030243598664433840),(69,1376393),(70,139654688211070),(71,1080961229026320552),(72,1657393389933035568),(73,13020446739),(75,61146779985810572598452726305787084804),(77,1270064574820999191),(79,10404224894390134603803),(81,128149162370373057381564435),(82,9187514495382062530712),(83,106663500800149),(84,106664641708181),(85,76169337236240345477677212),(86,819753549076562071),(87,112162334195881),(88,7158138430403755819156),(93,9150670556177935802405),(94,693329839947635904386722635784),(95,873787398689071253),(96,106663500783765),(97,106663500816533),(98,106664775925909),(99,99517077889177),(103,8892393595856011739300),(106,93696436745360302324047897),(107,1252017190694215698),(108,285878490688016073626736040033316445072090396727754756),(109,8781690601870007148695),(113,170159960976380090346943807326124696215577),(114,106664910143639),(116,819744752983539863),(118,136905305702511),(119,107898658781167084682641433),(122,11363613216609780801565),(123,1878141240735129653),(126,57430913236225699318259861),(140,855784546461147305),(143,4766908531723662293540040319647894),(144,873801142919995547),(145,1085479673134489769),(147,873801142920011931),(148,517250301749800934404749589343792422502404),(150,986394983572717723),(151,17114734827),(152,13020618931),(157,3925101312243646365339898694696243487249055748),(159,51176819439514443145693861434781466628),(162,130869614444426742494085140),(163,846777897163456665),(166,999917877552496793),(167,67706635115487758793293976),(168,9298226478424239046832),(170,8458747766896228594844368094937092),(171,72543851211628798138359957),(176,106389051217826614904086559),(177,7748194934382456952470509958856710),(180,111225787599524400567001129),(184,7600905337914900496554),(197,990896383975678105),(198,13289119903),(205,1008894837821505688),(207,195720317820963),(210,1342104577746755623),(211,1342130966160039973),(212,126034132481866612198375459),(215,127008828203157),(219,3449189),(220,11946778787),(221,106665380077737),(223,136345817628696),(226,237712598388855283939478208516),(230,1541591888941272553707278082113540),(231,136904701304985),(235,94569275629730),(236,98967322140834),(237,72846082662024456281907353),(241,1612349146650714147),(243,1612358492499599401),(247,10846928735012546469922),(248,14647174186978827886626),(249,202318529044497),(250,68726657818669),(256,1148518522038804630),(257,71032915225967506482290846),(260,819750800968704162),(261,1035923583082487970),(262,1035927981531652258),(264,208915598319661),(265,17114652895),(266,17114710247),(267,566250962322759596926608412179355490615302),(272,8892371076208338976932),(273,8892186430823579590816),(277,1117024657506951275),(278,70124486750208470048587912),(286,52178243255081260602010120081843200026),(287,824258248886730900),(288,1711498158917771317),(292,815246651652620424),(295,71335294344902343740719266),(297,918838790138970266),(303,127248740794941544766251115),(305,14021182889409192509485),(306,1657386792661942317),(309,17114292335),(311,1053937981793280162),(312,855786745484386458),(314,1121523315305160857),(315,113262516986030),(317,112162870960277),(318,846779546229620895),(320,121510531973268),(326,13171470721219056558121),(328,136904634310806),(330,1612345298024710191),(331,210015244501039),(333,72846562137745039782396073),(334,16711966868),(342,140203505017057),(344,9187559539076259831976),(345,1013422078895194271),(346,1369121227842879528),(347,33852800861986789043453958),(348,1369155862660481064),(349,1062952328142102692),(350,1053964373293850778),(352,1333164457022914577),(355,990910678297755801),(358,131955422773452),(359,2039977),(366,2433861836607928409737972631427313985704641059885557006340),(369,1040456320841851048),(370,1044962119291134120),(372,1148547663124029642),(373,104465887043737),(374,13020651699),(375,7158183478496469598370),(376,8228243272801384358066),(386,93091900048575592447320089),(389,855785096552456355),(403,8892389113150460780705),(404,1058445430181085333),(405,70730278001244871763181722),(406,14020088499305101828141),(420,1071985917487825005),(421,846777347407757465),(424,1013414382045364377),(425,8892344074404938490016),(428,1121508470690332824),(434,140203907703009),(438,8032611661429480801512135193804826),(440,948299853193923863182257569851),(442,28683162828666156985474082927229408600369316020228),(444,102816686727334),(445,4612100383681926307882),(446,94909827262577441050689562),(448,1085470876840091808),(449,1040455772025512107),(452,1121516717027475614),(460,614041835974208503625103327248),(461,52178243255080958149180773441946755098),(467,188185324230183448801647394820),(468,16711630906),(472,582584183648233256404923319087999226003460),(473,7527113854721228750996),(474,107603032030833776471711840),(475,1058450378587398298),(479,17114448046),(480,1144046262788341919),(481,279807698323514002842111615017),(482,140204444467351),(485,4612172441275964235818),(492,193137688850243785514731831302),(505,123709958095001),(506,1148536665524428974),(507,1612350795918270511),(508,1148544913539260591),(510,16711671997),(512,16980582625),(521,136905372500120),(522,178125917454405),(527,130857655902378),(529,563012082405703716),(530,1040455772294119619),(535,1459208065542299714),(537,13691822274),(540,17115291237433247915540746219387142148),(541,1085496718383702214),(542,309518863765905184234452156420),(546,126457663250626),(547,231452701007907),(548,113261980008599),(549,1860040527677186101),(550,1121528814138876070),(554,1085491218006483097),(556,98966449619093),(571,17114685665),(576,22012264465),(577,1121500773102297254),(579,195719647174733),(581,8892389116999288594608),(582,71335294344902343807885467),(594,13578415989046484197455),(596,100617059377302),(598,172879228499638258845803380607088704225286),(599,4605276765550311644441555680910001317462802438),(600,1878069768050090001),(602,2121217031292210508619400947748094243642788652831612125188),(603,13577375657530682105897),(604,1080987620124270796),(607,69823841733316148160954516),(609,4612194981816639905828),(611,1044962122311262374),(614,1603350193397932105),(616,12987016787981905911887),(617,1333096279584350215),(619,1657386792662081613),(621,15532644931812305838116),(622,14315177848892333588552),(626,123159329751244),(627,131956429430988),(628,126457663250629),(631,1801489334542024722),(632,123709957996697),(635,13577366650333441040457),(641,3023205),(642,9298239977124264730678),(643,115460939186895262470824063),(670,1878069771674017845),(672,122608164405407),(675,15385080012813586153514),(686,1058449279075770522),(688,819750801170038951),(689,1139547607674609832),(693,1243039128766054421),(694,38388006895682099480059957),(698,139103322218668),(699,16711950519),(701,1085498367919579305),(711,120960977551519),(713,15168192699),(717,140202833862830),(718,13020602547),(720,999917878357901465),(722,37783101313565410609201212),(723,628949711139082007741574668383),(724,17114587310),(725,140203236376750),(728,9372081028507381792864),(730,972885284671996057),(732,12987232960764153921616),(733,103366375415972),(735,32154429971678521008880133346533593942607945318404),(738,130304879992992),(743,13208440770560141156425),(744,9187491980683802968255),(752,1878057675569782834),(754,1085491220020134095),(760,14056990994651775721527),(770,2089185),(771,1711436585461620827),(772,6369414465592881451719680963493925),(773,567611759402302399128611075080575586181136),(776,8744815164409612288203),(779,37783101322572609461379145),(780,1044962122311000235),(781,123709555122333),(782,1044962122244227267),(793,14647124667723489001476),(794,208915598368813),(795,3984938117768413618217),(799,1013430876934635679),(802,15168135351),(803,72241988714110318246510746),(813,13577312605488443662409),(814,1520415935708765019570783045742992727552401705441752645636),(816,111225861386506745001287753),(817,1032479775643905712903782711300),(818,571695480457185759645476436605634275753988),(819,1896085269292834854),(822,7870456373679777930733653311225860),(827,38387453493361539474391072),(829,8892402629447102455981),(830,37782916796577929981739082),(833,1085495069049110735),(834,138554573168874),(835,1071985916682657955),(841,38386863026392951834222614),(845,132507192090782),(846,118478899786350502980222982),(849,126456052408487),(850,13355929156956256428111),(856,2555858464789129534723152861593606),(861,140203907670203),(863,132507192058014),(864,138555110015085),(865,8892393620598446194864),(869,17114685647),(873,1630372891680661578),(874,1612398075589779559),(882,1914091971288031279),(895,237501088940082),(898,74960263815619088436625428),(904,16712007833),(911,17114800353),(922,16712081639),(924,14462675240287337824262),(929,140203907596463),(931,14351864145614343290884),(932,14315015698961427202052),(933,94909827262577443265282079),(934,1769969080590188548),(935,14647012050793696116740),(936,10219793473103403728900),(937,14794631044877875544068),(938,1603335347977494563),(939,4612194985665668808784),(940,945862966101816062494175625313),(941,17114800363),(942,3514697),(943,3547433),(945,3252489),(946,140203907276975),(947,3416427),(948,14610163604140780027908),(949,14794640053176776130566),(950,14942204997467551956996),(952,14351918195407746891782),(953,3449141),(954,14610172612439680614406),(955,124825206662251983023669283),(956,130869835760325128897200163),(957,8892186430823445373088),(958,127243058301481241373081635),(959,1085496718383702182),(960,3252501),(962,3252503),(963,12987070831177568460873),(968,3547417),(969,1523770),(970,3219739),(973,16711925958),(974,1837518131560988690),(975,107603105867361763047284804),(976,219908366032931),(977,188180185373013794954013704196),(979,233103042428978),(980,231453774987314),(981,309514631529470910843974991898),(982,4686036005156035461182),(983,12987079838375816536096),(984,1117021365884412015),(985,3252519),(988,3449129),(989,3481897),(991,1477242806694649861),(992,9298240007917839073477),(993,3219755),(995,4259959620605676836568078430263458231425744900),(1001,140203236384958),(1003,8302025743848535490655),(1004,129205636866197),(1007,37782326334113491792052260),(1009,7527100343922078220436),(1011,1071983720075387046),(1014,3383611),(1015,3416379),(1017,3383643),(1018,1058466873409560671),(1019,14094924830806597451855),(1020,909835989534924979),(1021,127008492945615),(1022,4686036005156035502171),(1024,3416411),(1027,3252549),(1028,100617461989529),(1029,1603407919570575428),(1031,15101296788),(1034,3449161),(1035,3481929),(1036,8892389092256921264297),(1038,3187019),(1039,11585118262331840045098),(1040,1044962120767660190),(1042,229254751731762),(1044,14462751801482010001480),(1045,122060488933530),(1046,1135006073419169829),(1048,103366643867802),(1049,1139529466269581464),(1051,1013412181545541783),(1052,15772115107),(1053,1121522764274196631),(1058,3514721),(1059,38387453542908282603651134),(1061,3416421),(1062,9408879933363896836265),(1063,3481957),(1066,127008694321359),(1068,563010433741979690),(1069,32644797429120939409686569),(1072,918838790139035802),(1073,3481963),(1076,1603350193733214249),(1077,15772082339),(1082,3481969),(1083,1071985919098699949),(1085,227055728476210),(1086,75264118660593764871102613),(1087,120411020042393),(1091,37782916629923850497703956),(1092,4612194957624632320041),(1093,9298240007917838835907),(1095,120960977592474),(1096,1067474620473901240),(1102,14497120413),(1107,4612172461069388365874),(1109,2072795),(1110,15704498285),(1111,9298167939327409619140),(1112,17114685671),(1113,14056842373115293614154),(1114,1058470169394167970),(1115,13691838661),(1117,1896077572711030825),(1118,119857237680279),(1119,7010609525906256240800),(1120,138665304511909035328179175432),(1122,67708000215087108846911646),(1123,4612172440176251281444),(1124,14093884491596361588791),(1125,16712007737),(1126,579387977797812130688010534940),(1127,37783101322573158076080181),(1129,8855450586257519378589),(1131,1751954682080706564),(1133,1139547608614158523),(1135,136905372786869),(1137,140203504967863),(1139,130857454854339),(1141,15772180658),(1143,15772065955),(1145,14496292935),(1146,8892344065607100465333),(1147,1711436584387567645),(1149,1711436585461309493),(1150,6653254344321361733551337922674729),(1152,9372081028507380973679),(1154,1720444882952609847),(1156,131957099831405),(1158,195720318378052),(1159,1603340845535633449),(1160,7158165462447820128407),(1162,17114652859),(1164,1135039062928777288),(1166,1589814653826400264),(1168,93699720585582987004280887),(1170,15975132587005468393480),(1174,855787295844262058),(1176,12101424440460393652249),(1179,102816619503766),(1182,1603340847884443689),(1186,11437233557519181594646),(1188,4685914399168258334775),(1190,16711950517),(1192,819754098428944425),(1198,123709555138719),(1199,1603343596931948585),(1205,927842690590482582),(1206,71939757254718455763452074),(1216,13825990839),(1220,16710869061),(1226,72846303856305310170136739),(1236,132506252452017),(1238,2040033),(1239,9187514484936567873698),(1240,1878137942200647778),(1241,14967070894),(1243,15101321390),(1246,37782326334113491792052244),(1247,1058472921193373862),(1260,8707921672961711882405),(1267,9298240000213807407177),(1282,9372081016405639307359),(1283,123709957791897),(1284,1071986469458452675),(1285,3121509),(1287,14462598659850004201478),(1289,2089281327771555914135819929124868),(1290,1720444884026351671),(1291,9298167940976811278509),(1292,139104127639708),(1293,3383607),(1294,188186834760201105790816354310),(1295,1062978719374139562),(1296,8781505959233624285350),(1298,14499483139698522718212),(1300,8781708649255677542556),(1301,2040040),(1302,15772475570),(1303,4612100382032457539620),(1304,93695551328666912121307177),(1305,1121528814070898742),(1306,8781690615065019236521),(1307,3481959),(1308,65305546098163960627262069445190795268),(1309,1720444883153936415),(1310,1076489519061786775),(1311,3383659),(1313,1630371791967707210),(1314,1085496718316355754),(1315,1630365194897940522),(1316,1071985917487964323),(1317,127008761241781),(1318,945862965289898050143017197622),(1319,12987079838376688607257),(1320,16711925910),(1321,195720318345252),(1323,126038486129648487354482724),(1325,16980476085),(1326,136905372786904),(1327,1121496924677259414),(1328,16980345019),(1330,16712007861),(1331,38387453335714659312222246),(1332,16711876791),(1334,15827743316089871400992),(1335,37782510954696407830143008),(1336,195719982514212),(1337,16711729247),(1338,1711436584387829820),(1339,38387564223372723652878391),(1340,3383679),(1341,1603350194001715241),(1342,16712007849),(1343,16980213949),(1345,1085470876437389472),(1346,136903694852244),(1347,1067474072462786715),(1349,8892371076209278599337),(1351,855786745685754026),(1352,14056855885013754445856),(1353,17114710203),(1354,16711606453),(1355,2039992),(1356,2039991),(1358,16712007864),(1359,16712007905),(1360,3416445),(1361,2072817),(1362,2039989),(1363,123709957701785),(1364,16711999657),(1365,120960776249539),(1366,130306893611213),(1367,7969853728537095381128),(1368,104465887043750),(1369,140202833723566),(1370,1711436583984865309),(1371,37783101322573159217193033),(1372,1603350194404778020),(1373,500914421684394360923036200985188322295812),(1374,855787295844245658),(1375,210015244378174),(1376,1139543209426747568),(1377,71939794188723605458084010),(1378,1396215943801511943),(1379,3416373),(1380,16711876789),(1381,210015244394575),(1382,113262516822174),(1383,14899789977),(1384,15385413319322950934635),(1385,9187514495380988559429),(1386,1724931989905834016),(1389,17114652879),(1390,2924841),(1391,8781695141208057634985),(1392,1612358493171146790),(1393,196819494158374),(1394,1612358493171146822),(1395,1663173),(1396,139104396091548),(1397,1121495824964288660),(1399,76776087821495289244254268),(1400,1720444883556876367),(1401,14765719755),(1402,136901748498596),(1403,102816686710948),(1404,7010609525906390458528),(1405,1085471975949017248),(1406,1711436585461260333),(1407,13289054361),(1408,1711436585461309485),(1409,1085468677548400800),(1410,8781708649257691111597),(1411,16711590041),(1412,17114579143),(1413,129208119943351),(1414,7969876245435653488791),(1416,11476992165),(1417,202867143884836),(1418,17114579127),(1420,1607854893543809118),(1421,11437553315291882373142),(1422,70126220762173494508462216),(1423,13355951675504417628234),(1425,563012082405703748),(1426,208915598762076),(1427,17114710199),(1428,16711909524),(1429,918837140133249183),(1430,131405465510039),(1431,208915598762044),(1432,1008898684031033397),(1434,1603340847549096009),(1435,1612358492768493606),(1436,16710303751),(1437,13577312604388260913200),(1438,13577312605488510935113),(1439,11437260581316170539030),(1440,208915598680141),(1441,17780270328602092265278209970992627716),(1442,209464213651492),(1443,1612358492768493638),(1444,1013431976445968540),(1445,210563725279268),(1446,1053968769662468258),(1447,102266796671027),(1448,7018411948854286449054533474811925),(1449,1333096279584350225),(1450,14021128846211247677481),(1451,139103120875722),(1452,4685981960310501392457),(1453,1720444884228071518),(1454,15168102581),(1455,7010605014608973611157),(1456,23575750731575332442406918),(1457,1080995317913796767),(1458,131956496597151),(1459,38388006895682099278700597),(1460,1612349146650828835),(1461,1720444884227596335),(1462,1058472920522178747),(1463,3449191),(1464,71333560148283137287602345),(1465,3449143),(1467,12987016787982040137801),(1468,13208364209366475661353),(1469,140204377227455),(1470,572015983461122086),(1474,4612122919274463854624),(1475,209465488818270),(1476,17114710241),(1477,4686036005155095937084),(1478,115463853326510728799469599),(1479,7969822201690503454856),(1480,123156108107928),(1481,3137905),(1482,38387564232380472663433271),(1483,117572721930475793989894150),(1486,3547447),(1487,752757008528485587979675664392),(1488,140204713124027),(1489,8781695141208057520291),(1490,837767947586076827),(1491,10920972421984172711972),(1493,1121528264248836281),(1494,1040456321110311093),(1495,1657393389933281360),(1496,123707340431513),(1497,1891580569482674205),(1499,17114685615),(1500,17114734767),(1501,17114734799),(1502,128108608413877),(1503,106389051217826614434390085),(1506,16711671967),(1507,11363464594523139973140),(1508,16644915299),(1509,131957302050973),(1511,11585127268431583174682),(1513,4612194985665668710460),(1514,4612194985665668546608),(1515,196819964190758),(1516,8670987641972017627331),(1518,1058450378654703779),(1519,1720444883825385566),(1521,15503679651),(1522,4686036004055584063548),(1523,1711436585126076507),(1525,16980476091),(1528,188181697009966716149051817988),(1529,14020088508102268952667),(1530,16711950520),(1531,1085498367650930864),(1532,72846451614928575588163759),(1533,13577366650332568428592),(1534,1720444884228071486),(1536,1116991667460038697),(1537,1720444883153903647),(1540,1711436584387518493),(1542,17114603710),(1544,132507057873052),(1545,16980385980),(1546,1085497268139319472),(1548,846777896827855001),(1549,1013428677374501024),(1551,127006143865001),(1552,1058467972921122988),(1555,878301993499820183),(1558,8892402629447102578844),(1559,8892402629444485013660),(1560,6936804533563976687785),(1565,1333096278779002897),(1567,1117015867520950365),(1568,13577312605487772540976),(1569,11437260581316170539046),(1570,1720444884227678255),(1572,4685936917166395187255),(1573,69520245219352135603650710),(1575,2039961),(1577,2072811),(1578,16712048829),(1579,125736254805352517990801458),(1582,15121510078609214046209153087049875460),(1583,102266125508775),(1584,202317723713553),(1587,1148548761762881719),(1588,12550856857),(1589,1022421581367271574),(1590,21103076649220553042591711637287256068),(1591,563012083211010128),(1592,123159329734855),(1594,195717969240100),(1595,38387564200849228897681481),(1598,15121652085187000624538223610226065412),(1599,13208440772759499759657),(1600,1720444883825385534),(1601,855785096552530073),(1602,855785096552530079),(1603,14765555865),(1605,1062978719843958959),(1607,14899667097),(1608,1085498367919390893),(1612,1720444882751307807),(1613,1013413282600845465),(1615,1062978720179380399),(1616,855784545857093782),(1618,1148547113099509926),(1619,15503630499),(1620,104465417085077),(1622,102266259726501),(1624,1013413282063917209),(1628,995399983804268701),(1630,17114652847),(1631,17114579103),(1632,8671014676765800259753),(1633,15906611389),(1634,16711909572),(1637,1630365194897940554),(1639,1085498367919587497),(1640,107605761446326966176481300),(1641,120960776052889),(1642,15168135349),(1644,15235383493),(1647,1135039063399309484),(1648,195721459228708),(1650,1035932929870848162),(1653,10921215616363648040968),(1654,1720444883556614191),(1655,1040435979809603753),(1656,1720444884026318895),(1657,1720444884227645487),(1658,15436701895),(1662,4686036005154961473596),(1663,136905372278937),(1664,878300893853974677),(1666,8781713157805590405283),(1667,102266595188891),(1668,932356736383549611),(1669,13577366650333441122352),(1670,1711436585125765173),(1671,1720444883556900943),(1672,4612172439626495467540),(1673,810737553594581141),(1674,100617462005913),(1675,12987079853770187432016),(1676,11437553315291949621286),(1677,1116993324109840424),(1680,131405465313438),(1682,106663500767381),(1683,100617059377312),(1684,8781708649257691013290),(1686,195720318345284),(1693,11585118260682169860122),(1694,4686036005155968368732),(1696,1873567271356948535),(1697,106663500832919),(1698,855786745887121574),(1699,860287595661549730),(1700,70729171052474814881349786),(1702,16711876777),(1703,1058466873409659034),(1704,120410282213530),(1705,210563859537958),(1706,15101305004),(1709,819742003801809045),(1714,140204377366702),(1715,12550840473),(1716,13154820249),(1717,14832853164),(1718,269893900405549592242462785540),(1719,8486502193434690240664),(1721,13691756731),(1723,1058459173606678686),(1724,6936804533563976655011),(1725,72846340749790159054356616),(1727,13691756725),(1728,8523224525002509721750),(1730,123706602102932),(1731,1878069771338784859),(1732,8302034732903566688414),(1733,138554573168797),(1735,1040440927007817886),(1736,1076489519061254295),(1737,13355938164705535516714),(1738,112162468438180),(1743,100617260679327),(1745,6789190041979778793608),(1746,9408717783985095516313),(1748,136351656140851),(1749,6789194545579406164120),(1750,8523251547150365376687),(1753,1040453574210207897),(1754,6936804533563641110676),(1755,14765432985),(1756,127006949154995),(1757,572019282264277054),(1758,8560329705973794463902),(1759,8892371076208338976904),(1761,70730351788226114873680031),(1762,1135019818724311220),(1764,842270998262964375),(1768,918833841732616340),(1773,1144028117624897718),(1774,1612349146919657510),(1777,8671010170415783207082),(1779,9372063014105919160488),(1785,1144052860462170342),(1788,1711499815500619836),(1789,123159329751237),(1790,76171181910645516604006524),(1793,4612172441275964235802),(1795,4868238872977289136348878684438548),(1796,8191327246863545155742),(1797,122608030015637),(1801,14020642490993509113948),(1805,124259311042747),(1807,8707921672961711890605),(1808,193529079644177),(1809,6369414459848786694579663816376346),(1812,972886384183623829),(1821,9408848385625510125724)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475463 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x46c04d874b0d25 0xbcc1b78bcf0142 0x1d4c3cc80510fde 0x1c6c24482690962) (w 0x945508d0d073a 0x24c32e4029800e 0x70c59780771c46 0xd3c11381f70d82)) (q (w 0xb2c41280291346 0x1f240e489790be6 0x149405d8c090eda 0xb4c4b08c3f13be) (w 0x940de84b10fde 0x153400382690caa 0x34341ce871b0912 0x2a8402887130046))) (q (q (w 0x8e29e805113ee 0x46c03481650c11 0xb4c5978e230142 0x1f243a987990fde) (w 0x122425880250eda 0x3434134839d0e36 0x2aa014c0071542 0xddc19c81990792)) (q (w 0x156c09c80f513be 0xb4c179836f0266 0x1fbc563839d0e26 0x15ac412407780a2) (w 0x7242f9834305fe 0x3ac56382d3079e 0x1dc3a987eb0f06 0x122413484b10046)))) (q (q (q (w 0x2a84686839d0e36 0x209204dc007004a 0xb4c2f981550052 0x12c43b480511216) (w 0x12240038269004a 0x2a84686839d0e36 0x1dc04d881f0342 0x1fbc550839d0e36)) (q (w 0x27fc003c023000e 0x232011c05101ee 0x14da014c5151a9a 0x1dc423081110b0a) (w 0x25c15a87cb103a 0xd6c57b407784c2 0x25e2ce80ae811b 0x26e28084270f3d))) (q (q (w 0xcca055cb6b0569 0x2ee2f3861f1b22 0x187c2848a3d0a19 0x29a207ac5e70882) (w 0x1e4407c89170202 0x2ec21a844f1036 0x297c0bd831301a2 0x22416f8483069a)) (q (w 0x2e5205dc083010a 0x187c65280290d1e 0x120422785f5086a 0x24ac2f380830112) (w 0x251a07bc2e1124e 0x205443981f3001a 0x28b4310893f01ee 0x30ec0de80bb1246))))) (q (q (q (q (w 0x3182006c9431256 0x113c21a861f0d1e 0x1ef43dc875d10e6 0x179c0418089001a) (w 0x250c4958621127e 0x314c0488946801b 0x77c10e87b910e6 0x21c0418089001a)) (q (w 0x364a18621127e 0x21cc0f98c53128d 0x83c00682c10f72 0x364a18621127e) (w 0x250c006833917e9 0x16743fa8e208123 0x248c17389268177 0x2ec48f833b00a2))) (q (q (w 0x24bc38b854d0e06 0x21e455088450c0e 0x24ac3348b3b10e2 0x24cc4a18621127e) (w 0x179c04389470122 0x73c48b4051801a 0x24619d83411246 0x286452d40bb801a)) (q (w 0x83c19f8917018e 0x3dc5ae892281ef 0x342f380bb123e 0x1dfa006c94300a2) (w 0x343bf405183be 0x21c04182188177 0x49430840f78392 0xe4c522864d1822)))) (q (q (q (w 0x3dc3db84b1124e 0x251c2f380bb03be 0x34359891f18a6 0x249c01187b68177) (w 0x10840ef82ed01ee 0x251c21d877f148a 0x28a2080c00d18a6 0x1edc2588927075e)) (q (w 0x46c02880f68237 0x342f381010176 0x1acc48f8c53128e 0x12c4585892680a3) (w 0x1dfc0ef80f70f6e 0x8246298947001a 0x83c3bf86190362 0x14448f800d0bce))) (q (q (w 0x131c4c08d4480a3 0xce419d81df1246 0x12c45a98219124e 0x20c43988710f72) (w 0x72400685e7010e 0x1b8c6298947123e 0x224028893f0cd2 0x1466298947010e)) (q (w 0x1440068a651285 0x14632b86de801b 0x251a05dc0870112 0xc3c1cb83bd165e) (w 0x1cc55080fb0672 0x20c042887310e2 0x124031800d119a 0x12c033804d00ca)))))) (q (q (q (q (q (w 0x3de06589170166 0x233436b80ed0175 0x134032804900c6 0x24fa05dc04b00ce) (w 0x3dc05d810191be 0x250c5758943001a 0x46e45d887281ef 0x22449f80ed0dbe)) (q (w 0x12403188cd010e 0x12c033804d00ca 0x233432f8735001a 0x134032804900c6) (w 0x3dc48f804b00ce 0x46c05d4139801a 0x1940248063119a 0x247c0258067009a))) (q (q (w 0x2a8c49f800d01ee 0x257a05dc139128e 0x3de49f8b5315ba 0x1b7205dc0bb1285) (w 0x24fc07686571626 0x21c04488cb0c42 0x23342ec80bb037a 0x1940248063001a)) (q (w 0x46e0258067009a 0x2a8c49f80ed00a1 0x212c4398ce1128e 0x22461d87b70f72) (w 0x12403188cd010e 0x12c033804d00ca 0x2ec0de811b00a3 0x250a05dc943001a)))) (q (q (q (w 0x313c4a140918122 0x46c19f89168237 0x24448f82df1246 0x2543a840918176) (w 0x1cc07d80f9017a 0x14436e81c110e6 0x21445480890cae 0x233447080870106)) (q (w 0x134032804900c6 0xbcc048804b00ce 0x3b405d859d0822 0x40448b800d0dae) (w 0x3da028c11b1286 0x18c00688cd0e6a 0x19c02680650092 0x14448f80910096))) (q (q (w 0x2b4c240400d9286 0x206c06889248093 0x145405280490522 0x340418085122e) (w 0x247c62789170682 0x1692006c943154a 0x48403040498cb2 0x1362b783528097)) (q (w 0x52028c02318ad 0x17ac2da406389c2 0x1bd40c9806280cb 0xb3c48d40638816) (w 0x36ca006c943001a 0x2a8c4e840678b52 0x474234806080e7 0x20e1268245024e))))) (q (q (q (q (w 0x23a426983411671 0x17fc31540858c4e 0x1d942d44085810a 0x2bd41d44087962a) (w 0xc8c10d82d9037a 0xd40188033067e 0x2c1c4728b9d0ebe 0x2a5447840899216)) (q (w 0xdc42f88e90112 0x2a5a044c90b11da 0x242c476808906c6 0x24654b890a8113) (w 0x24419c83571589 0xdc42f8b9d1216 0x1c4447240918112 0x23a404284d30682))) (q (q (w 0x217c3af80890122 0xde2eb890b006e 0x9d4474833b00ad 0x2c1c47888ed05a2) (w 0xc401981cf0a3a 0xc601b88ff006a 0x286c01a80331289 0x23941a084d30f6a)) (q (w 0x2a6447840318062 0x145456488ed0062 0xdc47f8aa911d2 0xce3a180148063) (w 0x23a018c0311215 0x22f428640358532 0xce5dd8032806f 0x15e0c780df020d)))) (q (q (q (w 0x25b403d801d0411 0x21632984c10b5a 0x21604283830ac1 0x26d44f48c491345) (w 0x36a44da408993fe 0x2460068a12811f 0x289204ac00d0e91 0x343b440bb801a)) (q (w 0x14e0068052817b 0x1d4a07bc00d0ed9 0x3403640f9801a 0x343b5406d8062) (w 0xc43b840fb8062 0x343ba4101801a 0x34507411b8062 0xc43a3411d8062))) (q (q (w 0x506018874e8273 0x526018800d18f9 0x1f1a005c0310015 0xc45b041558062) (w 0xc400680d88363 0x71600681c481b3 0x73e006803118d9 0x1d320eec0311575)) (q (w 0x342df41f38062 0xc439c41f78062 0xc40068a1c8413 0x4ee018813a8433) (w 0x12ba119c0310c65 0x35b212dc031001a 0x345cb4269801a 0xc446b42758062))))))) (q (q (q (q (q (q (w 0xc40068c5c8533 0xade01882b68583 0xe9a17fc00d0c15 0xc40944323801a) (w 0x345f84129801a 0x73600681cc8667 0xd0e00680310cc5 0xd3600680310d61)) (q (w 0xd5e018800d0871 0xb7209fc00d027d 0x12b216ec00d0062 0xf621b1c031001a) (w 0x85a1bbc031001a 0xc451c42178062 0xc45a14383801a 0x341ba43a7801a))) (q (q (w 0x3425a43758062 0x341d843d98062 0x3433243b18062 0x3434e44398062) (w 0x34010447b8062 0x10f6006843c8043 0x58e018800d02c5 0x1e8a240c00d0cd9)) (q (w 0x341cc4483801a 0xc400680768733 0x2f405a8140801b 0x2a845638b550602) (w 0x252018c1c91096 0x4e404a40778202 0x1286588864c8913 0x268a121c24300c1)))) (q (q (q (w 0x2f2256c9791802 0x14ec29b82330aa6 0x12c62a38870895f 0x152225ac08f10f5) (w 0x47c03044c7825a 0xe3c138846b076e 0x2cbc4fe411f8256 0x8ae11589f0876f)) (q (w 0x134e03e85a31b85 0x5f4178811f0b1d 0x47e26982ed02fe 0x47c41583df04e1) (w 0x1c5a08fc12b05da 0x9141294271915a 0x11cc2c78d511ad6 0x47e1ef811f0256))) (q (q (w 0x40e08180ff09fd 0x94c415826d1655 0x4ac2d185450aca 0x5bc288426d87be) (w 0x47c2d182bd04da 0xaf43cd411f8256 0x50c0e2426d9366 0xaf60e8808c838b)) (q (w 0x1fc1a7898115f1 0x8ae076822a85e3 0x2cda195c12d0655 0x21d451b86db050e) (w 0x12c468544d38d32 0x228c5fe8b6b051e 0x12c62ef869909a6 0x29fa269c17d0159))))) (q (q (q (q (w 0x147639087230af2 0x55e285815700e1 0x15fc2c18b5713a5 0x1b1c329452d93be) (w 0x14f606284fc8a77 0xd2a1b0c3611b69 0x17c50b434b85be 0xa1e14383328af3)) (q (w 0xd621e2c3c514a1 0x169624c858f916e 0x31022dac83b0521 0x21d45708265050e) (w 0x345c3ac428796de 0x204440b8a791086 0x7410645bf9262 0x1f603e807b088a))) (q (q (w 0x28c2148c87d0521 0x1ecc0f745c7867e 0x15043a041ef8236 0xa3449e454196c6) (w 0x15040cd836712f2 0x9e42e28e3b1346 0x177c32a8bcb0d12 0x27c44fb89e90d22)) (q (w 0x2312146c891093a 0x1cfc5b185a9053e 0x3034146898f0e7a 0x3a46138b4c851b) (w 0x35945848511015a 0xa341f583e707d2 0xa7e391872518a6 0xa7c6b28b09159d)))) (q (q (q (w 0x1c94391828d07d2 0x2dec39f428d98a6 0xa3465e8adb1aca 0xa7e1708a8e851b) (w 0x26ea1f5c7f905d9 0x2ff445188750cc2 0x236c1e48c53139e 0x29840148655093a)) (q (w 0x1cc4e58ba117d6 0x195c1e1454193a6 0x3b432c8b3c8787 0x176e4e789cb13a2) (w 0x178e25b8b931889 0x15f22f9cd530e61 0x17d628a8cc5113a 0xa4666282911651))) (q (q (w 0x10e02187630235 0x2a942d782cf0009 0x15062d785410752 0x176c2ec89b110e1) (w 0x19a436b85af139e 0x12cc53981f68bb7 0x2cf40b484b7086a 0x204c41f8871089e)) (q (w 0x4720b4c04109b2 0x28ec59e84b38d3e 0x204440a8a7910e6 0x178c27c842708a2) (w 0x23dc2a685590176 0x5a455087171602 0x145458389590082 0x19a4167896f1186)))))) (q (q (q (q (q (w 0x15044ea83a909b2 0xb8c66a89bb0052 0xc4e682cf06be 0x5a6014854113aa) (w 0x3d43cd860f0109 0x16bc29187110882 0xc4e685e7059e 0x17d2042c02913aa)) (q (w 0x10d421383eb08d2 0x1043ae844f1262 0x164c04289590762 0x176c2f387030c8a) (w 0x16bc46189bb09b2 0x15044ea8003139a 0x25bc0b489850052 0x1b5c0b48047059e))) (q (q (w 0xada023c029059e 0x300c10f872f0b0e 0x29e43af843903ca 0x212442981b701de) (w 0x273c51981f514f6 0x10403989d51186 0x25bc1a081c91376 0x27446278959059e)) (q (w 0x1bec2ee8030810b 0x109c20940318682 0x212c63a80310bf6 0x2ec3e68b9f0f6e) (w 0x224c1088c091682 0x10403989d51186 0x25bc1a081c91376 0x27446278959059e)))) (q (q (q (w 0x11344e64031808e 0xc140ef843d127a 0x1ee43b9821b043e 0xd040428031036e) (w 0x275401488c30392 0x313c4ac804100e6 0x27444dd82cf12de 0x2a944c24031808e)) (q (w 0x1da018c031008f 0x272a039c5590ab6 0x52042c031135a 0x1bcc27084e30566) (w 0x2b1c33a821681df 0xb4419d82fd10b6 0x4404241698392 0x25bc1e189ba842f))) (q (q (w 0x21438f89cb059e 0x85c07689cf13a2 0x11e042875b008e 0x135c36d83d90829) (w 0x85e3488b1f1b26 0x5b60b681750215 0x83435186b90c99 0x83621f8bd882eb)) (q (w 0x22f20a3c35d028d 0x1f0c08e421b8296 0xce40108990843f 0x116c28a8a971592) (w 0x97c1d488651996 0x7c02388d91526 0x2aa44bd871f13c2 0x18343cd402193d6))))) (q (q (q (q (w 0x843688a2b0b52 0x271c627896313f2 0x27ac3ad80ed13e6 0x2a5c5d58a2a8043) (w 0x4401085ff04bf 0x3a461389108023 0x3a60d5820a8043 0x31da0d5c2a10ac1)) (q (w 0xc601885bf1312 0x35ba159cd5509f5 0x217442285b70afe 0x15941ac843515ca) (w 0x136450082910a9a 0x27ac28a8c4f13f2 0xb7c05742b78022 0x145466280a50aca))) (q (q (w 0x66c178838885fb 0x10c445b8c551b16 0xbf44d780390b6a 0xac401f8a7d10d6) (w 0x313c2d78515056e 0xe44d685b08073 0x4450089190022 0x154c2a782868073)) (q (w 0x1d6463b88a11146 0x26b44f089e70b4e 0x240450088d9138e 0xe404289f913d6) (w 0xc201fc20f0022 0x26b44f089e70b4e 0x27e462789631402 0x25ec008803913d6)))) (q (q (q (w 0x445008919007e 0x109c48e8b768063 0x2cc59484ff0a9a 0x279c4f088c1140a) (w 0x444e389ad0082 0x25ec28a8c4f12c6 0x179c03a403993f2 0x16b45e28be31c36)) (q (w 0x143428584410886 0x1454018803901a2 0x313c4b1833f135a 0x28046fe882d12f6) (w 0xe64c882d10022 0x386c40985d514ad 0xfe21a844111fa 0x14342b28d5b1651))) (q (q (w 0xe408f803f06b2 0x26444168dfd05a2 0x26b44e385150062 0x269419f80111402) (w 0x464bd8c4f12c6 0x1424286817d0041 0xd7c54e8bbd0043 0xc462785150022)) (q (w 0x460188aa91532 0x40426e40318e6a 0x169420940399596 0x44018803f8522) (w 0x299a008cc4f1532 0xe3a018c6a103ca 0x14bc3694075824e 0x42042ca3f10f6)))))))) (q (q (q (q (q (q (q (w 0x2b5448241278802 0xe840e7417d8b06 0x3b45c382708337 0x14d40b2837683cb) (w 0x1fcc39982971a1e 0x16a2143c58314f2 0x1b442d542b187f2 0x42a10ac2150d9e)) (q (w 0x32c206ec19101ba 0x260447a41918596 0xade1a384e309c2 0x1f42178c3671831) (w 0x1b342d442fd80da 0xe262f38cd48677 0x9a21ecc2df1459 0x1c5c38d8155090a))) (q (q (w 0x224c4508bb30b6e 0x117410b41559082 0xf0a10bcb1f0d4a 0x1c0a134c99f01da) (w 0xb8c52541af835e 0xb3c62785150042 0x9a44cd402186be 0x265c4d2812718a6)) (q (w 0x25fc4d082cf12d2 0x1454586850c84d3 0x24c42278427086a 0x22e426c83b10eba) (w 0x25fc4d089530082 0x9a41678969189e 0xf0e39a89970042 0xf0e1e189ad1335)))) (q (q (q (w 0x2a7c28c862116c9 0x266468b89a687f3 0xea4422811f122a 0x22e413488890762) (w 0x25fc4a889a109b2 0xb3c4b48c4f12a6 0xf0c1fc899b132e 0xfa010c7350042)) (q (w 0x1c4c282803f989e 0x2692134c021133a 0x25fa1d8c2691156 0x314c564899f12be) (w 0x22840db82cf12d2 0x1cac1d88999149a 0x2a8c4d081271336 0x14540108269134a))) (q (q (w 0x2a8c010825e84d3 0x268409780128763 0x2b244bf81c90986 0x844ce82cf12d2) (w 0x1c7c4cd801f1332 0xec44d28269134e 0xa540f740138a2a 0x22d2010c5d715c6)) (q (w 0x1b44559412f8b3a 0x1bc2134cb890d9e 0x86c1c642958d66 0x67c16d831e859f) (w 0x7c60f8811a833f 0x1c6216dc2cb1935 0xf0e2fc83b185f2 0x22a1fccb910445))))) (q (q (q (q (w 0x1345c78d7f1506 0x13f2200c1990a42 0x2aac29e430d861a 0x36141dc83608827) (w 0x19cc05d43618196 0xb2c1ad8406887b 0x11463378076889b 0x12a13bc3dd04ed)) (q (w 0x20c00a84651a12 0x52025c24b048a 0x20e155817f0992 0xe52023c04713a5) (w 0x5c617381710436 0x16b210dcdb90a11 0x62155c4c90782 0x32fc01940198296))) (q (q (w 0xcc5dc85a88067 0xc441ad81d68067 0xf061d582e1062a 0xefa22dc3d519d9) (w 0x1f9a1dfc6cb176e 0x328409880e71b22 0x7fc4df898119de 0xb5c0a040e78bce)) (q (w 0x1216005879c85af 0x20a225bc5ef1a09 0x115c24444d78176 0xa44ff445788ba) (w 0x122658c8a7a88bb 0xa42a8858303c9 0xb1e29182c683cb 0x20c1c987011609)))) (q (q (q (w 0x35ac2a58d73048a 0x9dc6a784710aca 0x127c27a8e2889bb 0x127c2798e28893f) (w 0x18452884bb098a 0x2a12061c0c31a4a 0x30c14e449f8a2a 0xe4c12286430c92)) (q (w 0x30e13b82ed0b26 0x1ff42d8851f0ba1 0x20c35b84bd0caa 0x194c328853b0d1e) (w 0x23ac2f6846f070a 0x4413b84dd008e 0xe161f0802918a6 0x20e41c283fd0185))) (q (q (w 0x23ac053829c8187 0x30c1c388390e06 0xa7620f85008187 0xbb4608888b09fd) (w 0x15f41c68ac30a3e 0xa7465c8c531ae6 0x123c32743858186 0xa741c28387893a)) (q (w 0xe166b98ac2853b 0xe441708c4f08b1 0x1841c2827f071a 0xa740618cb9070e) (w 0x340422c8b5e870b 0x194c20e84f90a46 0x30c38082e105da 0xe521c2c385053a)))))) (q (q (q (q (q (w 0xa741c288eb014e 0xe5214ec0c30d0e 0xbb21c2c8eb025a 0xa741c287011a52) (w 0x23aa14ec0c30d0e 0x130444784c70716 0x47c6108d6b002a 0x1821c2c24b048a)) (q (w 0x91409080a7093e 0xa74061868711d6 0x30427980a4870f 0x1c0c2f388eb0fb2) (w 0xe3c0ac80610932 0x30c3438245070e 0x564030849f053a 0xe1c1c7829d048a))) (q (q (w 0xb1c14840a58186 0x23ac38185e7014a 0x29606186871532 0x18465486eb0e0d) (w 0x314c218888b1412 0x1274247864a82b3 0x102a148c4f9115e 0x13f40a987070dd6)) (q (w 0x222c504815900c2 0x54e62982910862 0x2824234889d00c1 0x127455641598c96) (w 0x14244db81528523 0xa44030889d0836 0xbb41bf851502b2 0x92c1c280a50e02)))) (q (q (q (w 0x30c343829d048a 0x16c65c8a86814b 0x143407f80fc82a7 0x13e4594841b08b2) (w 0x14fc2bc40ff8a2a 0x145420d89ad0a12 0x294408180fc82b3 0x11644d685790a7e)) (q (w 0x9e407f815909fe 0xe440a980611432 0x190462a8cd50b26 0x294061863d0522) (w 0x108401b40fd8a2a 0x1c041768e1f143e 0xeb4122838d0722 0xde061851501fa))) (q (q (w 0x23ac2f684690919 0xdac08540ff814e 0x5cc1558cff0116 0x5406f8a510676) (w 0x35446808d550882 0x33141f5820d1916 0x17b4218846905c2 0x3fc28a80a511d6)) (q (w 0x3f401b8061093e 0x191c2c941039072 0x3fc081810b85da 0x30c01b8061093e) (w 0xde07e8839014a 0xfd406f84c90b59 0x142443f80c91b0a 0x106c1ac8c8b0a1a))))) (q (q (q (q (w 0x16c02e85ed083a 0x42a07fc515113a 0x3f401b80ff0242 0x2940618a991072) (w 0x6ac6a38390806f 0x17640428848814b 0x163c27f40858912 0x1c0a061c515093e)) (q (w 0xb841d5835f175a 0xf746c7883281fb 0x2a642b18c4f178a 0x3fe5f185151552) (w 0x25c41da82d10109 0x7944ed89dd130e 0x4c01480ff0022 0x26b407e8aa91532))) (q (q (w 0x13e2042c915006e 0xaec2208d6b0656 0x11646ad826d0a1a 0x145454c8c4f0186) (w 0xdc4558685023e 0x3f45548be303b2 0xde39a8085008e 0x2a6401f408584be)) (q (w 0x8da01bc085006e 0x4140a74085843e 0x3fe0d6826e81fb 0xfe12f8319007d) (w 0x1ba081ca4f0275 0x134c286406f8b0e 0x153c29b41058a12 0xc24194410b895e)))) (q (q (q (w 0x48600f8046823f 0x14209dc2b11629 0x260c4ab83cf067a 0x25346278013169e) (w 0xdc1d481270aee 0xda459840518a2a 0xea44c18051152e 0x14540148ac9006e)) (q (w 0xf14109825e8053 0x297401f40298052 0x145453480130052 0x1460548b4c8053) (w 0x145401f8a690025 0xea455480048027 0xfe00989ad006e 0x34447038ab7130d))) (q (q (w 0x2cc01480370752 0x22b40768b4f0672 0x1d6c534870b0186 0xfc00f8047189e) (w 0x145452e89ad006e 0x85400240298026 0x26b4014801100f2 0x4600980370752)) (q (w 0x42009cb131679 0x44c22b4011954a 0x23544da89f1022e 0xfb414d40298022) (w 0x12c32540378496 0xbb403a403f8c9a 0xe3400c83948097 0x16c45e40199b92))))))) (q (q (q (q (q (q (w 0x29ea02dcd4904a2 0x277c4c78bf31416 0x444fe89f112f2 0x166c35d823f13ee) (w 0x17a430980a718ce 0x1c0c0da8d490416 0xfc419b801f008e 0x1d649b801105ce)) (q (w 0x16e6a4805b059d 0x444fe885913e1 0x16c0dc801880f3 0xb9c00f83f100ea) (w 0x5c41528b268033 0x6400f807f07e2 0x2d340a5801a80b7 0xa84103838d072a))) (q (q (w 0x1ec02d83370402 0xfc4173801f0032 0x6e0208b9e8033 0x7e06282810a79) (w 0x14cc29c8167013d 0x12a41f1801680b7 0x8a41b38044802f 0x27e008862c80eb)) (q (w 0x18a2053c0110c5d 0x444f440a98022 0x3b600889608187 0x2712093c011131d) (w 0x444fe414f8022 0x56600889f682a7 0x27c20b8c0111345 0x4446a41ad8022)))) (q (q (q (w 0x6e600889de836b 0x6fa0ecc01112f1 0x4401541bf8022 0x7960088d1a8057) (w 0x384a100c0111bcd 0x441be42138022 0x8de0088df28453 0x1c12128c0110d81)) (q (w 0x44577425f8022 0x9be0088bc884db 0xe62044c0110111 0x4404742798022) (w 0xa0600884b4811f 0xa3214dc011076d 0x44296428d8022 0xa8600884ac853b))) (q (q (w 0x227a008c0110f61 0x12003c905000e 0xa961978347069e 0x188c56f87011515) (w 0xac62a580468557 0x11043f380830a21 0x360419a87010262 0x150c023408383fe)) (q (w 0x20e070808283ff 0x20a155c6bf0555 0x179c6f1408386aa 0xb1e2f38cc08577) (w 0x26fa167c35b0fc5 0xd1c4b543298bce 0xcbe2f487e68657 0x1002106c5ed0419))))) (q (q (q (q (w 0xf8c08c433b86ba 0xd564db8d888233 0x7321acc05f0765 0x12e427341cd804a) (w 0xd9e02e88d286bf 0x4a20cdc39f0335 0x9c1c141299682 0xc61ea8030804f)) (q (w 0x5a2000c001027d 0x1bf416e413f8006 0x36012800c82d3 0x12412e80730ead) (w 0x21cc40a87bf1b26 0x29e439785891a1e 0x48422e84b110de 0x1b6443887670c2e))) (q (q (w 0x9632c869109b2 0x11a024c46b008d 0x118c023407388e6 0xda62cf804685bb) (w 0x11a1b5c471008d 0x1644023437d8abe 0xe0e2d1804686ff 0x11a1c2c467008d)) (q (w 0x4ac02343878ace 0x49609280468257 0x11a1c5c569008d 0x11b402343918aca) (w 0x4b60968046872b 0x11a1ccc545008d 0x149423a40478a92 0xea62928478873f)))) (q (q (q (w 0x15f21d9c5250b59 0x165442a43b58a4a 0xf1638084be876f 0xfa032c5e900c9) (w 0x1bf402d403f896e 0x616a800080b7 0x5a2055c0ab0571 0x34371416985b2)) (q (w 0xae61be81fe801b 0xbaa16cc9b7140d 0x832153cd15054e 0x17b4326420d9412) (w 0x195c0ac42eb873e 0x8cc05e43eb835a 0x7fc705804687db 0xfac551825087e3))) (q (q (w 0xfae1a080ec84a3 0xfd61c183690029 0x9f21fec2750e61 0x55207fc07b01fe) (w 0x640b841558b06 0x21213ec2d10f26 0xfd41cc4085851e 0xb2c03a8220851f)) (q (w 0x3b419e832080eb 0x3b2110c51b01a2 0x8842844321867a 0x138c27842218a22) (w 0x9dc040433d9afe 0x872040cc150dee 0x1bca10ec041067e 0x1092154c2c30552)))))) (q (q (q (q (q (w 0x4b41cc44018bd2 0x36b422483308837 0x2ba453f82f08663 0x15d42e9441d8d02) (w 0x5b41c18180884b 0x5b606f818f155e 0x7fa218c51b0a15 0xbf405544578092)) (q (w 0x1b841328b6b08c7 0x9962c485870e5a 0x192a16ec2dd03fd 0x35cc3c9446786d6) (w 0x11a61e483cf080a 0x11ae162827f1961 0x1012166c4970599 0x1c643c9839707ba))) (q (q (w 0xe62236caa10046 0xf1c2bf85830296 0x9fc1e482770e66 0x6e4207840d1986) (w 0xd9c24b80608297 0x146c1b3c575084a 0x11a1e3c19908d6 0x15740ad80bf00e6)) (q (w 0x125c21240bf824a 0xf0a0adc46b0d12 0xd8a1e1c84b1542 0x56c34244258386) (w 0xa4453f415b8332 0x1a32239c28d08e3 0x16e223ac27f0522 0x11e63a284050afe)))) (q (q (q (w 0x45412c802708f5 0xf2c08980c3022e 0xfa43c980671c06 0x11d423c83c907c2) (w 0x21d44228b3b055e 0x225444b868f036e 0x181c2a88ab71126 0x564093865509b2)) (q (w 0x145c23981530242 0x44c23b81b88227 0xce428b84730d0a 0x1540d64113829e) (w 0xabc1428a471962 0x21d459e86db0372 0x33cc44f88a30ece 0xd9a02ac6550d42))) (q (q (w 0x87c11c42858cfe 0x33cc55f8167088e 0xf2c44f8be51126 0x8c1ce88fb1c06) (w 0x101423482770f26 0x95c02f82c504fe 0x35dc15d421f8caa 0x100427d80c10473)) (q (w 0x18fc248849b002a 0xb3410f8cdf0d1a 0xa140a98237076e 0x66428d815b0c62) (w 0x8e400a415b82b2 0x345c6c3883e843f 0x37c285823987ea 0x227c0a5427f80f6))))) (q (q (q (q (w 0x195400a82bf08da 0x14220a5c153024e 0x8e603f84430472 0x113c3d78c030085) (w 0x10e409883f113e 0x10c0118b6d0f25 0x60c07a861f086a 0x52c14181fd0d92)) (q (w 0x179c13f8239002a 0x83c0a98685046e 0x136409380eb0caa 0x9ba021c1590372) (w 0x49c168882518a6 0x314c115414b82e2 0x19540a58871167a 0x44c22e815b0372))) (q (q (w 0xce41508171024e 0x10a0a5c14f02b2 0x56c0a580438a2e 0x49c0b882a10672) (w 0x52e089845d029e 0xe5c15f82770809 0x23ec38c80150f26 0x213c2a688950c7e)) (q (w 0x56e37c85f71646 0x3d41e482030181 0x15fc15f81fd0e66 0x18fc2e584fb002a) (w 0x3d61db851b0332 0x1ccc3c985311c05 0x22fc162846904ee 0x330c66f849d06fa)))) (q (q (q (w 0xb340ad842701ea 0x10c0cc851b076e 0x1a1411b83c3113e 0x5c4150833902a6) (w 0x53c0ac81270caa 0x52c37c811308ba 0x1b4c1b18b5a8087 0x1d9c53c85f70c72)) (q (w 0x21bc0e181cb036e 0x2cf4009887310e2 0x19540d6822b14ee 0x1540a586f9024e) (w 0x13640b8811308ba 0xa8402183c70372 0x10c629814f02b2 0x10e2ca87fa8027))) (q (q (w 0x212c55083b10bf9 0x5c4190812680ab 0x44e165841c81eb 0x188c03286831b79) (w 0xf0c44f40658a2e 0x9bc03280c31902 0x63c1e48c11035a 0x1954207840705e2)) (q (w 0xb2c213811302a6 0xa8407a8013024e 0x109c64340658672 0x117403280f51986) (w 0x19607a80130066 0xfec27d82a3083d 0x5fc37380c906ca 0x174c030868b1ae6))))))))) (q (q (q (q (q (q (q (q (w 0x664290804d154e 0x115464d846b1986 0xa8400982cb0226 0x3d20a5c0f50672) (w 0xf5c06c415b8a2e 0x2d04604873107aa 0x211444a84390422 0x214442781b714f2)) (q (w 0x5c40d6890d1092 0x49c0da865501d6 0x11740dc806502a6 0x3d400981130296) (w 0x2b9c27d40658542 0x15fc2c1838b03fe 0x361c1c580be81b3 0xe5c1ce889f0f26))) (q (q (w 0x11a406c8be50e66 0x19e460881950192 0xb2c32a817100ca 0x6e40a981270672) (w 0x44c0a5845d02b6 0xcc15080f50026 0x1682009c0f50026 0x7cc3d44065936e)) (q (w 0x4740b181170a62 0x12403040bf82ce 0x53206cc64b0cf6 0x44e61780d90bda) (w 0x52e6ee831b0e61 0x5362f386c708cd 0x1f3403482b517f5 0x56e3c380bb0906)))) (q (q (q (w 0x103c43a82af1881 0x9b439783971146 0x1a7c0d841638d32 0x59e6798c030e5e) (w 0x6d4075820f02b5 0x21140ac814f0372 0x2294550887515fa 0x3ac0b3889f1146)) (q (w 0x56e0dc815302b2 0x1eb433786710905 0x161c0d886a107aa 0x3ac0ad85b30b12) (w 0x6e40a98159036a 0x1f440558bfa82b7 0x33cc0a7858700da 0x1220b3c15914f2))) (q (q (w 0x192c6b984530a6e 0x30c1e485e70812 0x58c399868f0456 0x2f3c3c9816704da) (w 0x21d453c87ed0fe6 0x4f409a8895111a 0x13c1d28c09030a 0x564107818302b6)) (q (w 0x4d60dc8153029e 0x4f6604855b1521 0x2bf438b8c0308a1 0x1a8434f8aa114f2) (w 0x16f433b883f107a 0x12cc397415b827a 0x12ca0b1ccf31806 0x119c00a41678d42))))) (q (q (q (q (w 0x30c0ae85e7193e 0x1a3c115869902ce 0x8c43a8793175e 0x54c0b1889f1146) (w 0x5640a781b909b2 0x327c01f828e82c7 0x1a3c34c80c30bce 0x2d6c3978793035a)) (q (w 0x22345f28a79079e 0x2ec1d18afd0ce2 0x15342ac855102c6 0x54c0da813d02b6) (w 0x5640a781b909b2 0x19c4701879282b7 0xe6405d810f007e 0x6d42a6855b0ab2))) (q (q (w 0x9dc176886082c7 0x58c1bd8793007e 0xdac03980490462 0x30c2f3864b0c9a) (w 0x8ac34c872d02ce 0x160c2bf81590d1e 0x29e413241638b12 0x33f444a888d10ea)) (q (w 0x19c405d83a51812 0x6d410787570cde 0x58c0ac814f09b2 0x3d419c813502b6) (w 0x11740dc82a102e2 0x60e009812702a6 0x2ec1d1867117a5 0x6d40c1855b0ab2)))) (q (q (q (w 0x58c0ac814f09b2 0x3d419c813502b6 0x11740dc82a102e2 0x60e009812702a6) (w 0x21d40ac84f7029d 0x60c08e8cf31146 0x56c2c4858702c6 0xa8419c81b9026a)) (q (w 0x5c4093801301ea 0x4d622e815302b2 0x56e0a98c6f02b1 0x109c05985210565) (w 0xe8c13084810606 0x1f4415a804f04ae 0x21d403681010db6 0xf541eb81b70ee6))) (q (q (w 0x1c5c3d68893112a 0x56c26784d50cd2 0x6d407a82a1041e 0x5640b8812705a2) (w 0x4d422e8153029e 0x1cbc29087d68167 0x54c57e888d14f2 0x2ac1eb82fc82b7)) (q (w 0x223453c8cf30e62 0x1cc20b1c71917aa 0x60e679872f0412 0x148464f89b70b95) (w 0x60c44f83c304de 0xe941ce80bb0f26 0x133c26a815b02c6 0x15340a781b50996)))))) (q (q (q (q (q (w 0x5020adc1530cd2 0x2f4294831d0146 0x17743978731038a 0x29e463a842d0df2) (w 0x21d40db80550786 0xe94439887110de 0x1b6417d82f90746 0x8dc334815b17a6)) (q (w 0x6d400982a1041e 0x5640b8812705a2 0x16bc22e8153029e 0x2cc07a81350332) (w 0x28e28d806480ab 0x19628d8c9f00c9 0x227c5f280bf1125 0x8c1ce88fb1c06))) (q (q (w 0x10c0328793079e 0x1a7c06186690a36 0x15411586990d42 0x3d422e81350b5e) (w 0x49c16881b50026 0x10e0a9815902e2 0x37144268421073d 0x145c23c87d300ce)) (q (w 0x2cec1e582af0792 0x6e411884d90aa2 0xab417485e70c9a 0x8c438883f0242) (w 0x54c0ac8669029e 0xdd202ac1270f26 0x380c1e6844b09da 0x13340e184290582)))) (q (q (q (w 0x338448681f50d2a 0x1a3c02a81ad04de 0x3d40b882a10672 0x10c09081b50026) (w 0x224c0db814f073a 0x19a4686888d0fda 0x49c3c9815302b2 0x8d40148e0280ab)) (q (w 0x1e41e48a4303ea 0x66423b840d035a 0x2f5455b82af0372 0x48407a833900aa) (w 0x218c0a7839d0086 0x5643348d0d112a 0xa6093879302a6 0x52413c83cd1c05))) (q (q (w 0xa040e1842909da 0x12942eb8a531a5a 0x6dc01480c307ee 0x19a46868893111a) (w 0x53c0ac81b502e2 0x21c442b80430242 0x54c09387930046 0x18040f683568053)) (q (w 0x303202acb690c06 0x57c29a406787c2 0x15fc0808233027a 0x1d143e587cf0666) (w 0x1a5415a842d0fe6 0x22340e1868f0d2e 0x108c55b8b3b1646 0x6e426c85510c0e))))) (q (q (q (q (w 0x7d41e1887100ce 0xa8410781ad04de 0x4840a78127036a 0x19a4021802907c2) (w 0x2ada03cc15302b2 0x53c0ac81b904d6 0x1e423b812102a6 0x54c0ac80290cd2)) (q (w 0x4c28e40298086 0x5e410f40298052 0x124127804703fe 0x4b41c94043829a) (w 0x350203cc7010bda 0x227c0a540b38046 0x5c42ef83c310ae 0x30c12881ad024e))) (q (q (w 0x54a05fc45d0022 0xb2c19c80bf1582 0x54a05fc0290542 0x1e4c05980291546) (w 0x5c40938011017e 0x166421840bf88ba 0x333c00486bf165a 0x2631182cb08aa)) (q (w 0x1b0c2498495190d 0x2431182cb0dee 0x3d40098029017e 0x2e8a05fc3390542) (w 0x31c414a41358bd6 0x2409ec43b0916 0x9b2004c2cb0c46 0x54c2bf83830aa2)))) (q (q (q (w 0x160c136414b8372 0x52c0c0812b0aa2 0x1e4c13b8405072e 0x1adc059818f01be) (w 0x6e40a9868f0d36 0x2da41f640df98a6 0x2dbc2eb86730f52 0x160c3fe872f1142)) (q (w 0x2d0450584cc8297 0x70c0f5877c82b7 0x1f2411986ad0476 0x2d9c07b80bd0296) (w 0x52e16885d70f52 0x52c33a81cb0bf1 0x52e2eb815b036e 0xcb4601829700ed))) (q (q (w 0x1bc0a588931142 0x52e2c185d702b6 0x70c3bb87c30475 0x300c13c811d0122) (w 0x1ea453c84ed09d6 0x9b4449888d0d5a 0x52c02783a5156a 0x6d42a8858316ce)) (q (w 0x175c037815305a2 0x24c3aa8140809f 0x2b8c2f68437177e 0x1e4c18d84b701b2) (w 0x175c0da89050e66 0x1e4c1e7837a81b3 0x18c40d385170226 0x2dc27741138f86))))))) (q (q (q (q (q (q (w 0x15fc0898c750606 0x47408d80fb01b2 0x156c1d2813300de 0x1ea45b78773036e) (w 0x211416885d71126 0x223453c8c03112e 0x223453c845b1812 0x7b42f940b79812)) (q (w 0x192a06cc3d50d5a 0x2c2089c0730bda 0xbb401d812d0182 0x227c0118793096e) (w 0x314c0a9812701ea 0x2d1201dc0130226 0x2ec10886750396 0x36401d8c03023a))) (q (q (w 0x1bc0ad804f016e 0x5c40dc80df0bae 0x53c1658127036a 0x314c0a9863108ba) (w 0xa405f80090186 0xce415080f50026 0x1f437482268077 0x143c2788dc504f6)) (q (w 0x2cb42cc83df00ae 0xb6c165869b0d6e 0x1eaa03ec51b08aa 0x2c6a058c4ed022e) (w 0x10443c2809101ae 0x193c356839f0236 0x207c08a823100aa 0x173c3f081b50452)))) (q (q (q (w 0x49c3c9802310ae 0x2c6c3c280d6816f 0x193a048c0910236 0x57400a82a305d6) (w 0x24627580eb0122 0x24403486ad00a9 0x2c405b87f10f52 0xf2416881b501d6)) (q (w 0x8c42b85cf0fc2 0x53c2eb81270f26 0xdfc222822080ab 0x8c3f080550226) (w 0x138c2708d730f26 0xe5c1e4807d0de6 0x30c01d82db08aa 0x2fc62981530012))) (q (q (w 0x4c07a833908ba 0xb2c0b8812705a2 0xa401982a10052 0x44c617812c8013) (w 0x4ac55e4013824a 0x53464f8277002a 0x5e45d240298756 0xc5a01dc04703fe)) (q (w 0xbba02ac9d907e2 0x1a638085ef0bda 0x1f62ce8d790189 0x30bc524805d073d) (w 0xdac0ff405d803a 0x2c659e814e8123 0x2de37e83730a69 0x13205fc5850239))))) (q (q (q (q (w 0x792060c1990a42 0x8ba06bc1df16fa 0xc5206fc0450152 0x18207ac8eb0fb2) (w 0x124c1af41158826 0xea42608508822f 0x7fa0a0c4010882 0x2b9c023414b95e6)) (q (w 0x4ac34d414d8a02 0x12402380138026 0x1164573850082bb 0x52c1cc81ff0a2e) (w 0x57e3358b348297 0x2f2007c553001d 0x8cc16087c50736 0xb5416b416385a6))) (q (q (w 0x6061bf850882f3 0x60e2c584ab0a65 0xd3205fc581017d 0x8ec0d4418f8516) (w 0x144c0ab41a983d6 0x11c43904157876e 0x52a0d8c5711826 0x52e2bf8583070e)) (q (w 0x1c0c082c4410209 0x7962f38b6d038b 0x2441cc812b0029 0x3a468a409187ea) (w 0x260419840e9854e 0x7ce130833283db 0x14046898d0100a1 0x52c5ac40518936)))) (q (q (q (w 0x6b40dc8159029e 0x1420a5c45d18a6 0x2f2c53f8cc30a2e 0x85428e828d08e6) (w 0x6c2028c14b077e 0x146028814b8a26 0x6c60ac8b59029d 0x21c422987670da5)) (q (w 0x53c0d88b3d053a 0x6b411581b902b2 0x52c22e8c5304a2 0x14602883bd051a) (w 0xd3c04180451639 0x64c1f2840c8297 0x14655180508363 0x3dc02087d1173d))) (q (q (w 0x85606982188407 0xb2c1a781b10555 0x87e1bf850a8433 0x4e0928c110025) (w 0x4961d181cb118d 0x9f2110c3db0f25 0x142a113c05105a6 0xb62114c38d015a)) (q (w 0x52a11ac1991606 0x20c20a5c2cb0c46 0x31a4076423987f2 0x9860e1827884af) (w 0x4740b38acb175d 0xe8c0e584da82cf 0x9bc113887a84cb 0x9ae1618014844f)))))) (q (q (q (q (q (w 0x285431c825d0645 0x9b65fc89b684bb 0x28e0cc83810145 0x4f632a813d1159) (w 0x363c4db8d430a15 0x1acc21d82c7026a 0x18a09ac6230c3a 0x8c45fb8a351ae6)) (q (w 0xb2c521863b0d1e 0x1c427d40638bb2 0x110427181970866 0x1c62e483f30b9a) (w 0x7c213dc0730ca5 0xf3c68c8abf033e 0x4d6289813483e3 0x2760ef809d1289))) (q (q (w 0x29e41e789210e65 0x9346e4427d9436 0x26dc00a850b1a86 0x93630e82c705da) (w 0x26dc0ab82450565 0x179c64f80650c9a 0x11ac0304065876e 0x1946c581e50522)) (q (w 0x14407385e70f82 0x55e4db850880cb 0x1bb437784e104d5 0x9ae04f81e58d36) (w 0x349a13fc5130301 0x144c28489b7064e 0xb41a48a528503 0xa046d58cf5037a)))) (q (q (q (w 0xa0e165834f1762 0x6460c880c11ae5 0x144c173811902ad 0xebc13685cc82af) (w 0x144c6088573032e 0x1c6413385f8832f 0x13ac0b142678cea 0xa161b582b082c7)) (q (w 0x572146c551050d 0x14da0aec3910cf2 0xa3e275855108c2 0x8cc3e481c30351) (w 0xb442eb80bd01ee 0x1cc1c580468353 0xe3c12282ed00c2 0x5740098d7304a6))) (q (q (w 0x79401b809e848b 0x65c289895d06aa 0x144c4ae869b096e 0x2e44de4037832e) (w 0x7961ce82d30ab6 0x9a129c6750879 0x224c05a81cb036e 0x94c38c825f118e)) (q (w 0x1e4c1ce81b503ca 0x9e0288153024e 0x1f7c3f681370479 0x30242ad888d137a) (w 0xe74169867504a6 0x34ec09b856a83cb 0x22340d387a90fda 0x1c6412f88c71126))))) (q (q (q (q (w 0x1e043e4802703ca 0x28ec08d806d023a 0x215c44f87f700b2 0x1e4c1698023073a) (w 0x175c0938153036a 0xda4142402780a2 0x4e122801304ee 0xbdc17a841519a1)) (q (w 0x2004563884b00b6 0x10bc3aa823280b7 0x212c02d85e1104a 0x47202dc8070bae) (w 0x16439984d702c2 0x20fc42b889f0fee 0x2f42c185d700b6 0x5202dc0f90f32))) (q (q (w 0x367c072869b041a 0x92c111820b066e 0x20c45ee838d1722 0x5c41ed82e718d2) (w 0x94c1cb805b009e 0x1b5c0da8c090e36 0xdbc318845d0bfe 0x19d432a81b90aa2)) (q (w 0x16e02881530ce6 0x300c0b2828f050d 0x14c1298823023a 0x1fcc33986750aa2) (w 0x1b62c18a790e66 0x5140b880b904ad 0x15440c281111806 0x3960288153074a)))) (q (q (q (w 0x1440a980391a2d 0x13e0728377009e 0x1fdc02c873300da 0x22645b78a79108a) (w 0x16c449888d112e 0x1b5c0a981b50ce6 0x160c1b786310bae 0x16e02881b908ba)) (q (w 0x8cc08e8c030519 0x54c0da80bd0176 0x59413c406d80a2 0x10ac33e810b09da) (w 0x22343f981b508fa 0x396028815317ce 0x70c072804f00d9 0x6dc13285f90bee))) (q (q (w 0x226435586ad0e66 0x20fc44f8893111a 0x16c6c38be70ffa 0x9c1b780130b06) (w 0x6e409381530c62 0x14422e85d70dae 0x28ec0e181ee804f 0x231c3fb8b3700b2)) (q (w 0x2cc42d8857113e 0x175c1698023073a 0x227c0d28546809f 0x219202dcbdf16fa) (w 0x211c52182930cce 0x16240ff811d08a6 0x1f2402d857f0b0e 0x30242a680f70176)))))))) (q (q (q (q (q (q (w 0x7d42eb8b41164a 0x1094397405b8ffa 0x17e45218d9300b2 0x2dbc4318a791016) (w 0x224c44a888d036e 0x440fa804f00b6 0x175c0138251035a 0x49c0a981b50bfe)) (q (w 0x9e028845d0372 0x8da027c05102a5 0x1440a8405b80a2 0x2ce02887c080db) (w 0x62072c0510535 0x1441da401980a2 0xb2c311813c80a3 0x5c40ef8d188217))) (q (q (w 0x14311814b0efe 0x13c3c980230fc2 0x9c061845d024e 0x363c13b804a8223) (w 0x29430f8329065e 0x22ca025c5e71062 0xe5c3ef871b0dfa 0x76422981c90096)) (q (w 0x12dc64f803f0c96 0x1acc2f386550216 0x2960dc804f0aa2 0x10a411981790f51) (w 0x17e42fb80bd0386 0x14d2085c1b7099a 0x4de3f9825b02ca 0x4cc0ec8c110af5)))) (q (q (q (w 0x1be42fc810b0392 0x13c0da8733026e 0x30c35986310dae 0x227c13281b7029e) (w 0x2f9c6c38893111a 0x4c2a88583014a 0x6e4093804f0222 0x29601380c308ba)) (q (w 0x2c3ce8b6702e1 0x243404c84170296 0x70c0db87a9000a 0xe7468688c71126) (w 0x6d43c9825f05a6 0x11740dc8127009e 0x106c09588208017 0x7e41fa839903fe))) (q (q (w 0x764311807503fa 0x3b204cc1bd0392 0x52c63481d90036 0x106422f401b8dae) (w 0x21ec3978a430b0e 0x6c0b882d10872 0x29e451f875f029e 0x33844248853036e)) (q (w 0x15343e888230132 0x30245f380f700a6 0x7d40da8b41164a 0x1d200dc127009e) (w 0x1d63118485013a 0x13b414b86a704f1 0x105c03a85830ffa 0x5c41688b8d10f6))))) (q (q (q (q (w 0x7640de81c30296 0x29e453d8ce1121a 0x224c44681b716e6 0x49c02781b50036) (w 0x9440d6826f0016 0x6e401380c3014a 0x135c2de400b88ba 0x112200dc06b030e)) (q (w 0x9e17389370232 0x1c1e481bb02e1 0x13c011889f0e66 0x9d4678810080d7) (w 0x28ec62281f080eb 0x13c001866902e2 0x8ac058400388ba 0x7640db800301ce))) (q (q (w 0x224c3f08871113e 0x117447d80231112 0xe02781590cd2 0x1b241ee824b1441) (w 0x1534048409983fa 0x118a048c71717ce 0x2cf459d8cf30d3e 0x99443a8a79171a)) (q (w 0x224c44a888d16e6 0x6e40a780990122 0x83c027866908ba 0x27660f817105a2) (w 0x21d44868b3d05fd 0x227c4518b4b036e 0x2960fa86691142 0x56c5e983a50129)))) (q (q (q (w 0x161c03a814f09b2 0x7d40528c0316b6 0x2740d6826f0456 0x11740da8c1f02e2) (w 0x1e4c02781590cd2 0x1d60dc805b0006 0x92c15d80730b25 0x2462f38be70122)) (q (w 0xe345c880350815 0xf6c1738c691062 0x2ec216814e806b 0x5c46798c0302ce) (w 0x21d453c890f006a 0x224c44a888d036e 0xc3c981b50122 0xe941d183970372))) (q (q (w 0x19a40ec81c9118e 0x246027845d02b2 0x21c40b88c0303b9 0x257c5a5884b006a) (w 0x2440d6826f0456 0x231c1cb83a3074a 0x1e4c03a81d90392 0x6e409381b50006)) (q (w 0x564334805b08ba 0x5c2001c04f0016 0x1c002800b8296 0x1622e8127009e) (w 0x8445a08c090175 0xd60198002800f 0x229c119814906d9 0x10a4006407585a6)))))) (q (q (q (q (w 0x53c006c4d902be 0x24f45b784a50c62 0x175c3728ab91a5a 0x225443a888d0fe6) (w 0x19a43038893036e 0x6e4090804f0aa2 0x6b401282168123 0x2ae469681c30122)) (q (w 0x21d40db81b50dca 0x22343f9889510c6 0x484303889304ca 0x9602786690372) (w 0x56401288b10185 0x960938003006a 0x2cf459d86970569 0x70c09c87cb029e))) (q (q (w 0x257c67084ed09d6 0x6d401281ad044e 0x225443a81b7111a 0x484303889304ca) (w 0x56433481b90006 0xe0278127006a 0x2cf459d828b0019 0x225443a85511646)) (q (w 0x6dc2fc888d0fe6 0x3633486071126 0x17341cc88370a15 0x144c1be837f0026) (w 0x73c64c811c8027 0x215c44f87f700b2 0x402012c5d70046 0xd644f80d50fee)))) (q (q (w 0x1e9c4128b9d146e 0x35408e40918dfe 0x149c3f0889f15e2 0x64407680910352) (w 0xb4406c813f03b2 0x943c9803702e2 0x1c542ab8253012a 0x19cc33a8631036a)) (w 0x175c027866902b2 0x258186 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,93090092267656369448181784),(1,15033860152),(2,76775681916627151902982203),(3,14500852278520095088644),(4,12215287865),(5,132506654679094),(6,2535581006945487517460850683748392),(7,12986944727088527286297),(8,128658296529007),(9,132506923573338),(10,13825851550),(11,9371954896378042433595),(12,140203437547703),(13,3925083617560566476540705699400723282578841604),(15,118760276402338),(16,886396200846194710691126198302),(17,229256563482677),(18,4766935777282977141815163734130741),(19,113262248517801),(20,8707921675709484277850),(21,571991791252185129),(22,12080996517),(23,71939757146614470708412578),(24,38387563989156953713926185),(25,2089201),(26,4639084540146539266508599176032549411781722137),(27,8892389115899374166199),(28,945824577541238800366258470942),(29,8117477221823526699098),(30,130307631521961),(31,8781713157805590405275),(33,4787230568104063350751535895511130),(34,1245321),(35,120959836307546),(36,129206375243866),(37,4827795387309964590413997130662042),(38,1085491219751608480),(39,124),(40,1008927826257346651),(41,1842014031989407748),(42,39216992801527272523614009516870770778),(43,972878685253345428),(44,1720571878760570927),(45,17047617766),(46,72846562340419668203036763),(48,13691617436),(49,4036762951688052244808196105245533441843093578),(50,4868367635368016054308386083602601),(51,17114603707),(52,1058470719619793077),(53,7158097878761628721205),(54,1067465274625032368),(55,4685936919366425239625),(56,4888632710788471116460587706908823),(57,129206240960602),(58,1924907945298663708769941523683271115317771595720528510980),(59,23576857594774246886965252),(60,71032767570948473843105882),(62,7158183478496469524629),(64,596758434119213237248728719536),(65,127005875314841),(66,23576378033471526839533598),(67,17114734775),(68,9371981919625543401554),(69,1376393),(70,102816485286052),(71,12483739699),(72,64636287416106467882978614558469767193),(73,13020446739),(74,1747438439814627332),(75,112163206635689),(76,1058472918575866025),(77,881484643265508636474152886420),(79,15638249640),(81,8892344066706477899929),(83,16108036264),(84,16108036326),(85,14094681636423095124008),(86,819753549076562071),(87,112162334195881),(89,1080994768225059013),(91,104575551798932478733279283),(93,1769956437951479812),(94,1783467236833591300),(95,1765464386619269166),(96,132506252320921),(97,1884262),(98,106664775925909),(99,99517077889177),(103,8892393595856011739300),(107,6752260501941636546600),(108,69825901027375),(109,8781690601870007148695),(110,68010047175525681025196168),(111,72544035507910756678271128),(113,170159960976380090346943807326124696215577),(114,25502244924),(115,129208119910569),(116,8486326532155280498841),(118,1245208),(119,72846562344933713190977710),(122,1058449278673240228),(123,1823999633479925764),(124,1805985234970443780),(125,220457316237342),(126,554662728614781525312545210517),(127,8633923006042299736223),(128,213860246470686),(129,3925104039154940570281125909441802946197266436),(130,8523368646787923861656),(133,69953158846806324796224751074602614788),(137,1071986469458436186),(138,8117540269469061103772),(139,131955892560069),(140,100617260753065),(141,217708537167902),(142,215509513912350),(143,1058445429308670101),(144,2089050),(145,1085479673134489769),(146,563009330807742509),(147,1474612),(148,940872817863784683876055998468),(150,873801142919979098),(151,1058470170266607778),(152,13020618931),(154,1085496718316544169),(156,1751936541212688388),(157,17114652855),(160,70730683816107543386153051),(163,103366241058969),(165,132506654793897),(166,120956615032922),(167,72),(170,1039908021006615113566446321668),(171,1013418780360368297),(172,1966192),(173,563003836001263689),(174,1085496716571402330),(177,52174348995306110253406419833533513732),(179,970660456792886996737064288286),(180,540425889951718565415396725176370899304452),(182,7969822189595405647962),(184,1490998),(186,596758434229916222437499134114),(190,38386973855495973406957600),(192,123709555261530),(193,104576769284041344838918215),(197,990896383975678105),(198,13289119903),(199,38085258972482823352885278),(200,1085491217805156505),(203,1085497818096607419),(205,314474551788383930695167729668),(207,107605835413450544845873187),(212,38091568502643636252216919231214983595851329536004),(213,100067035119783),(214,1917034),(215,127005741170837),(216,1013411083510481055),(218,5),(219,3449189),(220,1835104),(221,106665380077737),(223,6375784472),(226,8523413694329942098072),(230,22971509232241996432949276),(231,314460346836157933512206548996),(235,94569275629730),(236,1376296),(237,72846082662024456281907353),(241,1612349146650714147),(243,1612358492499599401),(246,1040444775969775794),(247,23576045938032805247467550),(249,22971398560784753430331396),(251,479138344104267969859840472735965161660420),(255,122060556288090),(256,1144046259231162536),(257,402912933167976015612703778988856554233860),(260,1765463286167887918),(265,1711470125062791260),(266,188186835276727959201666768919),(268,1085494518890291369),(269,1040453574210265267),(270,89463204123841691059011609),(271,123709554868314),(272,12819292218),(276,4503229779538555368134844083323032),(277,131957099847791),(278,70124486750208470048587912),(281,1787979085415464964),(282,1085491217603944601),(284,596754805792061239291356192920),(287,824258248886730900),(288,1711498158917771317),(289,1058458074095050908),(292,815246651652620424),(294,581901944685075568425774309545),(295,71335294344902343740719266),(296,1917037),(297,1769983380348436484),(302,34897388199037962686445561363029571942702590951428),(304,23576488691419070068932626),(305,14021182889409192509485),(307,1711563579859943469),(308,17114652897),(309,72846488553456570054541470),(310,8892389113150460887227),(311,1917027),(312,208922913775708),(315,13825990843),(316,2877989338365145890834),(317,8781708649256080195674),(318,15237983452226549907511),(319,15101116506),(320,8892389113148783124649),(321,484602138316584779571614844731223314841703),(328,15906570445),(332,213861655527428),(335,104466155479210),(338,76775054542658520934039611),(340,1085497266528444583),(342,140203505017057),(344,122059347935322),(347,1085491219281666229),(348,123709957947482),(350,102816485286051),(359,918833841128571028),(365,8892344056810604667033),(366,999920077448519770),(369,1040456320841851048),(370,1044962119291134120),(386,93091900048575592447320089),(389,855785096552456355),(390,990910677962367141),(401,22971841336692315527544836),(405,113261980065942),(407,130857387450534),(408,8523323608043005337778),(413,132506252124313),(414,8892344075502637981849),(417,15385147566257502330884),(421,103366375415961),(424,1013414382045364377),(425,8892344074404938490016),(427,255037713608641146354984435716),(428,842272647731691668),(432,123707206213785),(436,14966972506),(440,948299853193923863182257569851),(444,102816686727334),(446,15101304922),(447,15101321306),(449,14966579290),(450,112713566543962),(452,129208119943349),(453,14832345178),(456,14832738394),(458,113813078171738),(467,264946674236686412472698241028),(473,9371954918370355429467),(475,15503990991),(480,842272647664648340),(481,15385147566807392395317),(482,8523418180336443785364),(492,129208119910581),(501,83566709350441),(504,990902981179383898),(505,123709958095001),(506,14966702170),(510,14353287334229856206878),(521,990910679036108962),(548,113261980008599),(550,1085471976418877609),(554,1085491218006483097),(555,1058467972988379226),(558,2080894),(571,17114685665),(578,3320787768322956607492),(579,195719647174733),(592,8781713157805590249637),(594,13578415989046484197455),(609,4612194981816639905828),(614,1603350193397932105),(616,12987016787981905911887),(626,123159329751244),(628,126457663250629),(641,3023205),(643,115460939186895262470824063),(694,38388006895682099480059957),(701,1085498367919579305),(718,13020602547),(733,103366375415972),(738,130304879992992),(739,93695551328666362029875225),(754,1085491220020134095),(760,14056990994651775721527),(770,2089185),(771,1711436585461620827),(781,123709555122333),(782,1044962122244227267),(794,208915598368813),(795,3984938117768413618217),(799,1013430876934635679),(813,13577312605488443662409),(829,8892402629447102455981),(833,1085495069049110735),(845,132507192090782),(863,132507192058014),(874,1612398075589779559),(882,1914091971288031279),(947,3416427),(953,3449141),(956,130869835760325128897200163),(957,8892186430823445373088),(969,1523770),(970,3219739),(976,219908366032931),(980,231453774987314),(982,4686036005156035461182),(988,3449129),(989,3481897),(993,3219755),(1014,3383611),(1017,3383643),(1019,14094924830806597451855),(1022,4686036005156035502171),(1024,3416411),(1028,100617461989529),(1029,1603407919570575428),(1031,15101296788),(1036,8892389092256921264297),(1042,229254751731762),(1048,103366643867802),(1058,3514721),(1061,3416421),(1063,3481957),(1073,3481963),(1076,1603350193733214249),(1077,15772082339),(1082,3481969),(1083,1071985919098699949),(1085,227055728476210),(1091,37782916629923850497703956),(1107,4612172461069388365874),(1114,1058470169394167970),(1123,4612172440176251281444),(1124,14093884491596361588791),(1127,37783101322573158076080181),(1137,140203504967863),(1139,130857454854339),(1141,15772180658),(1143,15772065955),(1145,14496292935),(1146,8892344065607100465333),(1147,1711436584387567645),(1149,1711436585461309493),(1154,1720444882952609847),(1156,131957099831405),(1158,195720318378052),(1159,1603340845535633449),(1174,855787295844262058),(1188,4685914399168258334775),(1198,123709555138719),(1216,13825990839),(1226,72846303856305310170136739),(1236,132506252452017),(1243,15101321390),(1260,8707921672961711882405),(1302,15772475570),(1303,4612100382032457539620),(1307,3481959),(1309,1720444883153936415),(1314,1085496718316355754),(1315,1630365194897940522),(1321,195720318345252),(1331,38387453335714659312222246),(1334,15827743316089871400992),(1335,37782510954696407830143008),(1336,195719982514212),(1338,1711436584387829820),(1340,3383679),(1341,1603350194001715241),(1360,3416445),(1363,123709957701785),(1368,104465887043750),(1370,1711436583984865309),(1371,37783101322573159217193033),(1375,210015244378174),(1382,113262516822174),(1384,15385413319322950934635),(1393,196819494158374),(1395,1663173),(1401,14765719755),(1405,1085471975949017248),(1407,13289054361),(1409,1085468677548400800),(1413,129208119943351),(1416,11476992165),(1421,11437553315291882373142),(1425,563012082405703748),(1426,208915598762076),(1429,918837140133249183),(1435,1612358492768493606),(1437,13577312604388260913200),(1439,11437260581316170539030),(1440,208915598680141),(1443,1612358492768493638),(1444,1013431976445968540),(1448,7018411948854286449054533474811925),(1453,1720444884228071518),(1454,15168102581),(1463,3449191),(1464,71333560148283137287602345),(1465,3449143),(1468,13208364209366475661353),(1474,4612122919274463854624),(1477,4686036005155095937084),(1478,115463853326510728799469599),(1480,123156108107928),(1482,38387564232380472663433271),(1491,10920972421984172711972),(1495,1657393389933281360),(1503,106389051217826614434390085),(1507,11363464594523139973140),(1511,11585127268431583174682),(1514,4612194985665668546608),(1515,196819964190758),(1518,1058450378654703779),(1519,1720444883825385566),(1523,1711436585126076507),(1534,1720444884228071486),(1537,1720444883153903647),(1544,132507057873052),(1549,1013428677374501024),(1551,127006143865001),(1555,878301993499820183),(1558,8892402629447102578844),(1560,6936804533563976687785),(1569,11437260581316170539046),(1573,69520245219352135603650710),(1579,125736254805352517990801458),(1583,102266125508775),(1588,12550856857),(1589,1022421581367271574),(1599,13208440772759499759657),(1600,1720444883825385534),(1601,855785096552530073),(1602,855785096552530079),(1607,14899667097),(1608,1085498367919390893),(1613,1013413282600845465),(1615,1062978720179380399),(1619,15503630499),(1622,102266259726501),(1633,15906611389),(1641,120960776052889),(1644,15235383493),(1648,195721459228708),(1650,1035932929870848162),(1653,10921215616363648040968),(1658,15436701895),(1667,102266595188891),(1669,13577366650333441122352),(1670,1711436585125765173),(1674,100617462005913),(1680,131405465313438),(1694,4686036005155968368732),(1706,15101305004),(1715,12550840473),(1716,13154820249),(1721,13691756731),(1725,72846340749790159054356616),(1727,13691756725),(1731,1878069771338784859),(1738,112162468438180),(1745,6789190041979778793608),(1746,9408717783985095516313),(1749,6789194545579406164120),(1755,14765432985),(1757,572019282264277054),(1759,8892371076208338976904),(1768,918833841732616340),(1773,1144028117624897718),(1788,1711499815500619836),(1789,123159329751237),(1796,8191327246863545155742),(1809,6369414459848786694579663816376346)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2475463 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x70c3d487ed02c5 0xb4c5178893111a 0x13c0da87930426 0x215c01a409d824e) (w 0x175c04881a90fc2 0xd604a80d905a2 0x2a9c04f82c90101 0xd4076819107e6)) (q (w 0x2ad438d839704da 0x30c318804f036a 0x20601b817106de 0x2540e183050001) (w 0x13ac5c6810104f2 0x1ea453c87f709da 0x22343b98b7316de 0xb4406c80811126))) (q (q (w 0x9404e803702e2 0x49c0da80c30bae 0x19cc33a86550c62 0x13c33481590026) (w 0x2e9c08e40018006 0x1cc455f82530b1a 0x1edc44f85570e66 0x7240118a2f0056)) (q (w 0x355420185cc804b 0x19ec4db80ef0096 0xae64f805d007e 0x1acc0ec80250f26) (w 0x41db81350bce 0x195433481590026 0x144c093804f036a 0x121c0b140018006)))) (q (q (q (w 0x6dc3d487ed00ea 0x1fdc02c81cb0386 0x227c4638893111a 0x8c1ce8d0d10ae) (w 0x9b2012c5d705a6 0xfe06083f31ae6 0x30c0e4813503b1 0x6d41ce8025118e)) (q (w 0x3b2012c631009e 0x15542ab803f006a 0x18c402781b50a9a 0x1fdc13040358f26) (w 0x2dbc53c85f9171a 0x13b427581b716e6 0x1c5c4538893111a 0x5c416880d9006a))) (q (q (w 0x49406180370bae 0xd60128793009e 0x4d42f386b30055 0x1e4c0cb8035076e) (w 0x144c0938013004a 0xae2009c0010006 0x144c1be837f15e6 0x223413e8170804b)) (q (w 0x1e4c10088fb01ce 0x56422e8127009e 0x142430680648057 0x144c04c824d136e) (w 0x7843bc4035876e 0x17e431b88530466 0x187201bc2d10392 0xdc14c8093014e))))) (q (q (q (q (w 0x25405e87c90476 0x144c2aa855701ee 0xde1b780250c62 0x1e5405d847d16a1) (w 0xc045c686f902ce 0x29e43f985f9121e 0x6dc3b98b7310ea 0x1c5c4498895111a)) (q (w 0xb440188037074a 0xe5c5ee8b0b02e2 0xd40ec81c9118e 0x94015836f04ee) (w 0x4c0ac805b076e 0x13c0da8001024a 0xc289845d024e 0x2d1c4798bde8003))) (q (q (w 0x227c42b85130186 0x16bc02781ad0686 0x87a009c127036a 0xdf41bf818100e2) (w 0x2c0ec40258a26 0x231c44681c904fa 0x49c027839d1a1a 0x18a005c0030a26)) (q (w 0x188c1d3810b10ca 0xe9405c88868057 0x315c5c683d50056 0x3b40a7817105a2) (w 0x49428981910296 0x13c1a1889f0fc2 0x9409381b50b5e 0xedc005879304ee)))) (q (q (q (w 0x1554101402b8006 0x22540518b2501da 0x231c4278397074a 0x7640e48a7b029e) (w 0x9400587930056 0x9bc36b8013076e 0xd0c3db8251024a 0xc2d7804f035a)) (q (w 0x231a005c127036a 0x2ac05d81c9074a 0x4040a787cb0cb6 0x129c0b582890412) (w 0x2d6c5fe86db175e 0x227c00581590456 0x6b4092834310e2 0x13c0da800104a2))) (q (q (w 0x117400185af024e 0x2e1ed892c8003 0xf6c013843f0375 0x170c114402582ae) (w 0xae13983ad0b8a 0x182018c0330001 0x8e201ac38b0722 0x35ea01bc3db18d2)) (q (w 0x26a4595403f83fa 0x64c289804d0b9a 0xfbc642404b8b32 0x30b41d7803680bb) (w 0x18e2f6869b08de 0x38463480170f25 0x6b200bcc8f07ea 0x35c02f8291049e)))))) (q (q (q (q (q (w 0x6cc1078cf500a2 0x31ac62580c905ce 0x41c0c58c83066a 0xecc03d817302fe) (w 0x2bfc0df84c5002e 0x3ac0708c8f0a2e 0x5e22e83190672 0x28418181cb1c45)) (q (w 0x7bc1ab8b37016a 0x1ea43f687a10042 0x1c449888d0ee6 0x28ec08e80fb0f86) (w 0xe7442b889f00b2 0x175c03782d30046 0x35cc1c881fe800f 0xdc0dd8369072a))) (q (q (w 0x1c3c983db004e 0x13c0048319029e 0xd040ec81b9036a 0x1e093803101da) (w 0x860dd806b0441 0x1dcc0808bc70129 0xf441e9818901e6 0xb4c1ce8a6f1126)) (q (w 0x6d43c982130ada 0x13c2a880ed024e 0x18c0d640378b06 0x9c1bc805d01ae) (w 0x1bc0ad803705ce 0x1c2c18021029e 0x5c076834103b2 0xc400483390bae)))) (q (q (q (w 0x30c22e8127009e 0x90432740078372 0x894427802d112a 0x33d457181df0506) (w 0x6c434d8281086a 0x8c42b80450596 0x2411a80250f26 0x13c00980310672)) (q (w 0x49c076834103b2 0xc40048339046a 0x1e003845d0186 0x1c01880870011) (w 0x146348792800f 0xd040768319037e 0x240a581d9024e 0x160198031000e))) (q (q (w 0x32442e98cc31935 0x5403084e10592 0x43406e80c90d7e 0x2c0c29080c10116) (w 0x1410c83390332 0x4e0188009000e 0x4c00bc3eb024d 0xc4004821903b2)) (q (w 0x6ea002c005000e 0x62003c3e71b4a 0x1402d401391c6 0x142436a81ac8033) (w 0x215c2cb84770a26 0x1e4a010c04f0046 0x49c001802100ce 0x30c000800502b2))))) (q (q (q (q (w 0x961578b3a8043 0x401082690005 0x53c01280de8003 0x40048339000e) (w 0x7240ec81bd0cd2 0x48402780c30986 0x21c4093800502b2 0x49c2eb86690786)) (q (w 0x30c002800102b2 0xe0dc804f0032 0x240418c690401 0x1e00180050002) (w 0x39c3c9822b119d 0x1c00b81d9183e 0x24093814f09b2 0x19a400181b90002))) (q (q (w 0x1174027800502b2 0x409d8008800f 0x2f52001c003000e 0xf9c3348351055e) (w 0x30c47181ad0d22 0x4c3c9839d02b2 0x24001800500b6 0x1e02781270002)) (q (w 0x165c289895d1c11 0x2a4022822d03f6 0x1c00b81d90616 0xce4002805b07ce) (w 0x1600180010012 0x8c284889f0a0d 0x81c3c98441066a 0x5438082e70262)))) (q (q (q (w 0xedc4ae89810662 0xce4093804f0a26 0x400480050006 0xc002826908ba) (w 0x8fa001c2f30003 0xb7c43588eb018a 0x3a440440058002 0x15440aa40078002)) (q (w 0xe441fa84568013 0x77c1e482a48027 0x27640a38daa802f 0x23bc2ce817500e6) (w 0xd6c03482cb0e06 0xe4416740198002 0x40658db70716 0x1bcc6908daa8043))) (q (q (w 0xa4418681930bca 0x113457d84e30ade 0xcec1ad85130246 0x452011c0010596) (w 0x40ea81d11aaa 0x2d2415489b6804b 0x2ac447a805f0522 0xadc1a385130c36)) (q (w 0x74c6ca40278002 0x17947048b490ade 0x9c4c083e30b2a 0x4289861b12ba) (w 0xb6129811c804f 0x1241f8809b0625 0x22018c0010722 0x1cc02a40098006))))))) (q (q (q (q (q (q (w 0x2ec05f40378002 0x17c1c8804280ab 0xf6400040438bce 0x188c0d58a4480b3) (w 0x4bc19788e700e6 0x1acc2f3805911de 0x31c00040598002 0x1acc01e857a80bb)) (q (w 0x90c06240638002 0x2c442ce8dd1019a 0x179c021864d0226 0xeec01d40658002) (w 0x42ce8073006e 0x540fe8da2806f 0x13e402281170c7e 0x941db835b1b6e))) (q (q (w 0xee00085130c36 0x13e400f856f0281 0x19e0008ca70a26 0xff2034cb5d0001) (w 0xcaa035c095039e 0x35a2037c0010892 0x145c0578cd30932 0x19e403640718002)) (q (w 0xbc13d864b0546 0x167403987010596 0x1a6c43b402f8002 0x2b9c66c806104e2) (w 0x31c0b6854d0722 0x22c28b8cd31ad2 0x317c6d5406d8002 0x419e82da80eb)))) (q (q (q (w 0x179427484f880f7 0x206289837d04fe 0x35fc27181db06a5 0xb6c03d817f07f6) (w 0x428d819908aa 0x64c026809680f7 0x376c6728acd003a 0x186c01280231b56)) (q (w 0x403d82cb0a26 0x416f81ec803b 0x40fc89948047 0x1af426f86f0804b) (w 0x12546fd8500809b 0x13447386f1018a 0x184c381404d8002 0xb2c31180af009a))) (q (q (w 0x1dea03dc001007a 0x54288818d02e6 0x167418386830882 0x4311807b0e02) (w 0x5ec0b7877a810f 0x21c03d8307015a 0x2dc4030407b8002 0x376c12a877b032a)) (q (w 0xb2c37884e500fe 0xda03fc0011afe 0x10c05782cf0716 0xde000803d0bce) (w 0x2043c0010196 0x41404b409186c2 0x35542b783b91862 0x404885130076))))) (q (q (q (q (w 0x8e1db80228077 0x2048c35d0001 0xee4000409386b6 0x26e1d580008133) (w 0x204ec2e10001 0xc1a240a18622 0x29618780008147 0x2054c2df0001)) (q (w 0x32c00040ab8612 0x2c60668000815b 0x205ac3470001 0x23bc00040b98ef6) (w 0x2fe68a80008177 0x2060cd690001 0x359c00040c59afe 0x32640c8000818f))) (q (q (w 0x2065cad10001 0xc19140cd8492 0x35e1ac800081ab 0x206ec0030399) (w 0x2bc00040df878a 0xf601e8000815f 0x2070c61b0001 0x202400040e98b3a)) (q (w 0x3be172800081d7 0x2079c2e30001 0x16ec00040f78696 0x236046800081f7) (w 0x204bc0970001 0xa7c0004101828e 0x41e6538000820b 0x2085c2bd0001)))) (q (q (q (w 0xf04000410d8676 0x45620980008223 0x207ec0fd0001 0xe240004117823e) (w 0x47e45a8000823b 0x200fc01f0001 0x1f400041239b6e 0x3d607a800080fb)) (q (w 0x2092c21b0001 0x6bc00040298052 0xe001825c8003 0x1c0a03cc5ef00f1) (w 0x8140eb4127813a 0x20e07580bf0106 0xd606b80350299 0x2fe2c683d70e65))) (q (q (w 0x44206bcb910171 0x324085808d022e 0x2e41b482768193 0x1e840d1882481d7) (w 0x99c24380dd01f2 0x1c640a1884b0bf2 0x2c4407d40dd9542 0x9aa005c09b0016)) (q (w 0x1e207cc1970096 0x26c09380f51622 0x4b401a4079813a 0x49c00081070bd2) (w 0x91c0824035813a 0xa601e8028820b 0x179c04e810b023d 0x6000880e8223)))))) (q (q (q (q (q (w 0x45e0e0823310f5 0x42c057856f0229 0xe140ff411f813a 0xb7403741278722) (w 0x2bc1c8811907ea 0x5c640412b8152 0x32c42b889f17ae 0x117400281ad0022)) (q (w 0x13c06180b50152 0x2f3a002c7930256 0x43c1cb88490fda 0x19e402380190062) (w 0x1e4c05783910092 0x2e200bc09302e2 0xac40628d0702ee 0x1a6c35c83830026))) (q (q (w 0x3a405d8073005e 0x227a009c093002e 0x4464087ad01ba 0x175c00981ad04a2) (w 0x1e4c0b883cf0186 0x13c0da820f08ba 0x28ec03b4013800a 0x22844348b4111ee)) (q (w 0x2dcc355884b1542 0xcfc2e38a670fc2 0x6d406c81e9079e 0x2dcc58d4017809e) (w 0x22c084889301a2 0x2443c9851700da 0x3b400cc04f015a 0x4c0ec81e9002e)))) (q (q (q (w 0x1e4c0dc845d0186 0x16002808f02e2 0xf6c41880d70015 0x49a005c0c70136) (w 0x1f407f80fd01d6 0x2841c8815d022a 0x24c085808d015e 0x4e002809b013a)) (q (w 0x9c4072855b0005 0x175c0d682510022 0x224c5a088650186 0x2dbc45081b5009e) (w 0x76403c81ad18fe 0x30c00581710026 0x20400281b908ba 0x193c65680748007))) (q (q (w 0x46403786b708ca 0x17c04982cb00e2 0x1605480af0cf2 0x11740d680111a79) (w 0x3c40be4013809e 0x7ac62183250146 0x94c04a87e90272 0x361c5a088f70c6a)) (q (w 0x228444f8b731542 0xf3c48284ed09d6 0x140b8808f0112 0x160c00980c3041e) (w 0xc0dc855108ba 0x1602781b50f26 0x73c44b818914d9 0x28ec39980390252))))) (q (q (q (q (w 0x13c0da86730cea 0x23dc00d802c805f 0x227c4528aa1108a 0x6d433a8673005e) (w 0x45c08d401b809e 0x28ec3998a53016e 0x223444f81b70fe6 0x175c5f38d871126)) (q (w 0x1ab435585830aa2 0x2e12016c04f036a 0x13c0e7819b0312 0x40c53a402f836a) (w 0x227c4528aa1108a 0x19cc00d802f0e66 0x1aac356802d0cea 0x13c3c985830aa2))) (q (q (w 0x2efc00d402d836a 0x6f4119818314e2 0x2f40f381e30c02 0x2dbc400884501f6) (w 0x22941cb83a1036e 0x19d433988a1113e 0xb43fe872f1716 0x1e4c2c185510bae)) (q (w 0x3b200dc04f036a 0x6e4061801b000e 0x142003c1d908ba 0x304091805d0932) (w 0x5c4047801701da 0x1b5c00281d9000e 0x117400181b90186 0x10467540058f26)))) (q (q (q (w 0x240a780f50f72 0x31c076809b013a 0x13c0da80c903b2 0x3240ec833f03d2) (w 0x31c00580ed02e2 0x160c00980050372 0x117406181b90aa2 0x72001c04f0006)) (q (w 0x1bba002c0270126 0x53c04f821d055e 0x2de40d6868f1822 0x1f943dd8a3718fe) (w 0x140ec81e90b8e 0x5c404780e1079e 0x175c22e80270a26 0x43407687930186))) (q (q (w 0x144c08f40058006 0xffc2708c1a800f 0x3554067802b04ee 0x109c11880a509f2) (w 0x33844058639037a 0x31fc42b884b0ece 0x6b4128801102e2 0x3e401385130096)) (q (w 0x76404d809d0bae 0x1174027810d0186 0xcc0018005000e 0x3dc04c80828007) (w 0x13403f40058006 0x94401087fd0d1e 0xb2c0128063007a 0x140dc80910c46)))))))) (q (q (q (q (q (q (w 0x434001845d018e 0x1acc0324007809e 0x26001865504a2 0x41c35f81df01b5) (w 0x15c00c808b0212 0xc04880c70a2e 0x140b8845d015a 0x12840804011800e)) (q (w 0x9c432a83970d66 0x227c5508d870e36 0x442a88583120a 0xc22e800701be) (w 0x4340dc8091015a 0x140b880c70f26 0x8ba002c033009e 0x11401f8dbf00f6))) (q (q (w 0x24c165814b004a 0x1e00280030c46 0xc05a80f300d1 0x300c0354011800e) (w 0x4e0da83cf157e 0x243459f84170429 0x6dc5b987a919c2 0x18d447b80131142)) (q (w 0x4e027833f079e 0x67c20b80d30909 0x2dcc3d4890d167e 0x56c0098893036e) (w 0x1640d6826f029e 0xf3c04780030012 0x7640b8833f0f26 0x13c0da800501da)))) (q (q (q (w 0x8cc14c89488013 0x7840698095017a 0x2cfc5a0863511ee 0x227c5b98aa1063e) (w 0xf3c2c189051142 0x2402781b5067e 0x3b40088171011e 0x6e43c9845d000a)) (q (w 0x9c003c00703b2 0x7c2f481c48013 0xc0028513020e 0x2c003c009000e) (w 0xb2c01e804c8013 0x1a3c04e8623015e 0x5a43d48233033a 0x224c399888d0fe6))) (q (q (w 0x300c08d826f17ce 0x1aa42c18d87113e 0x5c40dc87fd0d4e 0x4740d6845d04a2) (w 0xc0038009006a 0x3382005c04f036a 0x8cc00581d90382 0x1ccc08d81690f52)) (q (w 0x227c0db87f31806 0x224c44686a70d52 0x160c5f387fd1b0e 0x6b4128826f006a) (w 0x6e422e8003023a 0x13c003800902e2 0x15bc66c4009836a 0x603380010e06))))) (q (q (q (q (w 0x2e2208c270a19 0x540058105003d 0xedc289804b04ee 0xc0038005004e) (w 0x564001c0330012 0x1e001805a800b 0x21d4252800d029d 0x181c449889516de)) (q (w 0x18c409084770372 0x13c00285d70cd2 0x26061820f000e 0x10b40fb800f00a9) (w 0x1294076814f09b2 0x21d437288450182 0x225444b842716de 0x181c59181c71126))) (q (q (w 0x11dc0dc85510986 0x175c33481d90242 0x1c0278005036a 0x6e2004c0c30012) (w 0x4840a78ab70c0a 0x240d686911212 0x1400180070186 0x262ff8007809e)) (q (w 0x2e0028669009d 0xb14066860f045d 0x25c03080ab0226 0x11402180b1015e) (w 0x24c043803d006e 0x360038029000e 0x181a008c0e7000d 0x4e002804f0be2)))) (q (q (q (w 0x24c009803b0371 0x3422e801102e2 0x44400380030f26 0x61c0c7400d800e) (w 0x21142e08b3b09a2 0x225444b80ed10ea 0x136455b85510182 0x2c31881b90c0e)) (q (w 0x2cc0a781210e56 0x2400686c50bce 0x1c001804f000a 0x36003800d055a) (w 0x1c00680ef1459 0x36001800d014e 0x32c4384011835a 0x6e40a784d9175e))) (q (q (w 0x2a422e822b0046 0x14008804f016a 0x4e00680070006 0x208c22f84a31729) (w 0x37e431a83a100a6 0x36ec550841908fe 0xf3c44f83710f5a 0x5c422e822b1192)) (q (w 0x44001826f0026 0x13c0da800b000a 0xd43c94015801a 0x36ea00ac007002a) (w 0xf3c1b887ad0a56 0x5c422e822b1192 0x1413780150026 0x34005804f0022)))))) (q (q (q (w 0x140c13340178006 0x155c2aa80d504c6 0x11741158b251bf2 0x13c00b826f002a) (w 0x3400181b5000a 0x96404240198022 0x2fc39881a1099e 0x33845d78d0b148e)) (q (w 0x6dc43a886314f2 0x644498895111a 0x5c422e822b029e 0x1400b80150026) (w 0x34001804f0022 0x6e2009c1210007 0xc003860704d2 0x56002804f0026))) (q (q (w 0x38c59d800f03e5 0x9a426681b909b2 0x109c06080ed029e 0x1a541378ce1121a) (w 0x21d444981b70d2e 0x5444b8845112a 0x140058013036a 0xc0088009009e)) (q (w 0x2004c00d000e 0x6e42898597024a 0xc004814f156e 0x14009800d000e) (w 0xb009e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  intro h32 h44 h50 h52 h58 h59 h61 h64 h96 h100 h105 h106 h107 h114 h122 h123 h125 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475463 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3620,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z935,Z4167,Z935,Z935⟩,(R u96 Z1625 96),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3839,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1105,(R u6 Z1918 6),Z2793⟩,⟨⟨Z557,Z3968,Z557,Z557⟩,(R Z1293 u58 58),(R (R u106 (R Z2168 u105 105) 106) u122 122),(R u121 Z2943 121)⟩,⟨⟨Z735,Z4049,Z735,Z735⟩,Z1460,Z2384,Z3415⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3668,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z978,(R u65 Z1679 65),Z2678⟩,⟨⟨(R u1 Z386 1),Z3883,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1148 71),Z1958,Z2815⟩,⟨⟨Z612,Z3984,Z612,Z612⟩,(R Z1345 u59 59),(R u106 Z2262 106),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨(R u1 Z798 1),Z4073,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1491,(R u107 Z2420 107),Z3470⟩⟩,⟨⟨⟨Z161,Z3760,Z161,Z161⟩,Z1035,(R u107 Z1786 107),Z2730⟩,⟨⟨(R u106 Z451 106),(R Z3916 u100 100),(R u106 Z451 106),(R u106 Z451 106)⟩,Z1196,(R u71 Z1999 71),Z2840⟩,⟨⟨(R u6 Z651 6),Z4008,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1389,Z2317,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u50 Z849 50),(R Z4108 u100 100),(R u50 Z849 50),(R u50 Z849 50)⟩,(R u96 Z1523 96),(R (R Z2461 u44 44) u64 64),Z3517⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3801,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1069 6),(R Z1875 u5 5),(R u50 Z2759 50)⟩,⟨⟨(R u107 Z510 107),Z3939,(R u107 Z510 107),(R u107 Z510 107)⟩,(R u121 Z1249 121),Z2045,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u7 Z694 7),(R Z4029 u60 60),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1415,Z2357,Z3341⟩,⟨⟨Z900,Z4145,Z900,Z900⟩,(R u96 Z1564 96),(R u57 Z2502 57),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3641,(R u1 Z17 1),(R u1 Z17 1)⟩,Z945,(R (R u96 Z1636 96) u128 128),Z2623⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3866,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1118 7),(R u6 Z1925 6),(R Z2802 u114 114)⟩,⟨⟨Z577,Z3972,Z577,Z577⟩,Z1303,(R (R u107 (R Z2217 u105 105) 107) u123 123),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z752,Z4057,Z752,Z752⟩,Z1468,Z2392,Z3433⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3690,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1000,(R u50 Z1696 50),(R (R Z2694 u100 100) u114 114)⟩,⟨⟨(R u65 Z402 65),Z3899,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1155 71),(R u7 Z1968 7),Z2821⟩,⟨⟨Z619,Z3988,Z619,Z619⟩,Z1356,Z2280,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z814,(R Z4078 u100 100),Z814,Z814⟩,(R Z1505 u32 32),(R u107 Z2425 107),Z3481⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3775,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1043,Z1812,Z2745⟩,⟨⟨(R u106 Z460 106),Z3924,(R u106 Z460 106),(R u106 Z460 106)⟩,(R u96 Z1204 96),(R u71 Z2004 71),Z2845⟩,⟨⟨(R u70 Z664 70),Z4012,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1403,(R (R Z2327 u105 105) u125 125),Z3318⟩,⟨⟨(R u50 Z860 50),(R Z4112 u100 100),(R u50 Z860 50),(R u50 Z860 50)⟩,Z1534,(R Z2482 u128 128),Z3524⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3823,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1076 6),Z1884,(R u50 Z2764 50)⟩,⟨⟨Z521,Z3945,Z521,Z521⟩,(R u121 Z1257 121),(R Z2063 u100 100),Z2891⟩,⟨⟨(R u7 Z704 7),Z4033,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u96 Z1419 96),(R u106 Z2362 106),Z3375⟩,⟨⟨Z907,(R Z4155 u60 60),Z907,Z907⟩,(R u96 Z1569 96),(R u121 Z2528 121),Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3652,(R u65 Z23 65),(R u65 Z23 65)⟩,Z952,Z1640,Z2630⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3875,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1126 7),(R u70 Z1941 70),Z2807⟩,⟨⟨Z584,Z3976,Z584,Z584⟩,(R Z1318 u122 122),(R (R u107 (R Z2222 u105 105) 107) u123 123),(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z772,Z4061,Z772,Z772⟩,(R Z1478 u125 125),(R u107 Z2409 107),Z3439⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3706,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1004,(R u106 Z1724 106),Z2700⟩,⟨⟨(R Z417 u105 105),Z3905,(R Z417 u105 105),(R Z417 u105 105)⟩,Z1170,(R u7 Z1976 7),Z2832⟩,⟨⟨(R Z628 u69 69),Z3998,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1371 u123 123),Z2289,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z830 65),Z4085,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1511 96),Z2437,Z3500⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3782,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1053 u69 69),(R (R Z1825 u44 44) u52 52),(R Z2751 u125 125)⟩,⟨⟨Z474,Z3931,Z474,Z474⟩,(R u57 Z1220 57),Z2019,Z2850⟩,⟨⟨(R u70 Z673 70),Z4016,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u96 Z1407 96),Z2332,Z3323⟩,⟨⟨Z873,Z4136,Z873,Z873⟩,Z1549,(R Z2486 u128 128),Z3550⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3827,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1091 70),Z1892,Z2768⟩,⟨⟨Z533,Z3949,Z533,Z533⟩,Z1263,(R u106 Z2154 106),Z2908⟩,⟨⟨(R u71 Z720 71),Z4040,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1433,(R u106 Z2367 106),Z3382⟩,⟨⟨Z921,(R Z4159 u60 60),Z921,Z921⟩,Z1573,(R Z2537 u114 114),Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3658,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z974 u52 52),(R u1 Z1658 1),(R Z2642 u123 123)⟩,⟨⟨(R u1 Z377 1),Z3879,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1139 71),(R u70 Z1949 70),Z2811⟩,⟨⟨(R Z601 u5 5),Z3980,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1322,(R u107 Z2255 107),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u96 Z784 96),Z4068,(R u96 Z784 96),(R u96 Z784 96)⟩,Z1486,(R u107 Z2415 107),Z3446⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3754,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1027 u5 5),Z1752,(R Z2722 u61 61)⟩,⟨⟨Z433,Z3909,Z433,Z433⟩,(R Z1189 u32 32),(R u71 Z1991 71),Z2836⟩,⟨⟨(R u6 Z642 6),Z4004,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1375,(R Z2301 u61 61),Z3257⟩,⟨⟨(R u65 Z837 65),Z4089,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 Z1518 96),(R Z2457 u44 44),Z3510⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3787,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1060 6),Z1864,Z2755⟩,⟨⟨(R Z500 u43 43),Z3935,(R Z500 u43 43),(R Z500 u43 43)⟩,(R u57 Z1229 57),Z2028,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u70 Z679 70),Z4023,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1411,Z2343,Z3333⟩,⟨⟨(R Z895 u114 114),Z4141,(R Z895 u114 114),(R Z895 u114 114)⟩,(R Z1555 u32 32),(R u57 (R u50 Z2493 50) 57),Z3568⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3831,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1099 70),(R Z1902 u69 69),Z2782⟩,⟨⟨(R Z552 u44 44),(R Z3956 u100 100),(R Z552 u44 44),(R Z552 u44 44)⟩,Z1280,(R (R u106 (R Z2164 u105 105) 106) u122 122),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z727 71),(R Z4045 u60 60),(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1453 u61 61),(R u106 Z2372 106),Z3388⟩,⟨⟨Z928,Z4163,Z928,Z928⟩,Z1579,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3632,(R u1 Z9 1),(R u1 Z9 1)⟩,Z937,(R u96 Z1627 96),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3841,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1110,(R u6 Z1920 6),Z2794⟩,⟨⟨Z563,Z3969,Z563,Z563⟩,(R Z1294 u58 58),(R (R u106 Z2169 106) u122 122),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z739,(R Z4051 u100 100),Z739,Z739⟩,Z1462,Z2385,Z3417⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3670,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z995,(R u65 Z1682 65),Z2680⟩,⟨⟨Z391,Z3884,Z391,Z391⟩,(R u71 Z1150 71),(R u7 Z1962 7),Z2817⟩,⟨⟨Z613,Z3985,Z613,Z613⟩,(R Z1346 u59 59),(R u106 Z2265 106),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R u1 Z800 1),(R Z4074 u60 60),(R u1 Z800 1),(R u1 Z800 1)⟩,Z1499,(R u107 Z2421 107),Z3472⟩⟩,⟨⟨⟨Z162,Z3761,Z162,Z162⟩,Z1037,(R u107 Z1789 107),Z2733⟩,⟨⟨(R u106 Z454 106),Z3921,(R u106 Z454 106),(R u106 Z454 106)⟩,(R u96 Z1198 96),(R u71 Z2000 71),Z2841⟩,⟨⟨(R u6 Z653 6),(R Z4009 u60 60),(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1400 u32 32) u60 60),(R (R Z2323 u105 105) u125 125),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u50 Z854 50),(R Z4109 u100 100),(R u50 Z854 50),(R u50 Z854 50)⟩,Z1525,Z2465,Z3519⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3803,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1071 6),Z1880,(R u50 Z2760 50)⟩,⟨⟨(R u107 Z513 107),Z3942,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u121 Z1251 121),Z2051,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u7 Z697 7),Z4030,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1416,Z2358,Z3353⟩,⟨⟨Z902,Z4146,Z902,Z902⟩,(R u96 Z1565 96),(R u57 Z2503 57),Z3575⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3644,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z947,(R (R u96 Z1637 96) u128 128),Z2624⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3868,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1120 7),(R u70 Z1935 70),(R Z2804 u114 114)⟩,⟨⟨Z578,(R Z3973 u60 60),Z578,Z578⟩,Z1307,(R (R u107 (R Z2219 u105 105) 107) u123 123),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨(R Z760 u32 32),Z4058,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1471,Z2396,Z3434⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3697,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1001,(R u50 Z1699 50),(R (R Z2696 u100 100) u114 114)⟩,⟨⟨(R u65 Z405 65),Z3902,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1156 71),(R u7 Z1971 7),Z2823⟩,⟨⟨Z622,(R Z3991 u100 100),Z622,Z622⟩,Z1360,Z2281,Z3211⟩,⟨⟨(R u65 Z821 65),Z4081,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1508 96),(R u107 Z2427 107),Z3486⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3776,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1045,(R (R Z1820 u44 44) u52 52),(R Z2747 u125 125)⟩,⟨⟨(R u106 Z463 106),Z3928,(R u106 Z463 106),(R u106 Z463 106)⟩,(R u96 Z1207 96),Z2011,Z2846⟩,⟨⟨(R u70 Z667 70),Z4013,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1404,(R (R Z2328 u105 105) u125 125),Z3319⟩,⟨⟨(R u50 Z863 50),Z4132,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1545,Z2483,Z3545⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3824,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1077 6),Z1886,(R u50 Z2765 50)⟩,⟨⟨Z527,Z3946,Z527,Z527⟩,(R u121 Z1258 121),(R u57 Z2081 57),Z2898⟩,⟨⟨(R u7 Z706 7),Z4034,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1420 96),Z2363,Z3376⟩,⟨⟨Z913,Z4156,Z913,Z913⟩,(R u96 Z1570 96),(R u121 Z2529 121),Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3653,(R u65 Z25 65),(R u65 Z25 65)⟩,Z962,(R u1 Z1644 1),Z2633⟩,⟨⟨Z368,Z3876,Z368,Z368⟩,(R u7 Z1127 7),(R u70 Z1944 70),Z2808⟩,⟨⟨Z590,Z3977,Z590,Z590⟩,(R Z1319 u122 122),(R u107 (R u106 Z2250 106) 107),Z3158⟩,⟨⟨(R u96 Z775 96),Z4062,(R u96 Z775 96),(R u96 Z775 96)⟩,(R Z1479 u125 125),Z2412,Z3441⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3733,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1019,(R (R Z1742 u100 100) u114 114),Z2703⟩,⟨⟨Z421,Z3906,Z421,Z421⟩,Z1176,(R u7 Z1977 7),Z2833⟩,⟨⟨Z633,Z3999,Z633,Z633⟩,(R Z1372 u123 123),(R Z2297 u61 61),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z832 65),Z4086,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1512,Z2439,Z3501⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3783,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1055 u69 69),Z1852,(R Z2752 u125 125)⟩,⟨⟨Z477,Z3932,Z477,Z477⟩,(R u57 Z1223 57),Z2022,Z2855⟩,⟨⟨(R u70 Z674 70),Z4017,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u96 Z1408 96),Z2333,Z3327⟩,⟨⟨Z876,(R Z4137 u60 60),Z876,Z876⟩,Z1550,(R Z2487 u128 128),Z3563⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3828,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1093 70),Z1895,(R u50 Z2770 50)⟩,⟨⟨Z539,Z3950,Z539,Z539⟩,Z1269,(R u106 Z2156 106),(R Z2909 u128 128)⟩,⟨⟨(R u71 Z721 71),Z4042,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1440,(R u106 Z2368 106),Z3384⟩,⟨⟨Z924,Z4160,Z924,Z924⟩,Z1575,(R u50 Z2548 50),Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3660,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z975 u52 52),(R u65 Z1670 65),(R Z2644 u123 123)⟩,⟨⟨(R u1 Z379 1),Z3880,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1142 71),(R u70 Z1950 70),Z2812⟩,⟨⟨(R Z602 u5 5),Z3981,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1327,(R u107 Z2256 107),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z787,Z4069,Z787,Z787⟩,Z1487,Z2416,Z3456⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3756,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1028 u5 5),(R Z1768 u43 43),(R Z2725 u61 61)⟩,⟨⟨(R Z443 u42 42),Z3910,(R Z443 u42 42),(R Z443 u42 42)⟩,(R u96 Z1191 96),(R u71 Z1993 71),Z2837⟩,⟨⟨(R u6 Z647 6),Z4005,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1377,(R Z2302 u61 61),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z840,(R Z4104 u100 100),Z840,Z840⟩,(R u96 Z1519 96),(R (R Z2458 u44 44) u64 64),Z3512⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3789,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1063 6),Z1866,Z2756⟩,⟨⟨(R u107 Z504 107),Z3936,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u57 Z1231 57),Z2033,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z682,Z4024,Z682,Z682⟩,(R u96 Z1412 96),Z2345,Z3335⟩,⟨⟨(R Z896 u114 114),Z4142,(R Z896 u114 114),(R Z896 u114 114)⟩,(R u96 Z1561 96),(R u57 (R u50 Z2496 50) 57),Z3569⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3833,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1100 70),Z1905,Z2783⟩,⟨⟨(R Z553 u44 44),Z3961,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1281,(R u106 (R Z2165 u105 105) 106),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z729 71),Z4046,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1454 u61 61),(R u106 Z2374 106),Z3390⟩,⟨⟨Z929,Z4164,Z929,Z929⟩,Z1586,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3603⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3633,(R u1 Z11 1),(R u1 Z11 1)⟩,Z939,(R u96 Z1634 96),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3854,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1113 7),(R u6 Z1921 6),(R Z2800 u114 114)⟩,⟨⟨Z566,Z3970,Z566,Z566⟩,(R Z1295 u58 58),(R u107 Z2201 107),Z3098⟩,⟨⟨Z743,Z4054,Z743,Z743⟩,Z1465,Z2386,Z3425⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3684,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z998,(R Z1687 u105 105),Z2682⟩,⟨⟨(R u65 Z396 65),Z3885,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1152 71),(R u7 Z1965 7),Z2818⟩,⟨⟨Z616,Z3986,Z616,Z616⟩,(R Z1348 u59 59),Z2276,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R u1 Z804 1),Z4075,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1500,Z2422,Z3477⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3762,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1039,(R Z1795 u100 100),Z2738⟩,⟨⟨(R u106 Z457 106),Z3922,(R u106 Z457 106),(R u106 Z457 106)⟩,(R u96 Z1200 96),(R u71 Z2002 71),Z2843⟩,⟨⟨Z656,(R Z4010 u60 60),Z656,Z656⟩,(R (R Z1401 u32 32) u60 60),(R (R Z2325 u105 105) u125 125),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z856,(R (R Z4110 u60 60) u100 100),Z856,Z856⟩,Z1526,Z2470,Z3521⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3805,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u6 Z1073 6),Z1881,Z2761⟩,⟨⟨(R u107 Z516 107),Z3943,(R u107 Z516 107),(R u107 Z516 107)⟩,(R u121 Z1252 121),(R Z2059 u100 100),Z2886⟩,⟨⟨(R u7 Z700 7),Z4031,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1417,(R u106 Z2360 106),Z3372⟩,⟨⟨Z903,Z4153,Z903,Z903⟩,(R u96 Z1566 96),(R u57 Z2505 57),Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3645,(R u65 Z21 65),(R u65 Z21 65)⟩,Z950,(R (R u96 Z1638 96) u128 128),Z2626⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3873,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1122 7),(R u70 Z1938 70),(R Z2805 u114 114)⟩,⟨⟨Z579,(R Z3974 u60 60),Z579,Z579⟩,Z1312,(R (R u107 (R Z2220 u105 105) 107) u123 123),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u96 Z768 96),Z4059,(R u96 Z768 96),(R u96 Z768 96)⟩,(R Z1476 u125 125),Z2398,Z3436⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3701,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1002,(R u50 Z1705 50),(R (R Z2697 u100 100) u114 114)⟩,⟨⟨(R u65 Z408 65),Z3903,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1158,(R u7 Z1973 7),Z2824⟩,⟨⟨Z625,(R Z3992 u100 100),Z625,Z625⟩,Z1362,Z2283,Z3231⟩,⟨⟨(R u65 Z824 65),Z4082,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1509 96),Z2432,Z3491⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3778,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1048,(R (R Z1823 u44 44) u52 52),(R Z2748 u125 125)⟩,⟨⟨(R u106 Z466 106),Z3929,(R u106 Z466 106),(R u106 Z466 106)⟩,Z1212,Z2016,Z2847⟩,⟨⟨(R u70 Z668 70),Z4014,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1405,Z2329,Z3320⟩,⟨⟨Z866,Z4134,Z866,Z866⟩,Z1546,(R Z2484 u128 128),Z3546⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3825,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1086 70),Z1889,(R u50 Z2766 50)⟩,⟨⟨Z528,Z3947,Z528,Z528⟩,(R u121 Z1260 121),(R u57 Z2083 57),(R Z2906 u128 128)⟩,⟨⟨(R u71 Z714 71),(R Z4036 u100 100),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1421,Z2365,Z3378⟩,⟨⟨Z916,Z4157,Z916,Z916⟩,Z1571,(R u121 Z2531 121),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3654,(R u65 Z26 65),(R u65 Z26 65)⟩,Z963,(R u1 Z1647 1),Z2639⟩,⟨⟨(R u1 Z370 1),Z3877,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1129 7),(R u70 Z1946 70),Z2809⟩,⟨⟨Z596,Z3978,Z596,Z596⟩,(R Z1320 u122 122),(R u107 (R u106 Z2252 106) 107),Z3178⟩,⟨⟨(R u96 Z777 96),Z4063,(R u96 Z777 96),(R u96 Z777 96)⟩,(R Z1480 u125 125),(R u107 Z2413 107),Z3443⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3735,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1022,Z1746,Z2713⟩,⟨⟨Z424,Z3907,Z424,Z424⟩,(R Z1184 u32 32),(R u7 Z1978 7),Z2834⟩,⟨⟨(R u6 Z635 6),Z4000,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1373 u123 123),(R Z2299 u61 61),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u65 Z834 65),(R Z4087 u60 60),(R u65 Z834 65),(R u65 Z834 65)⟩,Z1513,Z2450,Z3508⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3784,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1056 u69 69),Z1857,Z2753⟩,⟨⟨Z480,(R Z3933 u60 60),Z480,Z480⟩,(R u57 Z1225 57),Z2023,Z2857⟩,⟨⟨(R u70 Z676 70),Z4018,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1409,Z2337,Z3328⟩,⟨⟨Z882,Z4138,Z882,Z882⟩,Z1552,Z2488,Z3564⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3829,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1095 70),(R Z1900 u69 69),(R u50 Z2771 50)⟩,⟨⟨(R Z550 u44 44),Z3951,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1274,(R u106 Z2158 106),(R Z2910 u128 128)⟩,⟨⟨(R u71 Z723 71),Z4043,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1450 u61 61),Z2369,Z3385⟩,⟨⟨Z925,Z4161,Z925,Z925⟩,Z1576,(R u50 Z2560 50),Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3661,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z976 u52 52),(R u65 Z1673 65),(R Z2645 u123 123)⟩,⟨⟨(R u1 Z383 1),Z3881,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1144 71),(R u70 Z1951 70),Z2813⟩,⟨⟨Z609,Z3982,Z609,Z609⟩,Z1328,(R u107 Z2259 107),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z792,Z4071,Z792,Z792⟩,Z1488,Z2418,Z3458⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3758,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1032,(R Z1772 u43 43),Z2727⟩,⟨⟨(R Z446 u42 42),Z3911,(R Z446 u42 42),(R Z446 u42 42)⟩,Z1193,(R u71 Z1994 71),Z2838⟩,⟨⟨(R u6 Z648 6),Z4006,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1378,Z2304,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z845,(R Z4105 u100 100),Z845,Z845⟩,(R u96 Z1520 96),(R Z2459 u64 64),Z3514⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3791,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1065 6),Z1869,Z2757⟩,⟨⟨Z506,Z3937,Z506,Z506⟩,(R u57 Z1232 57),Z2034,(R Z2882 u52 52)⟩,⟨⟨Z686,Z4027,Z686,Z686⟩,(R u96 Z1413 96),(R Z2351 u42 42),Z3337⟩,⟨⟨(R Z897 u114 114),Z4143,(R Z897 u114 114),(R Z897 u114 114)⟩,(R u96 Z1562 96),(R u57 (R u50 Z2497 50) 57),Z3570⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3835,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1102 70),(R u6 Z1912 6),Z2787⟩,⟨⟨Z554,Z3964,Z554,Z554⟩,(R Z1291 u58 58),(R (R u106 (R Z2166 u105 105) 106) u122 122),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z730 71),Z4047,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1457,Z2379,Z3407⟩,⟨⟨Z931,(R Z4165 u60 60),Z931,Z931⟩,(R u96 Z1614 96),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3635,(R u1 Z15 1),(R u1 Z15 1)⟩,Z942,(R (R u96 Z1635 96) u128 128),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3861,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1116 7),(R u6 Z1923 6),(R Z2801 u114 114)⟩,⟨⟨Z576,Z3971,Z576,Z576⟩,Z1300,(R u107 Z2214 107),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z746,Z4055,Z746,Z746⟩,Z1466,Z2390,Z3427⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3689,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z999,Z1693,Z2691⟩,⟨⟨(R u65 Z399 65),Z3886,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1153 71),(R u7 Z1967 7),Z2820⟩,⟨⟨Z618,Z3987,Z618,Z618⟩,Z1351,Z2277,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u1 Z811 1),Z4076,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1502 u32 32),Z2424,Z3479⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3763,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1041,Z1800,Z2739⟩,⟨⟨Z459,Z3923,Z459,Z459⟩,Z1202,(R u71 Z2003 71),Z2844⟩,⟨⟨(R u70 Z661 70),Z4011,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 Z1402 96),(R Z2326 u125 125),Z3317⟩,⟨⟨(R u50 Z858 50),(R Z4111 u100 100),(R u50 Z858 50),(R u50 Z858 50)⟩,Z1532,Z2476,Z3522⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3806,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u6 Z1074 6),Z1883,Z2762⟩,⟨⟨(R u107 Z519 107),Z3944,(R u107 Z519 107),(R u107 Z519 107)⟩,(R u121 Z1255 121),(R Z2060 u100 100),Z2888⟩,⟨⟨(R u7 Z701 7),Z4032,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u96 Z1418 96),(R u106 Z2361 106),Z3373⟩,⟨⟨Z905,Z4154,Z905,Z905⟩,(R u96 Z1567 96),(R u121 Z2525 121),Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,(R u65 Z22 65),(R u65 Z22 65)⟩,Z951,(R (R u96 Z1639 96) u128 128),Z2627⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3874,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1124 7),(R u70 Z1940 70),Z2806⟩,⟨⟨Z580,Z3975,Z580,Z580⟩,(R Z1317 u122 122),(R (R u107 Z2221 107) u123 123),(R (R Z3103 u123 123) u128 128)⟩,⟨⟨(R u96 Z771 96),(R Z4060 u60 60),(R u96 Z771 96),(R u96 Z771 96)⟩,(R Z1477 u125 125),(R Z2404 u43 43),Z3437⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3703,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1003,(R Z1715 u42 42),(R (R Z2699 u100 100) u114 114)⟩,⟨⟨(R u65 Z411 65),Z3904,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1163,(R u7 Z1974 7),Z2829⟩,⟨⟨(R Z627 u69 69),Z3997,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1370 u123 123),Z2287,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z828 65),Z4084,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u96 Z1510 96),Z2435,Z3498⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3780,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1051 u69 69),(R (R Z1824 u44 44) u52 52),(R Z2750 u125 125)⟩,⟨⟨Z468,Z3930,Z468,Z468⟩,Z1216,Z2017,Z2849⟩,⟨⟨(R u70 Z670 70),Z4015,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u96 Z1406 96),Z2331,Z3321⟩,⟨⟨Z872,Z4135,Z872,Z872⟩,Z1547,(R Z2485 u128 128),Z3547⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3826,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1089 70),Z1890,Z2767⟩,⟨⟨Z529,Z3948,Z529,Z529⟩,(R u121 Z1261 121),(R (R Z2086 u42 42) u43 43),(R Z2907 u128 128)⟩,⟨⟨(R u71 Z717 71),Z4039,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1428,(R u106 Z2366 106),Z3380⟩,⟨⟨Z919,Z4158,Z919,Z919⟩,Z1572,(R u121 Z2532 121),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3656,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z973 u52 52),(R u1 Z1649 1),(R Z2641 u123 123)⟩,⟨⟨(R u1 Z373 1),Z3878,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1130 7),(R u70 Z1947 70),Z2810⟩,⟨⟨Z599,Z3979,Z599,Z599⟩,(R Z1321 u122 122),(R u107 (R u106 Z2253 106) 107),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u96 Z781 96),(R Z4065 u100 100),(R u96 Z781 96),(R u96 Z781 96)⟩,Z1481,(R u107 Z2414 107),Z3445⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3746,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1025 u5 5),Z1749,(R Z2721 u61 61)⟩,⟨⟨Z427,Z3908,Z427,Z427⟩,(R Z1187 u32 32),Z1979,Z2835⟩,⟨⟨(R u6 Z638 6),Z4003,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1374 u123 123),(R Z2300 u61 61),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u65 Z835 65),Z4088,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1514,(R (R Z2456 u44 44) u64 64),Z3509⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3786,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1057,Z1860,(R u50 Z2754 50)⟩,⟨⟨(R Z496 u43 43),(R Z3934 u60 60),(R Z496 u43 43),(R Z496 u43 43)⟩,(R u57 Z1226 57),Z2025,Z2859⟩,⟨⟨(R u70 Z677 70),(R Z4020 u100 100),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1410,Z2339,Z3331⟩,⟨⟨(R Z894 u114 114),Z4139,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1553,(R u57 (R u50 Z2490 50) 57),Z3566⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3830,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1097 70),(R Z1901 u69 69),Z2781⟩,⟨⟨(R Z551 u44 44),(R Z3955 u100 100),(R Z551 u44 44),(R Z551 u44 44)⟩,Z1275,(R u106 Z2161 106),(R Z2911 u128 128)⟩,⟨⟨(R u71 Z726 71),Z4044,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1451 u61 61),Z2371,Z3386⟩,⟨⟨Z926,(R Z4162 u60 60),Z926,Z926⟩,Z1578,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3601⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3663,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z977 u52 52),(R u65 Z1676 65),(R Z2646 u123 123)⟩,⟨⟨(R u1 Z385 1),Z3882,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1146 71),Z1952,Z2814⟩,⟨⟨Z610,Z3983,Z610,Z610⟩,(R Z1344 u59 59),(R u106 Z2261 106),Z3204⟩,⟨⟨(R u1 Z795 1),Z4072,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1490,(R u107 Z2419 107),Z3469⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3759,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1034,(R u107 Z1783 107),Z2729⟩,⟨⟨Z448,(R Z3915 u100 100),Z448,Z448⟩,(R u96 Z1194 96),(R u71 Z1997 71),Z2839⟩,⟨⟨(R u6 Z650 6),Z4007,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1383,Z2306,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z847,(R Z4107 u100 100),Z847,Z847⟩,(R u96 Z1522 96),(R (R Z2460 u44 44) u64 64),Z3515⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3792,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1067 6),(R Z1874 u5 5),(R u50 Z2758 50)⟩,⟨⟨(R u107 Z507 107),Z3938,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u121 Z1246 121),Z2040,(R Z2883 u64 64)⟩,⟨⟨(R u7 Z688 7),Z4028,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u96 Z1414 96),(R u106 Z2356 106),Z3339⟩,⟨⟨Z898,(R Z4144 u60 60),Z898,Z898⟩,(R u96 Z1563 96),(R u57 Z2499 57),Z3572⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3837,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1103 70),(R u6 Z1914 6),Z2788⟩,⟨⟨Z556,Z3967,Z556,Z556⟩,(R Z1292 u58 58),(R (R u106 (R Z2167 u105 105) 106) u122 122),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u71 Z732 71),Z4048,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1459,Z2382,Z3413⟩,⟨⟨Z933,(R Z4166 u60 60),Z933,Z933⟩,(R u96 Z1619 96),Z2594,Z3613⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
