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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16644522042) (lf 155655) (lf 155655)) (lf 8560118005452542083208) (lf 12175328519692063703115) (lf 132507192058063)) (node (lf 10403094675) (lf 3959857203) (lf 1531274456545771540) (lf 3293453)) (node (lf 102814874558611) (lf 12416639129) (lf 121510733455517) (lf 3227975)) (node (lf 2886000675) (lf 12819325087) (lf 128108608643239) (lf 3383707))) (node (node (node (lf 303109) (lf 16644784218) (lf 303109) (lf 303109)) (lf 837765199746654370) (lf 6241755205) (lf 16175145137)) (node (lf 99516071190675) (lf 12550824083) (lf 14899937430) (lf 3195163)) (node (lf 4093878293) (lf 33539064487963) (lf 123710025195679) (lf 3424597)) (node (lf 29140078370853) (lf 1597507) (lf 136355080093864) (lf 2031749))) (node (node (node (lf 368669) (lf 16913465468) (lf 368669) (lf 368669)) (lf 15906250925) (lf 5302214727) (lf 139104060407996)) (node (lf 10256524826167014998022) (lf 103916265447573) (lf 12765570287955625000986) (lf 3522857)) (node (lf 2214846491) (lf 855787295844155546) (lf 1585320401457250336) (lf 3391845)) (node (lf 56628003282983) (lf 4899512387) (lf 1071986469458690218) (lf 17046757502))) (node (node (lf 139273) (lf 16040452267) (lf 53331750395977) (lf 3162371)) (node (lf 84122774184073) (lf 855785096552530070) (lf 53332555816989) (lf 3178809)) (node (lf 14966579351) (lf 103916399665325) (lf 15772442787) (lf 3359091)) (node (lf 6715398561535624495238) (lf 12027628456416746422278) (lf 139104396091565) (lf 16644374568)))) (node (node (node (node (lf 9518817198302440767492) (lf 1966152) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10994520702001000833058) (lf 129206375243971) (lf 131407411994799)) (node (lf 12013756563) (lf 3691405347) (lf 121510599237829) (lf 3244303)) (node (lf 120407194820755) (lf 136901614297241) (lf 139103053717661) (lf 3162443)) (node (lf 11476967587) (lf 17114325167) (lf 131407143297191) (lf 3506559))) (node (node (node (lf 1351813) (lf 16644833376) (lf 1351813) (lf 1351813)) (lf 1417261) (lf 13758980293) (lf 679987)) (node (lf 117110136283283) (lf 31339638579221) (lf 15101272277) (lf 3522845)) (node (lf 10805813403) (lf 11584834534455803985946) (lf 17114587355) (lf 3359067)) (node (lf 88253503491431971867082756) (lf 5570650179) (lf 61030076801099) (lf 11275395112))) (node (node (lf 1679533) (lf 8707709976289488486564) (lf 7449731143) (lf 210015244632126)) (node (lf 10671562903) (lf 828761849185206420) (lf 122610379350219) (lf 3309867)) (node (lf 6375596059) (lf 33539064504365) (lf 843875) (lf 3539301)) (node (lf 88858040197222780681601030) (lf 5167980613) (lf 1941613) (lf 15033171985))) (node (node (lf 1187977) (lf 8781505959783715651750) (lf 1008921229322190992) (lf 3227907)) (node (lf 119307817394313) (lf 1515577) (lf 68725987057749) (lf 3391803)) (node (lf 53328528793629) (lf 16980091061) (lf 7315431461) (lf 3252619)) (node (lf 10920724719606218145828) (lf 15503843527) (lf 1135037413930401964) (lf 16107601972)))) (node (node (node (node (lf 1204359) (lf 119860995244116) (lf 1204359) (lf 1204359)) (lf 129204361732267) (lf 129207314800843) (lf 9372026984762366017710)) (node (lf 29139004465171) (lf 12282405043) (lf 120960776315076) (lf 3227925)) (node (lf 981871590655615122) (lf 136901614280873) (lf 69825498701915) (lf 3178833)) (node (lf 15235080355) (lf 1564861) (lf 1071984270166769830) (lf 12214902838))) (node (node (node (lf 581639) (lf 16644882534) (lf 581639) (lf 581639)) (lf 4094009381) (lf 14832771277) (lf 16712016089)) (node (lf 117110136348821) (lf 33538930286629) (lf 16711884953) (lf 3424547)) (node (lf 10805813397) (lf 103916399648923) (lf 17114587343) (lf 3277151)) (node (lf 99517413531813) (lf 13624713411) (lf 13355929156955920744490) (lf 15435874311))) (node (node (lf 9961593105864873607174) (lf 7449468971) (lf 14966989007) (lf 2089201)) (node (lf 12282224791) (lf 34638441930791) (lf 122060556427418) (lf 3391797)) (node (lf 10805829787) (lf 68723570860061) (lf 7181492323) (lf 3457383)) (node (lf 127004935774371) (lf 117111747289283) (lf 68726792478765) (lf 2031633))) (node (node (lf 1812111379) (lf 132503030849709) (lf 5704933395) (lf 3482023)) (node (lf 7969822190145161560200) (lf 31339638497305) (lf 68725718556749) (lf 3309885)) (node (lf 10805829789) (lf 69823216705591) (lf 1603340847549022244) (lf 3375485)) (node (lf 128104447402149) (lf 1477220814650114056) (lf 69826438324303) (lf 116560447045686)))) (node (node (node (node (lf 1597587) (lf 16644735060) (lf 1597587) (lf 1597587)) (lf 102816082649251) (lf 5436448843) (lf 16175194349)) (node (lf 46732801187861) (lf 12550856883) (lf 120960574849172) (lf 3408153)) (node (lf 4093878299) (lf 16711622809) (lf 69825364451359) (lf 3277139)) (node (lf 1351717) (lf 1548465) (lf 136904835915945) (lf 15704563818))) (node (node (node (lf 1630343) (lf 139653681234026) (lf 1630343) (lf 1630343)) (lf 11611234469) (lf 8707854109071898132676) (lf 2072701)) (node (lf 7822230220957885309060) (lf 11363446580124630417428) (lf 1117015867454554264) (lf 3211559)) (node (lf 14832345237) (lf 105015911211163) (lf 53332555735073) (lf 3440993)) (node (lf 810742502202318980) (lf 15235375299) (lf 130307900334251) (lf 1966215))) (node (node (lf 1433759) (lf 11879702695) (lf 14966972615) (lf 2040049)) (node (lf 31338296188949) (lf 11437260579116744491030) (lf 1810525) (lf 3522869)) (node (lf 10671579287) (lf 12685107381) (lf 15772475619) (lf 3457387)) (node (lf 100617059360931) (lf 116561924366468) (lf 132507057873069) (lf 16107372568))) (node (node (lf 5570224147) (lf 132503030833321) (lf 1744981) (lf 3178765)) (node (lf 10404224882845128286226) (lf 101717107974313) (lf 123709890977997) (lf 3359043)) (node (lf 1335331) (lf 69823216672799) (lf 1612349146651181094) (lf 3473789)) (node (lf 128104984289417) (lf 58829040083011) (lf 13503516619794991923246) (lf 16644489270))))) (node (node (node (node (node (lf 548871) (lf 138550948364346) (lf 548871) (lf 548871)) (lf 8560118009301034123400) (lf 120410416455883) (lf 132507192058031)) (node (lf 12013707411) (lf 3557187619) (lf 1531270608053633044) (lf 3326221)) (node (lf 120407060603027) (lf 16711622839) (lf 123709890928845) (lf 3424585)) (node (lf 6644129827) (lf 17114325179) (lf 131407277777095) (lf 3408255))) (node (node (node (lf 565253) (lf 138553095848026) (lf 565253) (lf 565253)) (lf 1053937981860438178) (lf 7315497029) (lf 8892402629997261095088)) (node (lf 117108257235091) (lf 6863008549520194945170) (lf 14497136790) (lf 3244315)) (node (lf 6241361941) (lf 34638576115739) (lf 15101321423) (lf 3473749)) (node (lf 3020234789) (lf 5033730115) (lf 136355549880488) (lf 16912523388))) (node (node (node (lf 9887797121271134814212) (lf 17047683198) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12684992677) (lf 6375989323) (lf 2089087)) (node (lf 100615582834835) (lf 103915996881045) (lf 12765570287955624935450) (lf 3162411)) (node (lf 4228128799) (lf 846779546229620890) (lf 1585320401323032608) (lf 3424613)) (node (lf 56628540153895) (lf 46734412128323) (lf 1071986469458493610) (lf 10200743953))) (node (node (lf 270353) (lf 12819226791) (lf 12396576851988690042896) (lf 3187075)) (node (lf 101715094462613) (lf 828762948696850582) (lf 68725718605909) (lf 3211577)) (node (lf 14966841503) (lf 103916399665309) (lf 1053968771877191842) (lf 3391859)) (node (lf 8486285992611741450374) (lf 13893165251) (lf 1135039063399416012) (lf 100067638165556)))) (node (node (node (node (lf 1204357) (lf 2031688) (lf 1204357) (lf 1204357)) (lf 10994736874783114616866) (lf 129207314784459) (lf 140203773485231)) (node (lf 801725406134829203) (lf 3691405331) (lf 121510599237781) (lf 3260687)) (node (lf 120409073901723) (lf 12416622761) (lf 9298167940976811278492) (lf 3195211)) (node (lf 15235063971) (lf 105015911309487) (lf 1071984270166999238) (lf 3539327))) (node (node (node (lf 1613957) (lf 138553498501216) (lf 1613957) (lf 1613957)) (lf 3020251173) (lf 14832738507) (lf 203416228479026)) (node (lf 99516339658901) (lf 33538661834789) (lf 16711885013) (lf 3178785)) (node (lf 10537361557) (lf 11584825526706189451290) (lf 14967070879) (lf 3391835)) (node (lf 95119098552483) (lf 6644392003) (lf 61030076801067) (lf 12214255623))) (node (node (lf 918828892453732484) (lf 3288719399) (lf 7449862223) (lf 210015244501054)) (node (lf 12282175639) (lf 846776247694688404) (lf 122610379350171) (lf 3211569)) (node (lf 4228112407) (lf 33539064504349) (lf 876643) (lf 3359079)) (node (lf 88859811120685952352403462) (lf 5704851525) (lf 8389501035) (lf 15435874321))) (node (node (lf 1319057) (lf 1369121227842879504) (lf 1080987069898670224) (lf 3326211)) (node (lf 7969822190145161576596) (lf 31339772813353) (lf 53332555767837) (lf 3440955)) (node (lf 53328528793625) (lf 16980091053) (lf 195720318304324) (lf 3449251)) (node (lf 10920724715757726105608) (lf 1035941177349128326) (lf 1135039063399170220) (lf 16644472884)))) (node (node (node (node (lf 1335431) (lf 123159530176596) (lf 1335431) (lf 1335431)) (lf 102815948431523) (lf 129207314768067) (lf 9372026984762365821102)) (node (lf 46732801122323) (lf 12550840499) (lf 990910679573102740) (lf 3277077)) (node (lf 981886983952629915) (lf 136901614280857) (lf 69825498701903) (lf 3211601)) (node (lf 12013887651) (lf 1564849) (lf 1071983720075411622) (lf 589829))) (node (node (node (lf 1122439) (lf 16108044394) (lf 1122439) (lf 1122439)) (lf 7315234853) (lf 14832738501) (lf 16712016057)) (node (lf 6641530511650192507012) (lf 31339638464533) (lf 136904298930389) (lf 3457315)) (node (lf 12684894365) (lf 103916399583387) (lf 17114587295) (lf 3318163)) (node (lf 774711505958748292) (lf 15235326147) (lf 131407546245347) (lf 15436144742))) (node (node (lf 1302663) (lf 4228243495) (lf 13893198023) (lf 16980582641)) (node (lf 6715326495144419672198) (lf 11437260579666835947558) (lf 999920078253801626) (lf 3424565)) (node (lf 10805829783) (lf 68723570810925) (lf 6913024067) (lf 3359083)) (node (lf 100617059377319) (lf 112163408068740) (lf 8389501005) (lf 2031761))) (node (node (lf 3422724115) (lf 11879702697) (lf 6107586627) (lf 3514795)) (node (lf 1269787) (lf 1405154423445192728) (lf 68725718556701) (lf 3277119)) (node (lf 10805829785) (lf 69823216705583) (lf 195720318058532) (lf 3391869)) (node (lf 128105521160359) (lf 1477224663142154248) (lf 69826438324271) (lf 126456051843126)))) (node (node (node (node (lf 1597603) (lf 138552693194836) (lf 1597603) (lf 1597603)) (lf 129204361715875) (lf 5167996997) (lf 16175194345)) (node (lf 83417800140907063963435012) (lf 12282388643) (lf 14967054535) (lf 3424537)) (node (lf 6241361947) (lf 136901614182553) (lf 12913153249393756454942) (lf 3342675)) (node (lf 29139809902627) (lf 1548449) (lf 136905372803241) (lf 1966085))) (node (node (node (lf 40134926082057) (lf 2031856) (lf 40134926082057) (lf 40134926082057)) (lf 12684992683) (lf 1695823) (lf 208915598770268)) (node (lf 1237015) (lf 11363464594523139899412) (lf 1794139) (lf 3227943)) (node (lf 14832607389) (lf 102816351084699) (lf 1585320401457348688) (lf 3490145)) (node (lf 1368103) (lf 1017924579749298371) (lf 131407411962027) (lf 2031623))) (node (node (lf 1695903) (lf 16040468655) (lf 16040714439) (lf 2040033)) (node (lf 10330428900450345598984) (lf 101717107957911) (lf 53332555817045) (lf 3359031)) (node (lf 12819095707) (lf 12685107373) (lf 15504007363) (lf 3285391)) (node (lf 127005338427555) (lf 1630279) (lf 139104127639757) (lf 16644243480))) (node (node (lf 3422773267) (lf 16174686377) (lf 51132995624981) (lf 3195149)) (node (lf 10404368998033204142098) (lf 101717107974297) (lf 123709890977949) (lf 3391811)) (node (lf 2617548835) (lf 11732412989545260630046) (lf 1612345298024710182) (lf 3506557)) (node (lf 6789194545579406164104) (lf 58829979607107) (lf 132507192090855) (lf 138550679928886))))) (node (node (node (node (node (lf 286739) (lf 15435874376) (lf 286739) (lf 286739)) (lf 8560118009301034107016) (lf 129206509478091) (lf 140203907735727)) (node (lf 10403111059) (lf 3557187603) (lf 12544200348022960848916) (lf 3162383)) (node (lf 120409073885339) (lf 101717107875993) (lf 123709890928797) (lf 3457353)) (node (lf 87650737709102135901454371) (lf 12819292335) (lf 128108608413863) (lf 3441023))) (node (node (node (lf 1122437) (lf 128657893703776) (lf 1122437) (lf 1122437)) (lf 1053944578930204834) (lf 7315628109) (lf 811091)) (node (lf 99516339626131) (lf 1482805) (lf 122060287819926) (lf 3277083)) (node (lf 6241624093) (lf 11584834534455804051498) (lf 15101321375) (lf 3490133)) (node (lf 3557105701) (lf 5570601027) (lf 1925227) (lf 17046741118))) (node (node (node (lf 1417373) (lf 139654889193596) (lf 1417373) (lf 1417373)) (lf 15906218149) (lf 7449731147) (lf 69826438225983)) (node (lf 10268893331) (lf 846777897163571364) (lf 12765561280206010400794) (lf 3195179)) (node (lf 2080595991) (lf 855786745484361882) (lf 15101304993) (lf 3457381)) (node (lf 56628540137507) (lf 5167947843) (lf 1062978719843958954) (lf 12214255633))) (node (node (lf 401425) (lf 16040452263) (lf 132505178595533) (lf 3195139)) (node (lf 119309428007063) (lf 855785096552431766) (lf 68725718605853) (lf 3277113)) (node (lf 8191210140627843104918) (lf 12685058221) (lf 7315677253) (lf 3424627)) (node (lf 8486322024707295297670) (lf 127007486173379) (lf 1135039063399415980) (lf 102266661453876)))) (node (node (node (node (lf 1335429) (lf 16912449608) (lf 1335429) (lf 1335429)) (lf 10994736881380318609451) (lf 120410416439491) (lf 140203773452463)) (node (lf 1220629) (lf 3959840803) (lf 119311307415701) (lf 3293455)) (node (lf 120409073868947) (lf 12416622745) (lf 9298167940976408625308) (lf 3293515)) (node (lf 11476983971) (lf 105015911309471) (lf 1071984270166999206) (lf 11275378728))) (node (node (node (lf 188423) (lf 128658296356966) (lf 188423) (lf 188423)) (lf 4094009387) (lf 15906480331) (lf 1859763)) (node (lf 117108525703317) (lf 33538661834773) (lf 14564368537) (lf 3277089)) (node (lf 12684861595) (lf 11584834533905444192282) (lf 140202699612367) (lf 3440987)) (node (lf 99517145063587) (lf 97322144410151951708749891) (lf 13355938164705535475786) (lf 12214919222))) (node (node (lf 385055) (lf 3154468903) (lf 14027448523) (lf 2089213)) (node (lf 10671546515) (lf 846777897163456660) (lf 122610245001371) (lf 3309873)) (node (lf 6375596055) (lf 68723570860085) (lf 811075) (lf 3408231)) (node (lf 96218610196643) (lf 5704884293) (lf 7315742765) (lf 1966097))) (node (node (lf 1712273) (lf 97318524526761) (lf 6107603027) (lf 3350935)) (node (lf 7969822186296669536392) (lf 31339772813337) (lf 68725987057741) (lf 3522875)) (node (lf 53328528777241) (lf 16980091037) (lf 195720318304292) (lf 3187075)) (node (lf 10920724719606218129416) (lf 44535120453701) (lf 1957999) (lf 102266795671606)))) (node (node (node (node (lf 1597575) (lf 128657088397396) (lf 1597575) (lf 1597575)) (lf 129204227498147) (lf 1053955576194228418) (lf 9372026984762097385646)) (node (lf 29139004497941) (lf 12148170915) (lf 120960776315028) (lf 3211543)) (node (lf 1286173) (lf 12416524441) (lf 69825498701855) (lf 3162451)) (node (lf 15235113123) (lf 1564833) (lf 136905372803303) (lf 14227767301))) (node (node (node (lf 1237127) (lf 16644915306) (lf 1237127) (lf 1237127)) (lf 7315365933) (lf 15906480325) (lf 16711884985)) (node (lf 7822122132367603810436) (lf 11363464596172608782372) (lf 123709622493337) (lf 3178789)) (node (lf 14832378013) (lf 105015911276715) (lf 9371954918371161129118) (lf 3375457)) (node (lf 810740302977712260) (lf 13624729795) (lf 131407546245323) (lf 15704580202))) (node (node (lf 1433735) (lf 7449468967) (lf 14966972619) (lf 2072825)) (node (lf 1253401) (lf 11437260579666835947542) (lf 120960977551514) (lf 3473717)) (node (lf 12819112095) (lf 68723570810909) (lf 6913024035) (lf 3391851)) (node (lf 127005338443943) (lf 116561454579844) (lf 8389500973) (lf 100065759117336))) (node (node (lf 5570207763) (lf 132503030849705) (lf 6107586579) (lf 3547567)) (node (lf 50029859676187) (lf 1405154423310975000) (lf 105180088500219139439820828) (lf 3350935)) (node (lf 10805813401) (lf 69823216705567) (lf 1892455) (lf 3416479)) (node (lf 128104984289445) (lf 1477224663142137864) (lf 69826438291535) (lf 128655075131446)))) (node (node (node (node (lf 873787397950718084) (lf 123159932829786) (lf 873787397950718084) (lf 873787397950718084)) (lf 129205167055019) (lf 7315497035) (lf 16175177961)) (node (lf 83418980732527781374738436) (lf 12282388627) (lf 14966907031) (lf 3490073)) (node (lf 2214830101) (lf 9150418326558640242840) (lf 15101321435) (lf 3375445)) (node (lf 2751766563) (lf 1450145) (lf 136355549880550) (lf 1966213))) (node (node (node (lf 684626317392527492) (lf 16913399932) (lf 684626317392527492) (lf 684626317392527492)) (lf 15906218155) (lf 6376005711) (lf 208915598770236)) (node (lf 30238247673875) (lf 103915996995749) (lf 51133398278171) (lf 3424553)) (node (lf 8117414157133615939732) (lf 855787295844221098) (lf 1585320401457348640) (lf 3514795)) (node (lf 30239321546787) (lf 1613893) (lf 129207851638955) (lf 2031751))) (node (node (lf 1695919) (lf 11745452199) (lf 16040845519) (lf 1974497)) (node (lf 10330428900450345582600) (lf 100617327796375) (lf 53332555817037) (lf 3408183)) (node (lf 14966579355) (lf 12685107357) (lf 15504007331) (lf 3309935)) (node (lf 127005875298467) (lf 56629748359235) (lf 139104127639725) (lf 128654135607336))) (node (node (lf 5570256915) (lf 1466419) (lf 46734814781461) (lf 3244301)) (node (lf 102815008792731) (lf 136901614297269) (lf 121510733455565) (lf 3227973)) (node (lf 2885984291) (lf 12819325111) (lf 1612349146650951718) (lf 3539325)) (node (lf 8560118009301034123428) (lf 12175256455500821782594) (lf 132507192090831) (lf 128655343566906))))) (node (node (node (node (node (lf 548899) (lf 15704342600) (lf 548899) (lf 548899)) (lf 1400875) (lf 120410282221763) (lf 131407411994831)) (node (lf 12013723795) (lf 3959873587) (lf 1531274456545656852) (lf 3211535)) (node (lf 102815008776339) (lf 136901614297257) (lf 139103053717709) (lf 3490121)) (node (lf 11208532131) (lf 12819292319) (lf 131407143526567) (lf 3473791))) (node (node (node (lf 1220741) (lf 16107962464) (lf 1220741) (lf 1220741)) (lf 1053944579064422562) (lf 14027432139) (lf 811059)) (node (lf 117108525670547) (lf 31339638579237) (lf 14899789974) (lf 3490077)) (node (lf 85837127663781805736280084) (lf 11584834534455804051482) (lf 14967070927) (lf 3539285)) (node (lf 3557138469) (lf 5033746499) (lf 59930565173291) (lf 10200743943))) (node (node (lf 1679517) (lf 15906349229) (lf 6375989319) (lf 210015244632158)) (node (lf 100615985504407) (lf 846777897163571348) (lf 12765570287405265141786) (lf 3260715)) (node (lf 4228112411) (lf 1548349) (lf 1859683) (lf 3506533)) (node (lf 56628540203047) (lf 5704818755) (lf 1071985919098699946) (lf 14227767313))) (node (node (lf 663569) (lf 16040583343) (lf 132506252353741) (lf 3219847)) (node (lf 119307817394325) (lf 855784546461073558) (lf 53332555767885) (lf 3359035)) (node (lf 1318945) (lf 12685058205) (lf 7315677221) (lf 3506547)) (node (lf 1384489) (lf 15503777987) (lf 1080994218401956012) (lf 128654940913716)))) (node (node (node (node (lf 1597573) (lf 17046683720) (lf 1597573) (lf 1597573)) (lf 102816082665643) (lf 129206509461699) (lf 9372026984762366017742)) (node (lf 29138736029715) (lf 3959840787) (lf 121510330671253) (lf 3326223)) (node (lf 837756402579759250) (lf 16711622837) (lf 1826911) (lf 3342667)) (node (lf 12013854883) (lf 9371806279240076607646) (lf 1044962122311188646) (lf 12214255621))) (node (node (node (lf 319495) (lf 16108011622) (lf 319495) (lf 319495)) (lf 7315234859) (lf 14027432133) (lf 1851570)) (node (lf 117110136316053) (lf 29140480991253) (lf 16711950553) (lf 3359011)) (node (lf 14832345243) (lf 105016045559963) (lf 140202699612319) (lf 3277149)) (node (lf 99517413499043) (lf 13356277955) (lf 13355938164705535475754) (lf 14227767303))) (node (node (lf 647199) (lf 4228243499) (lf 14027448519) (lf 2089209)) (node (lf 12282159251) (lf 1499191) (lf 122060556427466) (lf 3375413)) (node (lf 6375858207) (lf 68723570860077) (lf 811043) (lf 3424615)) (node (lf 100616656707747) (lf 97926090784102505085681668) (lf 68726792478797) (lf 1966225))) (node (node (lf 1204243) (lf 11879702701) (lf 5704933443) (lf 3449251)) (node (lf 7969822190145161576584) (lf 31339772715033) (lf 68725987057693) (lf 3277117)) (node (lf 10625473221738958618640) (lf 1564735) (lf 195719646969892) (lf 3219847)) (node (lf 97318121824421) (lf 1477224663142154308) (lf 69826438324327) (lf 12214403126)))) (node (node (node (node (lf 1335443) (lf 16107864148) (lf 1335443) (lf 1335443)) (lf 129205167038635) (lf 1679437) (lf 132507192107241)) (node (lf 46732801155093) (lf 12148170899) (lf 118761551593620) (lf 3227927)) (node (lf 1946378261) (lf 16711622825) (lf 69825364451407) (lf 3227987)) (node (lf 8338730055520019054755) (lf 1548473) (lf 132506789404841) (lf 15436128358))) (node (node (node (lf 1368199) (lf 138554169589866) (lf 1368199) (lf 1368199)) (lf 11879686315) (lf 15906611405) (lf 136904768684216)) (node (lf 7822230220957683957892) (lf 11363464596172608782356) (lf 136903762026649) (lf 3227941)) (node (lf 12684861589) (lf 105015911276699) (lf 1843297) (lf 3408225)) (node (lf 810742502000967812) (lf 15235342531) (lf 131407546245291) (lf 1966087))) (node (node (lf 1695879) (lf 7449600047) (lf 16040714443) (lf 2072817)) (node (lf 31338296188951) (lf 11437233557518980268054) (lf 122060489179290) (lf 3506485)) (node (lf 14966595743) (lf 11658617006051033448476) (lf 7181459523) (lf 3441003)) (node (lf 127005875314855) (lf 954875284410613892) (lf 132507057873101) (lf 116558433779736))) (node (node (lf 1812127763) (lf 11879686313) (lf 12470404363979179180050) (lf 3383707)) (node (lf 50031738724379) (lf 12416639157) (lf 123709890978005) (lf 3547567)) (node (lf 8264866511433774596240) (lf 69823216672815) (lf 1612349146651181126) (lf 3441021)) (node (lf 128104447385737) (lf 1663051) (lf 69826438291503) (lf 16107618358)))) (node (node (node (node (lf 172037) (lf 16107913306) (lf 172037) (lf 172037)) (lf 129205167022243) (lf 7315529805) (lf 16175177937)) (node (lf 86321931657363) (lf 12550824099) (lf 14899937478) (lf 3162395)) (node (lf 4093911069) (lf 1531963) (lf 123710025195727) (lf 3391829)) (node (lf 3557072931) (lf 855787295642878112) (lf 131957033582760) (lf 2031621))) (node (node (node (lf 756683911430455428) (lf 17047617662) (lf 756683911430455428) (lf 756683911430455428)) (lf 11879686309) (lf 7449747535) (lf 208915598639164)) (node (lf 30238650343447) (lf 99517816152213) (lf 12765570287955625001034) (lf 3457321)) (node (lf 1302559) (lf 855787295844221082) (lf 12986944728738600452128) (lf 3375461)) (node (lf 56627600613411) (lf 42336097181763) (lf 1071986469458690250) (lf 16912539772))) (node (node (lf 927837191354318982) (lf 12819226795) (lf 53331750412361) (lf 1144052860462170336)) (node (lf 88520954929301) (lf 855785096552530086) (lf 68725987057755) (lf 3424567)) (node (lf 12819095703) (lf 16980091067) (lf 15772442819) (lf 3482023)) (node (lf 127005875364007) (lf 56630151028807) (lf 139104396091597) (lf 16107503656))) (node (node (lf 10134659219) (lf 3691421747) (lf 1531274456545771588) (lf 3260685)) (node (lf 120407194837147) (lf 12416639145) (lf 139103053766869) (lf 3211591)) (node (lf 3422855203) (lf 12819325103) (lf 128108608643271) (lf 3359103)) (node (lf 8560081976655523119240) (lf 12175328513094859710530) (lf 132507192090799) (lf 16107651130))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb22423c0af092d 0x32c2514849835a 0xecc1d885be9097 0x213e3378776909b) (w 0x1a1c02848518c76 0x19943b7868690a7 0x71c42ac00900a2 0x10341dd4857838a)) (q (w 0x216e1b8864890b3 0x21761498359067d 0x12a42fc52d099d 0x1b6a2eec5dd0bb6) (w 0x1db433c46db8f02 0x24430c0430cc2 0x1712432c09910c7 0x22433c55f0826))) (q (q (w 0x199c33d46618cc2 0x21ae34388698086 0x171c123842d0095 0x69c430486d8b82) (w 0x156431748618012 0x21c60e182d290df 0x1342439c6710e89 0x10b426a4875821a)) (q (w 0x21e6133805e90ef 0x1dc43a9c7810ea5 0x152c2e585ac90f7 0x21fe2fd85c690fb) (w 0x21e2440c21f0b8d 0x12ac250487988b6 0x19942a680089107 0x15242b646678cce)))) (q (q (q (w 0x221e1e5856e910b 0xad23a5c7810e95 0x1b1a444c281069a 0x1da438046c78eb6) (w 0x222e3b587848e03 0xae2383c6730e0d 0x1b9a446c021003e 0x223e19286e78cee)) (q (w 0x15ba35dc7690d75 0x137c31f48918a92 0x22563c0877e9127 0x18da44bc8730da9) (w 0x1dd438f48998622 0x1c9439e86d69137 0x1d143af8722913b 0x15bc450c483113f))) (q (q (w 0x19ce33987249147 0x1c9614882f905c5 0x1b62452c36b0095 0x13dc26846d98cea) (w 0x22a62f6858c914f 0xb82455c52b094d 0x1282456c29105ee 0xc5c31b48af8a1e)) (q (w 0x12ac31b48b18956 0x1dce3ba87729167 0x124245ac4e9090d 0x104426b48b787a2) (w 0x19c435f48b98a4e 0xa4417e82e08d7f 0x22f614c82e09177 0x1a1c350c76f0d41))))) (q (q (q (q (w 0xcfa45fc05101f6 0x112c32448c18526 0x1db434f48c38c96 0x222e44586488d3f) (w 0x12a34ec73d0d39 0x1dd43a045e18bc2 0x231628e84a08e83 0x191a368c7750da1)) (q (w 0x98c02f443f887e 0x232644a8734918f 0x22f2392c1d70e49 0x15242bd48bd86fa) (w 0x233642786d29197 0x18fa2efc5df0bc1 0x225439f45e1919a 0x1af2468c64b119f))) (q (q (w 0x17d432346bd8ed6 0x19d633a86c091a7 0x1e6a360c10d0689 0xebc1f548d58cb2) (w 0x14e629c83f491af 0x1c7e38f87750e6d 0xc9a46cc62d0b81 0x19b434748db869a)) (q (w 0x9ec1cf466d80a2 0xd64162468f8616 0x7c45a48dd8526 0x9cc1cf48df8046) (w 0x10f621e843e91c3 0x1bca21fc8d50f3d 0x1441bd868b0eb6 0x1bce3a5873e86f7)))) (q (q (q (w 0x1dc246ac4b10c6d 0x239631d88e3912a 0x1c8c33887450add 0x1d16300858a8ce3) (w 0x14f2382c75f0e09 0x9dc10248e78e6e 0x23ae25684a291d3 0xb1a476c625110d)) (q (w 0x144441048ef86d2 0xbc401d80dc91e3 0x23d621983d691e7 0xb7a3a2c3e90e89) (w 0x76c2c648f785fe 0xdb445248f98c06 0x23ee0eb8202914b 0x216a043c08701a5))) (q (q (w 0x18fc3b886770efe 0x20c42fd88348eff 0xf5a47ec5490a96 0x1c2247fc3b10852) (w 0x1ccc3ae47098eda 0x17e602885f90d1a 0x15ac3aec8510e85 0xada480c3cb10a3)) (q (w 0x172c31d4903812e 0x19863318660920b 0xada331c6790085 0x21ac0284679812a) (w 0x19963b7866490d7 0x222e169888b0dbd 0x18ea483c5cb0c79 0xf242b5490989d2)))))) (q (q (q (q (q (w 0x24362f785789217 0xb52427c84f0e85 0x19643e7490f850e 0x244e42789069223) (w 0x1ddc33787430ad9 0x245e2f78576922b 0x15b248cc41509ad 0xdbc325491b8a96)) (q (w 0x247e2f68576923b 0x18ba490c3cb08fd 0xd1c31f4923832a 0x19dc3b0862a924b) (w 0x15240e285788cef 0x249e2ac85be8ec3 0x69415a8897110d 0x24ae3b5874e9253))) (q (q (w 0x1dac36f492d8f0a 0xae2497c7850dbf 0x17242b54931812e 0x19bc3c286469267) (w 0x16ec1a2466f8e9e 0x1d3e0d288848b77 0xb2a49ac0cb11d5 0xf6c48f49378152)) (q (w 0x24e614c833c923f 0x220249dc0f30981 0x1dcc39b48818ac2 0x191a49ec53d0c7e) (w 0x250631d893f91c6 0x1f4a4a1c8e30c7d 0x2bc07849119222 0x251e30a85be928b)))) (q (q (q (w 0x25262df862d067d 0x18fa4a5c0bb0115 0x178415a494d869a 0x21ee43d85ae8bc3) (w 0x246600c810d1231 0xb5239dc73d0e75 0xdc4143864b125e 0x2326464853c925f)) (q (w 0x5ba4a7c2910c5d 0x144345875b0d5a 0x1d7c3a8857692a3 0x1a2634480508ea3) (w 0x16324a9c2970c5d 0xdbc324495583a2 0x25661e5848692af 0x641f380d3094d))) (q (q (w 0x2576044810e92b7 0xb1a4afc5bd0689 0x47c29e49618152 0x1c0e3b5870292c7) (w 0x1a6a3a8c7510f0d 0x1dac3a1469b8ed6 0x259614c862e8e87 0x11fa390c76b0e41)) (q (w 0xa0415a46718ce2 0x15dc379856a92cf 0x25a61d884148de7 0x1a124b5c8970569) (w 0x152c41646858eda 0x57c253482d8a92 0x25be3de805e92db 0x1d3e0d2896b0e9d))))) (q (q (q (q (w 0x1fb24b8c4ab0929 0x24823f6c28104fe 0xdc463497388da 0x25d61f6853a918f) (w 0xb823b1c7630c55 0x2d2063c387018e 0x25de16482c5026e 0x141e28485070095)) (q (w 0x1ce427789630c7d 0x1142f349638eee 0x7741734979808e 0xa1c1b8832692f7) (w 0x25fe0eb82de92fb 0x178e2f180490bc9 0xd1419e812d10d9 0x21b62a485788bcb))) (q (q (w 0x205a4c0c40f0775 0x261640c89838cb2 0x261e0a8812902ed 0x191a4c4c21f0679) (w 0x8e419e498b8bde 0x263e471863c931b 0x6da4c8c4df0c75 0x1da437e49938312)) (q (w 0x236646c833c8dfb 0x2042332c6650011 0x18942b5499589be 0x10c3998680932f) (w 0x2541aa82b68d03 0x266e28a864a9333 0x954169499d86f2 0x13b4021499f84ae)))) (q (q (q (w 0x18f431d835506a6 0x268e1aa863e9343 0x1a1402849a589de 0x175c2ec804a8d0b) (w 0x17442e78042934f 0x1a1c3b7867b1342 0x17464d285f100a2 0x1b4a33dc7750ea9)) (q (w 0x1c241fe46878ed6 0x1d563af87588da7 0x10442ac86070b7d 0x26861f485928eb3) (w 0x25a247fc02b11fd 0x1ac4c349698852 0x6d601481b4930f 0x6da0d9c0290365))) (q (q (w 0xac1ec41b78052 0xf4e01583d287b3 0x78a1ebc02b07ad 0xdc0f241e3806e) (w 0x6e601481b883cb 0x78205cc0270171 0xd406941e1806e 0x21e601c887881a7)) (q (w 0xf2035c06b02ed 0x9c05b403d8066 0x2d601380b4816f 0x11a2013c0270165) (w 0xcc01f40b380da 0x5de01583d4807f 0x11aa1eac03907d5 0xd4043406d80da))))))) (q (q (q (q (q (q (w 0xae01588f4810f 0x23721f5c03911ad 0x8e44c94469861e 0x26e00f809a88d7) (w 0xf3a231c06708c5 0xc41f043cf8046 0x72e01781ca87c3 0x6a20e4c02f0391)) (q (w 0x7c04e41a98042 0x5be031816e813b 0x9aa43fc55910fd 0xb4060406580ca) (w 0x9ae2ae88f88183 0x25ea063c301018d 0x544ad48d78536 0x215e017885691eb))) (q (q (w 0x22379c5490de5 0x19ac00446698cd2 0x19ae33f80428013 0x10a33ec67d0085) (w 0x1a2c02840438d06 0x14634680508cff 0x49a341c6a7024d 0x1abc0c241278d52)) (q (w 0x1a3635881848d17 0xeb20c2c6b30309 0x1bec1d646a78df2 0x1aa638b8476875b) (w 0x11da357c71b08ed 0x1c6423b46b18e2a 0x1ace3b2862a88ef 0x612315c7670c55)))) (q (q (q (w 0x1cf434141858ebe 0x1bb637b86ec8d07 0x1ca2093c6f7024d 0x1e0434546f78f02) (w 0x1a9e3c086a68d17 0x1caa374c7750dd1 0x1dd41d646f98eea 0x1bee3ba8762875b)) (q (w 0x1aca346c76b0d19 0x1db436146b38ed6 0x1ac63b686b08d87 0x1c2a362c76f0d89) (w 0x1da4348470b8ede 0x1a5e3b486968d23 0x19a235bc7690d6d 0x1da435446698ed2))) (q (q (w 0x19ae3ad866a8d53 0x1c3233fc75b0cfd 0x1ccc028470d8e66 0x2637a800880a3) (w 0x72021c6f50085 0x15c00e4035806a 0xce019801c80af 0x7201bc0370039)) (q (w 0x14c00e40398072 0x15602a801c80a7 0x7237ac7a90039 0x1ed400e47158f66) (w 0x1c663e0801c8e2f 0x7238dc7bd0039 0x1eb400e47298f7e 0x763dc801c8e57))))) (q (q (q (q (w 0x17a008c01100bd 0x5402f40138026 0xf6012803c802b 0x11aa01fc025007d) (w 0x9401940298052 0xce3c686f4804b 0x1c5a02fc7970e29 0x1e9438c446b8f32)) (q (w 0x1c563d0871a8deb 0x1caa38bc7a30e51 0x1e7400e47198f22 0x1c6e0d18884803b) (w 0x8f62df823d0b8d 0x1242394c4130775 0x104c20584c907a6 0xb1c12181b28e57))) (q (q (w 0x8f402547338592 0x222239ec4c90a02 0x8f42f5475b834a 0xdc2c9475f8b7e) (w 0x11c08747638072 0xd401b82e48ecb 0x233431e47678546 0xec41e8875e8ed3)) (q (w 0x1dae06782e08ebf 0x1cf648884fd0e79 0x1db624b81390921 0x1dbe3b6850b0921) (w 0x1dd62af85610039 0x6ca01fc069007d 0x1a616382cd052a 0x18ba3c0c55b0b15)))) (q (q (q (w 0x18742df478d8abe 0xa5431747918c36 0x160c25147978ac2 0x14d402c81610c2a) (w 0xdc4325479988ba 0x1e962e588328f47 0x15aa3d4c54b0ad5 0x1ece41687ad8b96)) (q (w 0x43a3dac7a91071 0x172c41c47b982ba 0x154448647b58f6a 0xe401a84a28f7b) (w 0x171c11e82208f7f 0x20b64d385be8f83 0x23e610f89a70b81 0x1aa486c1db0b25))) (q (q (w 0x172c3fa495b82ae 0x2c41b382c692f7 0x179610f85e49327 0x26a629885330029) (w 0x26ae41484df1041 0xb4a108c2110b85 0x1a8442949ad850e 0x1aae355816e935f)) (q (w 0x1ab24d8c3cd08fd 0x1e0a4d9c16f0cd6 0x78a4dac7a30df6 0x1a5c34449b78536) (w 0x26be4d780f88d2f 0x26e603380630a81 0x21aa4ddc62d05c1 0x2ca4dec37506e6)))))) (q (q (q (q (q (w 0xdc416a444f889e 0x25c26d8480937f 0x270e38486629383 0xad24e2c1c30f79) (w 0x27261a489c78342 0x14ea4e5c0cb05c1 0x12b424849cd88c2 0x274623986fa939f)) (q (w 0x12b44e9c0cb0941 0x1ac6358866293ab 0x24824ebc4750cd1 0x2732490c46d09b6) (w 0x11c433049d989ce 0x1640f149db88de 0x12841f383e30a6a 0x11f42b749dd8946))) (q (q (w 0x272223ec2b90c4a 0x139c43449c98502 0x1bb43c544e789d6 0x1e2e2fd858a89d7) (w 0x22fa4efc45512d1 0x6942b948bf84a2 0x278e1f3859293c3 0x82c195807101f5)) (q (w 0xc9a4f2c6a10d8a 0xda4f3c2b7022e 0xada4f4c0150022 0x27ae140834b0132) (w 0x27b62b082150b81 0x1f5618c83030fa9 0x120a4f7c0f309a1 0x10f429d49f18126)))) (q (q (q (w 0x267c34b80c093e7 0xf0c23f469785aa 0x23b423f43c388de 0x72c0f448ed8796) (w 0x7a62a588348397 0x267e0ee83e913d1 0x774253852713d1 0x2ec457499f933e)) (q (w 0x1e0c16a864b115f 0x63411049f58dba 0x23b429c88f293ef 0x21cc04b803b0796) (w 0x1a7433986d50e0a 0x11c433245398dae 0x153c333469d88de 0x198c1e186648ccf))) (q (q (w 0xfc61e583f08787 0xf0e34283c310a5 0xf0c36bc51313e5 0x66c04987bb0fa2) (w 0x27ac4e4888d056e 0xdd4140834d12ce 0x1ddc343872106e6 0x1dec39d8771112a)) (q (w 0x20c21e1c4e9129a 0x6ec1ed83e70afa 0x129c14d829d0ece 0x191406582e105ca) (w 0x15f63d0836f0a1e 0x1ddc479c6870eb5 0x12024f9c94d13d7 0x1a724fcc4710126))))) (q (q (q (q (w 0xaec24089fb8336 0x1a844fc80fb0132 0x237c3dd87d110a6 0x1a1c3908281069a) (w 0x12ec274894d0eee 0x144c28a87e10d43 0x27fe25889d293fb 0x694500c0990575)) (q (w 0x8bc44786ce9407 0x24c15d46cf9392 0x82c02081a101f6 0xc9c19281830b56) (w 0x1dc434386b30dce 0x1baa447c2810eee 0xd34128832511e6 0x1c23b4a058502))) (q (q (w 0x17544344a07800a 0x282e35280fa9413 0x272415b866b00e2 0x6940e54a0d8502) (w 0x234c07d8065000a 0x1ae436588530d4a 0x191a0e5c8690cd6 0x1b24289820b0ba2)) (q (w 0x21a4340832b10a6 0x259c4e48a0d0336 0xdcc1ba8281069a 0x1bac4a684ed134a) (w 0x27bc19546b98f0a 0x144c4298869045e 0xdd4140834d0a1e 0x72c19546cb86e6)))) (q (q (q (w 0x20c42ac85c1040e 0xa04434885311a6 0xdcc1b883750976 0x191c2f686eb0b92) (w 0x174441a85d50f0a 0xdcc1ba86cb0c8e 0x253427684d9134a 0x1e14375834d0c7a)) (q (w 0x12ec35c86d50d7e 0x1f6a0e5c43f0f76 0x72a35fc819095a 0x72e4f587d111e6) (w 0x1b2e3f889ff0fad 0xd3431e89a51411 0x2ca3f8c94d09da 0x1fc442948f3884e))) (q (q (w 0x82a3f8c37306ea 0x26cc2a045a78b4e 0x144c36b843d09da 0x173c2ab85ac93df) (w 0x19a443489e507f2 0x144c322868910a6 0xdcc1ba8281069a 0x155e28789d487f3)) (q (w 0xa7424883af006d 0xb8447582e50536 0x1e8417485cf8196 0x23ae40c82f10fb6) (w 0x23aa0d0c1a10575 0x253426c82f10d7e 0x1afe1b887f906de 0xaea475c5ef1061)))))))) (q (q (q (q (q (q (q (w 0x27bc42949e5834a 0x12b42e74a0990d2 0x273627689cc8b9f 0x14f2507c1a70575) (w 0x1b3a508c77b0e76 0x283419346cf8502 0x1e143c186870dd2 0x21a44298a050c92)) (q (w 0x253431e84ed0d9e 0x144c28a8281069a 0x192404788be940b 0x225415b8327064a) (w 0x1ddc3b886870dce 0x1454140834d140a 0x23344cc48bf8a26 0x12c44fa4a13934a))) (q (q (w 0x281445f87730fae 0x1f1c3ca84bb0502 0x13b450647d78f5e 0xb544a68327028a) (w 0x1a1c36f87730dd2 0x1f5c32587850f06 0x1e5425d8281069a 0x1b9c4f347d78f8e)) (q (w 0x26943bb87710d0e 0x28563dd8a0493cf 0x150406d803b08c5 0x28563cf8a1481b7) (w 0x5140a080db0139 0x28343898691009e 0xc9c434867d00e2 0x1ba439d888d056e)))) (q (q (q (w 0x1e0c3c4869b0d0e 0x1f4450a864b0f0a 0x253431e84ed0d9e 0x36e25d8281069a) (w 0x1aa400187d1117d 0x27410585ab0d66 0x1a8c35286910d8e 0x1c4128851501f6)) (q (w 0xc94324864b0336 0x259c4e482b7064e 0x1a1c3738895111a 0xd3406d87770ee2) (w 0x279a001c4bb0502 0xc9a06dc281069a 0xb5407d86dd0dd2 0x401687ab0d4a))) (q (q (w 0x36c1408a050cd6 0x18f4367894d09da 0x1f6a000c515069a 0x1c520a0c7f90aae) (w 0xe144b745578026 0x27542e7852b0a4e 0x2722d5c7d30f42 0x1a440d282bb00e2)) (q (w 0x1a8e3cf87d10cfa 0x1de0a2807701f5 0x192a0a2c3c31031 0x25343b8889511e2) (w 0x238c32543c389d2 0x1aa626f8511129a 0x199420c8473097d 0x1b5c29d885310d2))))) (q (q (q (q (w 0x47435546c78a22 0x26e436b853d0d0a 0x5bc20c853e823b 0x19fc38786ad07fe) (w 0x16a41d580f70cda 0x12fc2608647088a 0x1acc37b88950e76 0x25343bb87710ef6)) (q (w 0x1eec3e8846d0a22 0xa0440c88211356 0x265207bc37306ea 0x27743b3416f89d2) (w 0xb94170829b053a 0x175431e43ab8196 0x21aa2d4c34f0833 0x14ec36b834f083e))) (q (q (w 0xdcc1ba863f0c76 0xa1c4df466d8c96 0x1ab62ea871a8d57 0xfce21e844907e5) (w 0x11261ba837310a5 0xd3c31e822f0649 0x1c6e32b883a8d9f 0xf9c45547d39082)) (q (w 0xa740ef8767133e 0x32c17082e511ae 0x37434d87388ecf 0x19c03180610a86) (w 0xa041a5867880c3 0x19fc398851a8a87 0x19e64ea87f68a37 0x1a6e0958081004d)))) (q (q (q (w 0x164a398c1d905bd 0x12b41d5488d83be 0x238e0ae84d49157 0xa6c478c5610c5d) (w 0x267e22c8534932b 0xa4dfc29d0c5d 0x72c06d84790396 0x72e12889fc8007)) (q (w 0x1f8400189ab13e5 0x72c32540039052 0x225419383250c92 0x13a44a687710dce) (w 0xc0a288190786 0x20a43f0834d0502 0xba426c85aa8007 0xbac3fc82f10fb6))) (q (q (w 0x5163e987e10006 0x1eec140811d13c9 0x1cec325837306ea 0x25343bb877b0d0e) (w 0xbc40a0834d028a 0x1f4c00182eb1052 0x11e435f41458fc2 0xc0a287830ee6)) (q (w 0xc9a0e5c7d30fc2 0x13b40e586cf0d46 0x1dcc374894d134a 0x5143c287830d0e) (w 0xbc423c834d0502 0x1f843e980031052 0x1aa41b788aa828b 0x20a418f81451042)))))) (q (q (q (q (q (w 0xbc43ed82e90f42 0x1f4c00182eb0ff2 0x27ec22441458fc2 0x47436b82bb0902) (w 0xc7c1ba83730afa 0x1eec3cf88290502 0x1a820e5c7db0fa2 0xc94461851504a2)) (q (w 0x72c3258649064e 0x1a1c390834d0502 0x225437387771256 0x25343bd873b0ee2) (w 0x1aa20e5c82909d2 0x20640e5882101ee 0xbc417587f9028a 0x1f84414800305d2))) (q (q (w 0x238c26740038fa6 0x51632a883c81ef 0x196441e41cb8cb2 0x25c434d84d08787) (w 0x16ae1d783d28afb 0x682350c1cb0005 0x21a20d0c2810692 0xd2617885431392)) (q (w 0x1b5438283f30fe1 0xfd22a1c7770d72 0x19941a483bf08c2 0xfcc0cd808f0892) (w 0x1a1c3818889056e 0x1f34404803b0a86 0xa04178834d0f36 0x196425d86470c96)))) (q (q (q (w 0x19643db80030d42 0x13644b843498006 0x1dcc15b894d011a 0xd243c287830d0e) (w 0x1a841a6828105e2 0x1cf441943498006 0xb84417862d0bde 0x27542e780cb0ece)) (q (w 0x1f3c3ce87f70fb2 0x192c1b787a3063e 0x1f5432c86470bda 0x2344f243bf8f46) (w 0xa043ec84b7092a 0x1a1c3b9894d09b2 0xd241df87850f06 0xc32c86a1069a))) (q (q (w 0x23c0cd86c68693 0x1cec15b88891392 0x1dec34386f7112a 0xdd41b987770ee2) (w 0x207c26f86a9129a 0xd343db879b0f9a 0x196414082f11426 0xdc41d587f6877f)) (q (w 0x12dc18c86a906de 0xc7c3ce87d9103e 0x1a841a483bf0cb2 0x18c29f43498006) (w 0x11841f7406380ce 0x1c0c1de88691012 0x12c3bb84970452 0x13f4280894d004e))))) (q (q (q (q (w 0x1fdc067857d09b2 0x220c1b8844907b6 0x1e7445f84ab093e 0x1edc3cd87cd0f9e) (w 0x35428985110a1e 0x19e14082f11426 0xeae047819b07f1 0x1f62033c65900cd)) (q (w 0x8415d43bf8cf2 0xdc41df43ef803e 0x1dcc4fa43f38a1e 0xefc4ea82eb0002) (w 0xa043cd87cd0fb2 0xfcc25585110a1e 0x144440f865900ce 0xc35086590692))) (q (q (w 0xf7c3a888d28003 0x13a440b40678bea 0x27ac1dfc94d0693 0x13a403143f385e2) (w 0x254429e40638f8e 0xfbc1b9837513de 0x280c140834d0d0e 0x1ddc3438349102e)) (q (w 0x1dc444a8281069a 0xefc3bd873b00c6 0x6841a4811c80c7 0x1a1c1b9837500c6) (w 0x1cec3b888950eee 0xfcc3db83bf0ef6 0xadc4e483aa80c7 0x1d5437383ef1112)))) (q (q (q (w 0x1ddc3bc87710d0e 0x14441a68349129a 0x47614082f11426 0x1f1c274809700c1) (w 0x68646682b680c3 0x1ebc2748097129a 0xa041788061023a 0x27fc3ec411d869a)) (q (w 0xdc428783498fee 0x1f0c4ff87c48757 0xfd64ff87aa87e7 0x1964031811d0755) (w 0x476178890280c7 0xd343c28687102e 0x1ebc45f43ab8502 0xa0450986a90f2a))) (q (q (w 0x2532030c2f100c2 0x13a408e83f9919a 0xa041d5864b00c2 0x1dcc1df4061869a) (w 0x1f5a08ec64b0f06 0x204436582eb01b6 0x18408e850f0d52 0x3ec0cd8a0081b7)) (q (w 0x1a9444784710d3a 0x14433f88530d92 0xc9c3bb868707de 0x1dc4373832504a2) (w 0xb641fa419b8502 0xb6016802f0f4e 0xfcc25882eb13e9 0x1924016819b0f86))))))) (q (q (q (q (q (q (w 0x1dc43b986df112a 0x36c274894d0eee 0x47428785150a26 0x1aa41a6828100c2) (w 0xc00080630cb2 0x19643ef40018d42 0x60018001005b 0x209a030c1830b4d)) (q (w 0x600186590002 0x2532001c73b0a7d 0x196441f40639422 0x408ec84301b7) (w 0x66e21483d28307 0x60c3f542518762 0x15540df85788757 0x258c4e68662837f))) (q (q (w 0xa6c39843bf8e72 0xfce1a8863e87df 0x60c3f443f589de 0x28020c1c3ab0cb2) (w 0x1921a5c2810696 0x1960f681eb0496 0x60a0f6c89d0905 0x19cc315424b8cb6)) (q (w 0x1186376877c8757 0x150e3b886f7097d 0x15560c1865b1075 0x8ae0be822b0415) (w 0x12422bec3cb1015 0x116c1f545a7877a 0x128c22c83ea8cf3 0x1a8e2fd858c8d43)))) (q (q (q (w 0x1ae600980150069 0xada35fc62d0f81 0x802363c08f050a 0xb5a365c1d7060e) (w 0x34a367c2d504a6 0x12a424846ed82b2 0x1c16255849e8e07 0x1bea398c2fd05bd)) (q (w 0x10623a8c54f0506 0x15643c5441986a6 0x1e2e0cf88608ecf 0xad23cac41b079d) (w 0x1d0c343856d0c4e 0x151c2d3856a8f3b 0x9340c082088b4f 0xcfc11d83448303))) (q (q (w 0x1ddc3a1856a8477 0x1e9e08284d48f43 0x17a23d5c46d1381 0xb1a2f4c047008a) (w 0x69c48d47af815e 0x12a625484948f83 0x1dc23e1c45509a9 0xf1c43147c58cee)) (q (w 0x1ddc31e47c7879a 0x1da63b482b68f9f 0x2c3e9c6590039 0x27823eac00f001a) (w 0x18940f647d792d6 0x6941e588870572 0x69429c82b883db 0x15342a786608a73))))) (q (q (q (q (w 0x276c35a81a88fe3 0x204613d82048d6b 0x3400587d50e29 0x159423f400b801e) (w 0x1dcc31d889b0df6 0x3e10e85c0801b 0x15960e9838505c9 0x266a3eac27304d1)) (q (w 0xd6419e486186ea 0x19ac3778356911f 0x22761d183fc8ddf 0x13041b780f3067d) (w 0xb52455c5110c96 0x192a05fc379017e 0x5361bc82d5029a 0x14e216ac5f10d09))) (q (q (w 0xf1c3344539812e 0x23362cc8636917f 0xd12471c4470aed 0x13a44a64903843a) (w 0x11b427184809237 0x25ae271863e92a3 0x22f24cdc26303c5 0x16fa180c3010196)) (q (w 0x1b2a4e0c4cf08ba 0x17f42df46cb8b32 0x15342b749c98822 0x17bc32449dd8782) (w 0x7b4313888693cb 0x188432f41ed834a 0x34417049e7873e 0x27be1ea84a693d7)))) (q (q (q (w 0x7b24f9c52b0941 0x3a0f6c3cb1142 0x2222450c5590c12 0x25c0f643f987f2) (w 0x27f617f82e493f7 0x28060cf82830571 0x280e0d1819d10c5 0xf1e1e683c70f15)) (q (w 0xb1c16583110365 0x281611c82208f17 0x1efa506c12d021d 0x1c54508c00b0956) (w 0x285621a83d29427 0x285e09d812f0681 0x12a2eec00b0bb9 0x2c452404b8016))) (q (q (w 0x177e00585de914b 0x269a4bbc00b12ed 0x2c28349a78016 0x1d8e00587628a0f) (w 0x1efa01cc00b0071 0x2c01b47bf8016 0x15e0058056806f 0x14a01ac00b0069)) (q (w 0x2c39e40538016 0x20b6005882c8e7b 0x179202ac00b00a9 0x2c47c45e58016) (w 0x27a600589e891f3 0x1ae22e7c00b0b9d 0x1f0c268400b8016 0x8c01085728d73)))))) (q (q (q (q (q (w 0x7842cb85ea8f87 0x10b41da858b0b26 0x1d8c14882930d7e 0x286614b8559052a) (w 0x14f422f811f10d5 0x242a22fc9cd0a76 0x7542c6490b8ba6 0x26ba50ec5971437)) (q (w 0x131c25f81470236 0x26be23989d68237 0x275e21b813b0095 0x1bea50fc4ab0921) (w 0x166444c4a218ace 0xd841b1804a9133 0x288e14982c506c7 0xb82512c21f0b89))) (q (q (w 0x66a4cdc2e31336 0xdb42ee419b909a 0x15bc31382b886db 0x289e05784948c4f) (w 0x2852514c2930c5d 0xecc1e94a2b8766 0x28be2748900945b 0x118a518c10d09a9)) (q (w 0xbfc17047138e26 0x174c31d4a338c5a 0x28de2e5856c946b 0xb8251cc10d0685) (w 0x7ea0f9c2e703e6 0xedc1ea4a3b8616 0x28fe0b5853c947b 0x7aa520c413099d)))) (q (q (q (w 0x17dc32441eb8332 0x291617f897e9487 0x26de17089b705c9 0xf52523c4f30c7d) (w 0x61c0db4a49876a 0x6ca525c2050406 0x6641624a4d830e 0x152c483856d068e)) (q (w 0xa443984a4f8b96 0x29464a186488e63 0x9a4cbc99708fd 0x94c4364a538032) (w 0x295e2fb8a558c92 0x15b252cc35f0c81 0xb5a52dc54f02f6 0x73c16f4a5d84fe))) (q (q (w 0x298610f85c094bf 0x28ba531c1890365 0xc2c1624a2f8a92 0x299e1a6863c94cb) (w 0xada534c51311a5 0x1da2535c09705da 0x5c0134769869a 0x32c17d82e294db)) (q (w 0x137c29d4a6f8522 0x2341634a718a22 0xdc44d64a73868e 0x27a600989e894eb) (w 0x22a463c911118d 0x75c4184a778146 0x4c3b14a798fc2 0x1d8e4888011002a))))) (q (q (q (q (w 0x2812376c0850dd9 0x114c5244a058312 0x27de12e89f69493 0x1e52030c22f00c1) (w 0xbfc2b2422f8746 0x15962b08a248747 0x28723cac55d1219 0x154448b490d8c06)) (q (w 0x1d7e1d9875e922f 0x1552000c6430001 0x841e34a1d854a 0x280e0108a02878f) (w 0x24022aac6430aa9 0x17430849018a92 0x4ac025460f8c1e 0xa743b546119222))) (q (q (w 0x17362e687c08ed7 0x23d9c5a50f65 0x190c50e4001854a 0x14e617885388f83) (w 0x9944f4c91113d1 0x28960af8878943b 0x29ee2e485bf0f49 0x4c00a80110e2d)) (q (w 0x74c16f47179222 0x4bc219850c94fb 0x29fe47f84d7099e 0x2196237819f10c9) (w 0x5bc40984e31039 0x2444008800a82df 0x204e042810e8017 0x18ea40ec0450a19)))) (q (q (q (w 0x10ac20a47c58f8a 0x1f9414387e29503 0x1eb62a587ac8fc7 0x12fc12b84450bf1) (w 0x225437b864b0c8e 0x17e61fb887c888b 0x1bca3f2c93f1209 0x12bc24f46f38796)) (q (w 0x334084808a9507 0x152c2748850950b 0x1ec07c48518b96 0x3e60e988f680f7) (w 0x2a1e1b8828705b1 0x23ca544c78310b5 0x57c045444d889a 0x1d0c390899691e7))) (q (q (w 0x33402949978eee 0x2a360dd886c9517 0xc8631f83210981 0x214c28a851909e9) (w 0x8c433588690e5e 0x17cc2b6890b024a 0x152c48385cb120a 0x1cbe0ac881289eb)) (q (w 0x88a409c0ff09a1 0x1fa2547c01b081e 0x4e41634a918cb2 0x158412f82209527) (w 0x88254ac5bf0b86 0x2a5e2e285bf04c2 0x21b254cc4fd09a9 0x14140254a9b925a))))))))) (q (q (q (q (q (q (q (q (w 0x1262281c9110a06 0x9940f0450587a6 0x2a7e03f80d2953b 0x1632550c12f0e5d) (w 0x2444171858f144a 0x2ac1868068944b 0x91c12282cc9547 0xd8e4888362954b)) (q (w 0x2a9e21a84370931 0x25ba554c5cb1201 0x25be488852d0a5e 0x155e48880150aad) (w 0x2aae2ae855b0e29 0x6da556c3051395 0x152c51b4aaf8486 0x2bc09a8494946f))) (q (q (w 0x2ace25684969563 0x244428084fd0095 0x4c01c8590956b 0x24444f48011002a) (w 0x2ae611a86ee956f 0x12a2eec9110bb9 0x244443c404b9222 0xf6488803c90f3)) (q (w 0x177a452c9111149 0x24444d345df9222 0x141e4888506934f 0x524d4c9111351) (w 0x244400840159222 0x4e48880128023 0x1792416c9111059 0x244447c45e59222)))) (q (q (q (w 0x288e4888a2291f3 0xdb24ebc91113ad 0x17fc008436d9222 0x84c19e49118bfa) (w 0x241c2e5887a9577 0xd6c025487b8a96 0x86c0094abd86ba 0x2b060d682c4957f)) (q (w 0x19be2f7866f0f79 0xa3c1a8834f10c5 0xca61968329051a 0x12a3adc8970eb5) (w 0x134426781050816 0x4dc21a804a90c7 0x12a44bc971143e 0x922561c36706ca))) (q (q (w 0xb8a562c6210c3a 0x17cc16a4ac783ae 0x16fc0ca822085ab 0x140c24a41958b86) (w 0x1dcc4c844b5896a 0x2d402281b29593 0x156c01a497792ee 0xbe453e4acb8aba)) (q (w 0x4401c4acd8522 0x25fa567c3e707d2 0x2a5a568c29105f2 0x1adc33e4ad38826) (w 0x1824303800a8d6f 0xe1400582e295ab 0xe1c463829105ee 0x2b6606784a695af))))) (q (q (q (q (w 0x2b6e00880150de9 0x2b2a512ca251489 0xdf419f4a45819e 0x3441c382e695bb) (w 0x2b2c4f1803495bf 0x2b8e1f3803895c3 0x9a572c4130b7d 0xb9a013c4970eda)) (q (w 0xf40fd4ae783a6 0x299c230832695d3 0x14c44f44aeb869a 0x2bbe062808a95db) (w 0x782576c53315d9 0x3142534af184c6 0x2bd60578ab295e7 0x289a57bc1b10599))) (q (q (w 0x3342534af9895a 0x2bee1478676819b 0x135257ec10b09a1 0x11fa57fc6b912d2) (w 0x221c4fc848710ca 0x9ec2cb820290cb 0x2b6e0098ada93f3 0x25c2580c30b0599)) (q (w 0xa4c34d4b038a02 0x2c1e29384ce960b 0x2c2632588cf0ad5 0x15ca585c55d0c5d) (w 0x15ce32587850e86 0x19ba586c3110589 0x23ac41a4b0f8386 0x279446787b291d7)))) (q (q (q (w 0x2c4641a88311082 0x2102589c30d0f5d 0x2c1a58ac8350f5a 0x2c5e00d83d30852) (w 0xb1258ccb111085 0x2c765618b1b85ee 0x15e2452c8a50c81 0xa0446d45798aa2)) (q (w 0x2c86095810e963f 0x134a591c1830ffd 0x210a592c16302b6 0x2c9e39f88950c96) (w 0x170246dc6e911b5 0x4a594c26704be 0x1e9441e4b2b86fe 0x2cbe10c8196965b))) (q (q (w 0x2bfa598c5611651 0x5c1e98047021e 0x2cc659880590036 0x2cce0b1815b09a1) (w 0x2c5c5998b310025 0x192c4678a369663 0x2caa59ac843106a 0x2c5e5988b171666)) (q (w 0x5dc1ec80190ec9 0x2cde3da88449663 0x2c8259cc7a50c79 0x2cc426a4b218102) (w 0x2cee47f8b3180b2 0xf5a59ec2f70e65 0x1d9600a80110eca 0x1d9259fc8ff09a9)))))) (q (q (q (q (q (w 0x23fc5928b3f160e 0x2cfe14888ee8ecb 0x2c523b2cb3b0ec9 0xdfc3b24b15964e) (w 0x2c9e00a81768ecb 0x522abc0110aad 0x23fc5928177160e 0x149c00a47658eca)) (q (w 0x2cee12884ce960f 0xf4a217c42f0165 0x54008810f008e 0x56c59d852d0712) (w 0x60c400438995fe 0x1744b484ce9683 0x25c45908afe9687 0x33c1f18038968b))) (q (q (w 0x2d1e250849f0016 0x2d2628785951629 0x149c00a80110f7d 0x2d2432c8b189697) (w 0x149c25585569693 0x2d2459d4b4d870a 0x2d261c4836f077a 0x11ac2a585cb1611)) (q (w 0x12ac41d47178e2e 0x2c261c28b33168e 0x2d1e1c28b4d1695 0x2d1a5a6c2910591) (w 0x2c52584cb091666 0x143c5a3c3bd06de 0x2c525a2cb33168a 0x2d0a5a7c3bd0a1e)))) (q (q (q (w 0x2d24584838f168a 0x1d945998b170712 0xe241c886408713 0x25a41d880568713) (w 0x2b6c00a87168ecb 0xdfc1c1850f0a4e 0xcbc3208765099e 0x2ccc1c48aff021a)) (q (w 0xcbe58b836f077a 0x20043f58281064d 0x1c5e56182ca8713 0x1bb23b1c6130ec5) (w 0x2b6e253849f0962 0x24da584c28115d5 0x28c249bcac3052e 0x133a5a1c01108aa))) (q (q (w 0x2a525a2c8750eca 0x2a52108c2670422 0x66c1084b498092 0xf4a5a8c32f04ce) (w 0x2a5a0cdc19b1692 0x43c0238045145a 0xcbc599825109aa 0x11740cd4b49962e)) (q (w 0x2cec5a480190022 0x66e5a8832f1666 0x1525a4c0110e29 0x13525a8c267109a) (w 0x2c9a5a9c5c30672 0x133c5a88b5308ba 0x2c5c47f8b251462 0x66a592c19b065e))))) (q (q (q (q (w 0x28445a44b2786fe 0x9445a9845d002a 0xcbc58b8b331686 0x2c940cd8b3b164e) (w 0xcbe1b182ca8337 0x2846097815b021d 0x2c5e3b9863b1079 0xf62508ca1109ad)) (q (w 0x2c9e0cd8b258866 0x16c0ad896909ad 0x2c5e5968b169687 0x66c5a4c43307a5) (w 0x641d88a1096a3 0x14a4508c19b16a2 0x2d5602e838e96a7 0x10cc2d58489093d))) (q (q (w 0x2d1a5abc19b164e 0x2d4c0cd8b2709fe 0x19645a3cb570a1e 0x6c456182cc96a7) (w 0x6c2cf82a3062e 0xf4c2c9862f0032 0xb1a5acc5ab145a 0xe145ac4b5b9586)) (q (w 0x128c005826716a6 0x10cc2d58527118e 0x2c9c55a8489091e 0x2d1c5ab81630336) (w 0x84400a83d2968f 0x28440b184c90a4e 0x8465a3819b0866 0x52508c2911679)))) (q (q (q (w 0xbec5a64b3d88ba 0x2c761488b1c968f 0x210a5a9c05b16a9 0x2d563b888950c92) (w 0x1efa5abc94d0fd1 0x4a5acc295052e 0x2d5c3ff4b5d8a4e 0x13ee27d804a96af)) (q (w 0x2d7e400894d0fd5 0x18525b0c4890055 0x2d8e26485bf08ba 0x127a197c293065d) (w 0xa7c0da4b658a52 0x2da6086871496cf 0x18bc150829f0f7d 0x2d0e0b18b4296d7))) (q (q (w 0x17125b6c5270015 0xcdc3174b6f842e 0xdbc1c18b4f09ae 0x13fc1d983b10422) (w 0x2dbc5a88b270336 0x8440cd8b27156a 0x2d3e5a883b30762 0xce426b81631679)) (q (w 0xec42e28b29109a 0xa4c5b34b3d8766 0x1c145b684a296cf 0x2c9c244837f16db) (w 0x2d0c1d78b4f0336 0x66e1088b51167a 0x84641785ef1065 0xaa593c011021d))))))) (q (q (q (q (q (q (w 0xdc458c4b3d89fe 0x133a58cc8010ff2 0x2d0e12883d30866 0x1fd63fa897b0f51) (w 0x24123d6c7ad0ff9 0x20e44228b37109e 0x1fd41b887ac8ffb 0x200c1b887fa8f5b)) (q (w 0x1fe41b88b148feb 0x2d023fdc8431002 0x1684173858112a6 0x2b9c58c48038ff6) (w 0x200c2cb8527164e 0x1ee4397815d0112 0x5dc42180471532 0x143c1de825107a6))) (q (q (w 0x2265a186510336 0x172c3d188cf0f51 0x200441a88410ff2 0x2d0c28e80889007) (w 0x18bc2c082e68113 0x22632b808892f7 0x2a573c15d1641 0xb8416f803503b2)) (q (w 0x1f8e3f687e283b3 0x249a3f6c9ed00a5 0x249e12885a10bf6 0x2c562678ae709a9) (w 0x18bc06785610069 0x1fb40254b198946 0x17023f6c0ff0212 0x1efa59bc561157e)))) (q (q (q (w 0x2225a7c4a300fe 0x233c3d14927924e 0x210c40087f90ade 0x2d461a6832a919f) (w 0x1e8c1a684eb0649 0x1fe442187eb06e2 0xc2c3f188011082 0xf4467819903f6)) (q (w 0x28cc10389f7095a 0x244454b85c30a8e 0x1ee40428495002e 0x2d0c26a8b150a1e) (w 0x11c024842902ee 0xef449383d304f6 0x22632880890336 0x2d24044825101ed))) (q (q (w 0x14bc59040898cae 0x13ae59d8aff092a 0x1cbc4ae897b0ff5 0x2bfc57384948a5f) (w 0xa5458548cf9676 0x249e04485a29223 0x1243ca82250fa9 0xf4c2ce860d03aa)) (q (w 0x2cec275849b12de 0xb12112cb4902ee 0x11c29744eb8362 0x143c0ae83d30b3a) (w 0x8941de8b3b15fe 0x2240cd89271692 0x3dc55f8a96844b 0xf5c47f80490b8a))))) (q (q (q (q (w 0xae2ac87590056 0x11c304815d164d 0xf4c5a185bf1532 0x1d642ac802b04a2) (w 0xac044859c8057 0x4240294225844a 0x183602c86148a5f 0x8820cbc1ab032d)) (q (w 0x72110c5c300ba 0x1ffa3cac0110026 0x164a3eac7f70f46 0x9842e248ff84ba) (w 0xc2c16449278b7e 0xf42c081fa92df 0x5c0db84ad0c5e 0xda41b583970732))) (q (q (w 0x4b44ae810f0b46 0x5dc32088cf15fe 0x16741128b3d0112 0xd2015c02b0112) (w 0xac2ce412d80fe 0x102c452402b8112 0xac02d80f712d2 0x1fe2015c225167a)) (q (w 0x1adc0d44089850e 0x8964dc87c88353 0xcac193824f0415 0x13542968968849f) (w 0xdc4fe432b89a2 0x9bc124436b806a 0x160620889c08a5b 0x1fb235bc12912b9)))) (q (q (q (w 0x1f2629084d10c36 0x1fb60b0815909a5 0x1ffa042c0850069 0x2b0c53248a58aaa) (w 0x270622c83d492f7 0x25724fec51d099d 0x2d24aec4d501ee 0x28ce16582c50626)) (q (w 0x299641e84e9104d 0x2d34317818b0e65 0x251a0c5c29105fa 0xb7a4a3c9270b02) (w 0x2c5424a41df83be 0xe7a59ec4ab164f 0x10cc59e4b4981be 0xac0bb825107a6))) (q (q (w 0x16fc49386148057 0x2cbe59780128c2b 0x22ec17e87ed03b1 0x1fb648987b283b3) (w 0x1c5240ac4e91029 0xd8c025833d0426 0xcf416081fa9177 0x4c10c81cd04ea)) (q (w 0x27f2160c293035a 0xa4c45d491384a2 0x16741ac868e9177 0x10a454c89870b42) (w 0x2c405489131176 0x5dc0cd8a27092a 0xa4c58548bb8056 0x22ec5558a289227)))))) (q (q (q (q (q (w 0xac0bb84950152 0x25be4b785a09177 0x16844b781ad0e29 0xd64589496f8526) (w 0x88c4474aab8526 0x25bc437891300aa 0x9441e98a310092 0xa4c0cd88bb091a)) (q (w 0x128a447c02b02ee 0x149c1ea81d90dda 0x9441e98b431532 0xac44782930336) (w 0x5dc24a80a9144e 0x1654585801c83b3 0xa4c24a80a903b2 0x12ac0158177111e))) (q (q (w 0xcba0ecc177111e 0x123c55a8363131a 0xa4c0bb81d90866 0xd120ecc02b0336) (w 0xd6c55d448f843e 0x22ee33d85ae911f 0x1d8a489ca65102d 0x25be02a805700a6)) (q (w 0x24fa0f8c1f104d1 0xa7c4b7498d8422 0x2cbc0ed80129627 0x76e293829f0aba) (w 0x2cf622c845d0b25 0x2d362ae829f0c5d 0xac57f810d003a 0x1240dc81da95ff)))) (q (q (q (w 0x165c518871507a6 0x2d0c12880f703b2 0x1c520dcc02b15fe 0xa8431741d990ea) (w 0xac2ac871503b7 0x28c438a4aff8372 0x4c085834496e3 0x228457f829f043e)) (q (w 0xac0cd81b90eb2 0x10a4082804a8373 0x2dc257fc4cf09a2 0x2dce0158b4513be) (w 0x2dd641a87ed1081 0x16825bbc1b90b39 0x9d41344b798372 0x4c3028219039a))) (q (q (w 0x2ddc5bc825110be 0xac0cd832b0216 0x223c57f432b96e6 0x191a42fc29f0c0b) (w 0x22543da888f8422 0x1ed63bb87710e86 0x86619e821916b9 0x20f43da8b39068e)) (q (w 0x1ed6287829f077a 0x217c4ef80f706be 0x66c0dc8b730656 0x3dc3da86410056) (w 0x2dcc0cd885f13be 0xcae0dc832b0056 0x2dcc14f819b0c09 0x1fb4422435f8056))))) (q (q (q (q (w 0xd1c5ba46059072 0x66c10c81b9077a 0x277c07b8b73053e 0xcaa0dcc02b06be) (w 0x9a20dcc1b90cae 0xa7c38a41cd839a 0x218c10b835b067a 0x6e4015819b10ea)) (q (w 0xd7e14f848e8657 0xcce26a83330b89 0x2622247c2a10e29 0x10a45b847b5853e) (w 0xac0cd87b507a6 0xd7402547ed8372 0x13342478345042e 0xcce19984290666))) (q (q (w 0x10a631684cd12bd 0xd7a199c33316e2 0xccc247c565099a 0x66c01581b90656) (w 0xcae32c81b98fda 0x944199ca310039 0x20e619d85c48fdb 0x66c015848f0fd9)) (q (w 0x1c62247cb3b0656 0x17c0198965161e 0x28c42b1846b0dea 0xcf2019c5950b36) (w 0x143c019829f1246 0x277c199405f93be 0xccc14f82188667 0x14a44ef80f700be)))) (q (q (q (w 0x2bfc14f8aba80bf 0xac0cd805f168a 0xcca02fc48f0372 0x14a44ef850f0066) (w 0x1dcc59c883c8067 0x84410cc6470f06 0xef419583338c0a 0xd1c0198b0b0a1e)) (q (w 0x123c4ef84d50662 0x193c01581b900be 0x2d0c0dc86550372 0x160449380148067) (w 0x9642c9405f81ee 0x9660d287e08373 0x922195c20f160d 0x28ba0f8c20f03e2))) (q (q (w 0x202c41888290b96 0x19744c28841106a 0x7c4025846b87a2 0x66c2d08527002a) (w 0x12a247c6210c36 0x11ac55e432b8656 0x1b4a235c105091e 0x1cec1df85b1139a)) (q (w 0x1cfc3a387430ea6 0x20a42e5854b13c2 0x210441a880b0fc2 0x147c3cf87d10fd6) (w 0x81c10780150876 0x12ec02582290492 0x6d428783a1077a 0xb54323448f8036)))))))) (q (q (q (q (q (q (q (w 0xd4c1aa88950cc6 0x2cd4494873f06f2 0x9fc2a582eb146e 0x20643f087f9034a) (w 0x1fac42088351016 0x25943cf87bb0fa2 0x123c20b83d11086 0x88a20bc50f0766)) (q (w 0xcf4195804911fe 0x6c0cd84170526 0x186c08283b3075e 0xcae23585970c42) (w 0x135419883b30c5d 0x3dc26a832b0762 0xcc1d883b300be 0xd6c107852c8657))) (q (q (w 0xcac28e865e882f 0x9842c9432b8a52 0x123e111846b84ba 0x1fea195ca590655) (w 0x9ec296c39f05fe 0x1d6c3f545638b42 0x200c2e582f70f52 0x200442088350fc2)) (q (w 0xba42b185971086 0xef4287865d13ce 0x1ee409480f7141a 0xecc02f84d50032) (w 0x66c019832b0762 0x54139852c8ac7 0x168c32f850f0a3e 0x1ee40948a0d077a)))) (q (q (q (w 0x3dc0cd85630032 0x135419583b300be 0x147e29480330762 0x135407b8a0d0c81) (w 0xec400c832b0a3e 0xbfc1cf432b8066 0xcac267451f84f6 0x1964195c0330762)) (q (w 0x1ea44f087dc8a5b 0x92412d81b88ac7 0x167c317833116ce 0xd1c19941b9841e) (w 0x1664136860f03e2 0xef41e8804b0372 0x1f9a0dcc3b3075e 0x7c63a185630f52))) (q (q (w 0xcac0cd81b9160d 0x14b428783b300be 0xec426a810501ee 0x7c43bb41b98066) (w 0x209c58b88e683e3 0x2054412426d9226 0x59e0b3826c8ac7 0x18cc25186ed01e2)) (q (w 0xa4c05b803f0c62 0xebc00c89650c5e 0x59c1cf40b78766 0xc5c1398333068e) (w 0x6e458380b70b32 0x17c195819b077a 0x3dc296850f0766 0xcc1d884d5020a))))) (q (q (q (q (w 0x233a05bc5290a3a 0x117430941678c62 0x9b62558b6c8373 0x14ac00a43338a56) (w 0x59c598452d8a4e 0xecc02f832b0a5a 0x2de05b80330762 0x3dc31783311419)) (q (w 0x133a0b3c64109aa 0xec41d98167016e 0x1efa019c0330032 0x84c1a240b78542) (w 0x2dc11d4167853e 0x132c5b08ab502ce 0x66c015843307ae 0x249c296402b8066))) (q (q (w 0xac1d980330992 0x59e55e8340816f 0x10cc015852d041e 0x66c01984cb156a) (w 0x20041a68b74841f 0x28da195c7eb1082 0x90c28f4331909e 0xf44ad8b4103f6)) (q (w 0x32c31782db05ba 0x143c1de87fb0946 0xb6c4a787fa85b7 0xef45b2852d04e2) (w 0xecc1d7850f0336 0x1404244802b016e 0xcc27b84ff156a 0x10cc1ec883b041e)))) (q (q (q (w 0x2de32c802b8066 0x83e4478b170f05 0x83a138c633073d 0x1eb2107c83f0a1e) (w 0x15cc3fa863b109e 0x9244ad81990196 0xb6e596850f073e 0xa8c44685ed0431)) (q (w 0x1ff416d83471586 0x59c137846b0a1e 0x249c107846b0c66 0x128c00c801b0c5e) (w 0x16ac1e98a2d0666 0x10cc26c819b077a 0x147405b84cb0992 0x1404244802b0a52))) (q (q (w 0xae01984ff156a 0xae0158b250065 0x2de01c80350949 0xac21985ab093d) (w 0x10cc1ec80330912 0x42c26b402b8066 0x245c41a4033802a 0x43442e419b9062)) (q (w 0x866024881c841f 0x1a12151c23b1569 0xd4c31f42db8bee 0x5400589ee85bb) (w 0xece52484a68667 0x3a1ebc4f909f5 0x10ac286400f8bfe 0x135c55a83d70276)))))) (q (q (q (q (q (w 0x43443a823b067e 0x414203804a8913 0x126227dc4d1099e 0x23943244529956a) (w 0x160622d86148ae7 0x168e20983bb0b7e 0x135a2d8c2a11471 0x1342302c337081a)) (q (w 0xa6456e460f956a 0x112638584488c2b 0x186e1a682810649 0x14a2310c10309a1) (w 0x1d543c345298162 0x1ffc42d87f68c67 0x1b4e05484988c83 0x133a37acad705c1))) (q (q (w 0x1dcc48284d90bf2 0x69451b45f98cf6 0x1d043b98a4e8e17 0x11044e1889c8e33) (w 0x21f42108231024a 0x1f9451b87b3120e 0x19ec3b987850e86 0x22723adc6470f06)) (q (w 0x174c2b547878886 0x8e453143cd879a 0xef4499802a8f5b 0x1f762768a348f73) (w 0x15ea3f3c355148d 0x10e2017c031005e 0xc62eb840b09f2 0x15aa27cc2170095)))) (q (q (q (w 0x17dc43647ed884a 0x157c39441c18382 0xcf408284f88e53 0xd8c14984f9867e) (w 0xfce27983f286c7 0x26f2231c71108c5 0x14a4025471187ea 0x1fd655a88628a53)) (q (w 0x174c1e6884f1211 0x14344f681d88ff7 0x214c43481150096 0x1eec3cf85ed0bee) (w 0x7661b189570fa2 0x155a2b2c56516d1 0xb7a3fec37f0702 0xa4417b886d0376))) (q (q (w 0xdc43bb87f91256 0x1e7c1b786450e22 0x200e28987d10f76 0xdbc3fc82f70ed5) (w 0x122240ac64b0f46 0xa7c2f2481d8542 0x87400845e58ac2 0x122445c83450a56)) (q (w 0x2b92412c10d0542 0x21162f287150abe 0x1d6c323892d0335 0x20d42f787d10f3e) (w 0xf5c431475b9062 0x50e0a1853e90bf 0x85c431c1b10491 0xc2446c36104f2))))) (q (q (q (q (w 0x17b4546403188ce 0xca0cbc9ed032e 0x157c20989c9001e 0x12244798010801f) (w 0xd425344678542 0x9401b8a3a8913 0x2dc06284a0804b 0x157c209823c816f)) (q (w 0x6ac10a8248911f 0x133c39783b28357 0x6ac012424989a2 0x922012c1b1124a) (w 0x2c8428242498432 0x13dc4538a410f92 0x247c41643b38092 0x14162af84130776))) (q (q (w 0x2b4a397c5ff166d 0x4a3e4c01b0abe 0x1cbe2b089c90e5e 0x106433148139026) (w 0x19fc08c8a0a913b 0x19142fb832d064a 0x1ad40bd817d10da 0x25ea196c62908e2)) (q (w 0x229e02481b10526 0x1f2c3d884f51009 0x17e43e185ef0be2 0x1d0423c850f0b96) (w 0x13dc38144f58ee6 0x102c2b284d68e07 0x20a4289851503b2 0x766287800f0cba)))) (q (q (q (w 0xf7435384430801 0x1c2433b82850cc2 0x1f9c0cf866313b6 0x1c522b2c3cb0a92) (w 0xc402588130c42 0x16c40d587148063 0xb6c32441ab842e 0x14541fa87110cc6)) (q (w 0x176444642db8a26 0x2341a382ca8c43 0x221c243863f0332 0x1e0c3a187210ee6) (w 0x28bc2ea81d90f0a 0x197441487fb09d2 0xf2c42088310a92 0x766149880b1032))) (q (q (w 0x1724517885f1051 0x20c4287862103b2 0x206442085a11016 0x1a9e1ad81aa83b3) (w 0x1ec600785a104f2 0xf2c3a0889b10c9 0x1d343c18a548f97 0x198c34285f70f96)) (q (w 0x1f2e2a484190fce 0x1ddc3a1872110c9 0x13a451787cb0baa 0x152428985150ff6) (w 0x1ec442f47cb8796 0x1fac3e588290c3a 0x1eec3cf850f03b2 0x210440588310fa2))))))) (q (q (q (q (q (q (w 0x52419641d99032 0x21b4322844b0652 0x1ad4237817b02fa 0x11432e824882f7) (w 0xc2124c1d90a1e 0x11fa018c02b07ae 0x1ba40bdc88702f6 0x1e0c3a187211256)) (q (w 0xca61e585490f0a 0x1c8449586e702f5 0xb6c3bb87710e86 0x13a451785d50652) (w 0x5ee1e585490ff6 0x143c12487c90061 0x2004152817b1052 0x202c420881903b2))) (q (q (w 0x1e7c3dd87d11062 0x187425d85a103ce 0x5244f880fa8063 0x276c35986eb049e) (w 0x12ec2b2819f0e3a 0xf2c2d285490f76 0x1b0c34f8281069a 0x1f443f3879f0cc6)) (q (w 0x1b6423d82ba82f7 0x15bc39f87490cee 0x152431f84f102f6 0x2004140834d0796) (w 0x13cc04c895882f7 0x11bc0cf86690cfa 0x1acc485888708e2 0x5ec3bb87430e42)))) (q (q (q (w 0x1f4440082810a92 0x1e820bdc79f0f76 0x1fac0bd84190baa 0x20641e581d90062) (w 0x210441885491016 0x5ee31087f48063 0x71c0fd82f90ff1 0x24ac2fb886d0376)) (q (w 0xb6c33187850d0a 0x144c3e887bb0f3e 0x7663ee83f50a2a 0x26f434285f716a9) (w 0x24dc38a42498cc6 0x2d5217cc04913da 0x17b417c43299006 0x24ac48585050652))) (q (q (w 0xf40ec87770e86 0x6c4015882915ea 0x1142ec82790766 0x20c42a4880b0452) (w 0xc40bd88011082 0x14a20bdc5a10a1e 0x29042678b430816 0xc4287817b156a)) (q (w 0x9e400786a682f7 0x3e28787f50bb2 0xb6c07988db0f05 0x136427684d10e22) (w 0x1eec3cf850f16be 0x1fac40082810fa2 0x28c57741d98a26 0xaec364822a85b7))))) (q (q (q (q (w 0x186c2fb811700a2 0xd341b8877f12fa 0x33438a42f98502 0x74c0e789e91492) (w 0x3cc0fd84d71172 0xba415d86830332 0x266404a816d007a 0xbe43fc814113aa)) (q (w 0x1eec3cf850f0492 0xd342d288310fa2 0x145428982290502 0x1ddc343877b1052) (w 0x922066c7710dce 0x242c28280cd09de 0x7643bb87431256 0xac41485130a2a))) (q (q (w 0x1142ec82790766 0x1eec3cf850f0452 0x15242d0880b0fa2 0x33640087eb1062) (w 0x1cbc1b785c915d5 0x17fc13a821b039a 0x3fc08185570e2a 0x3cc20584110096)) (q (w 0x2ad43078a41099e 0x3c4008281019a 0x1684018817b0fd6 0x1ef2007c8410a1e) (w 0x1cfc28d874b04a6 0x2c443d98447029e 0x1eec1e58a2f0de6 0x17bc42085cb0fa2)))) (q (q (q (w 0xb02018c831106a 0x2bd4308803d0806 0x133c24c810b0e2a 0x2ad430784fb15fe) (w 0x19241b7881d114e 0x210428784f50f06 0xb7a066c8310bde 0x6ec1b787f90522)) (q (w 0x1e0c3de864910b6 0x200418585f90e9a 0x17bc420850f019a 0x1d0c48540cd9062) (w 0x16bc1aa87570cc6 0x40e2e5818110f6 0x5ee2e6884f0831 0x14434286c90205))) (q (q (w 0x19242238253029e 0x1d343c1819b0f7a 0x1eec3cf831f09ea 0x17bc2a4880b0fa2) (w 0x40e41a817b1062 0x1924223844907f9 0x1d5444a819b0b5a 0x1ddc3bc87711256)) (q (w 0xcac53383c90782 0x3343f581031002 0x172c2f780311032 0x21042a4800f106a) (w 0x1eec3e888311016 0x1c42007c5a10976 0xabc24140318b52 0x40e0cf824e819b)))))) (q (q (q (q (q (w 0x17b41b7820f1089 0x217a0cdc6470c96 0x47c55c41cd8a3a 0x20a4274863f0a7a) (w 0x66c3c4873b039a 0x1dcc1e6856b0b92 0xf2c3e8879f0e82 0xc7c152880b0a92)) (q (w 0x2094422411f8c42 0x17b41b783630bae 0x47c3c186470c96 0x234580411f9082) (w 0x13a431f8487068e 0x221c0cc865d1052 0xf2c3a0889b0ee6 0x66e40c85491016))) (q (q (w 0x27a42af85c91391 0x3440e78037145e 0x7cc47b8829159a 0x1fe432e88150522) (w 0x1e0c32587a306de 0x202c08f88010336 0xeb208fc8411032 0x1bec142866907ba)) (q (w 0x19f438489db0802 0x10643f3819f0cc6 0x1d043b98887079a 0x21120cdc3cb0a92) (w 0x7361b788250c3a 0x9243908099090d 0x28bc4a685d50eee 0x197441487fb09d2)))) (q (q (q (w 0x17b40e6880106ea 0x66c3c186470c96 0xf2c033811f0fd6 0x202c42088190a92) (w 0x1e7c3dd87d11062 0x169400785a10976 0xdf455e84f8823f 0x140426a419b8532)) (q (w 0x7362098505020a 0x14ac0cc88c7165d 0x1142e487f5110a 0xa7c47c85c10822) (w 0x74e2b0821f1102 0xd7c30b810b0e5d 0x27f4128870283b3 0x1e9a0f9c11f09ee))) (q (q (w 0x17644d38413156a 0x7ee2f288450e2a 0x192c2f6836f104a 0x83e08f800f0c8e) (w 0x176413c83470355 0x6ae26c8ab50c7e 0x1c5408688b90ff9 0x1d0c3dc81cd03a6)) (q (w 0x20c42a487851256 0x2bf20e9c11f041e 0x17f42ff855702c6 0x1ee40e681ab03a6) (w 0x15243c2892b0e86 0x83c3c187731062 0x6ae2d0811f1082 0x209438a81d903f5))))) (q (q (q (q (w 0x1d0c3dc81cd0356 0x152410787851256 0x20b20d5c11f1062 0x1dac38a855f0826) (w 0xdbc3fc89ed05fe 0x191c32587a30bda 0x24dc01241cd8bb2 0x1dcc2828b5f0362)) (q (w 0x7343c287831256 0x14042ec82790056 0x200426c8ab509fa 0x1dcc4858030804b) (w 0xa6c52f41cd8e82 0x157c209879083a7 0xbfc3b581d30e2a 0x192c3d1836f0ff2))) (q (q (w 0x134003820a83b3 0x1acc03e80fb08ee 0x1a941408b1f0c36 0x158414a819683f7) (w 0x12c4d38715042a 0x2c458a85050816 0x7ec3f584990da6 0xfd4340866b0d92)) (q (w 0x7343dc890b0b52 0x1d0c49587730dd2 0x940ec87850f06 0x47c23c85a50976) (w 0x19c3e887bb0f3e 0x3c42088310a92 0x7cc41485a11016 0x2102012c1ab1002)))) (q (q (q (w 0x12ec00780250eb6 0x74c3b5836a801f 0x3a08fc2ff004b 0x11f437d400f8cae) (w 0xcfa0cbc7410da2 0xa7c1a141ab84be 0x84c0d78ac4839b 0x276c57d8660835f)) (q (w 0x3c42141d98cc6 0x7ce03a809c801f 0x4c60988133058d 0xb6a099caa51569) (w 0x1ef20fdc10d0542 0x6340f2420b9256 0x3c2ce420f84ba 0x84e0628034801f))) (q (q (w 0x17e2af841300bd 0xa8a10dc563106d 0x194400742298996 0x45c0be81d8801f) (w 0x18a42378327064a 0x28bc23f84870baa 0x1b9c39083cb110e 0x1ddc3a183cd0ee2)) (q (w 0x7662a484e90c7e 0x6ba124c9a71391 0x10ac26b41af86c2 0xa8e1858b5a84bf) (w 0xb0618581ad0599 0x5560aa815f01dd 0x134216dc4110479 0xeec02b42f98432)))))))))) (q (q (q (q (w 0x1fb2192c45b08ae 0x115c20a43278842 0x3e007859c8653 0xcae2678aa109ad) (w 0x203a196c2eb0fd5 0xcaa1b1c8070bde 0x23141b5c49f1492 0x6406943ad895e)) (q (w 0xdae1b584a08767 0xf5e33b873f110d 0x205c4048a2f104d 0x108609687328803) (w 0x111e007863106d5 0x112627b84b30921 0x882225c4370bd5 0xcac2538a3d08b6))) (q (q (w 0x16c30642218ac2 0x2cb4200883c88fb 0x129c56c80348803 0x133c3178a490ac2) (w 0x292456d44ed9482 0x121a27ac4d1099e 0xf2c04b87770e42 0x244c1a487e916ae)) (q (w 0x20221a4c8171012 0xeac23f44f98796 0x13ee2a483cb0757 0x1416258831b0c6d) (w 0x4ae040812b0169 0x10ac2868ac31525 0x7414b862f0442 0x196410c844b0f92)))) (w 0x2218f2e 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1008898684031033397),(1,15827743316089871400992),(4,15089733908562725355524),(5,113261375897751),(6,15385147558010427162674),(7,136355080093915),(8,113261375897747),(9,113261375938718),(10,113262785314974),(14,131954415779986),(18,873802793664045225),(19,7969952814327376576658),(20,12080996517),(21,129758010237125),(22,16711483432),(23,196819494387719),(24,517250301749800934404749589343792422502404),(25,67103463590368790980288686),(26,106663500767378),(27,106663836401810),(28,109414427410578),(30,1245321),(31,1376393),(33,15089778950057228369924),(37,13691617436),(40,14942214005766452543494),(41,106663500832914),(42,106664373272722),(43,113812473921682),(47,1062978719441445059),(48,1342132618984276011),(49,37782510954696407830143008),(50,91889283015429224472543240),(51,4685936919366223913033),(52,6936804533563573993620),(53,1008894837821505688),(54,131956429430990),(59,1270064574820999191),(61,10404224894390134603803),(66,106663500800151),(67,819753549076562071),(68,136351656140851),(77,10182836931263069331474),(78,10182981046451145187346),(89,123159329751244),(90,954848893111279762),(91,999917877552496793),(92,954862087519273109),(95,93696436745360302324047897),(96,1252017190694215698),(99,100617260621977),(102,102761830983068566870712357),(105,819742003801809042),(109,17047691390),(123,120960977551519),(124,855784546461147305),(129,52178243255081260602010120081843200026),(141,3858156880637391879129872562009310750438457350),(142,2080894),(143,106665380077737),(147,130869614444426742494085140),(149,116558635663509),(150,106663500767381),(152,828761849185181853),(153,71637009259452786955165844),(160,1117009811952025624),(161,106389051217826614904086559),(162,16712073340),(166,115463853326510728799469599),(170,7969853728537095381128),(179,918838790138970266),(183,1008926177526521949),(187,14228693186),(189,68726657818669),(192,1342104577746755623),(193,1144037462735388731),(194,128451984121095870547787811),(197,1121496924677275796),(202,71939794188730202393526444),(203,126034132639500296744484900),(205,1058466322647048375),(208,14056689230934203318292),(212,1541591888941272553707278082113540),(213,6936818042713390014618),(215,8892380085057666523299),(217,94569275629730),(218,98967322140834),(219,98967590576290),(220,9372026984762365960366),(223,1612349146650714147),(224,1612358492499599401),(228,10846928735012546469922),(229,2039932),(230,846779545692692634),(233,855785096552456355),(236,170158299238519165949625360481938172854276),(237,15168135315),(239,8523251547150365376687),(240,819750800968704162),(241,1035923583082487970),(242,1035927981531652258),(244,16644915299),(245,10921215616363648040968),(246,25692699261632521009700884),(248,14057472925446804701252),(249,10182981076687983411221),(253,986405428933107859),(261,1896085269292834854),(263,126456052408487),(264,1080992568865448047),(265,106663500783767),(268,1135030266232471725),(269,9298212978621948969053),(272,2810232855303049655598094811495796387159146677),(274,193529079644177),(276,67405768890801585246396594),(277,1342130966160039973),(279,1459212463790161989),(285,855786745484386458),(286,1071985919098699949),(292,8892389113699948421276),(293,1144051206630735931),(295,6369414459848786694579663816376346),(296,1663173),(300,136350716567589),(303,999920628009640090),(309,1085495069048692899),(310,9187464954137028182174),(312,9187527991886756577440),(337,918833841732657300),(352,846776247090700436),(362,117572721930475793989894150),(365,8781708649257691111597),(366,1711436584051974189),(380,76170591776986187913601178),(384,12550856857),(400,7708172341677220509474403788480563),(402,8818561594561559543954),(403,195719647174733),(404,1076488967493869762),(405,999919527357005975),(406,1116991667460038697),(407,918837140468826260),(408,209465354575908),(409,1035949973911748766),(420,41875732781495086156595670564469710902),(421,11363577187812560371741),(431,1058450378587398298),(433,1144042955662483528),(437,1035949974784508090),(438,139104127639741),(445,193137688850243785514731831302),(452,94909827262577441050689562),(465,100617059377302),(469,3615976216347537866802),(470,9187514500331610005690),(473,878301993499820183),(479,8519572712786697987837128723267588),(481,16913473660),(483,210470662604424519479910858758),(486,1603350193397997645),(487,11953868503918762827842),(489,13691822274),(490,126457663250626),(491,3615944689500274704420),(492,14228750533),(496,1468216364308684866),(501,126457663250629),(503,855785096552505507),(504,1477227411921223688),(505,1711436583582261277),(506,1711436584387567645),(508,4612100382032457539620),(512,9298240005718077505639),(523,1062952328142102692),(524,208915598319661),(528,58639691468378040452792471),(532,71032767728592055201939643),(535,123159329751237),(542,210015244394575),(543,5),(546,562167573798011413349219853654847337398278),(547,1049465171914481850),(548,1121520016971964612),(549,1135039063399309484),(550,15034097867),(551,123159329734855),(559,32154429949899951024864450106951626647544935792644),(560,3121467),(561,1747441190875791432),(563,5111716931693953180404876351537299),(564,136901748498596),(565,1040455772025512107),(571,14757800629119163580434),(574,1144046262788341919),(580,999907981947846802),(583,70730683861140239514165410),(596,123709823819924),(602,1013427025690697876),(627,118780540864369113610452996),(629,6936804533563976687785),(630,71032878404553448661377202),(634,9187514498682208346294),(636,16106823749),(637,3800443657084633423922),(641,123709890928812),(642,136904768299161),(643,139103053717676),(655,8892186430823579590816),(662,122610244935854),(663,986394981894971547),(668,29319587400939201322360857),(673,14056842373115293614154),(682,1080962877890748475),(683,136353267695774),(697,4686036005156035461182),(700,1612349146919657510),(702,16643694661),(704,5152326322788406913863808940851399),(721,5152326321881675633144492010799299),(723,13135104218557390168172),(724,208915598368813),(725,13691838661),(728,986391685037899923),(733,72241988714110318246510746),(743,8117526763618786795673),(744,4237314471934653280185028529401894961879760900),(750,139104127639708),(751,139104396091548),(752,37782326334113491792052260),(753,138554573168874),(754,1071985916682657955),(756,138554371817629),(770,67103463594868542048526515),(775,999919528095088794),(776,112161730027669),(778,103366643867802),(781,11585118262331840045098),(784,8892389092256921264297),(787,107605761446326966176481300),(789,235302065684530),(793,3137899),(800,14094393438491462590574),(816,14351864145614343290884),(817,14315015698961427202052),(818,14499438098204019703812),(819,1769969080590188548),(820,14647012050793696116740),(821,14794631044877875544068),(822,34897589212001704645165698500718249831840373325828),(823,572015983461122086),(824,3615976216347537866788),(825,3514709),(826,3547433),(827,227055728476210),(828,131407076188357),(829,3416427),(830,14610163604140780027908),(831,14794640053176776130566),(832,14942204997467551956996),(834,14351918195407746891782),(835,3449141),(836,14610172612439680614406),(837,124825206662251983023669283),(838,127243058301481241373081635),(839,8892186430823445373088),(840,3252501),(843,3456766604104390090580079209756419800803966982),(845,98966449619093),(846,14499523693536048365572),(848,1035950524338839702),(849,8892389116999288766630),(852,38388006895682099480059957),(853,11437553315291949621270),(854,1603350193733214249),(855,15052948534298516406290),(856,14955518880508028857597636092471934980),(857,231453774987314),(859,837767947787419803),(860,120960977592474),(861,3252519),(862,3449129),(863,71939757146614470708412578),(864,8080529691030267969683),(865,3186987),(866,3219755),(867,11363464596172608577555),(869,9187518980837935972488),(871,11437233557518980341782),(872,3416373),(873,990909029164687507),(875,14094897809208430526543),(876,3547445),(877,3383607),(879,3449143),(883,3383611),(884,3416379),(886,100065961246871),(887,188185324230183448801647394820),(890,7600887321317233541270),(891,3383643),(892,3416411),(893,229254751731762),(894,3252549),(896,3252551),(898,136904097571014),(899,3514697),(901,1603350194001715241),(902,3318091),(905,1765455589385273416),(907,918833841732616340),(908,15385413319322950934635),(909,2072824),(911,2892117),(912,3449173),(914,1040432131384615062),(916,1058466322244468931),(917,8670974137771413381323),(919,8892393622247377756318),(920,1121500773102297254),(921,6789217068525479542932),(925,3514721),(926,71939757254721205549359317),(928,3416421),(929,3449189),(930,1085495069049110735),(933,3383655),(935,32644797429120939409686569),(936,229253677752355),(937,3383659),(938,3481963),(940,1062978720179642575),(942,196271215050844),(943,76171182144862936817508547),(944,1612349146650828835),(945,628946084140266739667870007454),(946,1053953926456688786),(947,1085496718383702214),(948,37782916625420250870333460),(949,104465954168979),(950,118761551593629),(951,76170591758970140204040388),(953,3416445),(954,131957167775890),(960,1071984270166769859),(963,12175278980096028401733),(965,75262569062031781549850772),(966,15772180658),(970,1080977173287125150),(971,15772065955),(972,628946084324743186505849848024),(974,15532644931812305838116),(977,1720444882952609847),(978,131957099831405),(980,195720318378052),(981,12544222869319833788441),(982,11476992165),(983,7859159753297432559769),(985,1603407919570575428),(986,1058450378654703779),(990,1612358492768493606),(991,118760276246674),(992,1080956278068961333),(993,23891640325),(994,4612172461069388365874),(995,1724175665335251888982071854546948),(996,8707921669112951423148),(999,230905831325756),(1001,136902218104978),(1002,14094393438491462590558),(1003,267415602438437107638873694244),(1006,208915598680141),(1009,102266796671027),(1010,4686036005155968368732),(1011,1711436583582212125),(1016,1751954682080706564),(1018,8670969634171584471212),(1021,563003836001329229),(1032,8892375579807966331016),(1038,9298158932676165722259),(1042,9298217479471321538707),(1046,8892402629447102578844),(1052,71335294344902343807885467),(1059,972894630655205529),(1060,6789217068525546659988),(1061,118760544854169),(1062,1071986469458452675),(1063,3121509),(1064,563008783803654212),(1065,14462598659850004201478),(1066,1582191371073917402547305542893572),(1067,2089281327771555914135819929124868),(1068,8338914723447854104771),(1069,1720444884026351671),(1070,104466155479194),(1072,1720444883153936415),(1073,71333560148283137287602345),(1075,1062978719374139562),(1076,14499483139698522718212),(1077,1582216129875072045039775274549252),(1078,196819964190758),(1079,15772475570),(1080,93695551328666912121307177),(1081,3481957),(1082,999920078253678739),(1083,1067474072664383642),(1084,131404995747998),(1086,1630371791967707210),(1087,1085496718316355754),(1088,1071985917487964323),(1089,136904097570966),(1090,195720318345252),(1091,1603335349118509092),(1092,11363757331797856657444),(1093,38387453335714659312222246),(1095,1071985918628880557),(1096,195719982514212),(1097,1711436584387829820),(1098,3383679),(1099,9187546022779618304172),(1100,1121523315305259177),(1101,3416405),(1102,960756323050346804231322861572),(1103,2924885),(1104,1062978720179380399),(1105,3615944689499939045396),(1106,1080966177231274111),(1108,1044962122310926447),(1109,63477654977974575030106340879084773458),(1110,104465887043734),(1111,14496292887),(1112,136904768659625),(1113,136904768659640),(1114,12544348973407935168532),(1115,990910679573176515),(1116,129207314800794),(1117,15385080012813586153514),(1118,102816686727318),(1119,119989023854011543407607812),(1120,855787295844245658),(1121,210015244378174),(1123,113262516822174),(1124,1724931989905834016),(1125,196819494158374),(1126,1121523315305283753),(1128,196271349153854),(1129,1720444883556876367),(1130,136904768422041),(1131,1040435979809480854),(1132,71939794188723605458084010),(1134,102816686710948),(1135,1531292599292960773),(1136,7010609525906390458528),(1137,13208364209366475989071),(1140,8560118007651766665352),(1141,1117021365884412015),(1142,13135613054937746448420),(1143,1139511872942653588),(1144,15772041379),(1146,8523395668385687912600),(1148,72846562340430663319314588),(1149,70126220762173494508462216),(1150,136355617038435),(1152,4612172463818167459913),(1153,8670825501388973662362),(1154,208915598762076),(1155,208915598762044),(1156,1711436585126076501),(1157,1603350193397932105),(1158,1085494518957334697),(1159,11437260581316170539030),(1160,15503630499),(1161,1135039062526820445),(1162,209464213651492),(1163,1612358492768493638),(1164,70730351788226115544768659),(1165,14020088499304699224117),(1166,210019539738718),(1167,1612420071593664610),(1168,1531277205727518793),(1171,1062978719843958959),(1173,3449191),(1175,4685896365526550503446),(1176,93090424309049696622772249),(1178,117111277412505),(1180,855787295844262058),(1181,12765845008632473411666),(1182,4612122919274463854624),(1183,209465488818270),(1184,4686036005156035477596),(1185,210564866080828),(1186,65289853400927223680278664),(1187,5152326321881675633144492078096586),(1188,589330793994077820207731531930),(1189,801725406000603159),(1190,1711436584052023349),(1191,15168102581),(1192,1531292598890307604),(1193,15168086163),(1194,8781695141208057520291),(1196,1531274456545697812),(1197,1008928922883293336),(1198,8117553791813754970268),(1200,7859159753297432559763),(1201,1891580569482674205),(1202,15168135351),(1203,11363464597822077575204),(1204,128656686538949),(1205,1711436583985127484),(1206,122059079803039),(1207,628946084140266739667064602770),(1208,136903963353236),(1209,1531274456948449353),(1210,106389051217826614434390085),(1211,4300326452619072284963998948040850),(1212,131957302050973),(1214,11585127268431583174682),(1215,8523251547150365376681),(1216,8670987641972017627331),(1217,16711843924),(1218,1736788),(1219,123156108107928),(1221,1720444883825385566),(1222,14057499976735543779422),(1223,210564866211900),(1224,1711436585126076507),(1225,959367887847833757),(1226,15772082339),(1227,1715930837830770756),(1228,93091900048575593386844185),(1229,69520023853916902279889046),(1230,1720444883153903647),(1231,9371954918371161071774),(1232,1071983720075485350),(1233,1711436584051974173),(1234,1711436584387518493),(1235,132507057873052),(1236,140202699415726),(1237,1117015867520950365),(1238,11437260581316170539046),(1239,14647124667723489001476),(1240,1531274456545771597),(1241,188180185373013794954013704196),(1242,38387010757986372278476850),(1243,69520245219352135603650710),(1244,193520556818449),(1245,1022421581367271574),(1246,21103076649220553042591711637287256068),(1247,15168102547),(1248,126458804101314),(1250,13208440772759499759657),(1251,93089501971846011145265193),(1253,855785096552530073),(1254,12987070831177568460873),(1255,120960574849177),(1256,1878054926790713394),(1257,122060287697049),(1258,122060086370457),(1259,130306960498860),(1260,12986944728738130665545),(1261,14351949740946371952644),(1262,195717969240100),(1263,128657827389637),(1264,1603340845535633449),(1265,1071983720075387046),(1266,1720444883825385534),(1269,855785096552530079),(1273,120411020058774),(1274,125736254805352517990801458),(1275,102266125508775),(1276,8892371076208338976904),(1277,25692699261632521009700889),(1279,136904097325209),(1280,1387139475112747028),(1281,188186834760201105790816354310),(1282,102266259726501),(1283,1801489334609272867),(1284,285878490688016073626736040033316445072090396727754756),(1287,11363464594523139973140),(1288,824258248886730900),(1289,117111008805010),(1290,15906414786),(1291,995399983804268701),(1292,5111756551216446610158013136617644),(1293,8781695141208057569449),(1294,131405465313438),(1295,136903963353284),(1296,1878060973500547109),(1297,918837140670292132),(1298,574474002033256276653447127206),(1299,990910679572979865),(1300,15168135349),(1301,15906660549),(1302,15235383493),(1303,4612172463818503004233),(1305,616558219569349973360910762130),(1307,195721459228708),(1310,126459072594119),(1311,12986944728738600050713),(1312,1058467972988494019),(1313,1720444883556614191),(1314,127008828219543),(1316,15436701895),(1317,70124486750212318741995656),(1318,94569275646117),(1320,4686036005154961473596),(1321,878300893853974677),(1323,1720571878760570927),(1325,195720317820963),(1326,11437233557519181594646),(1328,8781713157805590405283),(1330,1135039062525845589),(1331,1711436585125765173),(1332,1720444883556900943),(1333,93090424327065194845323289),(1334,810737553594581141),(1335,100617462005913),(1336,12987079853770187432016),(1337,828761849184362517),(1338,11437553315291949621286),(1339,7859114700806605160595),(1340,1116993324109840424),(1341,8855509136350269907053),(1342,7010591510958326538409),(1343,9298167941526634266821),(1344,1053963822665654466),(1345,136904298971334),(1346,986386185600532627),(1347,11437553315291882373142),(1348,1873567271356948535),(1349,106663500832919),(1351,7637866384454172639403),(1352,16711581748),(1354,71939794188730202729169068),(1355,71335294344902343740719266),(1356,986405430141468826),(1357,210563859537958),(1358,1076460377775333538),(1359,819742003801809045),(1361,6936791017816621031577),(1362,1067454278904684692),(1363,130306423758996),(1364,4612167960218540089417),(1365,117110539198617),(1366,855784546461098137),(1367,103915929772194),(1368,7969952806079764340889),(1369,117111142949012),(1370,121510733455532),(1371,8781695141206715383966),(1372,269893900405549592242462785540),(1374,13691756731),(1375,1058459173606678686),(1376,6936804533563976655011),(1377,13691756725),(1379,8523224525002509721750),(1380,1878069771338784859),(1381,127008827957394),(1383,1040440927007817886),(1384,1040435979809628329),(1386,1076489519061254295),(1387,113262516953269),(1388,122059079737491),(1389,1121518366294982811),(1391,100617260679327),(1392,8781690601870007132306),(1393,127006948999314),(1395,122608030015637),(1396,6789194545579406164120),(1398,140202699243687),(1400,860287595661549730),(1401,122059079491731),(1402,117111143178393),(1403,6936804533563641110676),(1404,120960574726297),(1409,1121516718033969300),(1410,842271547012087957),(1412,4612172441275964235802),(1413,15503605923),(1414,9187325324955051434148),(1417,5152326321277065131352594903883922),(1418,990912328102264981),(1420,8670942601027673055410),(1421,846777347407757476),(1422,112162468438180),(1423,11585118262331840045082),(1425,9372026976512807174312),(1427,8117553799512148492474),(1428,1062978719843868847),(1429,927846539149467806),(1430,138554573144173),(1433,120960977461407),(1435,8781713157804248031390),(1436,1711499815500619836),(1438,1040455773703495846),(1439,1139511873076895892),(1442,70730351792736861527957666),(1443,824258248618221716),(1444,57430913236225699318259861),(1445,8228234263951788228766),(1446,15503679651),(1447,972886384183623829),(1448,94905288791508336031121434),(1449,1144028117624897718),(1451,14020606462196490149980),(1452,118760276402355),(1455,14020642490993509113948),(1457,42207857228854686786719680753169031342),(1461,124259311042747),(1463,8707921672961711890605)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2458786 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x88427a829109d9 0xd22110c6590802 0xdaa1a4c659059e 0x25c0d0436b8962) (w 0x1f645ab834d05da 0xd243f187e90fee 0x19643ff881709d2 0x196441e822106d6)) (q (w 0x88432c882e8443 0xc3c18b8b228443 0x196411088268693 0x88632786590692) (w 0x8821b5c2f113f5 0x28142e24221875a 0xe6410243ad924e 0x88632a822089db))) (q (q (w 0x275a038c071049d 0x54435b451b848e 0x158e02e8a8e8a53 0x1e1a2b2c2f7167d) (w 0x158447c459d8836 0x173612388968b43 0x1da22f7c28116a1 0x543ca45f98502)) (q (w 0x185e0228aa28c1b 0x119a318c62d1625 0x26e422f4467821a 0x19b64dc866c88bf) (w 0x185a2e6c51b0b99 0x14ac5a5436786ce 0x18c615086308c2f 0x1742321c6431645)))) (q (q (q (w 0xa1c4da45d18be6 0x112a34fc5490d07 0x104c2e346a78432 0xce20980328d6b) (w 0xb7a35bc16d0a79 0x8ec11146eb8532 0x249c5b18a7e8de7 0x1c0e20989470b46)) (q (w 0x1c262f5844b10ed 0x1eb40d982430b61 0xa2c14488be8487 0x1c4639086b308fe) (w 0x18fa38ac41109a9 0xdc17141a18342 0x231c171475b806a 0xf6621a83d885c7))) (q (q (w 0x133a123c2470e11 0x135a384c49f1492 0xe2c53e47698dda 0x1004417477f8532) (w 0x135c54084d08803 0x1e4618988d48f0f 0x127c2508a490ed1 0x1e5642785708ed3)) (q (w 0x80a3d0c29f11e1 0x143c468427584ea 0x1ec656d84d68f4f 0x18fc31e85cb0435) (w 0x2e068800a8437 0x1efc068c0c50945 0xdae314836a8f73 0xee61dc83b70f61))))) (q (q (q (q (w 0x14120d5c1ab0685 0xb8c4e5459b8b36 0x1002171c0cb0612 0x6443ad878d0cb2) (w 0xc0c375876b12ca 0x6461be86550532 0xcca1dcc3b90b45 0x4341c0837f1172)) (q (w 0x1a9c1dc801d104a 0x64653f819109ea 0x20f42748941107d 0x219c2e385c90bda) (w 0x209400e855f0826 0x209c306837f043a 0xbb449843338f42 0x19543d081908773))) (q (q (w 0x149c29583328323 0x195440b81910a1e 0xe424441918cb2 0x19540c884008667) (w 0x12c424f41918cb2 0xe5e1cb81aa8913 0x171a27ac98d0c75 0x1142f545a384ca)) (q (w 0x1a9c4ae875b808e 0x157c381c4130e06 0x1dac1f7801d0f1a 0xc0c32c860d070a) (w 0x644110852b0a4e 0x25c15d47cb8caa 0xf542b087b88fc7 0x20fa1eac78d0c5e)))) (q (q (q (w 0x1ee63b888950faa 0x13a43dc894d0ffd 0x1fa44138817107a 0x1f2c0c882210a1e) (w 0x1c0c5ac47ed8caa 0x149c25883d50c5a 0x1fb432a81910442 0x102c1338a9487ab)) (q (w 0x6c44ad804b073e 0x172416382c5014a 0x1ee431f863b068e 0x1e3400e883d09d2) (w 0x9cc3cb88270a1e 0xa5c381801c814b 0x25d41f047038c5a 0x7143b0857b0bea))) (q (q (w 0x21a433186ff13b6 0x121c01782250846 0x1c84495873b11be 0x1a0c3c2878908de) (w 0x20fc27487d50fee 0x18ec3ff8351069e 0x13a43dc882f0c7e 0x151c399808d107a)) (q (w 0xf54381862f014a 0x209c1a487ed0f2e 0x149c28788170c1a 0x1f2c0c882210a56) (w 0x1002017c6590caa 0x193c32c802f0caa 0x16402d8032805f 0x20741af80528067)))))) (q (q (q (q (q (w 0x29aa019c0330216 0xf410240a584fe 0x8864c7864a8323 0x1521a4c2a10d81) (w 0xf560d585b1053e 0xba200c5510b5d 0xc1c3bf402f8cb6 0xd8e1b188048c1b)) (q (w 0x116e2c6845b0b1d 0x1b0622b84530b15 0x1bfe2c78a1d0b15 0x1c0e2ae855b0039) (w 0x163a3bfc02f10ea 0x184a3dcc59903aa 0x9962c7858b04ca 0x259414f8ae315b5))) (q (q (w 0x157419947cb8c5e 0x4c19947ed8ab6 0x207401988a1002a 0x14342478a168067) (w 0x25bc57183bb0856 0xc5c101448f8432 0x200e381802e8ffb 0xcca1f2c3e510b1)) (q (w 0x133c52085b50bca 0x207401780330d4e 0x123c3e584d08067 0x2074401803314fe) (w 0xbc5a6802f0caa 0x12c44b280d28067 0x16c1f4849f094e 0x195440e88030066)))) (q (q (q (w 0xe42c74033805e 0x19640194037806e 0x16b431986488067 0x16d61338612891f) (w 0x1bfc46388790b19 0x4e423383328c67 0x104c353850d1652 0xcc26b84d10856)) (q (w 0x1a9c43341398caa 0x43419c83331482 0x1d8c32a80330272 0xcc017838106fe) (w 0x4e41c08b2a8273 0x97c48c41398066 0x200c3bf810d04bf 0x4e601781390ab2))) (q (q (w 0x76c317860500ad 0x22020edc0330272 0x2c2c01743338c0e 0xcca0edc1db053e) (w 0x4ec2d843338822 0x86419cc50d0446 0x21d426b842b0caa 0x15742ac8057021a)) (q (w 0x4e402e81db0ab6 0xe043194139805e 0x4e4019802f0b2a 0xbc09c85950e8a) (w 0x43412f88748067 0x174201833883b7 0x21d40ed84d70432 0x15742ac87ed021a))))) (q (q (q (q (w 0xbc09c86530066 0x17642e040338cb6 0x42c3c34139842e 0x97e1f48a8283b7) (w 0xce612e82610b19 0x1bfa233c6f30689 0x91c1ea459595c6 0x8742e384cd0826)) (q (w 0x162a123c8a10c12 0x16521eac45908ba 0x18cc3b183390692 0x1656017803307aa) (w 0x5dc28e806d0871 0x132c2668abd0bc6 0x6c14f8345067a 0x18cc3b183390b2a))) (q (q (w 0x1b6017803307aa 0xeec266840702cd 0xca0bbc37f08d6 0x2b8c0bb43398a3a) (w 0x5de00c83e5002a 0x86c0f884f9102d 0x1d8c0d5834703e3 0x18c44b7810d0a4e)) (q (w 0xcc19c883d02ee 0x178c0158b2d0b32 0x2d340178a2900da 0x4a036c655005e) (w 0x126c41287bf048e 0xf5431986ff07ce 0x2cf44b281e082ef 0x86e32a82470b32)))) (q (q (q (w 0x86c00a80110039 0x1b432a8177048e 0x4a0bbc02f0066 0xbc12381770666) (w 0x14ac03686550066 0x250c323406d8066 0x1b632c806c82ef 0x119a10dc26b0025)) (q (w 0x91e02c80530542 0x6e4130834900a9 0x15412e834884c3 0x9861308ab70b22) (w 0x98446385b50b21 0x4341cb863684c3 0x98401c849b159e 0x156c31680330a4e))) (q (q (w 0xbc03685590aba 0x2cb40f8883c8073 0x6ac2348655068e 0x1c0c08680110486) (w 0xcc01c85990a4e 0x1b42ac855d0c5a 0xe632c8339005e 0xe40858163048d)) (q (w 0x1b42ad855d0ab2 0x193c019c02f0066 0x1ffc4d687f68073 0x7c630485c680db) (w 0x23d2121c9770e65 0xaa130c3e70912 0xed437f426b87b2 0xc1c51243338d82))))))) (q (q (q (q (q (q (w 0x182450d433983ae 0xe5e515802a8693 0xf961288a2b0b8d 0x18da234c2510b86) (w 0x12dc18988470056 0x289c05783130266 0x28c24b4133896e 0x13361288b268913)) (q (w 0x1dcc2d384d91209 0xa6411445918e82 0x169e14d8b0a8b2b 0x1e022d8c55b0c5d) (w 0x8e41a145b5876a 0xcbe149832f06c2 0xd8641a85cb1081 0x9be1ad826f073d))) (q (q (w 0x172e2ad855d00a5 0x188a084c1090f0d 0x181613c8205048a 0x812318c0af0599) (w 0x20ea13cc2790362 0x152319c6510c9e 0x1ffa329c55b0aba 0x1a9e41e87e9069a)) (q (w 0x135c22983b50f0d 0x15642cc834888a7 0x15740e8845a8de7 0x8e611c822288b7) (w 0x782381c55d0e65 0x112c3e4418d831a 0x81c20041e18432 0x15f62be8818840f)))) (q (q (q (w 0x18cc293849b04c9 0x20042fc87ea8937 0x12ac2668a1e8bf3 0x2c4122804a899b) (w 0x1d8e14982c71446 0x3c23bfc0c515c1 0x2c418984b71562 0xeb42a3856e8f0f)) (q (w 0x2bdc02547c98332 0x9cc10147cb9586 0x18b41dd480383aa 0x80413b81b6900f) (w 0x27dc2d142778406 0x203e36084148b47 0x208c41584db1035 0x138435b416f82de))) (q (q (w 0xf741ef88548d6f 0x122625b848887bf 0x1ca4409c91f111d 0x220c4e084a28e53) (w 0x125c013807f0032 0xfae1f58704902b 0x220a40dc05b02c2 0x12a350c4ab0d42)) (q (w 0x136450f44eb89d6 0x208e40d8a9e903b 0x254424183cb1019 0x1ccc03f8242901b) (w 0x194c02b8ab680ff 0x142a121c55d0b96 0x1e743e745cb808a 0x289c219850a8e67))))) (q (q (q (q (w 0x12dc3c3813315ea 0x1ce039800c8267 0x26c15687f10df5 0x198c335869300e6) (w 0x11fc11a81210846 0x226c236896b0c76 0x2a742c740738ee6 0x1c9452283388847)) (q (w 0x207a392c5990522 0x195409947878cb2 0x22b40ee807e8267 0x1cc6148830f0e62) (w 0x1f3e2c58af30fd9 0x324062821b0069 0x125c2198970806b 0x209656a86b48fdb))) (q (q (w 0x132624884c90775 0x4c00a80110fa5 0x22b40c140118aae 0x5638f89728027) (w 0x155e44a86f71155 0x124424a84350c21 0x1f4e21a84908e3f 0x95e32382570c95)) (q (w 0x14c629985310021 0x46a299c8af0d55 0xa24145866907f6 0xa2e12b845e8237) (w 0x272a1fdc511133a 0x2c1426a46ab85f6 0x5dc421482b962a 0x156441648379082)))) (q (q (q (w 0x1a8e2ac86a2908b 0x8f412485dd0895 0x4bc30385590eb2 0x22e42088527099e) (w 0x180c30080108493 0x3fe07f84d4908f 0x175c31184270b7d 0x1262213c5fb0ab2)) (q (w 0x1f2c2258859886a 0xc2c55281710bba 0x112c42c85ea90bf 0x165c1858aa50897) (w 0x284c20786be90cb 0x4a416088c1052e 0x17741b6839511de 0xc2c008860710ca))) (q (q (w 0x1262094c59710be 0x176c28385930b56 0x7542258aa50ab2 0x165c1858aa50c12) (w 0xe7c0ad838e8897 0xb3409e876303ea 0xdb42ed85070aca 0x4a4432864d0bba)) (q (w 0x4a61858aa50896 0x5c409e815b073d 0x163c30381ef143a 0x281424c83af07ca) (w 0xb043b182971426 0x176c28388ef059a 0x2a942ac85dd06da 0x28620b8c1290616)))))) (q (q (q (q (q (w 0x2a9415185eb0bf6 0x146c42c41ef8616 0x7d618582c70546 0xd240b88aa703dd) (w 0x802094c5590252 0x28641dd8589007a 0x15641a48049085a 0x7be01e88e882e3)) (q (w 0xa8e21a82018096 0xdc15181710401 0x2bc05485590616 0xafc14a80b10bba) (w 0x165c41d40378252 0x2b8c1dd41298b32 0xa543168a1302e3 0x1540084201852e))) (q (q (w 0x10b4100405580ae 0x91405782a280af 0x10d44bc85e70f96 0x7bc2f342018616) (w 0x179c3e58245015e 0x195c100897900ae 0x15e09480370616 0x12c057803d04f1)) (q (w 0x178c2f4830b0f96 0x7be02b8129006e 0x126405782bf0321 0x178c13d81ef086e) (w 0x15c09480370616 0x2bc15f82a283df 0x7bc21a85e90f96 0xc2c094803700ae)))) (q (q (q (w 0x264c56184ea806f 0xdc2d840578616 0x14e02980548253 0xb1405481ad0252) (w 0x15601b830b058e 0x4a6185859909d9 0x20420f7c86f0bc5 0xb0c01e81ef0b2e)) (q (w 0xdc18581f5015e 0x9ec0fe405580aa 0x156c0b841ef8b2e 0xda416281ad00a6) (w 0x10b421b86d300aa 0xc2c01b8057086a 0xa5414b896e806f 0x58c4b640558c5a))) (q (q (w 0x2b8c2c988c702e3 0x162c192826483eb 0xe04008420195c6 0x9961c0833c848b) (w 0xeea13cc5990a09 0xf5437f42a387ce 0xb162a989d08583 0xc9626f85431321)) (q (w 0x1aa0e6c21f0399 0x21d402941318262 0x9fc1dc43499482 0x29e053805286d3) (w 0x20221b6c5111281 0xabc242438f92e6 0x1d0c39086b3110e 0xee6288881e855f))))) (q (q (q (q (w 0x258c31d8ab912d5 0x20f41c787210eee 0x544ec82250f36 0x202400ac3b9103e) (w 0x89632a8039063e 0x1dcc4068a7312d5 0xeee39c87370e42 0x1d7c4478ab5143d)) (q (w 0x10b61c5890287cb 0x22f221ac433092d 0x181c4d0444b85fe 0x13b6149834289d7) (w 0x141633283c510d1 0x141e2fe85ff0021 0x14a28dc2a100a5 0x162a2a9c295052e))) (q (q (w 0xacc24144238846 0x19dc39f871d110e 0x14428c859c8907 0x110c10486c90e1a) (w 0xcfc0c982228413 0x14a0c9c12f142e 0x156c199408b8116 0x110e140862a8447)) (q (w 0xa4414b8ae30845 0x6e657681b88847 0x6e4309805b11e9 0x14d422a85be8373) (w 0x127c25181610f32 0x15961b886a88a33 0x20222c4c659104d 0x14dc2c5c16f09f6)))) (q (q (q (w 0xad420c83fa8b63 0x225436c87370eee 0x1c9c44d8721034a 0xe3c13f82eb0e3a) (w 0x1e6c3db87f70fbe 0x14dc0b78015107a 0x164329833282df 0xad622b86130652)) (q (w 0x203a194c3e70f01 0x90e15a85b50486 0x14a15ac3111091 0x108a199c55b0aba) (w 0x2d43e54295852a 0x2c321fdc0450092 0x6c41fd82971586 0x4a20d8c3110092))) (q (q (w 0x4a60178b0d007a 0x25f454380f31295 0x1b7c37387f70ffe 0x18f40dd87770ee2) (w 0x20fc01e883d0406 0xb0c1cc839115a2 0x2cb41888033068e 0x19642cc82970252)) (q (w 0x4a632a8633005e 0x205c27484f9090d 0x18ea161c8270e42 0xb0c41e43119226) (w 0x1ddc18842c38caa 0x1954596883d0586 0x4a43c5808d0cb2 0x4a60d88017052e)))))))) (q (q (q (q (q (q (q (w 0x4a20d8c6590fed 0x101c12141298cb6 0x12bc44c42978c66 0xad402942c3805e) (w 0x80202ac65900aa 0x19642cc865514fe 0x15400d82c30666 0x18cc01781290256)) (q (w 0x11c05a80548257 0x16643198243052e 0x135a02ac02f0cb2 0x126c09480550256) (w 0x196444c81290666 0x1ff202ac02f0b32 0x1634309825b007a 0xbc2cc845b03a2))) (q (q (w 0xbc19980530c66 0x163c0eb81b8816b 0x166457183290f72 0x2d4319801b0666) (w 0x16c08440b5805e 0x1b043d841098032 0x166414e83388253 0x6e629581088257)) (q (w 0x4456783d50251 0x166409580170372 0x1ffa094c0b5005e 0x2d5c3bb86df150e) (w 0x6ec05d84d109b2 0x9dc29384a715b6 0x20f43fb8011159e 0x25fc0dc883f007a)))) (q (q (q (w 0x9cc1c981290c5a 0x166431980330caa 0x2d400b8055005e 0xbe40db4129862e) (w 0x2b6456d803d040a 0x195429383e904be 0x5c02a802f0b32 0x4ae0948317016a)) (q (w 0xf44018a850021 0x86420a80b912ba 0x19540db8049008a 0xbc2cc86330066) (w 0xc5c00c801700aa 0x4a432d812b0322 0x2d40178599062e 0x23ec11f81b680ab))) (q (q (w 0xc1c2d3803d0d96 0x196402a40b58b32 0x15413c802e80ab 0x12c406489f280ab) (w 0x12dc18d88cc8173 0x135c3b280268253 0xc5c46640278212 0x4ae02a81098956)) (q (w 0x64631689610665 0x6de28783db0e09 0x245a0dcc8b100a9 0x20cc417898b036e) (w 0x24ac44a883f036f 0x136431d87770ee2 0x19545968145143e 0x178c0dc802b0c66))))) (q (q (q (q (w 0x15609580550caa 0xd4c145412b8b3e 0x1ddc29e896b02d6 0x226c39088950e6e) (w 0x1e6c28887ab0e3a 0x66436541b98f6e 0x1a1c17687e30fee 0x2d5c14087770342)) (q (w 0xbc01987ff0d4e 0x202401e81b9103e 0x25c32a883d1226 0x205c41f85370fb2) (w 0x1bcc00841b9854a 0xbc05c80550492 0x274c1c6899e8403 0x1ffc3fb8aad1096))) (q (q (w 0x19dc221827d04fe 0x19cc13c882f0a92 0x12c429b838f0e3a 0x80440f846d09b6) (w 0x235a0dcc1b9102e 0x7d2100cae3093a 0xb8c43c829b053a 0x212c1f489d302c6)) (q (w 0x1dac10041f58962 0x7d431682e28403 0x212c1f4820102c6 0x7d618484b113a6) (w 0x28cc00887ad04d1 0xe6c1ca8173073a 0xccc2bf80d08403 0x8fe32d882681a3)))) (q (q (q (w 0x205c019881f02de 0x5be41f87c11012 0x17245b583e70a31 0x1ddc385863b1066) (w 0x90e36a868710e6 0x3c421981350a15 0xae404689711566 0xbac41e827f0486)) (q (w 0x3440d281f50fee 0x178a09ac4b10c6e 0x1324235802b104a 0x2b8c13084a304da) (w 0x2e40fd8b4d16d6 0x18dc068865503ea 0x4d205cc4b10632 0x209c05c881f09be))) (q (q (w 0x20fc452816f0cb6 0xc6401f8655107a 0x7d43f482790fbe 0x2cdc2c2877e81a3) (w 0x17243d2849f0eb2 0x18ec28783b90bda 0x22543bb864b0c92 0x4d6064871d0e42)) (q (w 0x66426887a7110d 0xe6c03482cd0432 0x23401980f1021e 0x11fc243881f0c4a) (w 0x3140648135071e 0x20f401f8313107e 0x22643c883670796 0x196c4138a650962)))))) (q (q (q (q (q (w 0x1a6404881701a2 0x160c0508b590401 0x3bc1f4858507ce 0xd9c18984a301da) (w 0x43e25888990f22 0xdc400a80330ffd 0x209c532810f00d2 0x20fc0fa87f70cb6)) (q (w 0x226401f82a51012 0xce40b84b101a2 0x289c09985451289 0xca034c3130962) (w 0x226401f80690caa 0x2b2a019c4b101a2 0x193c01940d1818a 0x43e44f89e08067))) (q (q (w 0x29dc1cb88bd0225 0x31c18c84890186 0x1d343c181b68187 0x1dd44198b2d0b22) (w 0x20fc01984b70186 0x1fdc317883d0c9e 0x1afc26c84f48187 0x1e641da8a1f14f6)) (q (w 0x1a841d1850f0c2e 0x12dc06589d31096 0x18b432d859f0c9e 0xa7400e82990536) (w 0x20fc3fb80c30536 0x7641e80330c9e 0x111c395873d12b9 0x24ac40940c38c5a)))) (q (q (q (w 0x18ec28787770f62 0x2ad45b785c91282 0xf942f6841309b2 0xcdc06f826e818f) (w 0x14b435083d10c22 0x1c2424a849109aa 0xa843df8413018e 0x18b418c84b70f42)) (q (w 0x17b426c8a50818f 0x1a9c06184cd06e2 0x20bc2a480c70ffe 0x74167883d107e) (w 0x7601984b70c9e 0x10dc2df85810a31 0x127a061c50b0856 0x16fa063c7990cf2))) (q (q (w 0x944063875f142a 0x740618491018f 0x12dc327865b0c5a 0x137c1b6401d8066) (w 0x2cb4108881f0187 0x122206fc83d0256 0x18ba062c0c50d42 0x7401980c50eea)) (q (w 0xcc32d882701be 0x289a00ec64f107e 0x7405787cb086a 0xcc2cf8319096e) (w 0xc6425b8636803b 0x2acc3ba80c681bf 0x1dcc4828833018a 0x14441b7864b0f06))))) (q (q (q (q (w 0x7e440f882704e2 0x136428085030276 0x2b40ba849501e2 0x37c2cf801d008a) (w 0x193c41f8655107a 0x7625b80330632 0x1a2062c0af168d 0x140424a4069807e)) (q (w 0x5441340c7815a 0x138c40482a50cb6 0xbc40f8817107a 0xc7c41f8033003a) (w 0x1ce0398480802b 0x11b4417865b0b15 0x74017881f102e 0x1fdc3f4827f0066))) (q (q (w 0x1c840394015802a 0x144432587850f06 0x1ffc1b8865b104e 0x1f343db879b002a) (w 0x20f4271846d01aa 0x74017881f102e 0x563fb883f0066 0x19c42ea89630351)) (q (w 0x79c0dc8721051a 0x15243fd83cb145e 0x1e6c2cf838f0b62 0x138c236882f0f9a) (w 0x144440b8809107a 0x209c41f802f103e 0x32c45e87ff0cb6 0xcc00e8319002a)))) (q (q (q (w 0xaac4b540158c9e 0x13ec15786710eee 0x202441785490796 0x205c41e84e308da) (w 0xcc00e802f103e 0x195400a87910fd2 0x7614f851a802b 0xce4df899500a5)) (q (w 0x1ce4a9878d00a5 0x1f6206fc9a9093d 0x1c9405a40f1802a 0x34e00b80d2816b) (w 0x44200bc0170221 0x1bc02940198032 0x44614e805280df 0x14a040c08100a5))) (q (q (w 0x43402940838106 0x2860508052821b 0x14a051c0a300a5 0x33c029409f813e) (w 0x41e0838052819f 0x14a080c10100a5 0xa6c08840538152 0x44614886aa8153)) (q (w 0x2112089c2990859 0x41c12341358bf6 0x4ae095800e82df 0x2c620dbc5530841) (w 0x14dc11241b98152 0x7ee230861a83f3 0x53e0a4814f0711 0x15b42b5819f0a09))))))) (q (q (q (q (q (q (w 0x18a40cb42018cce 0x145451f41978c4a 0x67c0cb8750844b 0x90e06786a0832f) (w 0x14a123c5530c5d 0x156c02942498f2e 0x96e14885a70c5e 0xca034c12900d1)) (q (w 0x19643ff40338ab2 0x61610681848253 0x9ec311865d0899 0x67c2b7425f8b2e) (w 0x9a6094880084c3 0x9be46985f511c5 0x6604281590031 0x5e00c8159002d))) (q (q (w 0x66596865906c1 0x1bd2042cad70221 0xe1c00842718522 0xfa401a4273870a) (w 0x344160403587ce 0x346251849f0192 0x4a213bc1ad03dd 0x19643d242798306)) (q (w 0x14ac2938010852f 0x18e414b83608537 0x148c2928010852f 0xa7e085885c853b) (w 0x1122150c4e51345 0xbec3d742af8056 0x15ec12a8576856b 0xae62198a2c84ab)))) (q (q (q (w 0x15ac31d83bd1039 0x1baa160c7410ee6 0x26742e842c386fa 0x2592171c7770f0a) (w 0x7ec4a642eb8ab2 0xbe609b834083f7 0x125a17dc55916d5 0xc2654f83b307a6)) (q (w 0x91e2bf83e7048d 0x1fa2041c0830c5d 0xc4640f80f10f56 0xc4e0c180390251) (w 0x1c216ec4df05b9 0x201a002c09d000a 0xa5420983e704d6 0x1c62ac862f0aa6))) (q (q (w 0x14443db879b0515 0x18fc31d8235044a 0x9ae39c87770f0a 0x10a2052c34d0149) (w 0x135435c80111666 0x26541a4810d0226 0x44e14c878d12ca 0x287c01989950485)) (q (w 0x25744158b028517 0x54145878d0826 0x143c19588828517 0xa442f686a702ee) (w 0x20fc3c68413111e 0x220a14ac83d0c66 0x12ac06781b91382 0x2ad414a8033132a))))) (q (q (q (q (w 0xce14584d909fe 0x44e08984fd0335 0x96c0c540338066 0x20f43ae8a368317) (w 0x6640cdcb2d1066 0x124426c84fd163a 0xbf42f186370056 0x18cc41f41b98caa)) (q (w 0xa2e327883e84b7 0x1adc43542118422 0x68c39d890b044a 0x9ac0cd877b0e86) (w 0x209c26f89910a22 0x1f343cd87b7165a 0x20243ef881f0cb6 0x20fc2f985f101e2))) (q (q (w 0x193c10885990a96 0xfc20cdc833107a 0x1474541881707b6 0x3c401d85e3055e) (w 0x8442cc87df1012 0x287c489426b8336 0x1de4135863b09b2 0x2cb43a388730e0e)) (q (w 0x66c41e85e30056 0x1a140b6866284d7 0x1e0c177899d01ba 0xb0404687f70d32) (w 0x12ac41384970372 0x68c1e58817055e 0x28dc3d4890b0fd2 0x1f7c01d826b0e16)))) (q (q (q (w 0x1e6c3e680f11012 0x16642f985f10f6e 0x152c2f1802b165a 0x8440cd8833107a) (w 0xe3a06ec65504b6 0x1574029419b89b6 0xd4c4e341a38ab6 0x27d432289cd0cc6)) (q (w 0x1a143bd87730e76 0x1b7c4cc80bf0ba2 0xb8c13f88090d0e 0xc3c3ef87f70fd2) (w 0x12ac45882e90606 0x1f343cd87b71166 0x20cc2f885f301e2 0x2fe06e865b104e))) (q (q (w 0x21cc3bc8909047d 0x152c31c8b2d0ad6 0x205c40483cb1066 0x2fe1458145017e) (w 0x12ac4b882b9092d 0x156c029870281bb 0xb1a0a2c62d0aba 0x28c24a41b980a6)) (q (w 0x128c0b083088423 0x14e212dc4ab0e0a 0x74317426b86d6 0x207c28888268517) (w 0xabe1b78730852b 0x134215cc0a3092d 0xb0627b810b0a42 0x4dc07f84130115)))))) (q (q (q (q (q (w 0xa4458d40ff8276 0x3e2cb800e826f 0xc265a289df09a9 0x220a18bc78d00a5) (w 0x2ad4114823b0dda 0xcae49587288637 0xcce3e886590f99 0x196431c89131299)) (q (w 0x3ea19cc65b0ee6 0x1b1c1158349809a 0xdc4176861b1112 0x1b2435287f712fa) (w 0x207c340866b0066 0x3c43cd889309de 0x10644838b39104e 0xd34533863f084a))) (q (q (w 0xccc37486d10ee6 0xbb449740338672 0x196c32c80328673 0x17ba019c63301b6) (w 0xdae25e89af02fa 0xdb63dd879f10a9 0x28821c3c22b0c35 0x299c374828106d6)) (q (w 0xdae3b9834d0c7e 0x186c58f834900c1 0x24c37d80fb028e 0x299c374828108f6) (w 0x1dcc3f3834d0c7e 0xd26019883a80c3 0x1412784e300c1 0x1a0435286930d92)))) (q (q (q (w 0xa0420c87510cd6 0x109400f83330dd2 0xd3431f812314ce 0x1b441a682bb0ee6) (w 0x1dcc53382970b4a 0x1fc444e40058502 0x1bec002808f0f76 0x109400f80330666)) (q (w 0x1dcc31f812314ce 0x1b44140834d0576 0x1a4c20c866a800b 0x18fc53384250666) (w 0xe8a030c773069a 0x1ae43978011019e 0x3ec410813f00be 0x1a9426c80f3097a))) (q (q (w 0x12a44d5413f8cd6 0x93c00386b10976 0x106434086c9027e 0xbc440c87f90fc2) (w 0x1d4030809d05da 0xa5c2d2800508f6 0x259c01983330dd2 0x17241a4808d003e)) (q (w 0x48c26c8a67084a 0xd3415d87730c7e 0x962002c6d10502 0x53c19c4007801e) (w 0x25f403e80fb00ee 0xcc37482a5063e 0x8cc199866b0d4a 0x299c1a6863f084a))))) (q (q (q (q (w 0x18600280210ee6 0x17c127806f027d 0x73c1b0819f120e 0x1843fc82ff03fa) (w 0x1f842b3827b0df6 0x269434086c9034a 0x26ac41484bb000e 0xccc37482810fb6)) (q (w 0x8cc2e480210332 0x18fc21284d9000a 0x18e432e8a67069a 0xcc41d87730066) (w 0x1340a38386800f 0x241c127807d01f6 0x19ac35286e90502 0xccc01086810d92))) (q (q (w 0x8cc1a6863f084a 0x136002877314ce 0x20ec277865d1051 0x11ec0f9405f8066) (w 0x159c17982b70df6 0x1b441408371034a 0x19ac372869301aa 0x8cc199800700be)) (q (w 0x299c1a6863f084a 0x1e00280210ee6 0x159c1b5804d0df5 0x19f401987bb0502) (w 0x1411980210666 0x299c1a6863f084a 0x1c30d817d0ee6 0x1dcc1a6863f00be)))) (q (q (q (w 0x210c002c0050dd2 0x2372003c0330c66 0xef43e4404d8616 0x11b41dd405f8932) (w 0x1de080804a80c3 0x26c204ec55d0571 0x102402540fb89e2 0x87c10b810701fa)) (q (w 0x1eec32c87b681fb 0x5e00b84a28247 0x4fe0b980c901d5 0x2004418869f0ff1) (w 0x224400414f9086 0x5f619988568113 0x73e19981230ba1 0x21a20fec3330cc5))) (q (q (w 0xccc33e421f8666 0x10e19980428467 0x19aa12cc3330d01 0xccc02842b78666) (w 0xccc33f40518246 0x48c34242b98246 0xccc34443398666 0xccc42943498246)) (q (w 0x48c33043618246 0xe1e091866886d7 0x221c4c1230cc9 0xccc34b40098246) (w 0x48c336438f8246 0x48c1998a088727 0xccc09189bc8733 0xee619984e6873b))))))))) (q (q (q (q (q (q (q (q (w 0x1a721ddc12313b5 0xccc1df43cb8246 0x48c19983c6877f 0x48c1998a02878f) (w 0xf56091845e87a7 0x11121f2c123135d 0x2ae21f8c1230666 0xccc16a43fb8666)) (q (w 0x48c3f842d58246 0xccc09181d8882b 0x108619986ee83b3 0xc619981230061) (w 0x6a2211c1230e21 0xccc3e341a98666 0xccc1ef44258246 0x48c08d43df8246))) (q (q (w 0xccc104411b8666 0xccc1bd42098246 0x48c100437b8246 0xccc17142018666) (w 0xccc4d941238246 0xcce199836c85c7 0x7f21b6c33903f9 0x1554094442986d6)) (q (w 0x10d63d685c0885b 0x1fe210ac2150095 0x8ca196c7e1065a 0x131c26183e509c2) (w 0x111608684d48887 0x102c1af80ff0095 0x3fe085833f0476 0x76a1afc9071081)))) (q (q (q (w 0x3da0edc05b0a56 0x58c0b0822901fe 0x8ea07fc1db003a 0x7407f860f0702) (w 0xa5c31d40ff8216 0x2ad410b816683b7 0x42c20980f71532 0x125a07bc38101fe)) (q (w 0x1fe2072c0e501c6 0x76c3bb86df05ae 0x3c0ff81bb1082 0x18d401e865f063a) (w 0x2ec17480e5004e 0x9f41608165073e 0x6c02c84670532 0x25a41ad84d901fe))) (q (q (w 0x18cc27f805b09ae 0xa4307823701ee 0x14ac26884fd02ce 0x3e1c0829f0216) (w 0x114c0078153094d 0x3e08580f70a56 0x6e14d84530e09 0x2382013c1ad0099)) (q (w 0xa602e82ff04e6 0x125202dc10d0611 0xa4415a40f780a6 0x6b602485ca81ff) (w 0x96a114c53507d5 0x8ee21982378b56 0x266a13ec81b0d41 0xc5a14fc0a9019e))))) (q (q (q (q (w 0x1c041a442b58f2e 0xb5e41186a08583 0x722184c2ef10e1 0x720e4c3490d76) (w 0x2a6c324431d900e 0x287c16b897087d7 0xb0616083e085af 0x5460a8815901dd)) (q (w 0x79410785ff0b81 0x79628485de82b3 0x1c6a107c3e31301 0xc3431843e18caa) (w 0x24c04c842887c7 0x7860f08a408127 0x34e06983b3036d 0x6320c3c18703c5))) (q (q (w 0xa4402b418d84ba 0x12ac50f881509fa 0x1ac014826c836f 0xf442d585cd0eb6) (w 0x6dc121802b04fa 0xa602a88b1132a 0x127c251816101a5 0xce4231402b848e)) (q (w 0x41c19f406b887a 0x144446487a281a7 0x5861a8839c820f 0x200c2a9829b03c1) (w 0x1564038862f0b32 0x6de01c802f061e 0x6da0f0c4230691 0x6de32c8015007a)))) (q (q (q (w 0x76c0db865916ad 0x18e427487830ee6 0x90e23c80390b12 0x1ddc34380a501e1) (w 0x19643fb85891236 0x11e401c81291522 0x6dc05f8640814b 0xe412180a50cb2)) (q (w 0xe606d863908f2 0x29605f893f03b5 0x6de3c287210335 0x1fdc38e899d07e1) (w 0x6dc05285a50336 0x36c288846d09d2 0x25cc3f7419b8aea 0x1e1c32c819a8487))) (q (q (w 0xd8a0cdc5890072 0x29a40f0425d92e6 0x25cc3c988050a92 0x2674288825708da) (w 0x7862c484e901b6 0x3cc2e483471291 0x18ec1b1c63f07ee 0x1cb43bb84bf0982)) (q (w 0x11b4274825d03c2 0x191c2f6864b06de 0x162428887a30252 0xd8c0ed41e181b6) (w 0x1ddc25f84c10c76 0x78438e87210dee 0x1e8c1b785ed0252 0x11b4274864b0c8e)))))) (q (q (q (q (q (w 0x7862c480db0a22 0x1acc341827f06ad 0x201412c85490de2 0x46411a89730f26) (w 0x18fc25f84c1083a 0x1c843b986f90c76 0x13a40f087850f06 0x162406d851108da)) (q (w 0x13040a383608233 0x1bdc10f864b04ae 0x19c2e985d5112a 0x240438e872112c6) (w 0x1fbc3f982430a92 0x14440cd81190f1e 0x13a401c878708da 0xc4201cc58901b6))) (q (q (w 0x1c8423c80b5005e 0xce208cc0150eee 0xefc5348257044a 0x226c39088950e6e) (w 0x20bc07883110e3a 0x1e1c28884e90f36 0x162406d8479005e 0x8d400a80b51012)) (q (w 0x13a408c863b0c7e 0x24ea05ac0390b12 0x1eac38e86150dee 0x14443f487d90c86) (w 0xe4017878708da 0x13a423c863f068e 0x2d5a08cc58901b6 0x13a40ed855912ca)))) (q (q (q (w 0x9e20cdc0390b12 0xe40cd81190602 0xc4c1884119816a 0x2d408c87770e42) (w 0x15ca05ac58908f2 0x36c2748479055e 0xa5c05f80390b12 0x36c288878700e2)) (q (w 0x11e405a87250b12 0x29205fc03903ea 0x162406d84e900e2 0x1c601c84790e4a) (w 0x1e1c0db891d0e61 0x1c940fa80bf00e2 0x2d42c480db08f2 0x175448040718072))) (q (q (w 0x1e6c078816d03fa 0xdd429e89d90672 0x29a4325806106e6 0x4a440481b7105e) (w 0xbc3c3851103f2 0xa9414882fd00e2 0x18e423c84e9016a 0xe601c858901b6)) (q (w 0x29a4260814706f5 0x225437b864b04ae 0x196401c40618a22 0x1c0a01cc65b0c9e) (w 0x1c62ae855b0142 0x14c2050c27f0d9d 0x156451440b58c16 0x3c6148886e817f))))) (q (q (q (q (w 0x18fc1c9841f07f5 0x1e144b1853b0c76 0x18ba08cc7390eee 0x9540e4419b8346) (w 0x1ca0d1c5491196 0x17ec31140738aa6 0x4860908420836f 0x78652d828905a5)) (q (w 0x7d62b682b10c79 0x3da0fcc9870a3d 0x174c10f40f7916e 0x90e1bf8244846b) (w 0x44202856300ed 0x1de10e821701fa 0x99c0b1845d0021 0x9163c3882081fb))) (q (q (w 0x95622e847d0a69 0xb2c163830b0365 0x290a12ec3590526 0xa141c3426786ee) (w 0xa2600486ae84f3 0x1c4a157c56114c1 0xe44c242b1843e 0xc4632a83c305fb)) (q (w 0x36c26f85110149 0x19641758313904e 0x33a175c65b048a 0xd5e14c878d0f42) (w 0x137c1ab829709e9 0x91406d8295104e 0xc0c45e82eb0cb6 0x12dc10842eb8cb2)))) (q (q (q (w 0x193c17581ca8423 0x4341db826c85d7 0x18bc00781d308ce 0xc1c17582990622) (w 0x16520e9c37d0c1a 0x3c13687050716 0x29b2136c31105d6 0xa7c09589ff035e)) (q (w 0xedc2bf8a3d08b2 0x125c3b68ab504da 0x12ac4598397143e 0xa6417583110c5e) (w 0xbac089830303a6 0x18b416d41138622 0x2af410b80fd0686 0x104427e8ab509ae))) (q (q (w 0x2d3a095c2430e2a 0x2d3a0d7c439091a 0x114422c81af0916 0x29c096804b1106) (w 0x4b625587ec814f 0x16e42de80a701b9 0x741458343042e 0x30c11f40a78486)) (q (w 0x17142f685fd0b92 0x157c20783350b8e 0x90c09582450f1a 0xe0c06d86550786) (w 0x4ac1c880a68257 0x20406e40a78f42 0xcdc3d0862f0f1a 0x11a424c40a7814e))))))) (q (q (q (q (q (q (w 0x269c3af849681bb 0xcf446c84b3003a 0x285c32a8abd0a16 0x170a095c0a701ba) (w 0x4ac0d7c4370856 0x2af446c40dd81ba 0x177432d850a8257 0x29c50b81af0256)) (q (w 0x294c34d82f88257 0x171c1d88491096e 0x29c3168293003a 0xd12095c12b01ba) (w 0x374095878d0102 0xd1206ec0a70bca 0x72095c78d021a 0x374095862d0d6a))) (q (q (w 0x1e3206ec0a70bca 0x115435c84450676 0x3c3fa8ab50022 0x12a095c21d042e) (w 0x85c0808081025a 0x37405385e50f1a 0x28c2458814835f 0x18bc2ac878d0492)) (q (w 0xcfc09d804b0866 0x29c2f28217035e 0x4ec025812d01ba 0x6bc19f80dd042e) (w 0x84416b41af814e 0x1e343178559035e 0x6be05385e50226 0x16fa0e9c6590ebd)))) (q (q (q (w 0x12443b784370856 0x12a0e9c65503a6 0x16fc42684090eda 0x8fe21b87d28423) (w 0xebc24f829d03a5 0x84411f804b0eda 0x6bc316801d0956 0x37410b821d0256)) (q (w 0x1c7a06ec0a70bca 0x2d22095c045142e 0xebc34d84a301c6 0x38e255849112e2) (w 0x196c24f84cb0359 0x2d220d7c4ab075e 0x6b4265888301ca 0x6bc24b869b0cb6))) (q (q (w 0x12c2ee824101c6 0x28a414583410256 0x16cc11f85b70b9a 0x38e25580dd014e) (w 0x2dbc43383b5002d 0xcf41a0862d003a 0x12ac071835b042e 0x102441c4017814e)) (q (w 0x206040878d0abe 0x166c01f831901dd 0x220c05a815704aa 0x140c1f380110192) (w 0x83c4938a9914a6 0x10241498a1f063a 0x3743c6855f07a2 0x12c09680810956))))) (q (q (q (q (w 0x2d63d080e3002e 0x39600e85bb0515 0x12c0968081016a 0x1e8406e80a7002e) (w 0x117429a401781c6 0x2b425a80df0192 0x249c251849f018e 0x157c1d883af04b6)) (q (w 0x12ac3b68045008e 0x20408080e48103 0x44c3d080e3002e 0xd0200bc0dd014e) (w 0x2612040c18d15e2 0x19541e18039002e 0x29e5648782802f 0x125a05ac0390395))) (q (q (w 0x31e255812d046e 0x18ba06ec1090621 0xa4c1ac830f0322 0xc4c1e140df8622) (w 0x5c32d865501c7 0x16c24840e58c9e 0x128c20b83e7156a 0x31c34d8a9f0036)) (q (w 0x3c25581130172 0x6d400b86550bc6 0x37c06e8311169a 0x6e32c80e5048a) (w 0x205200bc01701c5 0x7404384a3075e 0x16e00d81130526 0x1da418d85270485)))) (q (q (q (w 0x16c00d811305ae 0x5c1228015001e 0xe440b865b0c9e 0x205a007c6550786) (w 0x12ac32a83c30072 0x4c2007c659001e 0x62411c401781ce 0xe611283d48037)) (q (w 0x1c202dc51300cd 0x137426140718c5a 0xafc18b40b98886 0x193c034824a81bb) (w 0x2022034c00f0252 0x62c01540df8cb2 0x22cc255859900d2 0x92c094402b861e))) (q (q (w 0x196c2c44069801e 0x5632c801481c7 0x15242b781a70739 0x1e6c3a186b7139a) (w 0x1aa400387770e6e 0x4a43f487d916ae 0x137c28880df001e 0x36c12280e30786)) (q (w 0xef413e82290876 0x14dc3278015102a 0x38c25586550cb2 0x2d44c18659105e) (w 0x2d6458842c802b 0xbc007850f088e 0x38e00a863301b6 0x36c017800f0169)))))) (q (q (q (q (q (w 0xe8a05ac0150c66 0x1e0c3ea80290196 0x4a43f480690066 0xa6c07186550786) (w 0x36c01780b5088e 0x196c00a800f0c66 0x4240c140158cb2 0x5432d800f0252)) (q (w 0x19541e182fd0c9e 0x22cc2238294802b 0xc4432d830f001e 0x143c06d8659002a) (w 0x4a434f81b0805f 0x1be41904033801e 0x1a600781290ee6 0x89412b83df0345))) (q (q (w 0xa3c03487370f06 0x19c359892b051a 0x137c3cd85490232 0xcc1678029048a) (w 0x37c0078129104e 0x196c1e1802f054a 0x35406d86550cb2 0x167c00a83110aea)) (q (w 0x54188830f1166 0xce32785750cb2 0x8ec55a832b0f09 0x31c16b87d50492) (w 0x15d400780550052 0xc4432c865b01b6 0x35c16c4029802a 0x41c0b5817d00da)))) (q (q (q (w 0x3c09481b106e2 0x4b2007c6590f36 0x3c1488057056a 0xa943cd81190dbe) (w 0x137c05280df00ce 0x196400a8311048a 0xa4122847508e6 0xbc32a83c3104e)) (q (w 0x196432d864f01b6 0x18a431280d50aea 0x1f62007c02d0066 0x2b0c1f140298cb2) (w 0x4cc096803f03ee 0x12ac31b8029015e 0xc4432d830f001e 0xc3c459400f802a))) (q (q (w 0x79c2cf80150622 0x3e32c8575001e 0x20bc00a802b0621 0x16fa007c00f0cb2) (w 0x34a00ac5c100ee 0xec0324029803a 0x13140a4807a8057 0xe14009402d897e)) (q (w 0xc5401e40138746 0x3c418402f83fe 0x15600787da8067 0x12e2032c00f0fd5) (w 0x3c4054067801e 0x1b6007884080d3 0x20ea03bc00f0cbd 0x3c3fc407b801e))))) (q (q (q (q (w 0x2d60078834814b 0x1f82063c00f1051 0x3c47e40d3801e 0x37e007814081b7) (w 0x2d7a071c00f14f1 0x3c2be40e5801e 0x3be00785f881cf 0x7a2080c00f106d)) (q (w 0x3c0a74109801e 0x4a600783328227 0xd7a044c00f0111 0x3c196412b801e) (w 0x3e00788ea825b 0x163d180050f05 0xb7c17b82ff0305 0x4ce26b82448263))) (q (q (w 0xf9c4f180fd094d 0x2b1c172862d0152 0x134c12240a983ae 0x506267824481fb) (w 0x2a618280cb0151 0x1f2a0a4c55903e1 0x1564275414f8616 0x62e17b82708313)) (q (w 0x83a0c8c55b13c5 0xe1407c41ad8abe 0x6be024832e81f3 0x1092010c0210351) (w 0x7c04940238046 0x24e09d8192803f 0xc209dc34f02c1 0x1f0c10040318fba)))) (q (q (q (w 0x46e314811a82c3 0x9120c9c40b0489 0x100c12241a98826 0x6d629382448363) (w 0x9120e5c4110489 0x101c12241d38a56 0x42e085824483af 0x912082c1050489)) (q (w 0x13f412241e98a02 0x7de206824483e3 0x912086c10d0489 0x134412241ff8a5e) (w 0x83e26a82448403 0x142a108c4bb0a69 0x18b438142298976 0x2762ad809c846f))) (q (q (w 0x24a00ac2af0029 0x18a40164045808a 0x24e143811a805b 0x44653782630221) (w 0x8ca08dc84d0359 0x2b9c10741ad87ca 0x195c00c42398282 0x15a41a5401980f6)) (q (w 0x2643908687090a 0x74c0da80108477 0xd2c0cf83ca8483 0x1a1c1dc821f0476) (w 0x91616a86488477 0x92e02c801b04c9 0x6e27681ab0035 0x7ba08cc5110231)))))))) (q (q (q (q (q (q (q (w 0x152017c27b005e 0x156c151425585da 0x98e086820084b7 0x77e0ef800b05c1) (w 0x5540a881d302c9 0x5020a8c0c902e6 0x6c40a041558326 0x9960e585be8363)) (q (w 0xdc41cf8abd04d1 0x6a4107426d86de 0x4140e6813d013e 0x1d043b981f4813f) (w 0x7360cf8208827b 0x5260088abf0291 0x1920fac4ad1309 0x273a104c0a504aa))) (q (q (w 0x74445441e583ca 0x4fc28780a30c8e 0xf9c01a80110942 0x2740688745121a) (w 0x1e0c48b80330b2e 0xba408e813d0e9a 0x2d403285c9025a 0x1ec0f2806d0212)) (q (w 0x16742d6409d8412 0x2d408481cf0c8e 0x1c3c24980ad134e 0x26444ce804309b2) (w 0x225420c863b134a 0x1cdc39a87730cf6 0x195c036843f0b92 0x31c03483c9077a)))) (q (q (q (w 0x12b408e80a500ca 0x73e104807b01ce 0xd606880350941 0x2acc02580e10c09) (w 0x12b4252876d047e 0x269c0f4814081a3 0x3441ed8a49013a 0xef42878511006a)) (q (w 0x187c30c811d018e 0x1ec07384ad0c3a 0x346174812d0412 0x124c32580a703d1) (w 0x11c0ba80ad04da 0x150427782e2808f 0x1e0c1f68975133a 0x4240bd813d013a))) (q (q (w 0x34402389a7016a 0x35408e84ad039e 0x195c036843f0b92 0x31c03483c9077a) (w 0x294032827b01ce 0xba4096820900f6 0x1ec32e807b0ca2 0x27632e807a808f)) (q (w 0x121c31282b30ae1 0x1ddc3a1872108fe 0x7d4053c4e91212 0x195c03680650b92) (w 0x31c023820900f6 0xde41cc40d1813a 0x1f744d2864906ee 0x1cec3bc81230832))))) (q (q (q (q (w 0x1d1c4398743112a 0x29405a87a90e7e 0x19421f85c901aa 0x474063804700da) (w 0x82403d8657013a 0x504128849281c3 0x73e287851103d2 0x9a456481e9013d)) (q (w 0x192c1a3834d0f06 0x2b413681cf0442 0x3842eb89a702ea 0xba413d85c9014a) (w 0x344063806d00ca 0x1ec32b809d023a 0x261204fc12d0412 0x1942e4809f014e))) (q (q (w 0x11c03d865700da 0x1ec328809d018e 0x4e40c9804a808f 0x157c05b409d8b7e) (w 0x192204fc5a1013a 0x992053c57905a2 0x1f3a05bc5590c0e 0x2af401440d188a2)) (q (w 0x6a40c982430022 0x156415785bf0396 0x42c0b240e19142 0x5040ae81488273) (w 0x2dc0c98a97041e 0x157c08683428293 0x1c544415d8c5a 0x1d343c180a6839f)))) (q (q (q (w 0x1940528551027a 0x3c0198019016a 0x195c03640a7823a 0x113a053c07b014e) (w 0x97c3e780fd0862 0x17b4079850f0c46 0xd3458485650442 0x19432b806d039e)) (q (w 0xdc4063859704f6 0x6408e80a504d2 0x11c03d80a70cba 0x292a07ec12d0412) (w 0xd422780e90092 0x165c42386230f9e 0x844086833e806b 0x7401a84510436))) (q (q (w 0x188c194839b072a 0x165c13d8173108e 0x7540f740358cba 0x86c008839f155e) (w 0x3a62cb827b0486 0x2552068c3e901a1 0x3a40b7813d8aba 0x188c19480d10486)) (q (w 0x3f401a859704f6 0x824023807b014e 0x4e2068c2e9025a 0x30c06483810482) (w 0x3442f688470c06 0x3f432b806d006a 0x64053865d018e 0x11c104812d05d2)))))) (q (q (q (q (q (w 0x6da01ac11d00f6 0x29e3b38427089e 0x34613d85970cba 0x143c0e984df0201) (w 0x402074c0c700da 0x59408584df0a22 0x90c1cf834701d2 0x73c0b980c904d2)) (q (w 0x1b42f685070bfa 0x6b2064c657018e 0x15242e986b30ec2 0x30c32387851256) (w 0x213c48540e98a22 0x71434640fd8fba 0xf942fb820d033e 0x96411980e90d92))) (q (q (w 0x9fc2a486b30aca 0x17540d3856c81d3 0x152407e874301d2 0x267412b836c81d3) (w 0x3a43bb878505ba 0x14442a480fd00b6 0x1a2c362820c81d3 0x4a41b0817d033e)) (q (w 0x225423a8473133a 0x1ddc3b885f70d66 0x1041aa82a10202 0x137c288856501d2) (w 0x16c036827f087e 0x9841c340418a92 0x157c1ee897500de 0xb44157809d1196)))) (q (q (q (w 0x10fc3d1864b04d2 0xdc40fd406f8a92 0x2614256809f04d2 0x10fc0cf822b0796) (w 0x11da04ec6c50b4a 0x277415d88870122 0xae4037850f013a 0x45402d83610692)) (q (w 0x1a1c3a184ef06aa 0x15243bb86b31256 0x26743bd873b04fe 0x99c4d28771112a) (w 0x1be4d28771112a 0xddc2fb81c707d5 0x6a42af85be8123 0x261407388b4813b))) (q (q (w 0x434045808d0146 0x9a4157801d0426 0x1e143c18721000e 0x195c03680650412) (w 0x236023809d00f6 0x10642ea81a71229 0x2344ce8361043e 0x3f4020806f0122)) (q (w 0x31c064854900b6 0x9ec032843f014a 0x1b42d2811d00d2 0xd406880330cae) (w 0x4b4104804700f6 0x194403d865d05d2 0x97c2df403580f6 0x2742d0810c808f))))) (q (q (q (q (w 0x157c0dc406f820a 0x14a046c62d0ac2 0x242204fc5531582 0xa5c06380b50662) (w 0x9341d382c08147 0x9bc2d684010a2a 0x262c2a88579122e 0x2d408e8033001e)) (q (w 0x72c0a040c98032 0x18a419184c081d3 0x6ec33780e28203 0x1e3412482ca81c7) (w 0x1264128820e825b 0x1bc08585068273 0x5960c9820f00df 0x5be2fd832905f5))) (q (q (w 0x12fa0b9c28304f1 0x15ba0bec5170882 0x3361428023019a 0x1a541b080c10141) (w 0xe8409440a18712 0x11b426d8556835b 0x4440c38a6e836f 0x61e13981de8223)) (q (w 0x23ea0dcc199005d 0x71e17f80a9007a 0x29d41b481bb0371 0x1c7439386db0db2) (w 0x2f41e941b98b2e 0xf640d4825a83bf 0x1f5a070c0e10516 0x7960d285d506a6)))) (q (q (q (w 0x7c2e9810f01f5 0x7b41eb854f0a9a 0x1ba07dc1e5034a 0x332037c105134e) (w 0x65c37d84190fce 0x3363a0889b0ee6 0xd5427980990341 0x121c44f83cc820b)) (q (w 0x11c41dd802303fa 0x43e1be82688047 0x18a415382a91145 0xb4c0a580c083cb) (w 0x65c0e286dd14ba 0x174c10f801f0d2a 0x7e04b80990baa 0x9fc13483010149))) (q (q (w 0x165c0e340998502 0x11c41e340c184f6 0x42405188510f8a 0x31c2748019016a) (w 0x92051c3e100da 0x1b5c1128a57035a 0x1cdc3a6878306fa 0xa0c14280cd04d2)) (q (w 0x1b427486290502 0x961f082ff0a92 0xdf4066c1f90c29 0x6841a3834d04d2) (w 0x31c27480d5012e 0x1b520a5c3e100da 0x28040e286c3030a 0x8c0fe85a5033e))))))) (q (q (w 0x10fc3fd80910146 0xd34082811d0a92 0x13a413f81a106a6 0x8e1f0806d018e) (w 0x9a40c2c30100a9 0x31c069800104d6 0x1940608197823a 0x17ec07041ad80d2)) (w 0x9a4051846d0ab2 0x39c069800101f6 0x9fc082811d00d2 0x61f0898500da)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5152328796250191019920443660754997),(1,15827743316089871400992),(2,4686035996356653801525),(3,229256563482677),(4,1842008533760098308),(5,113261980008599),(6,15385147558010427162674),(7,128658296529007),(8,13825851550),(9,9371954896378042433595),(10,8781713157805590405275),(11,554662728614781525312545210517),(12,1917037),(13,70729097265500169579045018),(14,13020651699),(15,1393944955135676089488166855517281735164444676),(16,22971509232241996432949276),(17,5152286667598100313444547595509780),(18,30409518445270871122369087172868726809),(19,102816485286051),(20,7158192487895150117023),(21,752757007089639550230330638361),(22,856739739850376759401481920540),(23,8892375605646489600164),(24,940872817863784683876055998468),(25,1884262),(26,12215287865),(27,1067480119575486633),(28,3925104039154940570281125909441802946197266436),(30,1245321),(31,1376393),(32,42208100347860009498815264749433315381),(33,1842014031989407748),(34,8634071626479874457757),(35,72846562344939213702316201),(37,13691617436),(38,102816485286052),(40,222656339492894),(41,959373385405841557),(42,1245208),(43,959378882964111529),(45,4685936919366425239625),(47,7221122197631046799544653849075860),(48,8376949634211537309488239060926518),(49,37782510954696407830143008),(50,1474612),(51,123159866671256),(52,72),(53,115457101611025164501631006),(54,2064508),(55,1085496715363180634),(56,8523418180336443785369),(57,1058470170266607778),(59,139654890127584),(61,240),(63,524942193923226597285644402839),(64,56826413423918640950165658),(65,124257834385557),(66,113261980065945),(67,819753549076562071),(68,12483739699),(69,7158138430403755819156),(70,8670992148869508694197),(72,69825901027375),(73,540425889951718565415396725176370899304452),(76,10268090419),(77,10182836931263069331474),(78,1071986469458436186),(79,64382458077957500022628501),(80,421963096293700297374441063617383582810116),(82,1490998),(83,72846488553457669969281200),(84,127005875314841),(89,123159329751244),(90,1917034),(91,1062978720179544154),(92,7017953911644213732114844082192388),(95,129208119943349),(96,132506654793897),(97,4686036005156035502171),(98,959367338091905177),(99,1835104),(100,945895611009718453702929162312),(102,596754805792061239291356192920),(103,106664910143639),(104,1085497268340842665),(105,1376296),(109,16175194211),(110,8670929080880995778709),(111,117104364142616),(113,6752260501941636546600),(114,1711470125062791260),(115,1736773),(116,1058467972988395610),(119,6862999512079604842516),(120,129208119910581),(123,8117540287063461896354),(124,100617260753065),(126,563003836001263689),(127,959370087005331609),(128,104575551798932478733279283),(129,52178243255081260602010120081843200026),(130,4612068855185597153309),(131,38386973855495973406957600),(132,1917027),(133,102815008776282),(134,873801142919979098),(135,12819292218),(136,8486326532155280498841),(137,9371981919625543401554),(140,1039908021006615113566446321668),(141,1071986469458534595),(142,2080894),(143,106665380077737),(144,22971841336692315527487492),(145,8518926508086707586727685281718276),(147,130869614444426742494085140),(148,2877989338365145890834),(149,208924121587772),(150,8670929084730360348836),(152,76775054542658520934039611),(153,122059347935322),(154,1085496718316355740),(155,103366375415972),(156,990909026345844826),(157,314474551788383930695167729668),(158,1071984270166532259),(159,972878685253345428),(160,122060556288090),(161,106389051217826614904086559),(162,8523418196279563821224),(164,4787230568104063350751535895511130),(165,4888615366932244052237399148085273),(166,115463853326510728799469599),(167,918833841128571028),(168,7969822189595405647962),(170,1058467972988379226),(172,596758434229916222437499134114),(174,71032767570948473843105882),(176,118790096345335697382801426),(178,72846488553451071154380890),(179,918838790138970266),(183,8892389116999288684731),(184,13289119903),(185,1787965339506991108),(187,4686036005155095937084),(189,68726657818669),(190,104576769284041344838918215),(192,1342104577746755623),(193,1144037462735388731),(194,12550856728),(195,1040444775969775794),(196,129208120107174),(197,113261980065942),(198,100067035119783),(200,130857387450534),(201,129206375243866),(202,71939794188730202393526444),(203,76775054511125070963351605),(205,1040448624059105429),(208,37782326334113491792052244),(209,886396200846194710691126198302),(212,129206240960602),(213,846779546229661850),(214,76775681916627152105013333),(215,842272647731691668),(216,999920077448519770),(217,94569275629730),(218,14966972506),(219,1022595298863129988764430721109),(220,464185196159188165318059503189528689418265),(223,1612349146650714147),(224,1612358492499599401),(228,23576045938032805247467550),(229,129206509461594),(230,21103421447709748394294634281234161701),(231,4686036005152746823733),(233,14966579290),(235,112713566543962),(236,2535556245424138992274185426264068),(237,208922913775708),(239,188186835276727959201666768919),(240,107605835413450544845873187),(241,1035923583082487970),(242,3615944681802619592755),(244,121510330343514),(245,10921215616363648040968),(248,121510330736730),(249,10182981076687983411221),(251,113813078171738),(254,1747438439814627332),(255,873787398823305306),(256,122060555894874),(259,13356212885382383886439),(261,1896085269292834854),(263,120959836307546),(264,9371954918370355429467),(266,1058458074095050908),(268,1135030266232471725),(271,1769956437951479812),(273,1044962120767660190),(274,12987079838376688607257),(276,9298167940975871361115),(277,1342130966160039973),(279,1459212463790161989),(281,1783467236833591300),(282,14499703851815465615364),(283,8523418180336443785364),(284,990902981179383898),(285,69958594535055681069666811043958325252),(286,1071985919098699949),(287,130306625151181),(288,14966702170),(289,13825990843),(290,14353287334229856206878),(291,128108608413877),(293,8633923006042299736223),(295,6369414459848786694579663816376346),(296,1663173),(299,210015244501039),(300,1823999633479925764),(302,842272647664648340),(303,8892402629997193945257),(304,1603335347977494563),(305,8191345267310241005658),(308,1523770),(311,14094924830806597451855),(313,13825990839),(314,72846340749790159054356616),(315,72846303856305310170136739),(324,27203930368168594872877060),(325,15168192699),(331,15704498285),(343,1071986469458370723),(344,24483625881584896529629188),(347,1805985234970443780),(348,220457316237342),(353,102816686727334),(354,1878057675569782834),(362,1751970081485447198),(384,12550856857),(388,93695551328666362029875225),(402,37782916796577929981739082),(403,195719647174733),(404,130857454854339),(412,213860246470686),(420,217708537167902),(432,215509513912350),(435,99517077889177),(437,1751936541212688388),(438,23576857594774246886965252),(445,2877975834164675854366),(455,51509836377268881955445993092006739986),(462,314460346836157933512206548996),(469,3615976216347537866802),(470,8707921672961711882405),(477,1751946989861617668),(487,11953868503918762827842),(495,255037713608641146354984435716),(496,253),(497,959370086870974617),(498,1787979085415464964),(503,855785096552505507),(504,8376949635118416150647697652203550),(505,1711436583582261277),(506,1711436584387567645),(508,4612100382032457539620),(512,13355938164705535516714),(522,213861655527428),(524,208915598319661),(528,22971841336692315527544836),(535,123159329751237),(538,8781713157805590249637),(543,5),(549,102816619503766),(577,242661940399196172998576349234),(583,38387453542908282603651134),(637,3800443657084633423922),(643,132507192090782),(655,8892186430823579590816),(660,102266595188891),(665,93699720585582987004280887),(673,14056842373115293614154),(681,13020602547),(690,38388006895682099278700597),(697,4686036005156035461182),(721,71032730740510171787002023),(724,208915598368813),(743,8117526763618786795673),(752,37782326334113491792052260),(759,11585118260682169860122),(778,103366643867802),(784,8892389092256921264297),(787,107605761446326966176481300),(793,255),(823,572015983461122086),(826,3547433),(827,227055728476210),(833,4685914399168258334775),(835,3449141),(839,8892186430823445373088),(840,3252501),(849,1085496718383702182),(852,38388006895682099480059957),(854,1603350193733214249),(855,15052948534298516406290),(857,231453774987314),(862,3449129),(863,71939757146614470708412578),(866,3219755),(872,3416373),(875,14094897809208430526543),(877,3383607),(879,3449143),(883,3383611),(891,3383643),(892,3416411),(893,229254751731762),(894,3252549),(901,1603350194001715241),(907,918833841732616340),(908,15385413319322950934635),(912,3449173),(921,4612172440176251281444),(925,3514721),(928,3416421),(929,3449189),(930,1085495069049110735),(933,3383655),(935,32644797429120939409686569),(937,3383659),(938,3481963),(947,1085496718383702214),(953,3416445),(959,8781690601870007148695),(966,15772180658),(970,1715930838233284644),(971,15772065955),(974,15532644931812305838116),(977,1720444882952609847),(980,195720318378052),(982,11476992165),(985,1603407919570575428),(986,1058450378654703779),(990,1612358492768493606),(994,4612172461069388365874),(1006,208915598680141),(1010,4686036005155968368732),(1021,563003836001329229),(1046,8892402629447102578844),(1059,132507192058014),(1064,563008783803654212),(1069,1720444884026351671),(1072,1720444883153936415),(1073,71333560148283137287602345),(1078,196819964190758),(1081,3481957),(1086,1630371791967707210),(1087,1085496718316355754),(1090,195720318345252),(1091,1603335349118509092),(1093,38387453335714659312222246),(1096,195719982514212),(1097,1711436584387829820),(1098,3383679),(1101,3416405),(1104,1062978720179380399),(1117,15385080012813586153514),(1121,210015244378174),(1134,102816686710948),(1142,13135613054937746448420),(1154,208915598762076),(1156,1711436585126076501),(1157,1603350193397932105),(1158,1085494518957334697),(1159,11437260581316170539030),(1160,15503630499),(1168,1531277205727518793),(1173,3449191),(1178,117111277412505),(1180,855787295844262058),(1182,4612122919274463854624),(1191,15168102581),(1192,1531292598890307604),(1196,1531274456545697812),(1205,1711436583985127484),(1210,106389051217826614434390085),(1214,11585127268431583174682),(1218,1736788),(1219,123156108107928),(1221,1720444883825385566),(1224,1711436585126076507),(1226,15772082339),(1227,1715930837830770756),(1230,1720444883153903647),(1234,1711436584387518493),(1235,132507057873052),(1238,11437260581316170539046),(1243,69520245219352135603650710),(1245,1022421581367271574),(1250,13208440772759499759657),(1253,855785096552530073),(1258,122060086370457),(1266,1720444883825385534),(1269,855785096552530079),(1274,125736254805352517990801458),(1275,102266125508775),(1276,8892371076208338976904),(1282,102266259726501),(1283,1801489334609272867),(1287,11363464594523139973140),(1288,824258248886730900),(1299,990910679572979865),(1302,15235383493),(1303,4612172463818503004233),(1307,195721459228708),(1316,15436701895),(1318,94569275646117),(1323,1720571878760570927),(1326,11437233557519181594646),(1331,1711436585125765173),(1335,100617462005913),(1336,12987079853770187432016),(1338,11437553315291949621286),(1347,11437553315291882373142),(1349,106663500832919),(1355,71335294344902343740719266),(1364,4612167960218540089417),(1365,117110539198617),(1374,13691756731),(1377,13691756725),(1380,1878069771338784859),(1383,1040440927007817886),(1391,100617260679327),(1396,6789194545579406164120),(1402,117111143178393),(1404,120960574726297),(1449,1144028117624897718)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2458786 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1ddc194828b01c9 0xeac390854701b6 0xf842cb806d08fe 0x9a40b781da8147) (w 0x256439081b90eee 0x13a402a8067012e 0x1a40368985018e 0x36e1f08597023a)) (q (w 0x267436b819f0141 0x1b7c44a873b0ae2 0x1ddc3b8877b0e86 0x1b421f801903b6) (w 0x1b7c53a40a187c2 0xa2c31d82690eee 0x34419481bb0b92 0x2842ac85fb0d46))) (q (q (w 0x11c423780db01aa 0x42cb80a30c4a 0x1940d680a504fe 0x2614073806d09d2) (w 0xf8432e811d018e 0x26401280548003 0x67c1fc8268804b 0x7f402a83bb0602)) (q (w 0x9408284fb0296 0x1fec274843f032e 0x28bc2ea8549023a 0x961f0806d018e) (w 0x11c4237801f0045 0x94052827f09f6 0x10fc0008033145e 0x1a403684e900ca)))) (q (q (q (w 0xf8432e80c7130a 0x19740d640018ca2 0x7e0008035130a 0x221c112819f0251) (w 0x1d2c439873714ae 0x1c74391889b112a 0x1b4274809712b2 0x8e1f0854900b6)) (q (w 0x9a4072823b0eed 0x15417983010dc6 0x11bc0cb81e70046 0x120c2ea85d308e2) (w 0x1a40738a2f03ca 0x47400f80330a92 0x31c2748065087e 0xb3c03689850cba))) (q (q (w 0x19441f08001006a 0xd4c0d3879c8003 0x6000807a803f 0x216c2d7822d0841) (w 0x172405382968047 0x6ec03c8a5c804b 0xdc4299864a80f3 0x15b204bc6db112a)) (q (w 0x2662ea863d0462 0x904050c1cb0265 0x1bc19f81ab0486 0x29e26f80608147) (w 0x3460f885d702c9 0x11cc26f83ff0985 0x6a40f4820e81b7 0xcfc10b801d0096))))) (q (q (q (q (w 0x3440378abd02ce 0x13bc04a81a0803b 0x8d2070c34d0502 0x1d0c0b040fb8baa) (w 0x1ccc3bb808f034e 0x38407d863d01de 0x194134834d087e 0x40a070c3e100da)) (q (w 0x6842f086e7022e 0x3ec4d284ef0ee2 0x40e1a682810baa 0x1b9c2f7811703e5) (w 0x1ddc3b8822b0d66 0x40c31e80ef0e66 0xd8434886c901c2 0x295c430834900a2))) (q (q (w 0xd343a6878304de 0x10fc1348281000e 0xf842a4806500da 0x90c0da80a080a3) (w 0x189a00ec01d00de 0xb415682ab045e 0xb637c86d10e82 0x1bec1e7826107c9)) (q (w 0x15243a0802d058a 0x50c1b0402d8dfa 0x9bc52b864b0562 0xb439b874d0f06) (w 0x1a9411985110a92 0x46c008402d856e 0xb9c56f80cf0a0e 0x261c10e851f03c6)))) (q (q (q (w 0xc0430a87b5067a 0x104052837d0532 0x18fc07d8347005a 0x4742ba843f134a) (w 0x31c26f831f0b4a 0x1b42e985d50b92 0x36c030402d87c2 0x1c3c1b0899d028e)) (q (w 0x175426f804301f6 0x225432586f70ba6 0x2540c240618a22 0x3d44ce8127014a) (w 0x1b41aa84df02d2 0x1ac538406f87c2 0xdec02083e100da 0x192c030804180de))) (q (q (w 0x225439d826f14ae 0x1dc43bd877d1256 0x10fc2e9802d0eee 0xc7c2d2854900da) (w 0xf84063811d0a22 0xd844ce80a6805b 0x10fc119821f07ca 0x4a2030c3e100da)) (q (w 0xc9405c8475028e 0x1bdc21f841b078a 0xf8403689910ee2 0x1bc020806080df) (w 0x7c2b6856b033e 0x17d42fb864b0e86 0x1e0c3bb87710efa 0x2b244c880c30e6e)))))) (q (q (q (q (q (w 0xc7c00e8511005a 0x1b423c85a500a2 0x4742a480c700ca 0x67c0e4402d87c2) (w 0x9bc3de8a5710c2 0x1d3c3a687830e66 0xa04003834d039e 0x60445d40418a92)) (q (w 0x1464c5866f0f06 0x21f4129820b0ead 0x5041b083f7091e 0x14428785130a2a) (w 0x136412c821f0d92 0x15243ee8905134a 0x191a028c0c302f6 0x21f42008a57039a))) (q (q (w 0x1d5444a87b30ada 0x1de43b887431256 0x5ec02080510eee 0xb400c80b5001e) (w 0x1b421f85750a92 0xf8408e80c700ca 0x1061f0850c805b 0x1da028c3e100d9)) (q (w 0xf8410c406187c2 0x1be1f0812a80db 0x9203bc3e10451 0x29d2012c27b0b2e) (w 0x30435180a50376 0x1c36e81830b2e 0x474032805104d2 0x256000802d0066)))) (q (q (q (w 0x64456782430051 0x185404085930312 0x18a42a140298ab2 0xa41a385e10c7e) (w 0x16fc06983f7034a 0x9415788a1002a 0x137c2fd85590b92 0x1aca00ac0c700a2)) (q (w 0x67c1e083e502e6 0x242c2b6856b0466 0x51c26040298e86 0x97a040c6f707e2) (w 0x4540698135134e 0x18942b68029034a 0x14421f864b0102 0x1a401985fb0b4a))) (q (q (w 0x1dc43c1801f0e86 0x544c88ac90eee 0x25400e84df0a22 0x474063806500a2) (w 0x56000802d0066 0x2435785650149 0x1ea403a83a50182 0x67c3a186b30306)) (q (w 0xd3453387330eee 0x11e413480ef0502 0x194028843f0002 0x88a004c11d018e) (w 0x8040a082630216 0xbc0ea81d10482 0x6640d280d30b2e 0x34c0158054803b))))) (q (q (q (q (w 0xff200fc0c10602 0x191c43e85130752 0x29413f81230cee 0x1d4c33a8069003e) (w 0x1cfc3a48743112a 0x1b34387801d146e 0x264412c804309b2 0x10fc3ee8905134a)) (q (w 0x76032805102f6 0x11e41448079005d 0x17c4094401f8b2e 0x1444061847504ae) (w 0x53433b83a5003e 0x67c06080a504fe 0x28dc3d480d30332 0x1d0c36f88950e16))) (q (q (w 0x400e87770ee2 0x240328051087e 0x5400c80b50212 0x31c000802d0066) (w 0xac429f4009823a 0x2a00ac04f02d6 0x7614c844b01f2 0x141b7811f0149)) (q (w 0x14400387830c96 0x260048060803f 0x140c180c10149 0x1608e806500a2) (w 0x10643ee89a5043d 0x1ec32880088053 0xdf449c40098cba 0x7a40f8804a8057)))) (q (q (q (w 0xdf418080cc805b 0x1142158040805f 0x4408581330402 0x243412087450486) (w 0x10e0ea82748083 0xba022c38d13d5 0x141c207882d06ba 0x4c134404f8abe)) (q (w 0x275412080cb0602 0x8fc54b80b48027 0x292403b80e30092 0x2b414c818f03ce) (w 0x272c17289bb136e 0x55c0b180eb0b9e 0x1164009821100b2 0x2754256893501be))) (q (q (w 0xb3c17480d50196 0x69c1274013823a 0x1ef4047807d0576 0x281c0d181c907be) (w 0x1dc434386b30dce 0xae436280290eee 0x1e0c52b886106c2 0xa04003834d0e9a)) (q (w 0x502003c54900b6 0x6d40fb8abd03e2 0xdf400e802f023e 0xb3c034800704d2) (w 0x31c21f8051006a 0x15417880d308f2 0x43a003c0650012 0x7f200fc11f003e))))))) (q (q (q (q (q (q (w 0x3643438339141e 0x1ddc1b9837502da 0x1aa4140834d00c6 0x19421f826901ca) (w 0x144402884df00aa 0x38c02780b48053 0xa6400e82c3008a 0x1a402d80fd0052)) (q (w 0x34c0038511003e 0x1524009805505e2 0x2401a82e90002 0xcc08e806500a2) (w 0x1e328865d018e 0x37c002830104d1 0xbc402a82cf0002 0xd406080d300ca))) (q (q (w 0x19743288009000e 0x16152800180f6 0x26543c680531421 0x312003c0010522) (w 0x462004c0010222 0x9040aa401389be 0xdbc098401d83e2 0xf8c574401f8376)) (q (w 0x154c0ac81a9075a 0x23413d862f0f2e 0x53a014c0010616 0x2bc57c81e903e2) (w 0x3ec1b0402f8002 0x25ac0908950806b 0x17c1644045800a 0x40f881930472)))) (q (q (q (w 0x4e0028012809f 0xbdc14880b7030d 0x7c40a440598002 0x202fc5590092) (w 0x63443f406181e2 0x64419481a90b2e 0x1564030879700e6 0x22a030c0010bf6)) (q (w 0x154c54581ff0106 0x4f43b38329159e 0x17ec2ac8597121a 0xd9c00040638002) (w 0x156401b804680cb 0x14a023c0010bf6 0x154c38b80b1042a 0x17c2e0809d0f5a))) (q (q (w 0x202fc0010ab2 0xe741224073929e 0x2c0c5407583fa 0x10cc57a400b8002) (w 0x42568057144e 0x168c30e820280f3 0x9ec35f85bf047a 0x42a981a90c5a)) (q (w 0x4bc4d3819480fb 0x72c09980e900da 0x8f2036c05d036a 0x28b402581db0a0e) (w 0x54426c81f104a2 0x12b45138af506ce 0x2ba2040c001007e 0x74413b408393ee))))) (q (q (q (q (w 0x1194311408b8002 0x10bc24c408d8c02 0xca431180530862 0x18ba029c001011a) (w 0x165c02b80530b0e 0x236000803704f6 0x129c0b881570d1d 0xaf43a283e70022)) (q (w 0x165c046862d0aa6 0x54c34740118002 0x23415e808702be 0x12a008c0010022) (w 0x89c347817510c6 0x188c059805d16a6 0x12e0008ac304f6 0x41ac82930145))) (q (q (w 0x21e186800080bb 0x2046c30b0001 0xd64000408f86ca 0x26e002809a812b) (w 0x204ec2930001 0xb3400040a1858e 0x29e00282f48147 0x2056c2910001)) (q (w 0x2bc00040ab8156 0x2c617b8000815f 0x2059c68f0001 0x1e5c00040b791ba) (w 0x32e53780008173 0x2066caf50001 0x2aac00040cf9586 0x36e310800081b3)))) (q (q (q (w 0x206fc7190001 0x1401040e1835e 0x38e11b80008043 0x203fc07f0001) (w 0xdc000405780ae 0x3962a98000806f 0x2062c0c50001 0x62c00040e9828a)) (q (w 0x3be07f800081d7 0x2042c0850001 0x13400040f1826e 0x3d61f18000809b) (w 0x207fc2470001 0x9c00041039222 0x41612e8000804f 0x207bc0f70001))) (q (q (w 0x3740004017802e 0x2fe05f800081bb 0x2038c0710001 0x27c000410b95f2) (w 0x43e0968000813f 0x200dc01b0001 0x1401140018336 0x8e2b0815c800b)) (q (w 0x6ca088c09d0c5d 0x31406580a903ba 0x38401681388153 0x3164c380b2805b) (w 0x9c02680dd0209 0x6d412140cb81b6 0x5fc37d40db8166 0xc9c01082b7140e)))))) (q (q (q (q (q (w 0x4943a0856d0132 0x3c2010c7730c7a 0xae04a802b0f5a 0x44408787ad0045) (w 0xb2011c09d012a 0x4081855b021a 0x19da000c09d0222 0x6a016c19d07ca)) (q (w 0x22c2ad80b7021a 0x2742cb808d0082 0x75c0a0401b812a 0x6c4005404183e2) (w 0x15c0f880f90482 0x7c4f24099815a 0x37c3a6878310da 0x47400380b5001e))) (q (q (w 0x14401980b1015a 0x1b2003c2690132 0x3e4005801f8bfa 0x1a45178019015a) (w 0x31c00389850066 0xfbc03f406d80a2 0x214005827301d6 0x7e05880ad003e)) (q (w 0x1d5444a8aa90191 0x1ddc3bc87711256 0x13a400f80b503b6 0x1b40638007130a) (w 0x25f2003c0510066 0x3cc1a3873f0dce 0x175c1078029009e 0x9a402b81f10326)))) (q (q (q (w 0x2ca00fc08d014a 0x4cc067852902b6 0x141c2ff81d3003a 0x39405c81a900fa) (w 0xbc01e808d003e 0x15cc0108782803b 0x2d400c800f13ca 0xdc40198549003a)) (q (w 0x11e408e8269014a 0x1c028843f03ce 0xfd4430836c803b 0x1dcc3c286ad0fba) (w 0x1b7436f85f50e82 0xdc417783091116 0x14421f80910386 0x2ec36f8a86803f))) (q (q (w 0x20401f80ed0eee 0x2bc0438269095a 0x7c02a802180a2 0xcc00e80d30386) (w 0x29413480c7023a 0x7f200ec0070112 0x14421f83f30b52 0x26a014c0510fba)) (q (w 0x1c8439d8487044a 0x1a444ce87850f12 0xd4410f823306c2 0x76404885d508e2) (w 0x28bc02d80fd09f6 0xdc42a4806901ce 0x14421f898509d2 0x1c0528089003a))))) (q (q (q (q (w 0x31c019811d04d2 0x1854062802a800f 0x7606c809506fa 0x92c00b80db0081) (w 0x7c406880f7013e 0x9c02680570142 0x1c04a809d011a 0x1bc2778004802f)) (q (w 0x2d400c800f03b6 0x1f743ab80330a92 0x1e1421f80510eee 0x8c05a89c51256) (w 0x74052801701a6 0x1c063811d0066 0x1d54103833c800b 0x76c4f2877906de))) (q (q (w 0xcc05a8019001e 0x25402e8051013a 0x1dcc02e81da802f 0x261427480170f06) (w 0x4740638007000a 0x20a002c65d00a2 0x17f420285c3140a 0x9ec03c80f90016)) (q (w 0x15c2eb8049011a 0x3c3f24007815a 0x2e028811d016a 0xb6405380d7020d) (w 0x1b8c1b581c5135a 0xfd42d480fb03fa 0x1b7c3b98ac90fba 0x11d423987850f06)))) (q (q (q (w 0x22408983710f46 0xcc0f38007014a 0x137c08e85110016 0x10fc1348005018e) (w 0x5b4001400780a2 0x1ac018839d0ef6 0x174c2ea88610c96 0xd2001c051087e)) (q (w 0x1dcc39d83f5002a 0x174c00187830f12 0xe028843f0baa 0x2214080802d0691) (w 0x1d0c37b88610c96 0x2b243bb87710f06 0x144426f85491322 0x14421f85f70bea))) (q (q (w 0x4ec0b6893c801f 0x5621f8051073a 0x1dcc39d80391125 0x5432587830f12) (w 0x3c2ea85d30006 0x144426f85f50bee 0x3e21f805104d2 0x5f444889750005)) (q (w 0x6fc2bb819907ca 0x1cec07882330382 0xd443a1892b0df2 0x1e143c18789068e) (w 0x191c0bb85d50ba6 0x137c2a4800f0186 0x14421f82690a22 0xc00480548007)))))))) (q (q (q (q (q (w 0x34c08e80c70066 0x19421980768007 0x7c02a80cd0216 0x34c00180a50112) (w 0x140638033000e 0x4a001c269023a 0x14421f89210e42 0x31c4c2800780d2)) (q (w 0xe0028003023a 0x43c35e803b03d5 0x25404e801300d2 0x32c06980d900aa) (w 0xbbc0e18051087e 0x15405280cb01a6 0x2606380d9003a 0x24243ee85d50089))) (q (q (w 0x26140db871d0ee2 0xc7c04e80950012 0x137c288800b0006 0x1408e8033018e) (w 0x194432e8051087e 0x3bc04780a88007 0x14c02540058006 0x6401780c30bda)) (q (w 0x9ec0458047006e 0x1406380870b2e 0x1974001811d01b2 0x17ec02f400980a2) (w 0x2e00185c90032 0x40c42381bb0efd 0x4fc010803f01da 0xc04380d9095a)))) (q (q (q (w 0x14052811d015e 0x10d407a400f8012 0x76c2e483470bf6 0x1e0c3b98ac90c7e) (w 0x3c26f85110f46 0xc08e800901c6 0x19740638087015e 0x1405280d904d2)) (q (w 0x812002c65100a2 0xf402189f90022 0x23413d80c10116 0x2600280030b2e) (w 0xc05880e900e5 0x267403a400f8012 0x4621f83711186 0x1ea448783a503bd))) (q (q (w 0x1d0c36f86b3146e 0x16a41fa80110f0a 0x4602882ef06e2 0x7841d280bd0511) (w 0x1b7c35987a9121e 0x3f400887770e86 0x18405a810900d2 0x22423c80030016)) (q (w 0x294177826906e2 0x10fc002805501a6 0x1054341400b80a2 0x2f40fe823307ca) (w 0x1f742d483f5037a 0x1b7c3b982d3121e 0x14443d187850f06 0x14421f82ef06e2))))) (q (q (q (q (w 0x3c05280890016 0x9a408e800500aa 0x197400480d3018e 0x14a004c01d000b) (w 0x165c02b827b006e 0xf940bc85ed013a 0x1dc437b80930d66 0x4244c887770c96)) (q (w 0x2b243c1899d0692 0x30c2f885f30a22 0x47400c80a5018e 0x2400080bf016a) (w 0x14421f8003000a 0x34c0ce8a368017 0x24c35983e50016 0x1bdc4ce864b0692))) (q (q (w 0x17c42f987830e86 0x30c56487770ee2 0x42400085111322 0xc05f80b50032) (w 0x2405280c7023a 0x197421f8051000a 0x265c48440018ca2 0x214405a80590b92)) (q (w 0xc06384e901ce 0x19740288001130a 0x1b84053838e800b 0x267436b82d508e2) (w 0x1cec1b8885b0f8a 0x9a404486df112a 0x6c3bb87710ef6 0x18c48480b50212)))) (q (q (q (w 0x47400181e7004a 0x13a43198005014a 0x1440638001130a 0x2ac52680a28013) (w 0x64c4d385d9019e 0x140c685c70b82 0xc2fd808700e2 0x164c07f858c8017)) (q (w 0x214405a85fb0016 0x2614001800900e2 0x35400080e7018e 0x1e52004c051010e) (w 0x81448481090332 0x23413d802500c6 0x31c4c280030b2e 0x2401e800101ce))) (q (q (w 0x6741b5400380a2 0x23b4014846f08e2 0x1cfc38e8771001a 0x2241b8809713ea) (w 0x214405a805d04d2 0x47400180d305de 0x13a43198005014a 0x31c4c2806901ce)) (q (w 0x4004806700aa 0xe32e8051087e 0x26140018007018d 0x1974328811d0002) (w 0xf6 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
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
  intro h32 h44 h50 h52 h56 h58 h59 h61 h64 h96 h100 h105 h107 h114 h122 h123 h125 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4087 u60 60),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1001,(R Z1876 u5 5),Z2838⟩,⟨(R u65 Z399 65),(R u57 Z1223 57),(R (R Z2140 u44 44) u58 58),Z3378⟩,⟨Z612,(R u96 Z1407 96),Z2362,Z3645⟩,⟨(R u1 Z804 1),(R u96 Z1563 96),Z2624,Z3881⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4137 u60 60),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1051 u69 69),(R u6 Z1923 6),(R u128 Z2903 128)⟩,⟨Z450,(R u121 Z1261 121),(R (R u107 (R Z2219 u105 105) 107) u123 123),Z3443⟩,⟨(R u6 Z650 6),Z1434,Z2412,Z3710⟩,⟨Z856,Z1640,(R (R Z2697 u100 100) u114 114),(R Z3934 u60 60)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z4165 u60 60),(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1099 70),(R u7 Z1971 7),(R (R Z3209 u122 122) u125 125)⟩,⟨(R Z496 u43 43),Z1307,(R Z2299 u61 61),Z3515⟩,⟨(R u7 Z688 7),(R Z1478 u125 125),(R (R Z2460 u44 44) u64 64),Z3776⟩,⟨Z905,(R u50 Z1696 50),(R Z2748 u125 125),Z3978⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u71 Z1152 71),Z2022,Z3317⟩,⟨Z555,(R Z1371 u123 123),Z2333,Z3581⟩,⟨(R u71 Z730 71),Z1512,(R u121 Z2532 121),Z3833⟩,⟨Z945,(R Z1768 u43 43),Z2794,(R Z4045 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z4109 u56 56) u100 100),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1025 u5 5),Z1884,Z2845⟩,⟨(R u65 Z411 65),(R u57 Z1231 57),Z2154,Z3385⟩,⟨Z619,Z1411,Z2374,Z3661⟩,⟨(R u65 Z824 65),(R u96 Z1569 96),Z2639,Z3885⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4144 u60 60),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1057,(R u70 Z1938 70),(R u57 Z2928 57)⟩,⟨Z457,Z1272,(R u107 Z2250 107),Z3458⟩,⟨(R u70 Z661 70),(R Z1452 u61 61),(R u107 Z2420 107),Z3733⟩,⟨Z866,(R u1 Z1658 1),Z2712,Z3946⟩⟩,⟨⟨(R u70 Z279 70),Z1105,(R u7 Z1977 7),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u107 Z507 107),(R Z1319 u122 122),Z2304,Z3524⟩,⟨(R u7 Z701 7),Z1486,(R u57 (R u50 Z2490 50) 57),Z3783⟩,⟨Z919,(R u50 Z1705 50),Z2753,Z3999⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1158,(R Z2059 u100 100),Z3321⟩,⟨Z571,Z1375,Z2341,Z3591⟩,⟨Z743,(R u96 Z1520 96),(R u50 Z2560 50),Z3854⟩,⟨(R Z973 u52 52),(R u107 Z1789 107),(R Z2804 u114 114),(R Z4059 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4114,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1034,Z1892,Z2854⟩,⟨Z427,(R u121 Z1246 121),(R (R Z2164 u105 105) u122 122),Z3415⟩,⟨(R Z628 u69 69),Z1416,Z2385,Z3689⟩,⟨(R u65 Z834 65),(R u128 (R u96 Z1617 96) 128),(R Z2645 u123 123),Z3910⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4155 u60 60),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1074 6),(R u70 Z1946 70),(R u128 Z3095 128)⟩,⟨Z466,Z1280,(R u107 Z2259 107),Z3481⟩,⟨(R u70 Z670 70),Z1460,(R u107 Z2425 107),Z3754⟩,⟨Z882,(R u65 Z1673 65),(R Z2725 u61 61),Z3967⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u7 Z1126 7),(R u71 Z1993 71),(R u128 (R u96 Z3299 96) 128)⟩,⟨(R u107 Z519 107),Z1327,(R (R Z2325 u105 105) u125 125),Z3564⟩,⟨(R u71 Z714 71),Z1491,(R u57 Z2499 57),Z3789⟩,⟨Z928,Z1724,Z2762,(R Z4009 u60 60)⟩⟩,⟨⟨(R u1 Z373 1),Z1193,(R u57 Z2074 57),Z3335⟩,⟨Z579,Z1389,Z2346,Z3603⟩,⟨(R u96 Z768 96),Z1547,(R (R u50 Z2566 50) u58 58),Z3873⟩,⟨Z981,(R (R Z1823 u44 44) u52 52),Z2820,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4120 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1041,(R u6 Z1909 6),(R u128 Z2887 128)⟩,⟨Z440,(R u121 Z1255 121),(R (R Z2168 u105 105) u122 122),Z3433⟩,⟨(R u6 Z641 6),(R u96 Z1420 96),Z2398,Z3703⟩,⟨Z845,(R u128 (R u96 Z1628 96) 128),Z2682,Z3930⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4161,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1089 70),Z1952,Z3158⟩,⟨Z473,(R Z1293 u58 58),(R Z2275 u100 100),Z3500⟩,⟨(R u70 Z677 70),Z1468,Z2450,Z3760⟩,⟨(R Z897 u114 114),(R u65 Z1685 65),Z2733,(R Z3972 u56 56)⟩⟩,⟨⟨(R u71 Z311 71),(R u71 Z1142 71),(R u71 Z2002 71),(R u128 (R u96 Z3308 96) 128)⟩,⟨Z539,(R Z1348 u59 59),Z2329,Z3570⟩,⟨(R u71 Z723 71),(R u96 Z1508 96),(R u121 Z2525 121),Z3806⟩,⟨Z935,(R (R Z1745 u100 100) u114 114),Z2783,(R Z4028 u56 56)⟩⟩,⟨⟨(R u1 Z383 1),Z1202,Z2117,Z3372⟩,⟨(R Z601 u5 5),Z1403,Z2357,Z3621⟩,⟨Z792,Z1553,(R (R Z2616 u52 52) u59 59),Z3877⟩,⟨Z996,Z1858,(R Z2829 u56 56),(R Z4074 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4088,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1002,Z1880,Z2839⟩,⟨(R u65 Z402 65),(R u57 Z1225 57),(R (R Z2141 u44 44) u58 58),Z3380⟩,⟨Z613,(R u96 Z1408 96),Z2366,Z3654⟩,⟨(R u1 Z811 1),(R u96 Z1564 96),Z2626,Z3882⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4138,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1053 u69 69),(R u6 Z1924 6),Z2908⟩,⟨Z451,Z1263,(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3445⟩,⟨(R u6 Z651 6),Z1440,(R u107 Z2413 107),Z3712⟩,⟨(R u50 Z858 50),(R u1 Z1647 1),(R (R Z2699 u100 100) u114 114),Z3936⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4166 u60 60),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1100 70),(R u7 Z1973 7),Z3211⟩,⟨Z503,Z1312,(R Z2300 u61 61),Z3517⟩,⟨(R u7 Z694 7),(R Z1479 u125 125),(R (R Z2461 u44 44) u64 64),Z3778⟩,⟨Z907,Z1698,(R Z2750 u125 125),Z3979⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u71 Z1153 71),(R Z2034 u56 56),Z3318⟩,⟨Z556,(R Z1372 u123 123),Z2335,Z3582⟩,⟨(R u71 Z732 71),Z1513,(R Z2537 u114 114),Z3835⟩,⟨Z947,(R u107 Z1783 107),(R Z2800 u114 114),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4110 u60 60) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1027 u5 5),Z1886,Z2847⟩,⟨(R Z417 u105 105),(R u57 Z1232 57),Z2156,Z3386⟩,⟨Z622,(R u96 Z1412 96),Z2379,Z3663⟩,⟨(R u65 Z828 65),Z1571,(R Z2641 u123 123),Z3886⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4145,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1063 6),(R u70 Z1940 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨Z459,Z1274,(R u107 Z2252 107),Z3469⟩,⟨(R u70 Z664 70),(R Z1453 u61 61),(R u107 Z2421 107),Z3735⟩,⟨Z872,(R u1 Z1659 1),Z2713,Z3949⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u7 Z1116 7),(R u7 Z1978 7),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u107 Z510 107),(R Z1320 u122 122),Z2306,Z3546⟩,⟨(R u7 Z703 7),Z1487,(R u57 (R u50 Z2493 50) 57),Z3784⟩,⟨Z924,(R u50 Z1707 50),(R u50 Z2758 50),Z4003⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z1187 u32 32) u56 56),(R Z2062 u100 100),Z3327⟩,⟨Z576,Z1377,Z2342,Z3593⟩,⟨Z746,(R u96 Z1522 96),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3861⟩,⟨(R Z975 u52 52),(R Z1795 u100 100),(R Z2805 u114 114),(R Z4060 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4115,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1035,Z1895,Z2856⟩,⟨Z431,(R u121 Z1249 121),(R Z2165 u105 105),Z3417⟩,⟨(R Z630 u69 69),Z1417,Z2390,Z3690⟩,⟨(R u65 Z835 65),(R u128 (R u96 Z1622 96) 128),(R Z2646 u123 123),(R Z3915 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4158 u56 56),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1076 6),(R u70 Z1949 70),(R u128 Z3096 128)⟩,⟨Z468,Z1283,Z2261,Z3483⟩,⟨(R u70 Z673 70),Z1462,(R u107 Z2427 107),Z3756⟩,⟨(R Z894 u114 114),(R u65 Z1676 65),Z2727,Z3968⟩⟩,⟨⟨(R u71 Z308 71),(R u7 Z1127 7),(R u71 Z1997 71),(R u128 Z3301 128)⟩,⟨Z521,(R Z1344 u59 59),(R Z2326 u125 125),Z3566⟩,⟨(R u71 Z717 71),Z1499,(R u57 Z2502 57),Z3801⟩,⟨Z929,(R (R Z1742 u100 100) u114 114),(R u50 Z2770 50),(R Z4010 u60 60)⟩⟩,⟨⟨(R u1 Z376 1),(R u96 Z1194 96),(R u57 Z2081 57),Z3337⟩,⟨Z580,(R (R Z1400 u32 32) u60 60),Z2348,Z3610⟩,⟨(R u96 Z771 96),Z1549,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3874⟩,⟨Z986,(R (R Z1824 u44 44) u52 52),Z2821,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4121,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1043,(R u6 Z1912 6),(R u128 Z2890 128)⟩,⟨Z442,(R u121 Z1257 121),(R u107 Z2201 107),Z3434⟩,⟨(R u6 Z642 6),Z1421,(R Z2404 u43 43),Z3706⟩,⟨Z847,(R u128 (R u96 Z1629 96) 128),Z2691,(R Z3931 u56 56)⟩⟩,⟨⟨⟨Z161,(R (R Z4162 u56 56) u60 60),Z161,Z161⟩,(R u70 Z1091 70),Z1958,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z474,(R Z1294 u58 58),Z2276,Z3501⟩,⟨(R u70 Z679 70),Z1471,(R (R Z2456 u44 44) u64 64),Z3762⟩,⟨Z898,(R Z1687 u105 105),Z2739,(R Z3973 u60 60)⟩⟩,⟨⟨(R u71 Z312 71),(R u71 Z1146 71),(R u71 Z2003 71),(R u128 (R u96 Z3309 96) 128)⟩,⟨(R Z552 u44 44),Z1351,Z2330,Z3572⟩,⟨(R u71 Z726 71),(R u96 Z1509 96),(R u121 Z2528 121),Z3823⟩,⟨Z937,Z1746,Z2787,(R Z4029 u60 60)⟩⟩,⟨⟨(R u1 Z385 1),(R u96 Z1207 96),Z2124,Z3373⟩,⟨(R Z602 u5 5),Z1404,Z2359,Z3623⟩,⟨(R u1 Z795 1),(R Z1555 u32 32),(R (R Z2618 u52 52) u59 59),Z3878⟩,⟨Z998,Z1869,Z2833,Z4075⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4107 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1003,Z1881,Z2841⟩,⟨(R u65 Z405 65),(R u57 Z1226 57),(R Z2142 u58 58),Z3382⟩,⟨Z616,Z1409,Z2368,Z3656⟩,⟨Z814,(R u96 Z1565 96),Z2630,Z3883⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4142,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1055 u69 69),(R u6 Z1925 6),(R u57 Z2926 57)⟩,⟨Z453,Z1269,(R (R u107 Z2221 107) u123 123),Z3446⟩,⟨(R u6 Z653 6),(R Z1450 u61 61),(R u107 Z2415 107),Z3713⟩,⟨(R u50 Z860 50),(R u1 Z1649 1),Z2700,Z3938⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4167,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1102 70),(R u7 Z1974 7),Z3231⟩,⟨(R u107 Z504 107),(R Z1317 u122 122),(R Z2301 u61 61),Z3519⟩,⟨(R u7 Z697 7),(R Z1480 u125 125),(R u128 Z2477 128),Z3780⟩,⟨Z913,(R u50 Z1699 50),(R Z2751 u125 125),Z3985⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u71 Z1155 71),Z2040,Z3319⟩,⟨Z563,(R Z1373 u123 123),Z2339,Z3585⟩,⟨Z735,(R u96 Z1518 96),(R u50 Z2547 50),Z3837⟩,⟨Z950,Z1784,(R Z2801 u114 114),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4111 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1028 u5 5),Z1889,Z2850⟩,⟨Z421,(R u57 Z1234 57),Z2158,Z3388⟩,⟨Z625,(R u96 Z1413 96),Z2381,Z3668⟩,⟨(R u65 Z830 65),Z1572,(R Z2642 u123 123),Z3906⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4153,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1065 6),(R u70 Z1941 70),(R u121 Z2943 121)⟩,⟨Z460,Z1275,(R u107 Z2253 107),Z3472⟩,⟨(R u70 Z667 70),(R Z1454 u61 61),Z2422,Z3737⟩,⟨Z873,Z1661,(R Z2721 u61 61),Z3950⟩⟩,⟨⟨(R u7 Z295 7),(R u7 Z1122 7),(R u71 Z1988 71),(R u128 (R u96 Z3294 96) 128)⟩,⟨(R u107 Z513 107),(R Z1321 u122 122),Z2317,Z3550⟩,⟨(R u7 Z704 7),Z1488,(R u57 (R u50 Z2496 50) 57),Z3786⟩,⟨Z925,(R u50 Z1710 50),(R u50 Z2760 50),(R Z4007 u56 56)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1190,(R u57 Z2070 57),Z3328⟩,⟨Z577,Z1378,Z2343,Z3596⟩,⟨Z752,(R u96 Z1523 96),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3866⟩,⟨(R Z977 u52 52),Z1800,Z2806,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4118,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1037,(R Z1901 u69 69),Z2857⟩,⟨Z433,(R u121 Z1251 121),(R (R Z2166 u105 105) u122 122),Z3424⟩,⟨Z633,(R u96 Z1418 96),Z2392,Z3697⟩,⟨(R u65 Z837 65),(R u128 (R u96 Z1623 96) 128),Z2678,Z3917⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4159 u60 60),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1077 6),(R u70 Z1950 70),(R u128 Z3097 128)⟩,⟨Z469,(R Z1291 u58 58),Z2262,Z3488⟩,⟨(R u70 Z674 70),Z1465,Z2432,Z3758⟩,⟨(R Z895 u114 114),(R u65 Z1679 65),Z2729,Z3970⟩⟩,⟨⟨(R u71 Z309 71),(R u7 Z1129 7),(R u71 Z1999 71),(R u128 (R u96 Z3303 96) 128)⟩,⟨Z527,(R Z1345 u59 59),(R (R Z2327 u105 105) u125 125),Z3568⟩,⟨(R u71 Z720 71),Z1500,(R u57 Z2503 57),Z3803⟩,⟨Z931,(R (R Z1743 u100 100) u114 114),(R u50 Z2771 50),Z4017⟩⟩,⟨⟨(R u1 Z377 1),Z1196,(R u57 Z2083 57),Z3339⟩,⟨Z584,(R (R Z1401 u32 32) u60 60),Z2351,Z3613⟩,⟨(R u96 Z777 96),Z1550,Z2594,Z3875⟩,⟨Z990,(R (R Z1825 u44 44) u52 52),Z2823,Z4072⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4132,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1045,(R u6 Z1915 6),(R u128 Z2896 128)⟩,⟨Z443,(R u121 Z1258 121),(R u107 Z2214 107),Z3437⟩,⟨(R u6 Z644 6),Z1425,(R u107 Z2409 107),Z3707⟩,⟨(R u50 Z849 50),(R u128 (R u96 Z1633 96) 128),(R (R Z2694 u100 100) u114 114),(R Z3932 u56 56)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4163 u56 56),(R Z189 u100 100),(R Z189 u100 100)⟩,(R u70 Z1093 70),(R u7 Z1967 7),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z477,Z1300,Z2283,Z3510⟩,⟨Z682,(R Z1476 u125 125),(R (R Z2458 u44 44) u64 64),Z3763⟩,⟨Z900,Z1693,Z2745,(R Z3974 u60 60)⟩⟩,⟨⟨(R u71 Z313 71),(R u71 Z1148 71),(R u71 Z2004 71),(R u128 (R u96 Z3310 96) 128)⟩,⟨(R Z553 u44 44),Z1362,Z2331,Z3574⟩,⟨(R u71 Z727 71),(R u96 Z1510 96),(R u121 Z2529 121),Z3824⟩,⟨Z939,Z1749,Z2788,Z4043⟩⟩,⟨⟨(R u1 Z386 1),Z1216,Z2126,Z3375⟩,⟨Z609,Z1405,Z2360,Z3635⟩,⟨(R u1 Z798 1),(R u96 Z1561 96),(R (R Z2619 u52 52) u59 59),Z3879⟩,⟨Z999,(R Z1874 u5 5),Z2835,Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4108 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1004,Z1883,Z2844⟩,⟨(R u65 Z408 65),(R u57 Z1229 57),(R (R Z2143 u44 44) u58 58),Z3384⟩,⟨Z618,Z1410,Z2372,Z3658⟩,⟨(R u65 Z821 65),(R u96 Z1566 96),Z2633,Z3884⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4143 u56 56),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1056 u69 69),(R u70 Z1935 70),(R u57 Z2927 57)⟩,⟨Z454,Z1271,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3456⟩,⟨Z656,(R Z1451 u61 61),(R u107 Z2419 107),Z3715⟩,⟨(R u50 Z863 50),(R u1 Z1653 1),Z2707,Z3943⟩⟩,⟨⟨(R u70 Z278 70),(R u70 Z1103 70),(R u7 Z1976 7),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z506,(R Z1318 u122 122),(R Z2302 u61 61),Z3522⟩,⟨(R u7 Z700 7),Z1481,Z2488,Z3782⟩,⟨Z916,(R u50 Z1701 50),(R Z2752 u125 125),Z3993⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u71 Z1156 71),Z2051,Z3320⟩,⟨Z566,(R Z1374 u123 123),Z2340,Z3589⟩,⟨Z739,(R u96 Z1519 96),(R u50 Z2548 50),Z3840⟩,⟨Z951,(R u107 Z1786 107),(R Z2802 u114 114),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4112 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1032,Z1890,Z2853⟩,⟨Z424,(R u57 Z1235 57),Z2161,Z3390⟩,⟨(R Z627 u69 69),(R u96 Z1414 96),Z2382,Z3670⟩,⟨(R u65 Z832 65),Z1586,(R Z2644 u123 123),Z3909⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4154 u56 56),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1067 6),(R u70 Z1944 70),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨Z463,Z1277,(R u107 Z2255 107),Z3477⟩,⟨(R u70 Z668 70),Z1457,Z2424,Z3746⟩,⟨Z876,(R u65 Z1670 65),(R Z2722 u61 61),Z3957⟩⟩,⟨⟨(R u7 Z296 7),(R u7 Z1124 7),(R u71 Z1991 71),(R u128 (R u96 Z3297 96) 128)⟩,⟨(R u107 Z516 107),Z1322,(R (R Z2323 u105 105) u125 125),Z3563⟩,⟨(R u7 Z706 7),Z1490,(R u57 (R u50 Z2497 50) 57),Z3787⟩,⟨Z926,Z1715,Z2761,(R Z4008 u56 56)⟩⟩,⟨⟨Z368,(R u96 Z1191 96),(R u57 Z2072 57),Z3333⟩,⟨Z578,Z1383,Z2345,Z3602⟩,⟨(R Z760 u32 32),Z1534,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3868⟩,⟨Z978,(R (R Z1820 u44 44) u52 52),Z2817,(R Z4065 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4119 u56 56),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1039,Z1905,Z2886⟩,⟨Z437,(R u121 Z1252 121),(R (R Z2167 u105 105) u122 122),Z3425⟩,⟨(R u6 Z638 6),(R u96 Z1419 96),Z2396,Z3701⟩,⟨Z840,(R u128 (R u96 Z1626 96) 128),Z2680,Z3928⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4160,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1086 70),(R u70 Z1951 70),(R (R Z3102 u122 122) u123 123)⟩,⟨Z472,(R Z1292 u58 58),Z2265,Z3491⟩,⟨(R u70 Z676 70),Z1466,Z2435,Z3759⟩,⟨(R Z896 u114 114),(R u65 Z1682 65),Z2730,(R Z3971 u56 56)⟩⟩,⟨⟨(R u71 Z310 71),(R u7 Z1130 7),(R u71 Z2000 71),(R u128 (R u96 Z3305 96) 128)⟩,⟨Z533,(R Z1346 u59 59),(R (R Z2328 u105 105) u125 125),Z3569⟩,⟨(R u71 Z721 71),(R Z1502 u32 32),(R u57 Z2505 57),Z3805⟩,⟨Z933,(R Z1744 u114 114),Z2782,Z4021⟩⟩,⟨⟨(R u1 Z379 1),(R u96 Z1200 96),(R Z2086 u43 43),Z3341⟩,⟨Z590,(R u96 Z1402 96),Z2356,Z3620⟩,⟨Z787,Z1552,(R (R Z2615 u52 52) u59 59),Z3876⟩,⟨Z993,Z1852,Z2824,(R Z4073 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4136 u56 56),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1048,(R u6 Z1921 6),(R u128 Z2899 128)⟩,⟨Z448,(R u121 Z1260 121),(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3441⟩,⟨(R u6 Z647 6),Z1428,Z2410,Z3708⟩,⟨(R u50 Z854 50),(R u96 Z1634 96),(R (R Z2696 u100 100) u114 114),(R Z3933 u60 60)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4164 u56 56),(R Z190 u100 100),(R Z190 u100 100)⟩,(R u70 Z1095 70),(R u7 Z1968 7),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z480,Z1303,(R Z2297 u61 61),Z3512⟩,⟨Z686,(R Z1477 u125 125),(R Z2459 u64 64),Z3775⟩,⟨Z902,Z1694,(R Z2747 u125 125),Z3976⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u71 Z1150 71),Z2016,(R u128 Z3311 128)⟩,⟨Z554,(R Z1370 u123 123),Z2332,Z3575⟩,⟨(R u71 Z729 71),(R u96 Z1511 96),(R u121 Z2531 121),Z3830⟩,⟨Z942,Z1752,Z2793,(R Z4044 u56 56)⟩⟩,⟨⟨(R u65 Z396 65),(R u57 Z1220 57),(R (R Z2138 u44 44) u58 58),Z3376⟩,⟨Z610,(R u96 Z1406 96),Z2361,Z3644⟩,⟨(R u1 Z800 1),(R u96 Z1562 96),Z2623,Z3880⟩,⟨Z1000,(R Z1875 u5 5),Z2836,(R Z4086 u56 56)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
