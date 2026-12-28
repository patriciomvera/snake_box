import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2108816 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15435874311) (lf 155653) (lf 155653)) (lf 15906218155) (lf 14966989007) (lf 24831082546)) (node (node (lf 46731190542357) (lf 116560715481146) (lf 46731190542357) (lf 46731190542357)) (lf 1396146124410372118) (lf 136903762026649) (lf 3383707)) (node (lf 1946378261) (lf 8523341883) (lf 843875) (lf 3408183)) (node (lf 1368103) (lf 15503843527) (lf 131407411765419) (lf 3539301))) (node (node (node (lf 79791760605864921497911300) (lf 14362001425) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7449600047) (lf 941365585509941392) (lf 140754200363224)) (node (node (lf 47832447049751) (lf 117661971955796) (lf 47832447049751) (lf 47832447049751)) (lf 855784546461073558) (lf 122610379350171) (lf 3326223)) (node (lf 8117414157133615939732) (lf 140200551866527) (lf 1603340847549022244) (lf 3522881)) (node (lf 100067236446375) (lf 128107132035269) (lf 16175177901) (lf 3359091))) (node (node (node (lf 112161730035856) (lf 102264782405656) (lf 112161730035856) (lf 112161730035856)) (lf 97318524526761) (lf 119311307530437) (lf 210015244632126)) (node (node (lf 13745439023113) (lf 136354072559706) (lf 13745439023113) (lf 13745439023113)) (lf 11584825526706189451290) (lf 51133398294557) (lf 3162395)) (node (lf 14966579351) (lf 1663173) (lf 1071984270166999238) (lf 3260753)) (node (lf 128104984289417) (lf 129207314784459) (lf 132507192058063) (lf 3416479))) (node (node (node (lf 1187977) (lf 126455112319016) (lf 1187977) (lf 1187977)) (lf 3959840803) (lf 188022327394326) (lf 141304358969585)) (node (lf 7969822190145161576584) (lf 855786745484361882) (lf 140202699612319) (lf 3162411)) (node (lf 2886000675) (lf 117111747322053) (lf 1117024664621465768) (lf 3440987)) (node (lf 102816082665643) (lf 14832738507) (lf 9372022478413690945710) (lf 14362001413)))) (node (node (node (node (lf 73733) (lf 17046683655) (lf 73733) (lf 73733)) (lf 12684992677) (lf 16040714443) (lf 15168323762)) (node (node (lf 117108525703317) (lf 128655343566906) (lf 117108525703317) (lf 117108525703317)) (lf 101717107957911) (lf 1117012018962530456) (lf 3326217)) (node (lf 4093878293) (lf 8523341871) (lf 6913024035) (lf 3522871)) (node (lf 56628003282983) (lf 1646665) (lf 1062978719843958954) (lf 3457383))) (node (node (node (lf 109962438246537) (lf 15435874321) (lf 109962438246537) (lf 109962438246537)) (lf 16040468655) (lf 14430150867) (lf 1153058409375531192)) (node (node (lf 84023517546408279781031942) (lf 16107864148) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 136901614182553) (lf 122610245001371) (lf 3195157)) (node (lf 4228128799) (lf 1144019321196298414) (lf 61029808136231) (lf 3162439)) (node (lf 26940786663461) (lf 7969930299079227113608) (lf 61030076833871) (lf 3506547))) (node (node (node (lf 1302673) (lf 119856968712216) (lf 1302673) (lf 1302673)) (lf 797232803100295312) (lf 121510599237781) (lf 210015244632126)) (node (node (lf 1261025489527668744) (lf 136354877866086) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 105016045559963) (lf 121510733455565) (lf 3408159)) (node (lf 2214846489) (lf 1728711) (lf 1071983720075411622) (lf 3424597)) (node (lf 8560118005452542083208) (lf 15772377291) (lf 140203773485287) (lf 3441023))) (node (node (node (lf 1543675923) (lf 139649252048936) (lf 1543675923) (lf 1543675923)) (lf 4094058517) (lf 999917878962176198) (lf 3187075)) (node (lf 50031738740763) (lf 4094124061) (lf 1004422578034032798) (lf 3309867)) (node (lf 6644129827) (lf 56630151028807) (lf 1925227) (lf 3277149)) (node (lf 102266259734699) (lf 15906513101) (lf 141303419363561) (lf 1966085)))) (node (node (node (node (lf 73735) (lf 11275477032) (lf 73735) (lf 73735)) (lf 1433647) (lf 8781650092566125297862) (lf 3080313)) (node (node (lf 1237015) (lf 116561655005256) (lf 1237015) (lf 1237015)) (lf 105015642841255) (lf 51133398212635) (lf 3260685)) (node (lf 12684861595) (lf 69823216705591) (lf 1925347) (lf 3522875)) (node (lf 88858040197222780681601030) (lf 44535120437257) (lf 7315742765) (lf 3457387))) (node (node (node (lf 630829) (lf 1966097) (lf 630829) (lf 630829)) (lf 12819226791) (lf 1761491) (lf 15906611389)) (node (node (lf 118209782210711) (lf 126458199326806) (lf 118209782210711) (lf 118209782210711)) (lf 136351858360472) (lf 999920078253801626) (lf 3227927)) (node (lf 10551816850933027127318) (lf 4228358193) (lf 1612345298024710182) (lf 3375433)) (node (lf 1333091880732508196) (lf 8560262142083443753096) (lf 69826438291535) (lf 3408249))) (node (node (node (lf 1695903) (lf 136349643374616) (lf 1695903) (lf 1695903)) (lf 1466419) (lf 990910679573217428) (lf 140203773386943)) (node (node (lf 119307280507017) (lf 139653681234026) (lf 119307280507017) (lf 119307280507017)) (lf 105015911276715) (lf 14832853149) (lf 3227943)) (node (lf 2214830105) (lf 1017928978064261316) (lf 136904835915977) (lf 3359063)) (node (lf 25841543503907) (lf 5167996997) (lf 140203773485231) (lf 57349))) (node (node (node (lf 3422740499) (lf 117659958689846) (lf 3422740499) (lf 3422740499)) (lf 169328146415636) (lf 119311441764553) (lf 3260675)) (node (lf 10404369013426501156891) (lf 499741) (lf 6241787937) (lf 3309873)) (node (lf 2751766563) (lf 12027736546106405347334) (lf 13355938164705535475754) (lf 3440993)) (node (lf 3288703013) (lf 8707854109071898132676) (lf 141303419314353) (lf 10200743943)))) (node (node (node (node (lf 1122313) (lf 13422362641) (lf 1122313) (lf 1122313)) (lf 7449485359) (lf 5436448841) (lf 141303956185305)) (node (node (lf 47830836387863) (lf 128656283091016) (lf 47830836387863) (lf 47830836387863)) (lf 855785096552530086) (lf 1558296054712582170) (lf 3211535)) (node (lf 14832378013) (lf 105015911309487) (lf 7315431461) (lf 3408193)) (node (lf 100617059377319) (lf 1477224663142137864) (lf 132507057873069) (lf 3285391))) (node (node (node (lf 1679505) (lf 17046683665) (lf 1679505) (lf 1679505)) (lf 1450033) (lf 186923151433796) (lf 140753327849660)) (node (node (lf 963870386419859607) (lf 139652339056726) (lf 963870386419859607) (lf 963870386419859607)) (lf 94902964506261946789871642) (lf 6241869909) (lf 3408153)) (node (lf 10671579287) (lf 175926021685280) (lf 131407277777063) (lf 3244363)) (node (lf 128104447402149) (lf 1486237360290627659) (lf 140203907735787) (lf 3506553))) (node (node (node (lf 139273) (lf 109962437656616) (lf 139273) (lf 139273)) (lf 417811) (lf 1761367) (lf 1153061708313116862)) (node (lf 6789122479188201341064) (lf 855787295844221098) (lf 122610245099727) (lf 3424553)) (node (lf 88521290481808) (lf 5704884293) (lf 136905372803241) (lf 3490135)) (node (lf 58827831861283) (lf 7315529805) (lf 9372026984762366017710) (lf 12214255621))) (node (node (node (lf 1677893651) (lf 16107618358) (lf 1677893651) (lf 1677893651)) (lf 30239992635415) (lf 119311441666201) (lf 3449251)) (node (lf 102265185861787) (lf 1564735) (lf 193520221159456) (lf 3473717)) (node (lf 335909) (lf 118211393167559) (lf 131407546245291) (lf 3391845)) (node (lf 7315365933) (lf 7449747535) (lf 9445818464107209818288) (lf 13422362631))))) (node (node (node (node (node (lf 286725) (lf 15704342535) (lf 286725) (lf 286725)) (lf 11879686309) (lf 16040730831) (lf 1859795)) (node (node (lf 5704458261) (lf 117660227125306) (lf 5704458261) (lf 5704458261)) (lf 1396149973036613654) (lf 136903761928345) (lf 3178761)) (node (lf 6241361947) (lf 4228309039) (lf 876643) (lf 3424567)) (node (lf 30239321546787) (lf 15503909063) (lf 1071986469458690250) (lf 3359079))) (node (node (node (lf 110512261243017) (lf 14362484822) (lf 110512261243017) (lf 110512261243017)) (lf 11879702699) (lf 1080978823360118928) (lf 140754200363192)) (node (node (lf 84022336846697872777953286) (lf 119860995244116) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 101717107875993) (lf 121510733439179) (lf 3490067)) (node (lf 1302559) (lf 140200551833775) (lf 195720318058532) (lf 3547567)) (node (lf 126455515512999) (lf 128107668906181) (lf 1080994218401956012) (lf 3391859))) (node (node (node (lf 385055) (lf 109961363914776) (lf 385055) (lf 385055)) (lf 132503030849709) (lf 121510330785941) (lf 25636626494)) (node (node (lf 1261025489527685140) (lf 139652607492186) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 11584834533905444192282) (lf 6241820749) (lf 3195163)) (node (lf 14966841503) (lf 1728709) (lf 1071984270166999206) (lf 3342673)) (node (lf 6789194545579406164104) (lf 14698537163) (lf 132507192058031) (lf 3359103))) (node (node (node (lf 1319057) (lf 128654135607336) (lf 1319057) (lf 1319057)) (lf 12550856883) (lf 122610110881991) (lf 17249018097)) (node (lf 7969822190145161560200) (lf 1548349) (lf 140202699579599) (lf 3195179)) (node (lf 3422871587) (lf 116561924391109) (lf 1080992019110232232) (lf 3490139)) (node (lf 129204361732267) (lf 15906480331) (lf 132507192107241) (lf 14630469637)))) (node (node (node (node (lf 172037) (lf 10200743953) (lf 172037) (lf 172037)) (lf 15906218149) (lf 14966972615) (lf 2039929)) (node (node (lf 10470228117) (lf 16107651130) (lf 10470228117) (lf 10470228117)) (lf 105015777091751) (lf 1117012018962432152) (lf 3178765)) (node (lf 6241361941) (lf 8523341855) (lf 7181459491) (lf 3359035)) (node (lf 56628540153895) (lf 44535120453701) (lf 1071985919098699946) (lf 3359083))) (node (node (node (lf 237573) (lf 15436226662) (lf 237573) (lf 237573)) (lf 11745452199) (lf 14698586323) (lf 17248919773)) (node (node (lf 100615985504407) (lf 136353669906516) (lf 100615985504407) (lf 100615985504407)) (lf 101717040758936) (lf 120410684874907) (lf 3227925)) (node (lf 2080595991) (lf 1144019321196298398) (lf 1612349146651181126) (lf 3211591)) (node (lf 22542605918217) (lf 8560226109437932765320) (lf 61030076833839) (lf 3539315))) (node (node (node (lf 1433745) (lf 126454038577176) (lf 1433745) (lf 1433745)) (lf 1080961229026328720) (lf 119311307415701) (lf 141304358887647)) (node (node (lf 101715094462613) (lf 139653412798566) (lf 101715094462613) (lf 101715094462613)) (lf 103916399648939) (lf 14832853205) (lf 3359011)) (node (lf 2214846489) (lf 1859783) (lf 136905372803303) (lf 3473749)) (node (lf 8560118009301034123400) (lf 1053962173398221003) (lf 131407411994831) (lf 3473791))) (node (node (node (lf 1812111379) (lf 102266795671606) (lf 1812111379) (lf 1812111379)) (lf 3422855189) (lf 999917878962176150) (lf 3195139)) (node (lf 50031738707987) (lf 4094124077) (lf 1144036915530088606) (lf 3178801)) (node (lf 87650737709102135901454371) (lf 56630687899719) (lf 61030211084363) (lf 3318163)) (node (lf 128654538801323) (lf 14832738501) (lf 141303419347177) (lf 16643981317)))) (node (node (node (node (lf 188423) (lf 12215001142) (lf 188423) (lf 188423)) (lf 3288719403) (lf 1712209) (lf 3080313)) (node (node (lf 30238247673875) (lf 117661166649416) (lf 30238247673875) (lf 30238247673875)) (lf 105015642841239) (lf 190221686366282) (lf 3293453)) (node (lf 14832345243) (lf 69823216705583) (lf 7315677253) (lf 3309887)) (node (lf 88859811084653856798556166) (lf 1477224663142154308) (lf 1639370194860736556) (lf 3178861))) (node (node (node (lf 9887797121271134814212) (lf 1966225) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 16040452263) (lf 1794259) (lf 17181802716)) (node (node (lf 100066162573463) (lf 128657222615126) (lf 100066162573463) (lf 100066162573463)) (lf 1531963) (lf 990912328639266970) (lf 3277079)) (node (lf 10805829787) (lf 4228358177) (lf 1612349146650951718) (lf 3424585)) (node (lf 1333088032240467976) (lf 1663051) (lf 69826438291503) (lf 3424633))) (node (node (node (lf 1695919) (lf 139648178307096) (lf 1695919) (lf 1695919)) (lf 450611) (lf 972894631594852500) (lf 140754603065566)) (node (node (lf 119309428007063) (lf 16644964472) (lf 119309428007063) (lf 119309428007063)) (lf 105015911276699) (lf 14832804045) (lf 3309863)) (node (lf 270365) (lf 1613893) (lf 136904835915945) (lf 3408215)) (node (lf 58827026571307) (lf 7315497035) (lf 140203773452495) (lf 1187845))) (node (node (node (lf 3422773267) (lf 119858981978166) (lf 3422773267) (lf 3422773267)) (lf 169328817504276) (lf 136903762043093) (lf 3326211)) (node (lf 102815008792731) (lf 12685107373) (lf 23623073872) (lf 3375413)) (node (lf 303139) (lf 13893181639) (lf 13355938164155175485482) (lf 3490145)) (node (lf 7315267629) (lf 1695823) (lf 9445818464107210014928) (lf 11274616839)))) (node (node (node (node (lf 40134926082057) (lf 13422960712) (lf 40134926082057) (lf 40134926082057)) (lf 3154468903) (lf 12396576851988690042896) (lf 141303956185273)) (node (node (lf 47832447000599) (lf 16107765832) (lf 47832447000599) (lf 47832447000599)) (lf 855785096552530070) (lf 190221619118106) (lf 3244303)) (node (lf 12684861589) (lf 105015911309471) (lf 195720318304324) (lf 3440961)) (node (lf 127005338443943) (lf 119311039013063) (lf 15906726093) (lf 3309935))) (node (node (node (lf 1417373) (lf 17046839422) (lf 1417373) (lf 1417373)) (lf 3288719401) (lf 186923151433748) (lf 15839494332)) (node (node (lf 117659959279767) (lf 126458467762266) (lf 117659959279767) (lf 117659959279767)) (lf 11584834534455804051498) (lf 6241869901) (lf 3424537)) (node (lf 12819095707) (lf 175926021586976) (lf 128108608413863) (lf 3260747)) (node (lf 128105521160359) (lf 1486246156383649867) (lf 132507192090831) (lf 3539321))) (node (node (node (lf 270353) (lf 116559507521576) (lf 270353) (lf 270353)) (lf 3959873587) (lf 22951944262) (lf 140203706269886)) (node (lf 7969714099905612644488) (lf 855787295844221082) (lf 140202699612375) (lf 3457321)) (node (lf 2617548835) (lf 11953868503918762827780) (lf 132506789159081) (lf 3539287)) (node (lf 10994520702001000833058) (lf 6241755205) (lf 8855513644349823500462) (lf 12482723845))) (node (node (node (lf 46730922074131) (lf 136351656640566) (lf 46730922074131) (lf 46730922074131)) (lf 34638307581975) (lf 136903762043033) (lf 3482023)) (node (lf 119857371906203) (lf 4228341815) (lf 23622975520) (lf 3506485)) (node (lf 368677) (lf 127007486189767) (lf 130307900137643) (lf 3424613)) (node (lf 11879686315) (lf 5302214727) (lf 9445818464106941382832) (lf 14227767303))))) (node (node (node (node (node (lf 286739) (lf 1966087) (lf 286739) (lf 286739)) (lf 12685025453) (lf 13893198023) (lf 1859763)) (node (node (lf 5704491029) (lf 119859250413626) (lf 5704491029) (lf 5704491029)) (lf 105015777091763) (lf 1117012018962530504) (lf 3211529)) (node (lf 2214830101) (lf 4228309023) (lf 811043) (lf 3473719)) (node (lf 56627600613411) (lf 127008023109831) (lf 1071986469458690218) (lf 3408231))) (node (node (node (lf 92369178460297) (lf 14630469649) (lf 92369178460297) (lf 92369178460297)) (lf 11879702695) (lf 1080978823360086160) (lf 140754200232120)) (node (node (lf 84023517438318590189256710) (lf 126458065109076) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 136901614297257) (lf 121510733439131) (lf 3522835)) (node (lf 2214846491) (lf 140200551833759) (lf 1892455) (lf 3178821)) (node (lf 126456052433063) (lf 119311039013001) (lf 1957999) (lf 3424627))) (node (node (node (lf 647215) (lf 116558433779736) (lf 647215) (lf 647215)) (lf 132503030849705) (lf 117112149942421) (lf 210015244632126)) (node (node (lf 1261021641035644936) (lf 128658296356966) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 105016045559987) (lf 6241820701) (lf 3244315)) (node (lf 8191210140627843104918) (lf 1859781) (lf 1044962122311188646) (lf 3375445)) (node (lf 8560118009301034123428) (lf 15772278987) (lf 140203907735759) (lf 3383707))) (node (node (node (lf 1450129) (lf 16107503656) (lf 1450129) (lf 1450129)) (lf 12483739827) (lf 122610110881943) (lf 141304291852528)) (node (lf 1269787) (lf 499771) (lf 140202699579551) (lf 3244331)) (node (lf 6644097059) (lf 1630279) (lf 1117020816129196200) (lf 3539291)) (node (lf 129205167038635) (lf 14027432133) (lf 132507192107217) (lf 15435874309)))) (node (node (node (node (lf 303109) (lf 10201735192) (lf 303109) (lf 303109)) (lf 15906349229) (lf 16040714439) (lf 3080313)) (node (node (lf 14228357269) (lf 136351925076026) (lf 14228357269) (lf 14228357269)) (lf 105015777091735) (lf 1117012018828214424) (lf 3195149)) (node (lf 6241624093) (lf 34638576148527) (lf 15772475619) (lf 3391803)) (node (lf 56628540137507) (lf 40136939708425) (lf 1941613) (lf 3391851))) (node (node (node (lf 368669) (lf 15704342545) (lf 368669) (lf 368669)) (lf 12819226795) (lf 1745107) (lf 17248919741)) (node (node (lf 118208171548823) (lf 139652204838996) (lf 118208171548823) (lf 118208171548823)) (lf 136351858475176) (lf 999920078253867210) (lf 3277077)) (node (lf 4228112411) (lf 1144019321196232862) (lf 1612349146651181094) (lf 3227975)) (node (lf 26940786663433) (lf 8560262138234951729288) (lf 69826438324303) (lf 3252619))) (node (node (node (lf 1695889) (lf 128653061865496) (lf 1695889) (lf 1695889)) (lf 1080961229026295952) (lf 121510330671253) (lf 141304358887615)) (node (node (lf 119307280507029) (lf 16108044394) (lf 119307280507029) (lf 119307280507029)) (lf 103916399648923) (lf 121510733455517) (lf 3391779)) (node (lf 270367) (lf 1728715) (lf 132506789404873) (lf 3490133)) (node (lf 8560118009301034107016) (lf 1679437) (lf 131407411994799) (lf 3506559))) (node (node (node (lf 3422724115) (lf 109963377180726) (lf 3422724115) (lf 3422724115)) (lf 169328817618980) (lf 972895731106496662) (lf 3219847)) (node (lf 10404224882845128286226) (lf 4094124061) (lf 1144036915530023070) (lf 3244337)) (node (lf 1351717) (lf 56630687948871) (lf 59930564976683) (lf 3375457)) (node (lf 1417261) (lf 15906480325) (lf 132507057856721) (lf 17046683653)))) (node (node (node (node (lf 319495) (lf 12482723857) (lf 319495) (lf 319495)) (lf 3288719399) (lf 5436465229) (lf 3080313)) (node (node (lf 47830433718291) (lf 119860189937736) (lf 47830433718291) (lf 47830433718291)) (lf 100617327796375) (lf 1558296054712582170) (lf 3326221)) (node (lf 10805813397) (lf 69823216705567) (lf 7315677221) (lf 3350935)) (node (lf 88859811120685952419553286) (lf 1477220814650114056) (lf 16175177963) (lf 3309933))) (node (node (node (lf 1286289) (lf 16643981329) (lf 1286289) (lf 1286289)) (lf 16040583343) (lf 1744981) (lf 17181802684)) (node (node (lf 117658348617879) (lf 16107880534) (lf 117658348617879) (lf 117658348617879)) (lf 34638710399003) (lf 999919527894007962) (lf 3326231)) (node (lf 12819112095) (lf 4228259873) (lf 131407277777123) (lf 3457353)) (node (lf 1333091880732508168) (lf 58829979623499) (lf 13503516619794991923246) (lf 3449251))) (node (node (node (lf 113261375897744) (lf 100066832859176) (lf 113261375897744) (lf 113261375897744)) (lf 483379) (lf 990909030104334484) (lf 140754603065534)) (node (node (lf 119307280490633) (lf 17047617662) (lf 119307280490633) (lf 119307280490633)) (lf 105015911211163) (lf 14832803997) (lf 3375401)) (node (lf 270361) (lf 5167980613) (lf 128108608430249) (lf 3424599)) (node (lf 58827831877675) (lf 5436448837) (lf 140203773452463) (lf 10200743941))) (node (node (node (lf 10109040946669330530323) (lf 126456051843126) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 1499191) (lf 119311441764505) (lf 3350935)) (node (lf 120409073885339) (lf 12685107357) (lf 193520221159456) (lf 3391797)) (node (lf 3020234789) (lf 14430052551) (lf 131407546245347) (lf 3514795)) (node (lf 4094009381) (lf 5436465227) (lf 9445818464107210014896) (lf 12214255623)))) (node (node (node (node (lf 79790579942186610048679940) (lf 14227767313) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4228243495) (lf 132505178595529) (lf 141303956054201)) (node (node (lf 47830836371475) (lf 136352864600136) (lf 47830836371475) (lf 47830836371475)) (lf 828762948696850582) (lf 122610379350227) (lf 3260687)) (node (lf 14832345237) (lf 140200551866551) (lf 195720318304292) (lf 3473729)) (node (lf 127005875314855) (lf 128107668906183) (lf 15906726061) (lf 3342703))) (node (node (node (lf 1679517) (lf 92369177608216) (lf 1679517) (lf 1679517)) (lf 3288703017) (lf 186922681532436) (lf 2089087)) (node (node (lf 1253401) (lf 128657491050586) (lf 1253401) (lf 1253401)) (lf 11584834534455804051482) (lf 6241869853) (lf 3490073)) (node (lf 14966579355) (lf 175925887369248) (lf 127008828350631) (lf 3178833)) (node (lf 128104447402121) (lf 14698520779) (lf 132507192090799) (lf 3187075))) (node (node (node (lf 401425) (lf 117659019165736) (lf 401425) (lf 401425)) (lf 3691405347) (lf 22951944214) (lf 17249067257)) (node (lf 7969822190145161576596) (lf 855787295844155546) (lf 122610245099679) (lf 3506473)) (node (lf 2885984291) (lf 14295834821) (lf 136904835670185) (lf 3359067)) (node (lf 10994736874783114616866) (lf 7315497029) (lf 9372026984762365821102) (lf 13422362629))) (node (node (node (lf 5704425491) (lf 139650191573046) (lf 5704425491) (lf 5704425491)) (lf 1396149973036711974) (lf 136903762026697) (lf 3514795)) (node (lf 1286173) (lf 4228341807) (lf 193520221159456) (lf 3522869)) (node (lf 1376421) (lf 127008023060679) (lf 131407411962059) (lf 3457381)) (node (lf 11611234469) (lf 7449731147) (lf 9445818463007429755056) (lf 14362001415))))) (node (node (node (node (node (lf 1161947396767268868) (lf 16643981319) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 15906250925) (lf 14966972619) (lf 1728691)) (node (node (lf 83418980732527781374738436) (lf 126456320278586) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 101717107957927) (lf 977398781112287384) (lf 3227913)) (node (lf 6241394717) (lf 8523341879) (lf 7181492323) (lf 3506487)) (node (lf 30239724216359) (lf 1035945575865450695) (lf 1071986469458493610) (lf 3424615))) (node (node (node (lf 109961364504713) (lf 14630920282) (lf 109961364504713) (lf 109961364504713)) (lf 12819243183) (lf 1080978823225868432) (lf 136904768684216)) (node (node (lf 84023517546408279848181766) (lf 128657088397396) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 136901614297241) (lf 121510733373595) (lf 3178773)) (node (lf 2214846487) (lf 860289795624386718) (lf 61029808365639) (lf 3342661)) (node (lf 1384489) (lf 8560262142083443769540) (lf 69826438324327) (lf 3473779))) (node (node (node (lf 9961593105864873607174) (lf 117657945423896) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132503030833321) (lf 121510599237829) (lf 210015244632126)) (node (node (lf 1261025489527685128) (lf 16108011622) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 105016045559979) (lf 12839352759550854397980) (lf 3277083)) (node (lf 1318945) (lf 1663175) (lf 1071984270166769830) (lf 3391829)) (node (lf 8560081976655523119240) (lf 129207314800843) (lf 140203907735727) (lf 3408255))) (node (node (node (lf 1712273) (lf 136350717116456) (lf 1712273) (lf 1712273)) (lf 4094058533) (lf 122609976533143) (lf 3162371)) (node (lf 50031738724379) (lf 4094124077) (lf 1144036915530088654) (lf 3260715)) (node (lf 3422904355) (lf 47834058006599) (lf 1117024664621220008) (lf 3178845)) (node (lf 129205167055019) (lf 14832771277) (lf 132507192107185) (lf 15704342533)))) (node (node (node (node (lf 565253) (lf 11274616849) (lf 565253) (lf 565253)) (lf 8707709976289488486564) (lf 16040845519) (lf 3080313)) (node (node (lf 116558702772373) (lf 139650460008506) (lf 116558702772373) (lf 116558702772373)) (lf 101717107859607) (lf 1794139) (lf 3244301)) (node (lf 10537361557) (lf 34638576148511) (lf 1892579) (lf 3440955)) (node (lf 56628540203047) (lf 44535120453641) (lf 7315742797) (lf 3441003))) (node (node (node (lf 630813) (lf 15704662122) (lf 630813) (lf 630813)) (lf 16040452267) (lf 14698602707) (lf 17248788669)) (node (node (lf 118209782161559) (lf 119861129461846) (lf 118209782161559) (lf 118209782161559)) (lf 136351858475160) (lf 999920078253867162) (lf 3211543)) (node (lf 4228112407) (lf 1144019320927797406) (lf 13208364209366475784230) (lf 3342663)) (node (lf 26940786647049) (lf 8560262142083443769480) (lf 69826438324271) (lf 3375481))) (node (node (node (lf 1433759) (lf 16107372568) (lf 1433759) (lf 1433759)) (lf 1080961228892078224) (lf 990910679573217476) (lf 141304358756543)) (node (node (lf 101715094462601) (lf 136355146301546) (lf 101715094462601) (lf 101715094462601)) (lf 103916399583387) (lf 14832853197) (lf 3211559)) (node (lf 2214830105) (lf 1859787) (lf 132506789404841) (lf 3539285)) (node (lf 1400875) (lf 5436448843) (lf 140203773485263) (lf 3539327))) (node (node (node (lf 1812127763) (lf 116560447045686) (lf 1812127763) (lf 1812127763)) (lf 169328817618964) (lf 999917328870719638) (lf 3227907)) (node (lf 10404368998033204142098) (lf 499757) (lf 1144036915261587614) (lf 3260721)) (node (lf 2751766563) (lf 12027664488512367419398) (lf 13355938164705535475786) (lf 3408225)) (node (lf 3288703019) (lf 15906611405) (lf 141303419314385) (lf 1187847)))) (node (node (node (node (lf 581639) (lf 12483436602) (lf 581639) (lf 581639)) (lf 4228259887) (lf 5436465225) (lf 3080313)) (node (node (lf 30238650343447) (lf 126457259802696) (lf 30238650343447) (lf 30238650343447)) (lf 105015642742935) (lf 190221686366234) (lf 3162383)) (node (lf 12684894365) (lf 96114251522628260181950494) (lf 6644342821) (lf 3375425)) (node (lf 88859811120685952352403462) (lf 1477224663142154248) (lf 132507057873101) (lf 3342701))) (node (node (node (lf 1417361) (lf 16644186232) (lf 1417361) (lf 1417361)) (lf 8781505959783715651750) (lf 51132995510293) (lf 17181671612)) (node (node (lf 117659959230615) (lf 136353804124246) (lf 117659959230615) (lf 117659959230615)) (lf 33539064422427) (lf 1810525) (lf 3375385)) (node (lf 14966595743) (lf 175926021685296) (lf 131407277777095) (lf 3162443)) (node (lf 1333091880732491784) (lf 58829979639883) (lf 132507192090855) (lf 3473785))) (node (node (node (lf 1187857) (lf 102265856147496) (lf 1187857) (lf 1187857)) (lf 417827) (lf 990910679573102740) (lf 140754602934462)) (node (node (lf 119309428007061) (lf 139654620758136) (lf 119309428007061) (lf 119309428007061)) (lf 102816351084699) (lf 995415378645057692) (lf 3408169)) (node (lf 88521290514576) (lf 5704851525) (lf 136905372803273) (lf 3473751)) (node (lf 58827831894059) (lf 6241787981) (lf 9372026984762366017742) (lf 11274616837))) (node (node (node (lf 1220629) (lf 128655075131446) (lf 1220629) (lf 1220629)) (lf 34638307680279) (lf 136903762043081) (lf 3416479)) (node (lf 120409073901723) (lf 103916332482716) (lf 23623073824) (lf 3424565)) (node (lf 3020234789) (lf 15503794375) (lf 131407546245323) (lf 3375461)) (node (lf 7315234853) (lf 5436465223) (lf 8892402629997261095088) (lf 12482723847)))) (node (node (node (node (lf 79791760533807327459983364) (lf 14228267092) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7449468967) (lf 132505178579145) (lf 136904835801273)) (node (node (lf 47832446984211) (lf 139651399532616) (lf 47832446984211) (lf 47832446984211)) (lf 855785096552431766) (lf 122610379350219) (lf 3293455)) (node (lf 14832607389) (lf 140200551866543) (lf 195719646969892) (lf 3506497)) (node (lf 127005875364007) (lf 128106595147913) (lf 16175177933) (lf 3482023))) (node (node (node (lf 1679533) (lf 100065759117336) (lf 1679533) (lf 1679533)) (lf 11215841098488869093392) (lf 1531274456545656852) (lf 25636626542)) (node (node (lf 18143619768341) (lf 16107913306) (lf 18143619768341) (lf 18143619768341)) (lf 11584834534455803985946) (lf 51133398294605) (lf 3522841)) (node (lf 12819095703) (lf 1630405) (lf 131407143297191) (lf 3211601)) (node (lf 128104447385737) (lf 15772262603) (lf 140203907735783) (lf 3219847))) (node (node (node (lf 663569) (lf 119858042454056) (lf 663569) (lf 663569)) (lf 3691405331) (lf 188022327394326) (lf 17249067249)) (node (lf 7969822186296669536392) (lf 846779546229620890) (lf 140202699612367) (lf 3522857)) (node (lf 3422855203) (lf 14295867589) (lf 1117024664621465800) (lf 3391835)) (node (lf 10994736881380318609451) (lf 7315628109) (lf 9372026984762097385646) (lf 14227767301))) (node (node (node (lf 1946361877) (lf 109963645616186) (lf 1946361877) (lf 1946361877)) (lf 1396149973036711958) (lf 119311307448473) (lf 3547567)) (node (lf 2214830107) (lf 4228341791) (lf 1859683) (lf 3359031)) (node (lf 1409189) (lf 14430101703) (lf 131407411962027) (lf 3506533)) (node (lf 12684992683) (lf 7449731143) (lf 811059) (lf 14630469639))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11b246cc19d0a89 0xd042c148db815e 0x1f143d748dd868a 0x237e300860f0f42) (w 0x1a62470c699008d 0x1c023866b0f7e 0x23960c6818f11c7 0xdcc473c3c306a1)) (q (w 0x23ae1be846891d3 0x12b246cc60511b1 0x102476c3c709be 0x1cf2477c59d0b36) (w 0x1ebc30648f18f7a 0x1d4447ac68111e7 0x1a5a47cc45b11ef 0x1f1437f48f191e2))) (q (q (w 0x9f447ec7af11f7 0x1ef434548ff8c26 0x1c480c0330cce 0x1622482c0851207) (w 0x1a483c5110792 0x19b434649098cce 0x243634c890b8066 0x23ba487c65d0cad)) (q (w 0x133c020491185ea 0x1c0bd89009227 0x245634087449203 0x9ba48bc50d0c11) (w 0x15248cc6770dea 0x1d4248dc4e109be 0x62c13e491d922a 0x248604d827e923f)))) (q (q (q (w 0x146c491c67b0ef9 0x249e03b8270924b 0x24a619084e50cb5 0x1c14495c79f0f11) (w 0x28404f88e4925b 0x24c63e087b0925f 0x197c32949338ef2 0xd4249bc5c5126b)) (q (w 0x24e621c836506a6 0x24ee190831f00a9 0x18ca49ec1e105b9 0x1984329493f87c6) (w 0x250e11a80549283 0x250a3c5c7c50f15 0x84c0ed4943881a 0xce405f827e928b))) (q (q (w 0x1bcc38b870304de 0x1f0c3e486810cf2 0x11cc235494784a6 0x19ac00349498852) (w 0xf8449f494b8cda 0x2536280851c927f 0x1e0a4a7c3570a3d 0x14c437989518f8a)) (q (w 0x254e129818b04e2 0x1b1c373c7990dcd 0x255e30b87ea92ab 0x184c498c9310de9) (w 0x256e2df85fa92b3 0x2576214847108d9 0x1cb24afc36d08b5 0x1ed43e4472d8f5a))))) (q (q (q (q (w 0x19244b1c75512c3 0xdf44ae496588b6 0x34005827092bb 0x18024b4c25512cf) (w 0x1a04385496b84a2 0x1b463d686d08e17 0x1de44b6c5010a3d 0x136c237496f8cee)) (q (w 0x25ce499861292e3 0x25d629589510f5d 0x1ebc4bbc7c50f85 0x25ee30b864112f3) (w 0x1d1a4bec9230df1 0x1dd437d497f8f82 0x9c44c1c74d1303 0x1df43cf874a930b))) (q (q (w 0x1d324c4c43d130f 0x1bd4138498b8cfa 0x263630987b10f82 0x18424c7c6430fd9) (w 0x1ec4308499192f2 0x1d1c4cac6771327 0x266633f86fc932f 0x11ba4cdc95904d9)) (q (w 0x19dc3c2499d89ba 0x268647d86f2933f 0x10f24d1c42908d9 0x18924d2c00f0016) (w 0x11cc31349a788e6 0x26ae4bb86f29353 0x18fa4d6c5bf0ca9 0x12d24d7c6810f86)))) (q (q (q (w 0x1e824d8c4d9078e 0x18044d9c6f30f8a 0x1b6e33d86da936b 0x1a044dbc7c30c85) (w 0x116c1ff863e9373 0x25e64bc86429377 0xf2425949bd8c22 0x27064dc86f2937f)) (q (w 0x1fb44abc65d12ad 0x171c3f449c38c86 0x195c27284e300aa 0x1fa24e2c7d30caa) (w 0x271e0c587e50a96 0x1ae433b86f512cd 0x272e3df86c29393 0x1f0c4e189c5131d))) (q (q (w 0x19f43dc86b70d02 0x190a13dc27b0d7a 0x255c3f689c3860e 0x2736129827c92af) (w 0x27143f689cf860e 0x1f0c37f827b12ae 0x19f43dc86b70d02 0x9e44e4427b8d7a)) (q (w 0x24ec271894892af 0x271621e87db0fbe 0x27124e4c143065d 0x1f4c007800b04b6) (w 0x1fac4c782f904fa 0x9ec17c89570c22 0x1bfc3e187470f72 0x1af434086770cfa)))))) (q (q (q (q (q (w 0x2406486b70d72 0x1f640aa80910016 0x19e43d9860e84f7 0x1ef436049578e36) (w 0x263e33c87b28d83 0x271637f87c50e2d 0x18824e8c361089d 0x9ec3f049d38aae)) (q (w 0x27564b0864084f7 0x1ee44ebc7750d79 0x1024ecc6110192 0x1f043bc49db8b42) (w 0x277e4c8863e93bb 0x18424f0c7c10de9 0x278e35e867d0f72 0x13ec4f2c3f90c7d))) (q (q (w 0x27a64f0871893cf 0x25a24f5c54b0c41 0x32435c86770dea 0x1f0a4f6c00b0012) (w 0x19e43b849ef922a 0x27ce118805493e3 0x1b0c076815513d9 0x9d405486af0cda)) (q (w 0x4ac00087d104f6 0x278435c40018056 0x2c00480c904e6 0x25dc3b6402b801a) (w 0x27623e8c63f04f7 0x15024ecc00b0012 0x5544ec49ed86fa 0x27d62e9865293b3)))) (q (q (q (w 0x277436b49f789c6 0x98c18e82da93f3 0x27ec17287da93f7 0x150a4fec0e505c6) (w 0x26e435b49ff833a 0x2806004800b0192 0xac50089fd0fd9 0x28064d287de93fb)) (q (w 0x14aa501c5010a61 0x27f43ec4a058a02 0x27f60aa80010136 0xad43ed826305b5) (w 0xbe4072802b05c6 0x404d87d913fa 0x167c4ed400182aa 0x3c006896c856b))) (q (q (w 0x27f64c4894e93b7 0x1b62503c9770eed 0x16c431f46d98f6a 0x1b7e33f86de9413) (w 0x23cc34087831405 0x28360aa80c89417 0x1dba1ccc4f10731 0x1f92278c7470f82)) (q (w 0x198c3f44a0f93b6 0x284e30285849423 0x1f8a50ac9b90da9 0x10fc3ef84cb092e) (w 0xac1718637096e 0x1a0433b875d0e8e 0x2406486b70d72 0x28440aa800f0016))))) (q (q (q (q (w 0x19d435040018002 0x27643f5402b808e 0x94c4c640018002 0x14aa33ac00d0016) (w 0x263628386a186d6 0x1df4320867b0f95 0x285e2a58a0e93b3 0x6ca50cc9510eed)) (q (w 0x27bc32149c7938e 0x286e3e2875093df 0x1d5250ec91d08b5 0x258c22d4a1f8f6a) (w 0xdac511c6431443 0x289e3e28776944b 0x1faa514ca170fd1 0x1f0436b4a119422))) (q (q (w 0x285650a81b29457 0x271a516c3011371 0x28024e3c00d0012 0x271c3108a018902) (w 0x19dc33e86d70e9a 0x94c13886f50df6 0xa9c15487d90fae 0x28a24e3c00d0016)) (q (w 0x28043a5867b0efa 0x1f544e386230c4a 0x271e3f58a110002 0x116a500c47b0c4d) (w 0x28a63408a118ea2 0x1d2c33d877d0a3d 0x13fc0c08542945f 0x28ce18386409463)))) (q (q (q (w 0x1ec251ac4b709ed 0x28de30889a512fe 0x9f251cc3110c85 0xd942a44a3b8302) (w 0x28fe2e08540947b 0x10f239ac79f0e69 0x169431f4a41932e 0x29162a685429487)) (q (w 0x1bd24d1c4751345 0xdec2a04a2b9456 0x171420e85fa948f 0x244e26889129493) (w 0x12d425684d101f1 0x322526c42f1497 0x170c2fd4a4f8036 0x15142e181a094a3))) (q (q (w 0x28fa529c3830a82 0x6740e54a3f870a 0x23242db88ce94ab 0xad252bc5010a06) (w 0x296631b863509aa 0x1cda52dc42b095d 0xc0432247378f7a 0x29764be851c8c8b)) (q (w 0x39c07583b51205 0x7540ec84970926 0x1a7c3b5879a94bf 0x26c2530c0470b6a) (w 0x261c21c49b1885e 0xd5c532c51b14c7 0x29a6041826e94cf 0x116a535c5fd1065))))))) (q (q (q (q (q (q (w 0x19a44844a6d86d6 0xd941a983aa9213 0xb62537c45b087a 0x9644844a7185f2) (w 0x29d64b9851a94e7 0x10ea53bc3570a35 0x120c4068a798106 0x29f653b881a94f7)) (q (w 0x20aa53fc60d106d 0x140c41985bf0a56 0x2a0e0bc894e9503 0x1502542c68b0065) (w 0x197c4ad4a878aaa 0x30a4adc06700ca 0x20ca544c08302aa 0x169432a8a8b8cbe))) (q (q (w 0x20cc2ad83aa951b 0x147c4a783531036 0x2a3e281806700c2 0x2a4612a82e504d9) (w 0x184c41b82a50349 0x14bc3c186810f5e 0x7342d2818106ca 0x156c2fd81c70756)) (q (w 0x19c03280610096 0x1c141404a938a4a 0x1e24129809b0cf6 0x604152852f1026) (w 0x71c0e6836b0b4a 0x1564411880d0bf6 0x19403084730902 0x1e4472452f80ce)))) (q (q (q (w 0x2a5e0aa80c6952b 0x11d4406815509f5 0x2a661b5838b1046 0x1ac1374a9b8a56) (w 0x95417282bd000e 0xc7433688170cd6 0x64432a86cf05f2 0x1bd43f787d304ea)) (q (w 0x208a336c1a70e1a 0xabc13f8475125e 0x1fbc3e9805704a6 0x20ea54ec2f91026) (w 0x19b454e85a7151a 0x16a42d585a502b6 0x238a336c5a71076 0xa0c0af825f012e))) (q (q (w 0x1fbc3e9805704fa 0x2a761728338951b 0xc7440b8a9f82aa 0xbe454688131543) (w 0x208c23a880d0caa 0x20ec336853106d6 0x16942d385ab0b52 0x1a043c186ff1536)) (q (w 0x19e43b8871b0f5e 0x14bc41b86130f66 0x2a4c40d8357103e 0x20bc281816d06a6) (w 0x60454c85308cdb 0x1e0c3b8866d0386 0x1ebc3d986810cf2 0x20dc03280610c26))))) (q (q (q (q (w 0x206c1ab881f0a5e 0x140c0b683531526 0x23d43c1452f905e 0x14bc28d466d8a5a) (w 0x14be3bc882f0a06 0x9ba47ac0830879 0x119432b4a8d80fe 0x204c40b831d0542)) (q (w 0x2a4e128825304aa 0x14ac1b588230c02 0x184c3d786810f06 0x206c3d185030376) (w 0x6043364a99906e 0x156c41b8a990386 0x17f42d285e10ab2 0x12c297858d0bf2))) (q (q (w 0x19c0328061009a 0x14940b6882f0a06 0x169c32f883a8a5f 0x1ebc34087830a5a) (w 0x60430c88370c1a 0x19403081c3039a 0xf4c1dc466d8a06 0x18fa54cc5730ae2)) (q (w 0x2a8e41d8a9b8b4e 0x1ebc34087c30cbe 0x19b430e88370c1a 0x14be0b6882f0a5e) (w 0x284336c25304fd 0x132c2744aa5860a 0x14be2978832954f 0x7d60fa81f10679)))) (q (q (q (w 0x1f0c4ad89c31075 0x204c30b87af0d02 0x1842a781c7033a 0x5b4297882b00ca) (w 0x2aae12982809553 0x18ea556c1f1066d 0x24340234aaf946a 0x30a558c153121b)) (q (w 0xcf2559c07f02a2 0x1efc3354ab582aa 0x20ca55bc0070d9e 0x27543814aa99552) (w 0x2aee1838ab984fa 0x256c2fd883b0b4a 0x207a55ec06700ca 0x11dc239881b06ae))) (q (q (w 0x94c55e8832957f 0x6040ce861d1026 0x20dc2a981c7039a 0x184297882b1552) (w 0x1802297c16d00ca 0x198c3194aa984b6 0x2b061a78608957b 0x15c03d80811205)) (q (w 0x29aa03dc7ef0fa6 0x20603380650b1a 0x1bfc535c7c50d6d 0x152c33186229587) (w 0x2b1e0bc8810958b 0xd6428d452f8a5e 0x14c2564c5030b1e 0x12dc31d4acb8316)))))) (q (q (q (q (q (w 0xbec13f4acd8b1a 0x14b2568c09b159f 0x26542974ad38b4e 0x2b562ac8832932b) (w 0x2b5e0328061039a 0x1e8256cc25b04fd 0x20c300843d122a 0x208c2398abf103e)) (q (w 0x60412982810136 0xaa40e38813101a 0x1840bc8811054a 0x187c0b6850300ca) (w 0x14bc33b8701105e 0x2b1a48ac995106e 0x265441b891515ae 0x1dc139491582da))) (q (q (w 0x169c2954ac785c6 0x2b1a56dc36b15af 0x14743be867b0df2 0x2b7648a882f0a06) (w 0x147256fc5e10bf5 0x1f0c3408ae18eee 0x19fe33f872095c7 0x23a390c7cf0672)) (q (w 0x20cc55e8ae58892 0x2f401a8add0b1a 0x2b9e4b9851c95bb 0x1dc48a895904e5) (w 0x2b7656e883705c6 0xce2574c65f0c65 0x2bb61808aeb82aa 0x18d2577c65f0c69)))) (q (q (q (w 0x2bce56e8af18b1a 0x2aba57ac3010c85 0x18443d986790ee2 0x2bcc331883702aa) (w 0x2abe56e858d1066 0x20bc579c5030a39 0x2abe4b98aaf122a 0x198c2d18ae50c75)) (q (w 0xdc01a8aaf106e 0x2abe56e80bd0072 0x1472571cae30c7d 0x261c21f49d993b2) (w 0xd4572863695ef 0x2abe05e8add155e 0x2b6e2a58adb1055 0x20bc56ec50315cd))) (q (q (w 0x2be6350882a95cb 0x18ea0a5c14b09f5 0x16341398afb85c6 0x19dc37a87790a3a) (w 0x112441b860d0f62 0x112603b85030902 0x116c2d685a706e1 0x19a441d87290c7e)) (q (w 0xcc419868b15d2 0x12dc262858d0b22 0x1de421d851d1592 0x19dc3a887c30e8e) (w 0x18343d787b10d02 0x140c3f787d300ae 0x20342248077103e 0xe244178915155e))))) (q (q (q (q (w 0x2bfe3e286f295fb 0x112422c8afd0909 0x20bc48a8aaf101a 0x25cc4a74afd906e) (w 0x208c23c881b1603 0x112440f850315fa 0x20bc48a8aaf101a 0xd5c4fe4afd906e)) (q (w 0x2bf4241881b13fb 0x2abc4068449103e 0x2454417850300ee 0x27f628189fc8893) (w 0x2be2557c6630101 0x1f0c31f883b12b6 0x16943bb86810f06 0x187c04085fb0a3a))) (q (q (w 0x140c03380650c3a 0x284257cc915105e 0x1d5c22d4afd86d6 0x169454087890cf6) (w 0x1ddc4a6858d0bf2 0x20ac1b58afd0d02 0x19433086230a96 0x2be448a882f00ce)) (q (w 0x152c2f085f89503 0x12c2c68aaf0c32 0x2c0e0338065009a 0x204c14d82f90c85) (w 0x1804048809b04a2 0x1d443d087c308ba 0x2c0c28e87770d02 0x140c57c8a811076)))) (q (q (q (w 0x12044068915105e 0x27f440f88331503 0x27f640d882f122a 0x17ea581c4cb0959) (w 0x18fc2d28b058cc6 0x1d143aa8a6e960f 0x1f0c3e486810cf2 0x2c1a3aac06700c2)) (q (w 0x20ec3aa806700ca 0x20cc4fe847d103e 0x29be50d86f28eab 0x20ac584c5a50a55) (w 0x18cc2d1895b0bf6 0x12dc1a983ab06ca 0x1e0c3a5843b087a 0x1ddc3be86810cf6))) (q (q (w 0xe401b80810a3a 0x140c033806500c2 0x11f440f8915105e 0x1d5432e875513fa) (w 0x1d5625b86328103 0x27f404085571065 0x206c57e882a8103 0x1a0441985570a96)) (q (w 0x2a0440f49fd8eee 0x20cc2ab881b129e 0x2454417850313fa 0x2a06171826c93fb) (w 0x1ddc34087c3160d 0x1944198aaf0a3a 0x27f448a850300ce 0x10e257ec83b105e)))))))) (q (q (q (q (q (q (q (w 0x2abc4194b0786ae 0xd144b586089617 0xdac40d83ab0686 0x20ac2d2852b06ca) (w 0x184330895b0bf6 0x1e0c57e806700ca 0x14743bb86810f42 0x140c48a89fd1616)) (q (w 0x16542fc496b905e 0x19c03285b9161b 0x29be537826e961f 0x2ea588c0350119) (w 0x12406d80e3051a 0x1172589c06300c2 0x26c22e4b1591ee 0x2c664cb843a962f))) (q (q (w 0x1eba58dc2e5102d 0x127426b4b1d9436 0x2ea24ec039006a 0x2340714b1f8092) (w 0x18401a8b1f054e 0x24458a4b1f80c6 0x1ae40614b219046 0x10ec3a381550cee)) (q (w 0x20dc58f880d0106 0x207c25b80911642 0x2c860aa84f6963f 0x10ec3a386770ede) (w 0x5e41384b238106 0x1d3433e86fb164b 0x204c408843b04a6 0x36c15382a900ee)))) (q (q (q (w 0x18c0308b23101a 0x1db427b4b27903e 0x55422e87510d02 0x12dc5934b298136) (w 0x5e44b64b27963e 0x2cb60bc82729657 0x189250eca1d0875 0x19742774b27964e)) (q (w 0x2c9e0268049164e 0x184427b89f10f65 0x1dc58c49f182aa 0x1844f8880d01b6) (w 0x20dc58f84b700c6 0xca58fc81f164e 0xc741704b278b22 0x158457782f7055a))) (q (q (w 0x26544a68a8f0b1a 0x20bc287882b03d6 0xd4c1d580d90a22 0x10e4048836500ee) (w 0x1de422e845b0876 0x1a0433b87510e8e 0xdc01a87af0f62 0x19c03180610096)) (q (w 0x1214244860d0c16 0x122640f88230c16 0xd5c22d891d0871 0x2c8c406499586d6) (w 0x208c4ca881b0906 0x2042547c82b103e 0x143c5474b2f8316 0x12263048489106e))))) (q (q (q (q (w 0x2a3e3a987c10f45 0x2cc634087a10c01 0x128458f84b70911 0x1274024804d09d2) (w 0x1d643ba87068913 0x204c1318b1a9667 0x1d4437d8b1704de 0x1d143a686810cfa)) (q (w 0x121c1288a7b0106 0x29ee40f8823101a 0x15143a283651451 0x26541ab882b0872) (w 0xa9c154881b0342 0x12c30f8a7b0906 0x29ee302881f1046 0x19542c582d103d1))) (q (q (w 0x2c6e302804b006e 0x206c1ce83a306a1 0x2c6c2e4882b132a 0x181441184b713fa) (w 0x12dc53d865d0c46 0xb9415e4a7b903e 0x14040c6852c9637 0x1d1c49c845a966b)) (q (w 0x1ec434086770ea2 0x181425b86110f5e 0x12742448a7b106e 0x127c40f8823163e) (w 0x13bc024804d09d2 0x382244c04d0092 0x1f0c4e1449d815e 0x23ce47989398d02)))) (q (q (q (w 0x178253dc50d0b05 0x262c21c4b1f8b2a 0x25f44a74b378f9a 0x1e1a59cc17904da) (w 0x2cf63e48b3b8f6a 0x1f24381c7b50e05 0xc1c4e1827d167f 0x267e4cf87a29683)) (q (w 0x9c25a1c18b0a59 0x2c844064b458106 0x154423b83ae968f 0x2d26033806106fa) (w 0x2c1a5a5c58d0a35 0x18fa5a6c6770e8e 0x2d3e3c386790f92 0x18842978abf0a41))) (q (q (w 0x14be2818569155e 0xd5c557cb4b0bf1 0x155c2a5881b0bc2 0x13402585030a5e) (w 0x198c2b4806700ca 0x1ddc3d7860d106e 0x1f0c3e386810cee 0x2d462a585fa8a5f)) (q (w 0x2d4e03380650cc6 0x1942fd862b0bed 0x4140194b5580ce 0x253c53b843f03ee) (w 0x206c2818ac906ae 0x19a43458b550a9a 0x13dc09480470d2e 0x19e43a387790ee2)))))) (q (q (q (q (q (w 0x18343d887b30cee 0x169c4158b53106e 0x190c2d282210b5a 0x1f4c02b852f0c7e) (w 0x20bc41d84b70fde 0x2d664ef883696af 0x2d542d285fd0cc6 0x2d6e2ca806700ca)) (q (w 0xb6c34082f9136d 0x181430681e90f5e 0x198c2c38583106e 0x12c01b862f0bd2) (w 0x147a4dbcb5b0b2a 0xd5c5954b5d82f2 0x155c2ac881b1022 0x1ddc3d7860d106e))) (q (q (w 0x18242bf82e096bf 0xc1c40b881304c6 0x1f0c32382f90602 0x16945ad8b5f0d02) (w 0x16542fc85b71056 0x2d5c4db806500ce 0x10bc24f84a11066 0xe401a883b09ae)) (q (w 0x135a2bfc489103e 0xd4244857f09b6 0x289c37f44898072 0x11b41a586088aff) (w 0x9f2142c28d050a 0x182433d82510e0a 0xd94298834b0f12 0x5e44a6467b9056)))) (q (q (q (w 0x1bfc3408777136f 0x19ec23680910506 0xbe414288130316 0x1942fc86550b1a) (w 0x1564408862500ce 0x18842a5882b0a0e 0xd4c2294283905e 0x1ddc28f8ac7144f)) (q (w 0x7ac1704b578de6 0x62c409826301f6 0x2d5c34087830a5a 0x178c1414b5782f2) (w 0x122421484730c42 0x1802141c65f161e 0x23944154b5f84b2 0x11b45af854f0cf6))) (q (q (w 0x203420b814d0196 0x206c4f884f309ee 0xa1440982ad0ab6 0x1dc428d835308a6) (w 0x19dc33c87a10ef2 0x1ec43d982f90d02 0x178c30786550f5e 0x10a43f787d300ae)) (q (w 0x2032142c8370b1a 0x32c03b838d018a 0x11b4229881b0122 0x146c1b28353075e) (w 0x1e0c3bc86bd0a56 0x1ee434086770cfa 0x20ac30787af0f62 0xa145aa895b0b4a))))) (q (q (q (q (w 0x10a425b806700c2 0x20bc281858d0912 0xa0c41b865f161e 0xa1648a8ae48197) (w 0x9bc199c33309ed 0x1bfc37a877104fe 0x1ecc34086770cf2 0x94c30887af0f62)) (q (w 0x24405780771026 0x27c440680e101c6 0x12dc03180610196 0x16341418837050a) (w 0x146a065c65f161e 0xe2c20c868b164e 0x156c34b881b0cd2 0x62c0c78811008e))) (q (q (w 0x53423680af1026 0x13dc1b283f702a6 0x1dc4296852b09e6 0x19dc33c87830ef2) (w 0x1ebc3d887b30d02 0x1fbc3e980570c1a 0x11d44f8880d0a0e 0xa0e21489f1101a)) (q (w 0x15644088b5705ed 0xd4141883708e6 0x10a40258049006e 0x268a141c82f0a0e) (w 0xa0c4154669815e 0x17e42d286510b7e 0x2c3c0658aef0bfa 0x12dc03380650cbe)))) (q (q (q (w 0x1952065c4db0912 0x14b4141c2f90b4a 0x19de37f878304fa 0x2c2233cc077144d) (w 0xb8c578467b86ca 0x1a06129826c8cfb 0x20ca345c9f11019 0x5e413640cb8196)) (q (w 0x12426584ec8ef3 0x382513c489009a 0x1840578ae5854e 0x32c5134af180c6) (w 0x1340248aa68197 0x20ba065c0cb0912 0x16fc2dc882b0a0e 0x289e50d876c8913))) (q (q (w 0x12d2553c07704dd 0x181c1e4890705ae 0x2c9e048827e9613 0x23aa5abc3a91035) (w 0x2c4c3454b5f8852 0x110e25b84430852 0x1dca345c0910cd9 0x2a2c32b47738eea)) (q (w 0x2d862d389de9627 0x27c213dc27b09ed 0x2d964068b63896e 0x12044118b15106d) (w 0x1dc45904b6788ea 0x14aa5b4c7b30f6a 0x1d5c5b5c79f0f12 0x2dbe1b58b6d88b6))))))) (q (q (q (q (q (q (w 0x16942df84891056 0x1e7c3c48a0496e3 0x194c5b8883296e7 0x208c23e881b0cba) (w 0x2be43114b7588e6 0x198c5a9854b0b6e 0x290e521883a95f3 0x1654417850115b5)) (q (w 0x1f345218b550bf2 0x1d643cf87750f12 0x20ac1b5845b0eae 0x198c41d806700ca) (w 0x208c5ba883315f2 0x20dc23e84731036 0x28a521c0cb16ca 0x1a743cc86b31386))) (q (q (w 0x116c1fd806f008e 0x1d7c3a88493092e 0x1ec43d787c10f8a 0x8843f780570c2a) (w 0x2644321812f0c7e 0x208c05e8b67096e 0x1856240883708ea 0x20cc32f8b710ca5)) (q (w 0x206c30a883b15b7 0x290c23a847f1046 0x32c01a803909ae 0x25d43064615904e) (w 0x1a6e34d804692eb 0x290e13f892f04f9 0x1ec257cc2e30c69 0x9fa5a6c60d169a)))) (q (q (q (w 0x26c58b83071666 0x73c38682ba96cb 0xdac5024b678f82 0x265e4cb843896e3) (w 0x1d363a6898104dd 0x208a4c0c42908d1 0x2cbc2964adb95b6 0x98c07d82da965f)) (q (w 0xc1c1808813102e 0x2dd617c8049006a 0x1e925bbc6631065 0x2586300863f12c2) (w 0x165441585a7105d 0x1942d285f916a6 0xa9c5a34b7980ce 0x2cbe2ac8b2e968f))) (q (q (w 0x1345aa8b1f0bf9 0x2c7e03380650096 0x2cbc4098b470c49 0x1f143c3876d163e) (w 0x18fc3e487c30f6a 0x2de44f5882b0a02 0x2ddc30a84b71066 0x2bfc33b47c38c7a)) (q (w 0x204c129818b04da 0xb8c17b831d02f2 0x178c41588110c6a 0x20cc2df84890ab2) (w 0x20ec32b86210ca6 0xdc01a8b770f86 0x11aa3e1c6150196 0x1f1456d86ff164e))))) (q (q (q (q (w 0x156c307881b0f5e 0x195c17c82ad0886 0x1f0c41b86150196 0x23cc41d825304ea) (w 0x18d2221c7c3106e 0x194c18e85e305ee 0x32c01b80350cae 0x20ba221c4431026)) (q (w 0x16942d385f90b2a 0x1ed43e4863f0dff 0x110c41d860f0f66 0x1f0c41b806700ca) (w 0x19c03286fe8887 0x38a56dc9df0dff 0x206c40683a9089a 0x2604411836b16d2))) (q (q (w 0x1e7c3c4852b06ca 0x18425b860d0f6e 0x1854065806700c6 0x11363e188370a02) (w 0xd2c57fc2650c11 0x194c2d2844c964f 0x32c2218adb1076 0x110e3e188371056)) (q (w 0x197c41d8b751379 0x110c3e188370c5e 0x11a41b289748887 0x140430a80cb0852) (w 0x16943e188371056 0xec2226c44316aa 0x25d6033806106ba 0x206a56dc92b0ead)))) (q (q (q (w 0x1134411897516de 0x14042218b550b4a 0x20ea221c6151056 0x2d544ad85a513be) (w 0x11363e188370886 0x2cbe32f85bf0ca5 0x1b0c0bc8a9101d9 0x88402386990f7e)) (q (w 0xff4037812b01fe 0x125c27b864308ba 0x1dc43e487510926 0x1ed43e286f50ebe) (w 0x1ec43d987af0f82 0x153c40889df0c1a 0x1fbc02b84b7089a 0x110c597883b104e))) (q (q (w 0x11363e188370196 0x113441183831301 0x20cc30a80cb0886 0x110e01a803909ae) (w 0x1eda226c0830185 0xd5c21f461596e6 0x1b0e2d285848d33 0x11ba3e1c5c90ca5)) (q (w 0x17725a3c3830166 0xa5414985490cae 0x2d56025804d0c12 0x2da613183c91499) (w 0x12401a826301f1 0x12401a80f896e7 0x2c4e0658b1296eb 0x206a5bdc3071025)))))) (q (q (q (q (q (w 0x1240598479169a 0xa4c5608a4c96fb 0x11a42378b7d063a 0x1e7c3c4852b06ca) (w 0x1694244860d0f6e 0x207c32b86531056 0x12dc265865f165e 0x110c21780cb0092)) (q (w 0xa5430444899066 0x1dd435e844c949b 0x203430881550f72 0x207c4118091015e) (w 0x12d2226c4430996 0xd2c1a3860916e6 0x1af6221842f0196 0x11ba30ac6150c19))) (q (q (w 0x10bc065844d0d7a 0x1c22226c4431046 0x2dec4de46bd8e46 0x122441d844d0e13) (w 0x11c45af444d9046 0x1cce3da87328913 0x20ca5afc17912a5 0x1e7c3c4853316f2)) (q (w 0x94c0c5827f0e0a 0x20ac05982a91022 0x204c1b280910092 0x11a418386250706) (w 0x10bc226883708d6 0x204c06584431046 0x2dee1a384b48a67 0x14ca5b5cb6b0f95)))) (q (q (q (w 0x20ec226883716ee 0x2dce5b98b7a8a67 0x30a35dc7b50d75 0x20c3c1815514d6) (w 0x143c41585a70a56 0x182427f8511105e 0x14cc578880d16e6 0x244265881f1076)) (q (w 0x20dc234836508d6 0x208c21780cb089a 0xd2c23445338886 0x208c0658783885e) (w 0xb4c5bd4a6b8886 0xa341938a6b0c12 0x14cc32e86570c4a 0x12c024846b08d2))) (q (q (w 0x110c411842f0196 0x28ca146c44d106e 0x20bc2d388330a5e 0x208c22184cb103e) (w 0x16542ef452f9076 0x20ac297858b120e 0xb4c16b8b130706 0x204c1a384b516ea)) (q (w 0x12c026860916e6 0x110c411842f0196 0x20c21f452f8696 0x147c3be879f0e96) (w 0x203440f8abf122a 0x12dc28884ff08f6 0x20dc221828d0996 0x147a299c823089a))))) (q (q (q (q (w 0x141c48a8abf15ee 0x20c5b4882f096e 0x14bc23780490166 0x10bc29986090196) (w 0x20dc146847b101a 0x132c40f8823089a 0x152c5aa4a6b8886 0x29ac41585450c32)) (q (w 0x1824059829516d2 0x11ec297846f0a66 0x10bc2268837051a 0x110c06580491046) (w 0x20cc4ad8afc851b 0x1dea14ac28d13fa 0x2ddc310444d8f6a 0x14ce13186088a5f))) (q (q (w 0x20ca14ac2950a5d 0xa5614a877b8a96 0x1d224fec65d0f85 0x2d6c41947498f6a) (w 0x27f414a877b1076 0x2d5a065c2950196 0x19c030836506d6 0x155c4ca881a852b)) (q (w 0x20ac25b852f13fb 0x132c40f828d0196 0x27f458f452f8886 0xa34065882b096e) (w 0x110c265881f0cc6 0x2c3c4b5852e8197 0x32e14686630196 0x20ca297c65d0ca5)))) (q (q (q (w 0xa5450840cb8196 0x265c3d783530f8a 0x10e24fec81f0c1a 0x9541364a11945e) (w 0x95c0e8816a945f 0x11c019818502e6 0x199c34b868d000e 0x1cf439f87bd0f7e)) (q (w 0x1f4c2ad841b1022 0xe2428087ef00ae 0x1a40a681531066 0xdb422e84f309ee) (w 0x1dc43d887c10d9a 0x20dc30687b30f6a 0x1ec43e087470876 0x19c1a983ab0c1a))) (q (q (w 0xd944cb835900c2 0x207c41b89fd090a 0x32c22184cb08b2 0x20dc47b84b7051a) (w 0x1e6435941d18196 0x199e02380a30d3a 0x32c41b81d111f1 0x95c13641d1851a)) (q (w 0xcc003817505de 0x19ae3df868d0cd6 0xdc42aa872b1022 0x1a41fb81050756) (w 0x117427984f706ca 0x18402b87d308b6 0x206c41587ef00ce 0x1bd43b887510876))))))))) (q (q (q (q (q (q (q (q (w 0x1f043da87c50e8e 0x1ebc1a9835906ae 0x18344cb87b10f66 0x207c0658837096e) (w 0x74414684430996 0x1804547845a83a3 0x1a3608d82b48887 0x14ac366ca190a35)) (q (w 0x9b23a3c36b0deb 0x5e428d875192fa 0x182413282a510c2 0x188c12a8441068a) (w 0xd4c46488870c42 0x1ece12a86008883 0x1ecc44648f790fe 0x1e9a3d9c8f708fa))) (q (q (w 0xd4c3d98925924a 0x1a5e3de86968f67 0xed44fec1d71219 0x15bc2b8817b076e) (w 0x1e7c3be87910a42 0x95409186010f4e 0x233c460888d00aa 0x188441a88070fd6)) (q (w 0xbd422087470f66 0x171c1a982b501fa 0x178c2c682e30cbe 0x16fc2dc85c515d2) (w 0x7544fe44418b4a 0x15bc2b8895f076a 0x1e7c3e087910ea6 0x1d1e30087a70f46)))) (q (q (q (w 0xdac300899f0a55 0x267e4fc81b28f67 0x27e65548a8f162d 0x1a34220842d08a9) (w 0x444259444195d2 0x11541a082b513fb 0x231250cc68d0856 0x2ba2535c5010a06)) (q (w 0x16e453584411432 0xd3425844418b7e 0x228a1a6c91b095e 0x220412a834d0e8e) (w 0xad407e82f50222 0x15457481230b1a 0x20743fd87df114a 0x17142d28441114e))) (q (q (w 0x16fc2dc8a6b0b8e 0x9bc1b48a948883 0x1e24379852b0a5a 0x1e9c3d0879f0f8a) (w 0x9543c4caa90e8f 0x220443788451122 0xbd4192847b08ee 0x178c15a86570c42)) (q (w 0x154574812309ca 0x20743fd87df114a 0x17142d288a11156 0x16e453582e30b8e) (w 0x4fc23747a18b7e 0x1154272833f0cae 0x286645b80550852 0x1d460bc8751136d))))) (q (q (q (q (w 0x2174152878910e1 0x29ac17185a50ea2 0x1ff441086230b1a 0x120442385b90fc2) (w 0x154091847d1126 0xad417a888304aa 0x28642f1862108e6 0x11043d08ae90d1a)) (q (w 0x16fc2e285c70cbe 0x286431084731162 0x1e8457485e30d1a 0x171c2e285bf0882) (w 0x1d3c21d44418cbe 0x1bf444a87230972 0x20c088826f069a 0xb8c2e38843056a))) (q (q (w 0x60433b434d95d2 0x9c15281c7107e 0x9b4041816d107a 0x1f143cf86f904de) (w 0x2ce428d87770efa 0x29ac171834d06ae 0x179c2c685bf0b72 0x197c57485e30c46)) (q (w 0x1bf627286568cef 0x21ac02a8789864a 0x15449d86fc8f43 0x14b23d0c7a10dfb) (w 0x16340c083570d9a 0xa3455e8a931056 0x16fc2e285c70f42 0x94c12a85ff0b4a)))) (q (q (q (w 0x204412987508d9b 0xc7441585591026 0x198432a8b530bf6 0x9ba50cc06700ca) (w 0x20c36687811332 0x207c406881b0a42 0x11ec23b8abf122a 0x28642f1862108e6)) (q (w 0x1634587882f0a06 0xa3431b82e315d2 0x18dc17b866108b2 0x116401a8037051a) (w 0xf9c319428d8cc2 0x18022f6c5ed0842 0x24961ab86cd924a 0x2866214847308a1))) (q (q (w 0x29ac42c892510b5 0x2a4e59c8896951f 0x29ac5478751114a 0x954129886a952b) (w 0x1a3450c8a951553 0x17e42c686310b2a 0x18c61718327044e 0x18c455fc32300a9)) (q (w 0x152c2ab85590bda 0x195432984e309ca 0xaaa2f6c661051a 0x167c2104631957e) (w 0xc9c11385f50bf6 0x11ec23b8631054a 0x13942f686230c42 0x1984329865509c6)))))) (q (q (q (q (q (w 0x81417b45ed851a 0x20c3a684388c63 0x19dc45d884b0972 0x19de2df82e306ae) (w 0xd324d9c9b304dd 0xd3630584410cee 0x110612a82530f41 0x4ec33bc11101f1)) (q (w 0x136c2178657095e 0x178c310847b069a 0x17142e3844115d2 0xd36330828d0bda) (w 0x5e43d0c3571421 0xd3408f82f695ef 0x4fc4a484d695fb 0xfc02a84e50cae))) (q (q (w 0x17b42e285c715fa 0xd3408f8661051a 0x12d41a3846e869b 0x15457ec13b027e) (w 0xd3426d842f0cae 0x171c2e2828d0cc2 0x11dc4e9434d8bda 0x2204583887e93a7)) (q (w 0x1e7c3a582e51627 0x2a540bc851d0efa 0x2aa43beca6b151e 0x296402a8a8f8646) (w 0x194c32a84e309ca 0x27ac31085590bc6 0x163431b84b7051a 0x274c1a68aef0b2a)))) (q (q (q (w 0x138c02a4a958cc2 0x2a3c32a4b1f89ca 0x11043be4a8f8b8e 0x11065478b1f126e) (w 0x151c118828b0341 0x152c32a84630c46 0xa3422085bf165e 0x16542c68637096e)) (q (w 0x19844e9834d15de 0x17ea220ca9508e6 0x23da3bec2450b8e 0x210c17280831366) (w 0x2aa4532835710fe 0x1d1c30048f794d6 0x2294437884505ca 0x224440e87fb0fbe))) (q (q (w 0x169447b8aa91102 0x15409184e50ca6 0x138c49b474794d6 0xa943be874691ef) (w 0x12dc1f786230842 0x11ec31b8aef0ab2 0xa3454a834d0882 0x110647b866113a6)) (q (w 0x171c3a3c31f0ca9 0x110437ec6fd0efb 0x110647b8661051a 0x163457786fd0699) (w 0x19844e9828d0882 0x1bf454a434d91ee 0x1984146834d08e6 0x24ec2f6434d91ee))))) (q (q (q (q (w 0x16542dc8aef0caa 0x110647b828d0cc2 0x139423189f30a8d 0x2cbc4f5854b0caa) (w 0x23dc14686610b7e 0xa34220834c851b 0xd361558622851b 0x1802220c38b09e5)) (q (w 0x94430445ed8f46 0x1e8e17d827c8dfb 0x140453348f784b6 0x26ce1f484209277) (w 0xbda532c6610c41 0x116a533c03d007e 0x102547c4fb07ee 0x250a54ac4d509a6))) (q (q (w 0x27543c34b558636 0x183458e84608f0f 0xcac027832893ab 0x4fc0a189488653) (w 0x44449f80408657 0x296c4a4c4ad041a 0x2d5e21584cb0c6e 0x2d6e01e803b0b45)) (q (w 0x2da612d83110579 0x1ca25b9c19d0531 0x140429647298f7a 0x2df61e2835096eb) (w 0x18225bfc1cf05c1 0x136c32d4b81885e 0x2e160f282dc9707 0x106c478c8f1008d)))) (q (q (q (w 0x2e262e4865a970f 0x3825c5c09b1089 0x2325c6c0230906 0x120c3144b8f821e) (w 0x85413e46298aba 0x284c16c4b91842e 0x60404882809427 0xa0459984609727)) (q (w 0x1a4a5cac2530136 0x16d2349c0330ed6 0x1a5c0234b978a06 0x2e660f282d88d2f) (w 0x165e2cb85990081 0xb6a5cdc13d05b5 0x1f043c64b9d8226 0x1bde3da86f68f1b))) (q (q (w 0x11a23c8c79f0f21 0x172c2c1479f885e 0x17f22e5c3c70a1a 0x17ea5cfc5f50806) (w 0x2dca5d0c40f0802 0x7ec1254ba384c6 0x55e031815683f7 0x2512125c0650495)) (q (w 0x18c0ac41ef83de 0x93e032824e82b3 0x922126c0650499 0x19c211424980ca) (w 0x108603384208847 0x1092213c067084d 0x197c587442580ce 0x2bc623d8af0928b))))))) (q (q (q (q (q (q (w 0x7ea4d9c0671365 0x7f40bf41fb80ca 0x860048020961f 0x7220dc05f0835) (w 0x2400f401d8012 0xd6e007835a803f 0xdba1b8c01706e1 0x540cb436f802e)) (q (w 0x65600a8194832f 0x64a0c8c0150321 0x4c0534193802a 0x28e00980a2814f) (w 0x21a054c0130151 0x17411f40878016 0x29600980a4847f 0x18a25c6c2a91719))) (q (q (w 0x5447246298552 0x24be009892e91cb 0x249237ac5010de9 0x19bc0034ba58a06) (w 0x19c633880068cdf 0xca003c673000d 0x1a3c01946738d22 0xce34a80328d1f)) (q (w 0x11a348c69d008d 0x1a8c03a40478d3e 0x1d635280748d2b 0x5aa098c6c90261) (w 0x1e9c300416b8d96 0x1a7e3d286008d3b 0x1802351c7a90c01 0x1dd43ac46018f56)))) (q (q (q (w 0x1b263ba87628d4b 0x1afa34ac7750d29 0x1c8c38846bf8e46 0x1d639180748d97) (w 0x5aa388c7c50eb9 0x1f04386416b8f8a 0x1c8e3e0875e8e1b 0x1a7a2f6c7c10bd9)) (q (w 0x1ef4370469f8f6a 0x1aa63df86a88dc3 0x1a1a371c7bf0dc5 0x1eb435546878f5a) (w 0x1ac63d686b08d57 0x1bba337c7ad0cdd 0x1e6439d46ef8f32 0x1d063cc87408e77))) (q (q (w 0x19ca338c7990ce1 0x1e6434846738f32 0x11e3b580468d23 0x1ad2344c7150d11) (w 0x1c5400346b58e2a 0xce38a8032800f 0x72010c0110041 0x4400f401d8022)) (q (w 0x8602c8020803f 0x7a00ec0590039 0x88c0fd401f80b2 0x1c560658abc83f7) (w 0x294a3acc431168d 0x5dc4a6475d8a1e 0x160c100858a8ebf 0x1dae1e483508ec7))))) (q (q (q (q (w 0x189a3bac2550ef1 0xf407c47998aa2 0x114c08e844e807b 0x212404d88728f4b) (w 0x1ea659088408f4f 0x1502014c0610051 0x50405d47ab8a1e 0x10b428886088f5b)) (q (w 0x17a42f585828f6b 0x13ac02884e68f7b 0x13ae02784ee89cf 0x5042ef853708d9) (w 0x139c20784ed009e 0x1f06281851a8f7f 0x3e23e2c9c310d5 0x2bd43e24a53827a))) (q (q (w 0x2af62838ad28f8b 0x2e2212c4010849 0x1d8c0f440b98282 0x14c2038ad38b16) (w 0x2e9e2cb8582968f 0x11825d4c13d01f5 0xd2c2364bab8136 0x100420583ae975b)) (q (w 0x2ec619f846c975f 0x78c2c34bb388a6 0x2ed612d827c83c7 0x1eba3bac2e50ee9) (w 0x24325dbc611145a 0x2ee627b89e70986 0x13cc03583f511c5 0x10ec24b84930a0a)))) (q (q (q (w 0x25fc39185ed0ee6 0x183425c87b10f72 0x203c32183150626 0x2382189c7f30fae) (w 0xfd411083159396 0x1dd25ddc12b01da 0x240a5dec3011382 0x1ac0808bbf85d6)) (q (w 0x10ec13684970a0a 0x278439185ed06b2 0x9543d8899712fe 0x230c0bc860d0972) (w 0x20e4434888f115a 0x2f0646b87ed1012 0x1f45dd4bc3976e 0x117432184f3010a))) (q (q (w 0x1dcc21d84970926 0x25fc3918a1b12ee 0x277c3d887af0f72 0x221444184b90c1a) (w 0x2f0c44087f7102a 0x2ef44464bbb9782 0x2f045dd88671787 0x22cc2e488b09777)) (q (w 0x2eee32b8bba978b 0x240a5e3c5011161 0x1f4175801700be 0x141422d84f3010a) (w 0x286c3b9843b04da 0xd644bf89e10bda 0x265c3d887af0f72 0x9540bc8611146e)))))) (q (q (q (q (q (w 0x2f2628085ec946f 0x22925e5c66f0e71 0xd6421c4bcd8a02 0x2a145e8c4c3179f) (w 0x21403e82eb1212 0x17b41388a2f0a0a 0xbae12a897f13c2 0x217a3aac58d0ea9)) (q (w 0xbaa5e9c8c3177a 0x2f563fe88210fc2 0x1cba5ebcbbd1171 0xfec5ecc371000e) (w 0x27843ba4bdb802e 0x18044cc877497bb 0x2f625f0c25517bf 0x10e421d835700fa))) (q (q (w 0x2f662828501002e 0x39c07583cf177d 0x266424b8493145e 0x2f643a2874f0e22) (w 0x5c0bc8be10a0a 0x13cc4e3805f07ee 0x1d4c3b7845b08ba 0x18ca5dfc4b917ba)) (q (w 0x1d542914be38b1a 0xfb41f586328eab 0x2f5a5f2c93f06a2 0x1f1a5ebc60b177e) (w 0x28e651c8be78bda 0xbaa5f4c7c715e9 0x25fc2f684390a2e 0x1f5c3f984b917d2)))) (q (q (q (w 0x2f4c5eb8869101e 0xf4c291451784aa 0xfec5ed83bb06aa 0x2f5e5de885a87a7) (w 0x145e28b8beb915a 0x2fb6280850517b5 0x188a5f7c5910ebd 0x3fc0764bf1854e)) (q (w 0x106a5f9c12700de 0x2c4c21c838906b2 0x2fcc24b87610e92 0xac34887430d8e) (w 0x18fc1fb81270442 0x117427984f70c86 0x1d4c3b787c708b6 0x221425c88150fee))) (q (q (w 0x19bc3624bf59102 0x17b4076825717ef 0x116c22e8bed0256 0x2fee18a80ec97f3) (w 0x13dc09483fd0442 0x1f343b686430c7e 0x1f45fc86a51436 0x125c2498389010a)) (q (w 0x25fc3918b130876 0x221444184b917ea 0x223c3ed87f7102a 0x15c228bc5171102) (w 0x1e2e388878b14be 0x145e5dd86570a2d 0x12e424983fb17b1 0x1a7c39189a508b6))))) (q (q (q (q (w 0x1f243e38749143e 0x2efc4344bbb84aa 0x2f4c3058bbb0c86 0x5e45ea87c69777) (w 0x2eec45c885d0c86 0x1f45fc4bbb97d6 0x125c2498389010a 0x1c8c50f8b130876)) (q (w 0x190c5fa87c912fe 0x1fdc44288830972 0x2f66440888f0fb6 0x17b25f5c60f1181) (w 0x2fb65f68bf584aa 0x2fb25fec60f116d 0x124c21c806906ae 0x1c8c4d284b90876))) (q (q (w 0x2fb430788aa97db 0x2fac5fe845b08ba 0x1f1c3a48a1f131e 0x2eec5e086430f92) (w 0x290c4304bbb97b2 0x1884153855110aa 0x20f442c84830c4a 0x10ec21c808306ae)) (q (w 0x2f063f987d7101e 0x140c43085c910c5 0xfdc5e04bd98a02 0x1c043b7898b09e6) (w 0x2f642f686a30886 0x182c12a8bbf0a5e 0x22f25e0c2f90972 0x140428188bb0b92)))) (q (q (q (w 0x2ff6379877497db 0x9542978bed17bd 0x22c25e0cbc110be 0xa9c2a88871123e) (w 0x224c24186250c42 0x10e40418357108e 0x140c5e24bed8876 0x2fb43a28b310a02)) (q (w 0x95425c8bd50e02 0x2174457852f02f2 0x229a5e0c2f91782 0x140428188a50b92) (w 0x9542978bdf178b 0x2efa5e0cbc110b6 0x194a51bc4b9146e 0x219c46f8a3717b2))) (q (q (w 0x1ec251bc255146e 0xbae0bc861105d6 0x1ffc412885f1182 0xbaa3ffca370fc6) (w 0x21743f088210ffa 0x194a3ffc7ff116e 0x18443d885ed178a 0x2f043ff88ab04aa)) (q (w 0x209641380548fff 0x140c44385c91111 0x1d0420d48278a02 0xe241ac8bf30d8e) (w 0x1b245898439092e 0x12e459886a30e8a 0x1d061fb8881110a 0x120c43f84411421)))))))) (q (q (q (q (q (q (q (w 0x2aa43d482a70c4a 0x117427984f70e82 0x12e43a9876f08b6 0x2214441888102f2) (w 0x18923a0c52f104e 0x21043d4c2a70906 0x2c4c21d8aa90106 0x12e43a0897f0bda)) (q (w 0x14bc4138881110a 0x125c5fc84928e83 0x21403e88278e46 0xd5c4bf8a1b0876) (w 0x18444cb87b10f5e 0x220c25c8741111a 0x1f6c3fb8857110a 0xbe45dd87ff1102))) (q (q (w 0x165446a45178a2e 0x2ef43a0c8d10c66 0x13ea3ffc4b70a06 0x188251bc05f00b6) (w 0xbec43e4b138aa2 0x252c03784969777 0xbf437988e10e22 0x1ffc27983f70eea)) (q (w 0x5c4e3812f146e 0x1d4c3b7845b08ba 0x1ffe5ee85050c16 0x1a3a5dfcbe30a39) (w 0x12dc5df4bc18d56 0x1ffc5ef4bbf82f2 0xb8c51747ff84aa 0x190c3e486f70c6e)))) (q (q (q (w 0x1d06281874102f2 0x1ddc5df4bd5896e 0x2efe12a8bd51662 0x271c0758bcb07a5) (w 0x117424b8493002e 0x113450f872308b6 0x141428087c90f8e 0xecc2c443d38a06)) (q (w 0x18d438881ff0926 0x2a543ba88ef0de6 0x32c1e9864311a2 0x13fc281874109aa) (w 0x9545ef81790c16 0x9ba1e9c7ff177e 0x3ac48486a7010e 0x19fc15e8aeb01ce))) (q (q (w 0x1f1c3e786f70e1a 0xc0417286430f92 0x1f5c12a84350a0a 0x17b45f447418fe6) (w 0x9541e988690e82 0x1d06075890287a7 0x12043ffc2a70c49 0x2f2e2a58622977f)) (q (w 0x2f5604386710d59 0x13da1e9c3d317a5 0x2ef442e40bf817e 0x219a1e9c3d31172) (w 0x1dd25e9cbbd176e 0x2f764348bd992b2 0xa6a5efcbd311ae 0x163c4854bed8c0a))))) (q (q (q (q (w 0x2f7a5f9c51d11c2 0x139c159851707a6 0x145e095849a87a7 0x2582353c6a7010d) (w 0x1f3a4b0c5070b4e 0x190c5758bf98cfe 0x20c25c843a97ff 0x300e33886b29803)) (q (w 0xaea602c11f09ad 0x301e387876114be 0x65a394c7290e49 0x6d60db81b502b6) (w 0xa6a604c17504d9 0x10642794c0b815e 0x2a14607c4bb181b 0x304e23a844e9823))) (q (q (w 0x17e260ac6970e49 0x104c2794c178826 0x6240c288e29833 0x3076057846a9837) (w 0x9c260fc42908ea 0x27744f0851f0cf2 0x232c2a588d48cf3 0x232c2808b309843)) (q (w 0x1dd437988d513d6 0x2f7446b84731847 0x2a5a5eec25510d2 0x2f741e94c258036) (w 0x309e0bc867897bb 0x30a641488011219 0x2f72615c4730c41 0x140c5fa4c2d977a)))) (q (q (q (w 0x2582617c60d0f62 0x27ac4324c3184aa 0x219c2398c3110c2 0x2f741e98c2d185e) (w 0x77437386ac985b 0x7c45c88173010e 0xcdc517826f10aa 0xb9412a8625054e)) (q (w 0x184443341f1907a 0x3ac41e847503e2 0xaf415d8aeb01ce 0x1c0c4c7870d0cfe) (w 0x1f243e387cf0dee 0x217c18082e50c86 0x9545ee843507a6 0xcc3cb41f1985a))) (q (q (w 0x2ef40f846ad8b26 0x9fc42a41f197ba 0x1abc31280a5054e 0x5a441e894b08f6) (w 0xaec57580eb01d2 0x1a7c386867f057a 0x1f243e387cf0e06 0x116418082e50c86)) (q (w 0x217c3f987d704aa 0x219c4c883128dcf 0x95442d885f0dce 0x1b9e25c8b068627) (w 0x1dd23cbc4c31819 0x30363e48bdd8dee 0x2616041898514f1 0x242a616c9a10ee9)))))) (q (q (q (q (q (w 0xc4a618c4c50986 0xc4e0f883d3177a 0x2614429847b1845 0x12e4434825502f2) (w 0xf5427e4c23915a 0x308c17588d69867 0x20e443488ad1186 0xf4c18987ed1012)) (q (w 0x1b2c3e741f183e2 0xf4e25f8bce8627 0xfb4020834113f9 0x83421584cb08aa) (w 0x24fc52984b293fb 0x2d5c4fe811b0082 0x18dc319820d0856 0xd417b49fd8996))) (q (q (w 0x18dc319820d0566 0x2d5e15989fd0996 0x229a5e7c8ef0c69 0x25242574c2395e6) (w 0x2f5a4a4c6370c66 0x27f44564b5796ae 0x7c41598b571076 0x2f5e0bc852296af)) (q (w 0x2fce28185af17e5 0x1ac07782130629 0xaf415d826f066e 0x1bdc12a830105ca) (w 0x19fc3e3870d0f92 0x21413743158f9e 0x30de12a82ed186b 0x30e6262815309ed)))) (q (q (q (w 0x3bc36386ef047d 0xaf4137804500d6 0xc041728315066e 0x19fc3e3870d04aa) (w 0x1f2437b8c370f9e 0xb940a68338808b 0xc540bd8044862b 0x1fcc407848f145e)) (q (w 0x1f2437b82e50602 0xc0432187cf0cfe 0x27a64f4826e808b 0x2c4a61dc08315d6) (w 0x20c34c4c3d8906 0x310628188b2987f 0x776077895503b9 0x148a4aac4771625))) (q (q (w 0x2ef4022452386ae 0x20345788822808b 0x27942794af19026 0x310e03e8b189627) (w 0x1a6c4708c310cde 0x30c41ac843e988b 0x311e34b88e1150a 0x86610c821f0361)) (q (w 0x6da624c503119d 0x11b2625c05900ba 0x2812626c47906fa 0x2bc6264c4f86ca) (w 0x20243f682ea989b 0x11ec3ff42eb9072 0x227c4e988d498a3 0x9bc37d89d7149e))))) (q (q (q (q (w 0x3144429808302aa 0x95417282fb10fa 0x2b865988ae098a7 0x262c1ab8755160d) (w 0x28bc37c86fb1246 0x1d3421d475585ca 0x227c0bc875498ab 0x1d5615386250906)) (q (w 0xbac46b82fb10fa 0x8f45424c5790d2 0x1314261869718b3 0x1c6421d8a8f156a) (w 0x278450d898b0ee6 0x55413786f30df6 0x20c17282fd05fe 0x314c45c8c5710a6))) (q (q (w 0x20e440487ed04aa 0x2a3e43482eb11ae 0x23ec13e818b1841 0x188443e87750de6) (w 0x308612a847b18a2 0x60c07f8bf701dd 0xaf418a8339013e 0x1c2c38c827f04fa)) (q (w 0x95437989e111f6 0x1d5443e877505ca 0x1fb42478c211172 0x21a417588d71012) (w 0xb9461d42eb951e 0x2a3c17588530eab 0x6ca022c04504aa 0xbae3438185003e)))) (q (q (q (w 0x1165ab804503e1 0x293a0f8c7c70c85 0x6c1ab8b070732 0x262c37c87350106) (w 0x29e21ccc6fb13ae 0x14144a54a8f9862 0x30862a689ec96af 0x2822629c3570729)) (q (w 0xffc22d4c579442 0x317603e843a98b7 0x317e217847b1839 0x1172630c6c701dd) (w 0x5bc4814c6380de 0x1bec4eb80c498cb 0x2400080c498cf 0x1dc50c40c58016))) (q (q (w 0x31ae20b84fa98d3 0x1172636c5a71191 0x2f040434c6f80d2 0x31c630888069783) (w 0xe5a33ac6750fb1 0x3ba639c41706ce 0x23fa077c12b00de 0x3bc5b448ff8316)) (q (w 0x31de0e7858498eb 0x18443d889e11649 0x31e612a8754964b 0xbb45464c7b8602) (w 0x5bc13842ed84aa 0x2a360bc8bf282df 0xe4a63ec10f08a9 0x43c045439387fe))))))) (q (q (q (q (q (w 0x32061d9858298ff 0x54641c1790365 0x67c2a44c858022 0x13ec1eb84f6990f) (w 0x322609e84b287af 0x2a32645cc7f0965 0x60451e4a8d8b5a 0x32360738496947b)) (q (w 0x13b2647c1cf0575 0xc0454f4c918816 0x1f3c64ac67f1927 0x323625e8c8c992f) (w 0x131464cc0850875 0x1aae35580869937 0x2bd2644cc890959 0x11dc4754c97992e))) (q (q (w 0x327631584ac91d7 0x2f765ee871b1925 0x2b96057847b15c9 0x21923ccc4830f31) (w 0x2ef40228bd30cc6 0x17c02d84f897a7 0xda45b58a08993f 0x317c45a4b6b8b62)) (q (w 0x317e43c884f117e 0x328621584cb08a1 0x249a651c47508a1 0x11c4227492782da) (w 0x42c27b4ca58852 0x3941604ca782a6 0x1a1c3474ca9839e 0x32b633188d49957)))) (q (q (q (w 0x1165e9804517be 0x2f7e2578c7f08a9 0x14b2657c341089d 0x2ed2658c509030a) (w 0x12dc57d4cb38316 0x32de0198742996b 0x117a65cc5070bd9 0x312a65dc0170026)) (q (w 0x260c21e4c4b82f2 0x32f62818b389307 0xbda65fcb571661 0x262c3514cc1841a) (w 0x31c35f875a9987 0x259c63387d4998b 0x260058009138e 0x24c6308893104dd))) (q (q (w 0x165461149678106 0xd4c2274c238b1a 0x331e2db854298cf 0x2b4a664c3611949) (w 0x9641374ad38c0a 0xa940e44ccb80f2 0x8741404ccd833a 0x4e40594ccf84fe)) (q (w 0x138c2e9865a99a3 0x141412b85ec99a7 0x24060b9890099ab 0x335e28282570d3d) (w 0xb6266cc3d106b5 0x17fc1364cdb863a 0x113437b851d19bb 0x333c182869699bf))))) (q (q (q (q (w 0x5e466f4ce184fe 0x86c0b081da99c7 0xb6c0ff82e082c3 0x9fc48c87008437) (w 0x33962f687009233 0x102673c0f50965 0x18cc17982f507da 0x33a64fe84cb0c6e)) (q (w 0x2a5402083ed0c65 0x33b6672827e99d7 0xbd46754cef85f6 0xdb44714ceb85e6) (w 0x2b6e56d853099e3 0x55a579c17b15e5 0x101c2594cf3826e 0x33de2838b6c99eb))) (q (q (w 0x12ba67cc14709ed 0x181c0ab813319e6 0x2c5c48e8a788267 0x33f61ac890299f7) (w 0x152267fc55d0c4d 0x172432a42918522 0x340e2d28b6c9a03 0x2c5a682c4f109ed)) (q (w 0x2f5a537c08314de 0x14144814d079246 0x342e15486249a13 0x260c1384d0d88f6) (w 0x13ea4c1c17906ae 0xc1c4f74d0f8ee6 0x5e41cc827093df 0x344628289088733)))) (q (q (q (w 0x5544abc9570671 0x34564c887c49a27 0x345e0a1813d05b9 0x2b7268cc17915cd) (w 0x144c21c4add82f2 0x3082289c97f0bda 0xc1c13e4d1b8b6e 0x347e0f385849a3b)) (q (w 0x34860bd82ef04d9 0x54c691c2f10671 0x434084843a9a4b 0x41c082843a9a4f) (w 0xc52083cd270672 0x23ec140431585fe 0x34a6050845c8503 0x110a695c50311bd))) (w 0x34be1b58d2d8a02 0x125c17c80e505b5 0xd318c86 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1677910021),(3,1841990940500213764),(4,83570937184261),(14,145138219417609),(15,145140366901257),(16,145140367032329),(20,13423149193),(21,15089787958356128956422),(25,15089778950057228369924),(30,112712425390235),(34,17047027771),(35,14942214005766452543494),(58,15975105562108967944211),(61,43826697249820601424748565),(64,9187532510326904512532),(67,10182981046451145187346),(81,10256632915856673923090),(82,10256777031044749778962),(83,10256777044239291973655),(84,10256777044239291965458),(92,1004420376862851223),(95,1585317648047202325),(98,18790686725),(101,16711917713),(119,1270064574820999191),(131,1531399800871174173),(152,15347970310097510547478),(153,990912326558556316),(165,193519415451673),(171,10805821596),(172,10805821592),(176,1342104577746755623),(181,124825206662251983023669283),(183,1387136175772557332),(200,10846928735012546469922),(201,10847144907794660253730),(202,10847144912193109426215),(203,10847144912193109418018),(218,732949363068065809792615391240),(232,1810577),(238,17614096474918247351157474233877225490),(241,8781713157803979694253),(247,1342104578082299938),(248,27918327870),(250,175924880646176),(253,16107577515),(268,1333126515751460900),(269,855786745484386458),(287,1369121227842879528),(292,97318457409704),(293,131953275027628),(294,131953275027624),(295,131953275011240),(317,25703448608),(320,1860016886029533206),(321,140754602025023),(322,1053961619548086380),(326,140204444623063),(328,71939609680754869964038323),(330,7969876225090996854855),(346,132507057225872),(373,983013855503596981728575774744),(374,169328750338073),(393,3137851),(394,21475319839),(404,139650796044470),(405,1121514519010992287),(409,193520221020221),(422,9445854489602069692568),(429,1459212463857270853),(439,1468220762757857351),(440,1468229558850879559),(457,12101564055897871294532),(460,3136275282793964183572),(489,186923084324941),(491,23622950944),(525,1513254010252525640),(528,114912791199944),(529,131955422773452),(530,131956362322120),(531,131955422757064),(544,1585317651268821061),(545,53881908805682),(548,128657424294033),(550,3449189),(580,1040453574143418569),(590,65289927187904618030112904),(627,139652943790294),(629,1144036915261587631),(632,2892117),(649,1878060974171922482),(651,1558295503815565335),(657,1603340846676647972),(663,140204444598494),(665,124258908332215),(703,2924855),(715,1085497818096042128),(741,1062978720179642575),(758,27985199154),(768,28991832114),(778,66527836299334),(788,1153058407294771353),(792,103916332523676),(802,210015244632123),(819,1582161660512826952449269436645382),(820,968391031162069145),(821,7971749568270409602663292363390980),(822,170428463505430),(823,1787947744971767812),(824,1805962143481249796),(825,14794631044877875544068),(826,12214804485),(827,103916332368027),(828,126038486647647109917327396),(829,1612420071593664610),(830,17180762173),(831,3547457),(832,169328817659940),(835,3252489),(836,3350793),(837,170434436251703),(838,1085497815008977040),(839,14610163604140780027908),(840,14794640053176776130566),(841,14942204997467551956996),(842,15827531609519291531283),(843,14351918195407746891782),(844,1531274456545697812),(845,14610172612439680614406),(846,28454961202),(847,28253634610),(848,13208364209366475923529),(849,28723396658),(850,3514711),(851,14315051718962084749330),(852,3219733),(853,14647093112288856678418),(854,32947139636540034250833924),(856,3252503),(858,3350807),(861,3449113),(862,3547447),(863,3547417),(864,3186971),(865,1062978719843696751),(868,3514715),(869,3547451),(870,59380205125682),(872,3252519),(876,3449129),(877,3481897),(879,3547433),(880,3186987),(881,3219755),(883,186923084324937),(887,3285297),(890,495455339551440964),(891,3449141),(894,15168323635),(895,9445818412972603465831),(897,3449143),(900,100065289953401),(901,3383611),(902,3416379),(904,3383643),(906,136905372827793),(912,210560637960224),(913,3416411),(916,2679109),(918,3252551),(921,3449161),(922,3481929),(923,3187019),(925,3285323),(928,15121510061273519655428371307101732868),(931,1153061708312830127),(932,3449173),(934,187470759477268),(936,486445388631785513),(938,382840057146785817),(940,8523395679380804190360),(942,8892375605649576738984),(943,1603340847884378153),(945,1071985919098699949),(949,8670987648569892716740),(953,3514721),(954,20670013481),(956,169328817618985),(957,136904835915921),(958,1153061708514156719),(961,1022439175902396631),(963,197370860912702),(964,1153061706769293471),(965,562164749229097570219611947317471586861060),(966,3416427),(968,3481963),(971,193519751372873),(972,1121523314298650777),(975,999919528296767686),(976,441403346722037796),(977,1396148323769270310),(978,972894631594852509),(979,8043600154838470156311),(980,1153058407294886041),(981,130857454854342),(982,122609909285015),(985,4058747620859629346866),(986,15772328114),(990,9482711950605160300746),(991,628946084324743185955758473426),(992,195720318378052),(993,1153061708111864030),(994,210019204644991),(1000,23690469486),(1023,1153058408301519001),(1042,981897980142665818),(1043,567647814387152177130372270150166603939844),(1132,8560329690579088072873),(1133,7969961829224420925593),(1134,130857723322565),(1135,8120975410),(1136,14462598659850004201478),(1137,193132550029958606017521565700),(1138,255039224175588326885526994948),(1139,8338914725097725542596),(1140,8338914725097725567172),(1141,9187519002281500098761),(1142,9408897944465281007823),(1143,130307899752592),(1144,12433456811741953523718),(1145,8523817015),(1146,186922681532441),(1147,170428262178854),(1148,8120885318),(1149,3383607),(1150,3088695),(1151,4464575970687882510377),(1152,22970955757850095071051780),(1153,188180185409898270404082974724),(1154,1724192996495801852780723050692612),(1155,129758144454826),(1156,1751918947952803844),(1157,14499483139698522718212),(1158,1582216129875072045039775274549252),(1159,140204444467390),(1160,1067482316988178576),(1161,121510733119632),(1162,128657424261157),(1163,129208120131762),(1164,2287666511357552017428),(1165,1148540515224240272),(1166,2810197),(1167,11437445230550093021225),(1168,11437373172956055093273),(1169,3481957),(1170,486442641530626098),(1171,169335864860722),(1172,1148548761293119647),(1173,3481959),(1174,2941239),(1175,255041945107304749733985255428),(1176,66524480421908),(1177,3088741),(1178,140203907727582),(1179,140203907596495),(1180,27717001271),(1181,486445390779555913),(1182,7010609527555657932954),(1183,17181548747),(1184,1148554810352320734),(1185,1076469725167599760),(1186,140203907702929),(1187,1724912746170343449),(1188,9445732885817544294544),(1189,1769933346462285828),(1190,195720318345252),(1191,1603335349118509092),(1192,3383655),(1193,31133455732197361558257684),(1194,1153058409308414153),(1195,66524614721568),(1196,2531449),(1197,1148550411701772433),(1198,1040449725718405270),(1199,188023401275471),(1200,69826169856050),(1201,3137879),(1202,572017631654625342),(1203,544982288182951961),(1204,20670013445),(1205,9187564044874977255511),(1206,195719982514212),(1207,229255087161380),(1208,9408825884121859932310),(1209,2924665),(1210,1044953875101589649),(1211,3383679),(1212,25301082174),(1213,69827109437502),(1214,2924853),(1215,3416405),(1216,999917878962200774),(1217,382846103856685076),(1218,414377898318004249),(1219,2924885),(1220,196268530368532),(1221,3514709),(1222,13208364211565834723401),(1223,3449209),(1224,3137657),(1225,3407993),(1226,463921344993206345),(1227,66526628192324),(1228,3547445),(1229,66524480421924),(1230,8080642293666678038678),(1231,1607807609510068232),(1232,2548021),(1233,968391031161823382),(1234,22817710085),(1235,1153058408234655928),(1236,1121523864994226360),(1237,3137845),(1238,1153061708514517182),(1239,27717001326),(1240,1058466323385409690),(1241,130306155331784),(1242,20737441842),(1243,195720318345257),(1244,27717001278),(1245,1720563082667417679),(1246,8523817022),(1247,1058466873409683610),(1248,20737679422),(1249,25636626487),(1250,2629943),(1251,8053252101),(1252,1144036913717887150),(1253,3219739),(1254,170428463505446),(1255,170432825581606),(1256,8117540287063797637321),(1257,1153058409979502793),(1258,66526292525078),(1259,3514649),(1260,4685968450061441941540),(1261,23891599365),(1262,3416421),(1263,8523817070),(1264,3416373),(1265,2302073),(1266,210015244394575),(1267,1720568580225490976),(1268,176475643199508),(1269,1153058409979633880),(1270,8781695141208057897161),(1271,22885163063),(1272,8120926233),(1273,927846537807249552),(1274,1153061707843354831),(1275,1153061707843297487),(1276,441400596197990425),(1277,1148521271623344282),(1278,1153041915425800336),(1279,8781695141208057634985),(1280,1121523864993988761),(1281,196819494158374),(1282,196819964190790),(1283,3137893),(1284,210015244574799),(1285,66527366266918),(1286,153933305774088),(1287,23892639749),(1288,441403346721996836),(1289,71939794188723605458084010),(1290,4685752240441661882376),(1291,1603418372716699653),(1292,1121517267924459668),(1293,3383639),(1294,414379000178720788),(1295,3449175),(1296,25703407686),(1297,69824827408446),(1298,572013783363952702),(1299,2892119),(1300,27716673606),(1301,2531625),(1302,27717001275),(1303,169328817692708),(1304,1071984270165958695),(1305,210015244632119),(1306,23624130592),(1307,2883601),(1308,572011032705687602),(1309,1396207697866973234),(1310,1071983720074371111),(1311,8892375605650315206863),(1312,66526158290964),(1313,51509674140279809373858833862454460420),(1314,8892402627248079315110),(1315,8781695141208057831625),(1316,77380661380308926490812592),(1317,8191340772507713487006),(1318,1017928976788938903),(1319,10330505466592283009044),(1320,77380144830941916288123055),(1321,122608030023835),(1322,70126220762173494508462216),(1323,1117025214779031651),(1324,1153054010053722256),(1325,999920078253891738),(1326,169881795051556),(1327,7017978669840536462358482102829060),(1328,274854729019061305799199555590),(1329,196269000269892),(1330,1148554810352271576),(1331,13758865594),(1332,1387155418501234713),(1333,15705358435),(1334,188023401275465),(1335,3210116307782828703769),(1336,846779546229620799),(1337,1751928294875381764),(1338,66527702040644),(1339,1603340847549161545),(1340,186923151433753),(1341,1071986469458731210),(1342,13134982580128516423765),(1343,25234964625),(1344,169337474662436),(1345,1603335349118509097),(1346,14315015698961427202052),(1347,8781690634857973596329),(1348,153937332346902),(1349,17249067153),(1350,484583194241461855984767061255241351610372),(1351,118789505945937598170136580),(1352,20670013476),(1353,569512868125832848445834412073),(1354,121510330466448),(1355,153933305790472),(1356,896368328881499161192219394090),(1357,210015244607591),(1358,175926021677088),(1359,175926021677081),(1360,96723474268936069720817689),(1361,1720514705363918951),(1362,170430141227039),(1363,169334790389810),(1364,12483739699),(1365,170427993604118),(1366,1441185969645920293),(1367,881490688116048706595696951364),(1368,1582216129875072058551673668288516),(1369,153933574250518),(1370,175925887369241),(1371,1328580582979977220),(1372,4685968424769788723238),(1373,572017629506977830),(1374,1612358492768493606),(1375,9408767324130752315536),(1376,14094524594),(1377,2547993),(1378,136905372786872),(1379,169337475473444),(1380,195720251088973),(1381,13208332681418425950249),(1382,12617359453),(1383,1396148323769270294),(1384,11437373171306787651609),(1385,8781708636061336756398),(1386,136904835408017),(1387,13208440772759500111942),(1388,1396149973305188374),(1389,1544791303614152742),(1390,66527702114345),(1391,42540448193914465113535449317458182318),(1392,59380204978212),(1393,572017633064140836),(1394,9187446923243293974664),(1395,66527702040612),(1396,140203907711196),(1397,175926021685273),(1398,1441221703773937689),(1399,140203907711164),(1400,1121476027580071960),(1401,195720318378029),(1402,25636626491),(1403,441403346722037801),(1404,17181802557),(1405,15839494205),(1406,8191340775257029468319),(1407,124258908324022),(1408,544989436686442532),(1409,999919528095400138),(1410,9187564047075007660208),(1411,186923151433801),(1412,8707921670763829485747),(1413,136904768102509),(1414,9445818464107142709424),(1415,1400997),(1416,14228299921),(1417,1720568580225597519),(1418,8120885270),(1419,188022327271449),(1420,66526628192276),(1421,1414164371814629402),(1422,3088727),(1423,1148540514955804816),(1424,23623073817),(1425,6174711833),(1426,66523809259540),(1427,115462077104310),(1428,50583373799449),(1429,195719982514217),(1430,169328817545236),(1431,140203907670238),(1432,27716763698),(1433,2810167),(1434,1612349146650828835),(1435,210562651430980),(1436,3615944684551599964201),(1437,3449191),(1438,3137895),(1439,3137847),(1440,69822679760934),(1441,13208364209366475661353),(1442,1387155417830031385),(1443,8781708649257959547066),(1444,1121523315238314129),(1445,195728975347780),(1446,66526628192329),(1447,24093122670),(1448,77380440019383342121746608),(1449,1121528814340202641),(1450,8818439988574923710608),(1451,1769969080590188548),(1452,136349173669998),(1453,131957302050973),(1454,195719646969897),(1455,3800470670434248237076),(1456,69827109412967),(1457,14832050201),(1458,572004985123258393),(1459,15385354707098933878834),(1460,11585127268431583174682),(1461,572013784102199369),(1462,495452590436966470),(1463,495452590436966473),(1464,1612349146651091017),(1465,8523251547150365376681),(1466,196819964190758),(1467,17249018001),(1468,9445854494547388653679),(1469,999919527893983386),(1470,8670987643621889065156),(1471,855786745484230699),(1472,124259512541362),(1473,1148548761561784510),(1474,8670825501939333439642),(1475,200569863221943473470368251910),(1476,1148547113099706558),(1477,7822104082230603603991),(1478,9187383865151929393302),(1479,14228349077),(1480,1396146124410462255),(1481,1396207703839662130),(1482,391851654179504153),(1483,13503516617595767341102),(1484,8670825501939333480621),(1485,8228103644170304241823),(1486,8154316667875466035357),(1487,9445818463007429746864),(1488,9445818460807802511536),(1489,8523251548799699968169),(1490,486447589332951090),(1491,72846562340430664325890192),(1492,122610177507483),(1493,1540278906014588953),(1494,1022435877099028630),(1495,8560293671679284551816),(1496,972895731106488470),(1497,7969961830874493403284),(1498,1396149973305188390),(1499,8523817019),(1500,4259921471595192253195511474854563887703965700),(1501,1144014369366466619),(1502,8523309097),(1503,1153058408100192409),(1504,1703910586891928834940339568640004),(1505,1116994970693074985),(1506,1148549310846885972),(1507,126458199302230),(1508,27985240114),(1509,1153058409979633848),(1510,126458065084500),(1511,1153050709840855184),(1512,22817710157),(1513,139649252057147),(1514,207984203502536376595909754884),(1515,195720318058537),(1516,8120655913),(1517,30830375736082308503060484),(1518,69822948122649),(1519,67103500542409781875867800),(1520,6577152041),(1521,17181671533),(1522,1153045763515326662),(1523,25703497778),(1524,27918327867),(1525,206724830806106),(1526,1022421581367271574),(1527,1603340298128564265),(1528,1153058409375260825),(1529,3969705527226055608408041352943449498923876356),(1530,27985199163),(1531,1274537387451531268),(1532,3137857),(1533,1582171564033141253508066162376710),(1534,27649335337),(1535,69823149604889),(1536,186923084324889),(1537,1256522988942049284),(1538,995415378645057725),(1539,571692156717827249231937126173444837261316),(1540,1387141673934757929),(1541,7932955736791659724953),(1542,25703178281),(1543,193520154026057),(1544,960747859315217389068165971972),(1545,8117535783464170193049),(1546,11990734953972924284934),(1547,9445818464107209556049),(1548,23624032348),(1549,2089281320215179205195035031158788),(1550,8191327264458147291289),(1551,999917329071923353),(1552,8892402627248079429833),(1553,13135167278297752698916),(1554,1261048030589820950),(1555,126038486647647109917327401),(1556,4665206772184756009858194104090628),(1557,1153058409375523029),(1558,20871340073),(1559,8121049147),(1560,14499559723433250127876),(1561,1585317651537240096),(1562,1387155418501234717),(1563,169330495414301),(1564,23623016477),(1565,382840057213894681),(1566,1153058409308299417),(1567,1531274456545697817),(1568,128657222557782),(1569,66526628192275),(1570,20106297634195713368567625790391369732),(1571,462798143642073377909074563627525817286660),(1572,136355146301539),(1573,19864559633),(1574,8523364151435908800665),(1575,196825936937063),(1576,1153058408234410137),(1577,1477227411921223688),(1578,414377898989207572),(1579,572013783364001862),(1580,117268608628417157407047684),(1581,188023938146383),(1582,186923151433747),(1583,75264487708014647781539864),(1584,14757800599428658323474),(1585,188022327042067),(1586,1541572080993838901906272013041668),(1587,990910679573217349),(1588,1121517267924459541),(1589,193519348686880),(1590,9150620958301275152491),(1591,188022326992915),(1592,25234964487),(1593,1477228511835529224),(1594,6369374852115496924540640952549399),(1595,1071986469458690091),(1596,46733405413401),(1597,69824693100569),(1598,8117526774614708166811),(1599,10403119253),(1600,1071986469458690123),(1601,162730472685576),(1602,19864559623),(1603,8781690634857772146863),(1604,990912328639266975),(1605,8117553796212875002005),(1606,190221618995229),(1607,11585325427914766245938),(1608,1144036915529965726),(1609,175930383753241),(1610,238052790722585),(1611,8523309081),(1612,186923151433757),(1613,22817710109),(1614,9482693929058885583050),(1615,23623073809),(1616,120411020501140),(1617,8117535783464169840788),(1618,990910129817329860),(1619,23622557717),(1620,11585325479042056937522),(1621,9777116656828877504516),(1622,141304291860606),(1623,990910679573217483),(1624,1612349146650714147),(1625,11437445230550361497641),(1626,15838453821),(1627,12433447803443052937220),(1628,229255355883570),(1629,22951944199),(1630,3947986077878371893289),(1631,15238780547026644942852),(1632,130304812990620),(1633,22884925490),(1634,1544752266052026376),(1635,8892389116999288766630),(1636,990910129817362633),(1637,169328817414163),(1638,75264192600692997936677000),(1639,1396146124410445846),(1640,100065961246871),(1641,1148544913002586302),(1642,3416099),(1643,3448867),(1644,1459212463790161989),(1645,9408686257138436554922),(1646,169331434946596),(1647,231454445895716),(1648,963211045192985788600021024774),(1649,231454445895721),(1650,20871659570),(1651,8117553796212875288733),(1652,1153041915425890448),(1653,9445692340774500786320),(1654,441386852034166806),(1655,441385202766725142),(1656,17115575191167699038926681480905146372),(1657,14966595740),(1658,8228238769203099328666),(1659,495454789795766342),(1660,23623639132),(1661,414379000178597913),(1662,1724175665335251888982071854546948),(1663,1121515067961442473),(1664,1153061708111863998),(1665,1076416942367760454),(1666,22884876320),(1667,233653469216809),(1668,245135098992517561557031370756),(1669,1153058408301404313),(1670,1153058408234295449),(1671,28790358048),(1672,1751954682080706564),(1673,66524614721561),(1674,102266796236921),(1675,1004406083547381919),(1676,66527702040617),(1677,8892389116449197318345),(1678,1396185707164614694),(1679,8781713157805590405295),(1680,20669939757),(1681,175926021455901),(1682,21475344413),(1683,186922681475101),(1684,188022327271455),(1685,8121049138),(1686,56630687875122),(1687,56630687899698),(1688,945890769034245238156711133275)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2108816,get4 s2108816 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2108816 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x132c699c42b08a9 0x3241c8841a9a6b 0x34e62d686969a6f 0x2e5269dc1a10a91) (w 0xe625cac18b06d6 0x2f8c28d43998106 0x20c3a68a7897c7 0x1adc50d845c8e9b)) (q (w 0x34f60aa80830186 0x2a7269fc5530c4d 0xd9c22d4a9d85f6 0x30d61788c3486cf) (w 0xb7a6a0c17518c9 0x2f243804d4383d6 0x351611a832e9793 0x242a6a3c90b0d5d))) (q (q (w 0x12e427b4d498f2e 0x76655801c9a97 0x33ba655c1e705c1 0x54c4ab4cef84a6) (w 0x27c22e495785e2 0x1d603e80749a9b 0x9b26a7c19b0a8d 0x3022556c2ef155a)) (q (w 0x1f244e14c0985de 0x354e33189ea9aa3 0x17b26aac36b0835 0x85419b4d5784be) (w 0x58c0ad826c842b 0x85610e82149ab3 0x17b26adc0af0561 0x6041504d5d84b2)))) (q (q (q (w 0x358611881a29abf 0x195a6b1c31d0cb5 0x92a6b2c65b0bd2 0x4a43214d67844e) (w 0x173c26f865a9ad3 0x35b620785829ad7 0x154c6664d6f895a 0xf1c2dd8582999b)) (q (w 0x35ce32f86569ae3 0x19526bac30b1219 0x12dc5f14d77863a 0x35e62d3864097c7) (w 0x5e44c185ff129d 0x35ee50f845c9307 0xa826bec5b90ca9 0x9543a84d7f8162))) (q (q (w 0x5dc0d84d8185ca 0x13742354177847a 0xbbc0bd82729b07 0xd5c4c489829b0b) (w 0x262632f86549307 0x347a6c3c65f1359 0x260a6c4c50d0b9a 0x26c0614d8b8106)) (q (w 0x5cc12b82709b1b 0x19bc0fc868e9b1f 0x17fc12c8d270a3a 0x5e46c7827104e6) (w 0x364604c845c9a4f 0x364e0c482190a59 0x23840d881f31215 0x1d7c6324d959836))))) (q (q (q (q (w 0x364c6ca4c65929a 0x31962808d4118ca 0x15226cac3591201 0x266a6cbc50d0b92) (w 0x140c508499b84a6 0x7f60fe81e89b33 0x22a6cdc47f01b5 0x113c22a8d9d88fe)) (q (w 0x368608d808a9b3f 0x44c16e4da388aa 0x1a140104da5823e 0x5546c280c9151e) (w 0x15c3e98a8f8106 0x22c465988829b4f 0x34b61298d2c9967 0xeee1dd873b0d8d))) (q (q (w 0x21461c84f10875 0x10ac67a8a5a89e3 0x145628a8cdc8e77 0x15267ac1410165) (w 0x2f2c43a4da99026 0x36ae0cd85429797 0x337428f4dad8a9e 0xad266ec44d0dee)) (q (w 0x36be31b863305ea 0x124c096810317f5 0x8845c341038936 0x190c58984f3025a) (w 0x1dcc1ac8357092e 0x277c4cb872312ee 0x18343d887af0f72 0x3b413085ec970f)))) (q (q (q (w 0x2384363866f16ae 0x40411086910d36 0x190c1fe812d00d6 0x4b63918493092e) (w 0x2fee1f7811f0081 0x36c62148473089d 0xdc26d9c6c90f99 0xffe31f845b07fe)) (q (w 0x358614e8d610535 0x15646dac2a50c45 0x5e452e87749b6f 0x36ee2ad88329b73) (w 0x36f6505836b1036 0xd0c25c84ad1049 0xa541a983410872 0x124026881f08b6))) (q (q (w 0x57c67843438096 0x116c1108099012a 0x190c22e89df0bda 0x14043f780570fa6) (w 0x1ebc50d89770f62 0x106c27d415f8c1a 0x14040af851e9b7f 0x319c30687b113ba)) (q (w 0x1342778343085a 0x25fc31e84590092 0x18343d78a1b0f62 0x25d42ad866482bf) (w 0x2044514836b1036 0x319c28f863d02f2 0x11146cd4c678a02 0x117414a881b0122)))))) (q (q (q (q (q (w 0x18c030845b14da 0xd4c5578832888b 0x11844ef82950b4a 0x2774280806700ca) (w 0x18343d78a1b0f62 0x36f4497881288c3 0x147c0bc88110546 0xa5440d835312ea)) (q (w 0x384514836b06da 0x111463384610122 0x182c0af880d0686 0x18c03080570fa6) (w 0x13402484ef0a02 0x25fc4ee84590c7a 0x18343d78a1b0f62 0xd9447c415f83a2))) (q (q (w 0x19c03083af052b 0x11862a68832888b 0x11160af882b088a 0x20aa47cc0bb01c1) (w 0x319e0af8aaf8a1e 0x1f4c04f8277197d 0x96413842778fde 0x2044337817900d2)) (q (w 0x204c2a4819d19aa 0x238434d836504ee 0x15c3e9836708b6 0x169409789e10fde) (w 0x286c321863f0442 0x1ec4633881b162a 0x18343d78977088a 0x5ba0afc15f1056)))) (q (q (q (w 0x2e4c06d416f84ae 0x9bc0b68077038e 0x19403180611336 0x23ec3d889e104a6) (w 0x190a13bc60f0f5e 0x27743a9444597ce 0xa344b588229727 0x32fe03b80c898cf)) (q (w 0x1ddc6deca1b14d9 0x1634411851b1b83 0x207c1ab8633051a 0x20ac40d8345089e) (w 0x13fc41989eb0aae 0x370e31080cb0c06 0x163428d89af0eed 0x32c27f863316f2))) (q (q (w 0x207c1ab8dc31076 0x155c40d8345089e 0x20cc31080cb0c06 0x2de63908646935f) (w 0x9ea6e1c9b71021 0x2ddc4d74dc582aa 0x371e1a28454935f 0xd2c1d54dc98c06)) (q (w 0x20ec2d28ae29b97 0x24544ad8b531616 0x26bc27f850d0a96 0xa3456f4ae39066) (w 0x194025804d0cc6 0x2b7e571883300ce 0x1942ba86630bf9 0x17da2bac83300ce))))) (q (q (q (q (w 0x2b7c2ba8b0b8b2a 0x15d6419806700ca 0x2b7e03380651615 0x208c4b5836b1a06) (w 0x20cc4d784ff0aea 0x18ca2bacae31056 0x26bc30c80cb0bc6 0x19458688330aea)) (q (w 0x15d44d7861900ce 0xa3455145759066 0x20bc571882b1066 0x253c411877712ee) (w 0x13fc2ba891512d6 0x372a2bac833135e 0xd142ba881b0aae 0x20cc0338061103e))) (q (q (w 0x2a8e28884488aeb 0x26bc06585751b92 0x1ec44ee8b5c8aeb 0x1cfc20d49af8c1a) (w 0x2c2e65b841a95c7 0x15ac31f4b0d820a 0x2a8c2274cb78926 0x2a8e0e8860308aa)) (q (w 0x24ce30689330a3d 0x6ee15081bb0535 0x68a551c3451545 0x68e292804b1b76) (w 0x340e4a685111229 0x36ee30687b113ba 0x240a6e4c575106e 0x10f41ef808500fa)))) (q (q (q (w 0x14640fb81730872 0x25fc3f780570fa6 0x2a8c40f860d0f62 0xcda28cc575106e) (w 0x1a3c17c8dcb83e6 0x21403e866f0542 0x9cc1ac8cd51026 0x1f4c28c89331336)) (q (w 0x181427f87ef00ae 0x1eec33f87b113c2 0x20dc551881f0c1a 0x163431d82e30aea) (w 0x68e0d18dc903a2 0xea40d1809108b9 0xd1403380610756 0x208c30687af1436))) (q (q (w 0x68e1a58575106e 0x286c0d18a6d1035 0x20dc411860d0f5e 0xd2c1d441a38aea) (w 0x14661a2806700c2 0x1ec44bf88f51019 0x20dc551881f0c1a 0x2ba441d499b8aea)) (q (w 0x9fc13b855f060e 0x204c0bc82531022 0x18ec171899b015e 0xd5c236858d0122) (w 0x206c1a5894f14ee 0x1ebc4ee88fb0a32 0x180c27f860d0f62 0x1494551881f03a2))))))) (q (q (q (q (q (q (w 0x9de0d18575106e 0x24540fb85690d59 0x1f4c4a78a770f2e 0x1ec44ee84ff00ae) (w 0x9dc30687b90ee6 0x15d441b8aa3103e 0xc2c0f98bb88a33 0xb8c19c833d0612)) (q (w 0x15c3e9858d0c76 0x5543dd867f0fde 0x146440d8479101a 0x25dc3dc87731872) (w 0x2a8c40f860d0f5e 0x20dc13b81a303a2 0x1ec44ee8d030aea 0x15d441b82770c1a))) (q (q (w 0x20dc6dd82768347 0x2ba441942778aea 0x68c41d82770b1a 0x12b20d1caaf03a2) (w 0x16cc32042778792 0xc2c47045198612 0x15d63f780570612 0x266e50d89771375)) (q (w 0x2d424ddc4330c11 0x2a8e03380650b7e 0x1172557c1811399 0x2ee63218b51825e) (w 0x14ca681c25304dd 0x6940e14dbb8346 0x287c6a84dc98aa6 0x28cc4094d51962e)))) (q (q (q (w 0xaa45a2880c9b9b 0x6040e381cb02da 0x1940308253139a 0x72a5a2c7030dee) (w 0x24840c0880d0552 0x1940308253139a 0x71c4938a189b9f 0x373c0c0881f1046)) (q (w 0x18412989cd168a 0x1c0c37b80cb00ca 0x156440983070f92 0x165431949279066) (w 0xc1c4938640968b 0x26446e649279026 0x249e4938dcd906e 0x2c126e7c9c31025))) (q (q (w 0x169438488370ab2 0x19c0328833124e 0x249e5a988328e13 0x263c30788370b4a) (w 0x1bfa582cdcf0f92 0x20aa37fc8330cc6 0x183c41b86ff160a 0x2c166e787c9131e)) (q (w 0x20bc2c6850313b1 0x354c2db85fd122a 0x1945a9854b0cc6 0xc1c4ecc83300ce) (w 0x1f225a9cb051026 0x1e1c2964d539af6 0x1e1e18385010316 0x1e1c4158b531b99))))) (q (q (q (q (w 0x204c3848811160a 0x98c02288168e13 0x183c4ec8836960b 0x276632087c9131e) (w 0x207a5a9c42f0a65 0x10bc21488251a96 0x352e0258049009a 0x352c6dd8c93102d)) (q (w 0x1f343e787730cfe 0x116457881550c82 0x25ec41b870904ea 0x130c6328da69af7) (w 0x20345918d91012a 0x117461c83430906 0x1fbc02b87d3086a 0x20421a1c81b0196))) (q (q (w 0xea42ae835316ba 0xd0c40f847d12ea 0x20ac280806700c2 0x13402484ef1046) (w 0xd941b6881b0c7a 0x2cec3b98a6d0a56 0x1aec36c86f7143e 0x1f243e6844d0e92)) (q (w 0x20dc6bd88230c8e 0x2764415850112f6 0x25d621686088687 0x1c24131897b8346) (w 0x2d762148dba93b3 0x208c57881551a95 0x20c2618d2695e3 0xa9440688111646)))) (q (q (q (w 0x1174048829b054e 0x1bdc50f877315e2 0x1f243e6844d0e92 0x276440f86090c7e) (w 0x68c3f780570fa6 0x1c2413182f904ea 0x2d641a18301102e 0x2b7c2c682848687)) (q (w 0x20dc03380650bee 0x2c144bd8484850b 0x18f4142854f0a9a 0x116438483430b4a) (w 0xa16419883702be 0x8624bdc30b0c85 0x8662a7881102f2 0x12e441283c90b05))) (q (q (w 0x140c2c68513105e 0x1344a785230bfe 0x27740d1804b0092 0x209661088328a27) (w 0x144e0d185131036 0xd0c2d281a31049 0xe4e20b8392904b 0x2a140fb8b9714ed)) (q (w 0xe4c01586970f3a 0x209440d83570f2e 0x15c3e98c390a26 0x1ec44ee85250fde) (w 0x1ee43b987b70e6a 0xc2c1a185a50c1a 0xe4c5ae881e8727 0x20dc3848301102e)))))) (q (q (q (q (q (w 0x25dc32182851046 0xa1641b860d0f5e 0x20cc417821915bd 0x1edc36d82850b5e) (w 0x20dc1a185a50c1a 0xf7417886ac8433 0x5e468c896d04e6 0x1dc1518d851022)) (q (w 0x15c3e980db01c2 0x2774280806300c2 0xa1630687b113c2 0x7dc2ba8c391a91) (w 0x207c5808a77137a 0x1f4c23c84751036 0xd0c2d8850100ae 0x1ee43b987b113ba))) (q (q (w 0x20dc10c882b0c1a 0x20dc38480af050a 0xd0c10c882b0b4e 0xf7c1ec84fc850b) (w 0x7cc0fc833c8727 0x144e4bd869683e7 0xe4c0f985930f26 0x16c42d387ef00ae)) (q (w 0x1ebc4bb83430b66 0x20340aa87bb0cfe 0x18343dc8773050a 0x15d641b82191056) (w 0x18343d7897712f5 0x329c69b4709906e 0x1c24478815509f6 0x16cc2d887ef00ae)))) (q (q (q (w 0x1ee43b989d70686 0x15d428d8285101a 0x20dc30687b113ba 0x1c2610c882b0a02) (w 0x1f4c38485131509 0x16cc2d887ef00ae 0x7d43d789770686 0x1ec44ee8575129a)) (q (w 0x19fc142880d02aa 0x864415860d0f76 0xf6c61941f5906e 0x5542ba851b03ea) (w 0x27742808285101a 0x18343dc87730f62 0x7d641b82191056 0x207c2618359132d))) (q (q (w 0x116c1b5881b08fe 0x286c1eb8155101a 0x18343dc87730f5e 0x156c0bb8810850b) (w 0x116c294836b1036 0x54c0a68697150a 0x144e3f780570fa6 0xac3a18d5508b5)) (q (w 0x25dc4bd87ef00ae 0x57c142851309f6 0x1edc36d87af1436 0x16942d3882f15be) (w 0xd0c2d885b31066 0x20ac30687b90ee6 0x7d441188370432 0x57c37f834282bf))))) (q (q (q (q (w 0x65e367819683eb 0x57c0fa89271055 0xeba0afc3430b4a 0x94c49041f5867e) (w 0x14044ee851a8433 0x112422a42858f62 0x144e2df8a448687 0x15442bac65d0c41)) (q (w 0x17b43a946ff88fa 0x60428988328e13 0x20960af883b0346 0x36ea478c2f91541) (w 0xb6c07d80b5085e 0x2a7c19c881705c6 0x55405e8049006a 0x249e0af883b11e2))) (q (q (w 0xe44347817b0a3d 0x15c3e984fb07ae 0x65436786d116ae 0x2acc03c8927043a) (w 0xa8404880c3018e 0x275c3b9867f11e2 0x1ec43dc87bb13ba 0x1fbc3e981550c2e)) (q (w 0x206c13a81810a4a 0x6560af883b104a 0x356410a8ab70321 0x1eec4f0867f1996) (w 0x205c17286110f62 0x1fbc3e9819504c6 0x1dd440b419584ea 0x197c31b421d84c6)))) (q (q (q (w 0xbe419c82e31066 0x31c048821d0542 0x1eec4f089d70cfe 0x55430b87b10f72) (w 0x57c41d818103a2 0x209440d81950036 0x68c3bd8542832b 0x6560ca88370302)) (q (w 0x65410ec5bf1065 0x20ea0cac15f1076 0x147210ec15f043a 0x208a3bdc50502b6) (w 0x238a40bc42908b6 0x15c3e980970126 0xe5c20b8a970fde 0x1edc3dc873513ae))) (q (q (w 0x60c0c3801b0c26 0x153c2a58811106e 0x15242a183651066 0x206c0c081a3043a) (w 0x24e0ca8813104a 0x24520c1c6611545 0x1b6c6414187922e 0x6c04986130f6e)) (q (w 0x7440c3844e8127 0x6562748652830f 0x1340c384290856 0x61e0af883b0092) (w 0x17ec2a780931021 0x20dc2df806700ca 0x197c0af883b0306 0x1ee2049c15f1076)))))))) (q (q (q (q (q (q (q (w 0x20ca10ec6171a1e 0xd0c22740938126 0xd7404584548687 0x74405e8035085a) (w 0xd0a412c0931036 0x17da478c42d06ba 0x20cc2c685bf0a9a 0x20ec03380650a3a)) (q (w 0x25cc0bc850302be 0xec22fbc0931036 0x1544411808103ea 0x20603380611692) (w 0x20442aa895b1065 0x20bc04088370bee 0x24c40d815f1076 0x206412881f0106))) (q (q (w 0x11840d183770a81 0x2042e480931036 0x188a040c15f1076 0x155c53e409395aa) (w 0x1c54633858d14ca 0x7d60af883b128a 0x29dc230c58d15d1 0x20ec040882b0a02)) (q (w 0x17de40f883302be 0x11860af84611075 0x5c40d5807b1419 0xd9440885310ebe) (w 0xd4c1d883a90ab6 0x11844a6851b122a 0x19c03085f71036 0x24ac4a2882f1592)))) (q (q (q (w 0x184c3dc89d70f6e 0x20ac28081f5106e 0x20cc0af883b0102 0x23c203dc1d1103e) (w 0x7440af883b128a 0x194c2d28b6e82e3 0x10a4215882309d2 0x206c28d83530686)) (q (w 0x197c319858d02e2 0x12402681d1128a 0x20ac280815f1076 0x1ee03d88330102) (w 0xce419e8217047d 0x20ec32e8a7e82e3 0x1ec49187b702be 0x208c6788baa83eb))) (q (q (w 0x1dc041881f1432 0x204c129830504de 0x1f4c0b98093054a 0x20441587ef00ae) (w 0x332c0fa87771436 0x15e03d87811332 0x20c304842d103d 0x68c136827304a2)) (q (w 0x5e402b88108103 0xcf410b89990102 0x74431b82e30672 0x20dc3c0867f02aa) (w 0x1ec49187b70c1a 0xdac411405783ea 0x207c1a188170852 0x163428d8a7706a6))))) (q (q (q (q (w 0x20bc28181d10c66 0x1ebc50d87b113ba 0x57c41d89450c1a 0xec42ad8dc280f7) (w 0x146c28e8353122a 0x1ec40d86330b1a 0x18430687b113ba 0x20bc28181d100ce)) (q (w 0x1ee0af883b128a 0x24542278607030d 0x29dc28e8353103e 0x183c3d889dd0a36) (w 0x2514417850303a2 0x19c2df85f90b1a 0x256c2a6881b00ca 0x1ec415815f1076))) (q (q (w 0x2b62033c8371066 0x10bc4b8407b85f6 0x20ec54580668103 0x18dc5bb806782be) (w 0xdc01a826305ee 0x732049c0670196 0x18402582a91b92 0x19c02b880d00ca)) (q (w 0x60c68085a28097 0x12c40887511056 0xe417b82c502fe 0x24c1288037006a) (w 0x18dc17186330b1a 0x32c0af883b0cba 0x25f4517403580ce 0x2b4a01bc17917ae)))) (q (q (q (w 0x178c0ca4039868e 0x112458886210856 0x68c3048049009a 0x25140658633006a) (w 0x57c41d8833051a 0x2ec06d403580ce 0x12401a896b0ffe 0x15c406806300c2)) (q (w 0x20cc1468823128a 0x1974033815f1076 0xd60af883b00ce 0x126131831d0531) (w 0x2ac2025c01b036d 0x1dc527404d829a 0x1864f08a2e80af 0x152031c03513e5))) (q (q (w 0x1965238055806a 0x36b2033c26319b5 0x180c5d640938b86 0x57e2838ad68197) (w 0x30a20c1c40f168d 0x10b45d941878fca 0x68e00a8c1a832b 0x33c20e8c63d17a5)) (q (w 0x346ca41f5802e 0xec60068d408687 0x11262eb80530bb1 0x118601a810f0081) (w 0x29ba2ebc59115e5 0xd458f45d984a6 0x1c5611980548bef 0x11723e9c13f1285)))))) (q (q (q (q (q (w 0x2b0c06147ef925e 0x26c04181551242 0x8d42ed480d84a6 0x204e2e886549023) (w 0x205e27185cf0ca5 0x162a409c3231025 0x1af4521481b839e 0x207e221860106da)) (q (w 0x56408a802301bd 0x66414c415982ae 0x20960b989049047 0xc9a415c5010a35) (w 0x5e442b482f827e 0xd5c1b586f49067 0x8841fe8a60906f 0x1c44321863f0926))) (q (q (w 0x169c3c343fd92ee 0x17b43e386489077 0x1bd61ab86f491e3 0x17e2482c1cf0ae1) (w 0x73c10742438486 0x249e2e28652922b 0x11a24a2c13b095d 0x50c4a2495b86f2)) (q (w 0x25ae09c80f8928b 0x196a4b8c4b9170d 0x8b40f4497d8baa 0x1aa635486ae93b3) (w 0x161a357c2fb1485 0x8bc0f449f393b2 0x682506c5890b06 0x29162a287ab0466)))) (q (q (q (w 0xcc41364a478c0a 0x1b7c4cc827d0362 0x147c3bb878111f6 0xcc60c5850102f2) (w 0x25aa527c1431735 0x2042568a618226 0x29be204842f096a 0xa742a287d30a85)) (q (w 0x11e405947d3806a 0x161253ec46908de 0x2afa53fc03511de 0x195432989f70286) (w 0x120c0124a8b806a 0xd42a883ab074e 0x13cc6538b0a874f 0x2a5e18388d48757))) (q (q (w 0x302a48dc0351235 0x11d42294aa18546 0x13240204aa38852 0x161a264c035099a) (w 0xa8c24e4ab18b2a 0x15041bd8062893b 0x151a289c5bf0a26 0x7e4136437b86f6)) (q (w 0x244255fc17b129a 0xd44774911806a 0x10601a804091df 0x9a4a1c0351285) (w 0xd40124027806a 0x244e01a8912804b 0x296215ac0350569 0xd43464a59806a))))) (q (q (q (q (w 0x165e01a85968d1b 0x2a52561c03516a9 0xd45d34a95806a 0x27f601a89fc95a7) (w 0x2f3a4a4c0351291 0xd46754ad5806a 0x2b6601a8ce895af 0x2fea56fc0351b5d)) (q (w 0x7e46e54035806a 0x2bce1b5844295e3 0x2a52582c65f15bd 0x2c1452c8b0b85e6) (w 0xed44864b118cbe 0x2c7e1798040921b 0x175432a4b4785ea 0x25664ac8a909693))) (q (q (w 0x270a5aac5011369 0x190a5accaed17f2 0x2d3c55e4b5d84f6 0xc8c4be4abd8b4e) (w 0x11f42ab8a64969f 0x11f4152862696ef 0xbcc5cc4b878aba 0x2e662398980972f)) (q (w 0x1025cdc7031485 0x2e9e25680f50782 0x12ba5d5c42b14b6 0xfb40204ba7974e) (w 0x2ece50c8db10236 0x83a5e7c4b91631 0xa725e9c5f10bd6 0x171402a4bf9833a)))) (q (q (q (w 0x34e25fdc77d0caa 0x26c5444c0b8b5e 0x17dc218846e9837 0xa424280de9853) (w 0x174c2ea80549867 0x724101824a98cf 0x241416c4cdb8396 0x13c29f8c28920b)) (q (w 0x81c124453f8162 0x152674c5fb0be6 0x124a2e1c5c10b86 0x89c2fc4ceb8766) (w 0x343e1c1854899e3 0x34de151802901b5 0x343a69cc3251afd 0x34e46338d418a1e))) (q (q (w 0x319e0588c669a93 0x2ae19280ab053d 0x2c8a1bdc5d306f5 0xdfc6144d4b8972) (w 0xa8c0554d5580aa 0x15541bb88d89af7 0x1154066844e9aff 0x36560cc829e819b)) (q (w 0x369e22987a50115 0xc8c6d6c32500a9 0x256e238895a9b5f 0x26226ddc345089d) (w 0x36bc32b4dc38b8e 0xa5c2a44dc993ee 0x19341c1850f1aaa 0x30a26aac323064a))))))) (q (q (q (q (q (q (w 0x196c4be8c670706 0x17da614cdc91aaa 0x2a2e5458c290baa 0x343a6a4c19f1a91) (w 0x35260cf8d490c0a 0x2a2e545864b0bee 0x7fc0f54c299852 0x4f413182e1149e)) (q (w 0x35562878548949f 0x6826e4c5f70911 0x39c3a04dcb8462 0xc5e38983168e83) (w 0x11ac1c280ad00a9 0x1dc498471388d2 0xd042594dcd88aa 0x209421f4dcf8856))) (q (q (w 0x2b24412c94f18ba 0x37461ab89dd12fe 0x6246e9c5ab0a59 0xc3418788e09bab) (w 0x9de2198276861b 0x9f2187c1390175 0xbd40204dd791ca 0xb26164863a9bb3)) (q (w 0x24ca6edcb470c75 0x19943194ddd8a06 0x219456e88d29bbf 0xb242594add919a) (w 0x231c1b5889a9bc3 0x231c55e88cc9bc7 0x33da6f3c8d51bcb 0x231c4668de30b4e)))) (q (q (q (w 0xcc267bc8b511aa 0x26bc434433184a6 0x31b446749af91ae 0x37a60bc886298db) (w 0x37ae45385071149 0x37b64458c79109d 0x37be4438a9f1095 0x2326f8c5070a59)) (q (w 0x37ce06f80e1022a 0x3e26fac0451119 0x4ec2584df7821e 0x193c3194df98286) (w 0x8d411685848c9f 0x37f653589329bf7 0x1f244c7860d11a5 0x4ec52d498f8c86))) (q (q (w 0xb246e74dff8286 0xe841f283628593 0xf601e83629c03 0x18ea701c3450c11) (w 0x13bc236896b0222 0x263e4c788d49c0b 0xe8c029833f1c09 0x12cc256864f007a)) (q (w 0xf602783410866 0x12b2327c0451101 0x154702c4df0866 0xf419683411bf2) (w 0x182201ec3411bf2 0x154c69d4e0785a6 0x234428189ae9a77 0xd042198de09c13))))) (q (q (q (q (w 0xf94210403d807a 0x19dc6e743a18742 0xb2401e8dff0c76 0x14c193403d807a) (w 0x37864b487da8593 0x2c6a6ffc50711bd 0x2c5c4204b1b84aa 0x3143ea4e0b9106)) (q (w 0xdac59e815e818b 0x227445b88c91af2 0x220a3eac8d7119e 0x95415e4e0d83a2) (w 0x32cc42e4e0f911a 0x109c2084cb390e2 0x11a423d8cd09c23 0xd042564e1388de))) (q (q (w 0x8d40f189f29c2b 0x38562158e149c2f 0x161c30182d50965 0x4ec07c4e198b06) (w 0x96c3664e1b8226 0x137c6d78afe9c3b 0xa4c3044e1f8866 0x50c02984ef08da)) (q (w 0x50c219832d0652 0xe8c70d84b51c3e 0xcfc1a283630866 0xa4e01e83eb0682) (w 0x4ec1d1c3410969 0x388670d84b49c3f 0x388e27f854914d5 0xaaa4b9c9730f81)))) (q (q (q (w 0x132c1494e2581b6 0x25ac25a4293807a 0x33c611a8cf09c4f 0x2202714c40f00a9) (w 0x37d4715c045132e 0x141c12a8cc29beb 0x223446788c90872 0x8d42a44e2d9156)) (q (w 0x50c26c806300aa 0x38c659188529c5f 0x1144474e33915a 0x10cc1e48e209c6b) (w 0x127c32885829c43 0x160c20785de9c6f 0x2e544204e39893e 0x215c43f88871106))) (q (q (w 0xb141074b9590d6 0x4fc02a42c585a2 0x38f616a84b49c77 0x387a3cfc4db0f3d) (w 0x17142084e1f8286 0xc7c190805509be 0x390620880549c7f 0x219c464883b10f5)) (q (w 0x5b46fe88d7119e 0x8b41138319041e 0x37f4299832e9bfb 0x387c1798e3f0866) (w 0xcfc1a0843306a6 0x156c2a68e01068a 0xf448983eb06c6 0x7942c44dfd8526)))))) (q (q (q (q (q (w 0xf44898dfd1c7f 0x37f61a283410526 0xf2703ce070969 0x1526fecdfd0996) (w 0x234a721c31f09be 0xd4c722c8a9132e 0xf46fe8e47896e 0x38a60a18e289bfb)) (q (w 0x37f601e84cb1bf9 0x350e18c82631a85 0x39261168227041d 0x381e2198e431c0d) (w 0xbcc197817d1c91 0x10cc70389130a66 0xf41f583630aba 0x387c1a283411bfa))) (q (q (w 0xf426582930866 0x231c2d388cc807b 0x37f618088888527 0x222441985030a3d) (w 0x281e50387c09c0f 0x190a70fc13d1bed 0x387c2594e4b9bfa 0xc4c15d4e4d895a)) (q (w 0x393e183886a8627 0x39462ea819b0a91 0x394e2c1822f0b11 0x17b2705ce0b10d5) (w 0x96c43d4e5584b6 0x396617d886e9caf 0x224272dc2fb10f1 0x397645288a114da)))) (q (q (q (w 0x397e4368a6d10e9 0x3182730ca6d110d 0x2c5c4264c618ce6 0x2c5c4254e639166) (w 0xf1c6b64e659162 0x35be1e38d6e9adb 0x12c2733c08908a1 0x4e42374e698272)) (q (w 0x39a60a08e689cd7 0x2672736c301110d 0xc043ea499d885e 0x2eec44747d5911a) (w 0x39be0e888889777 0x39b2738c1d11115 0x39ce3218dfd0b4e 0x1d1273ac30110fd))) (q (q (w 0x62c47b42818502 0x12cc64480f89cef 0x5e45084e798c0e 0x39f617d88749cf7) (w 0x393273fc77510c1 0x22d2740c42b0682 0x14c2754e839bc6 0x2e560228b9489d7)) (q (w 0x215c443833110d5 0x160c72985de9d0b 0x3a26183887a9d0f 0x216c453883b10dd) (w 0x397c4384e8b914a 0x3a3618388749cbf 0x8da747ca9710f1 0xcc443e41b98372))))) (q (q (q (q (w 0x94c43c4e9190d2 0x263e747898e9d27 0x3a56205840f0a91 0x18fa74bc30710ed) (w 0x169c4314e998526 0x277c28f817910c2 0x18443d889dd14d6 0x1bac0a981709d37)) (q (w 0x20041858697030e 0x35bc72980549d3b 0x21da6b7c4331912 0x103c2fc4e9f9386) (w 0x68474a4ea18802 0x7840dc820e9d47 0x3a9674786428373 0x159a5e9c17d17a5))) (q (q (w 0xd7c58f4ea79ca2 0x5e442d4b1f8c76 0x8ac11785489d53 0x39ce739863e9d57) (w 0x169c74f4ead9322 0x362c4264eaf8c7e 0x3ac644c8863114e 0x3ace3e08bd710c5)) (q (w 0x22d443c85d9109d 0x103c2ee45d99152 0x136426e80549d6b 0x182416686769d6f) (w 0x3ae631d84b31912 0x3aee2198341068a 0x7944894ebd8996 0x1ef63de86349d7f)))) (q (q (q (w 0x155425b83531be9 0x7fc3de8e8706c6 0x138475e8ebf141a 0x241c6b68e5300aa) (w 0xd1475d849f07d6 0x219c198887a941b 0x26bc74d8d6d9192 0x37d6535821b04c6)) (q (w 0x25dc73989971159 0x37d4716860d0f5e 0xd4c1b1854d0ab6 0x1542e382429beb) (w 0x138432f83a10487 0xe8675d891309be 0xfac25b803d1be9 0x244c75e8a0d0942))) (q (q (w 0x24f21d0c3a11d76 0xe84723493d85e6 0x1521d0cebb1d7a 0x283626f84e11692) (w 0x216444b8e7710d9 0x132c1b14df590fe 0xe8475d83eb0aae 0x25846f48a109c8f)) (q (w 0x9444638e911152 0x29ac10d82631bd3 0x3a6e7388e349d0f 0x15742a88e391d0e) (w 0x132c275834506c6 0x12dc01e83531226 0xe8475d84a107d6 0x39ec4544e399c8e))))))))) (q (q (q (q (q (q (q (q (w 0x15745358e7b90ca 0x7fc4838a0d06c6 0x244c265865d0c6a 0x12dc01e83531c72) (w 0x391c1d08ebb07d6 0x21e40c58de69c73 0xd8a743c865118e 0x3af475d8ec187d6)) (q (w 0x3a6c49e89129d87 0x1374761855d00aa 0x391c71c84db09b2 0xe8475d84a1007a) (w 0x38e60ff85888743 0xd8a723c55706c5 0x7847204ec38aa2 0x216c0c5886e9c83))) (q (q (w 0x181c252821a9d8b 0x21c40c58df0894b 0x3b1e42e88b11166 0x2f4a764c3011775) (w 0x219a2f4c5e91c82 0x18d25e9c8c91656 0x380419f855b0bd2 0x3dc48982f306c6)) (q (w 0xfac21983a1096a 0x17a675e83411d76 0x104402a82410371 0x3dc2f485610892) (w 0xcfc01e82f31c7e 0x12d44898e01068a 0xd0475d84330742 0x38ac71645e99d7a)))) (q (q (q (w 0x38061b1855b06a6 0x380448381ff0f79 0x17a44898345096e 0x3af41a08ebb07d6) (w 0x3aec25b83531c8a 0x359472245e99d7a 0x38064f888448f7b 0xf41a987bd0bd1)) (q (w 0x3af475d83a1096e 0x29ac6f486088bd3 0x12dc1a98e3f0a66 0x15741a08913068a) (w 0xd8c21985e91c8e 0x3a6c75e8ebb07d6 0xfac1b1855d1c8e 0x243c2f48ebd1d76))) (q (q (w 0xf61d0803d0bd2 0xd4c1b1854d1c89 0x132c01e83eb096e 0x3dc25a43a19d76) (w 0x3b0a2f4c43300aa 0xfac01e83a10996 0x57c46743a19d76 0xf0c02a415f9192)) (q (w 0x243e2d38b6c8f7b 0x367a68fc5bd1a3d 0x1026cfc42b0992 0x12bc25680f5077a) (w 0xb4c1e184b49bd3 0x390626f89269c57 0x235a723c3c31c09 0xa4c3204e899d12))))) (q (q (q (q (w 0x19040e786c29d77 0x1b0e38787c90576 0xe76237839d08d5 0x22223e5c7910f95) (w 0xd6a75ec8870b4e 0x11fc63f47278e4e 0xbc41394ecb9a66 0xc2c5f98ecd810a)) (q (w 0x20a44ef85ad0c86 0x27844ee87e51002 0x183c3d789770f62 0x34cc563863a9d9f) (w 0x5e47674ac78996 0x278456388a510c2 0x164430783a10f62 0x218468c81790b1a))) (q (q (w 0x348a767ca6b16c2 0x1e5434b86931ad2 0x348e57885930f26 0xb455f825918c9) (w 0xb634b87930b26 0x16c4016830b1a45 0x1ebc4bb89e113be 0x1b6c6c987bb0cfe)) (q (w 0x34641ee87b71256 0x183c3d889dd0a3e 0x29cc138402d82f2 0x1a4c042816f14e7) (w 0x1e4e2c987930f2a 0x1f9c462802d10c5 0x29ac767882d1006 0x1d7e578875e9007)))) (q (q (q (w 0x2bc61a98b4b0079 0x238420d8d6909f5 0x2d2e019890b0e86 0x14c25d3c913174d) (w 0x102691c017002a 0xf7c28d4d9383ca 0x1ec44ee875e87bf 0x2dd23afc7bb0cfe)) (q (w 0x1daa767c1890b66 0xf54415476b8a22 0x27740aa839309fa 0xe4e3dc87730f62) (w 0x364a27ec1e5120d 0x364e16d82d901ea 0x3762768c73d0835 0xfc26c9cd93172e))) (q (q (w 0x15a40164dd9883e 0xf6428d402d8a02 0x1a5c39e841b06b2 0x3b4e27b84f31ad2) (w 0xf0420f84cf07e1 0x28dc0164ed58b2a 0x24ac3b989db1a46 0x1ec43db87b913ba)) (q (w 0x2c32016c5010c1e 0x10ec27b84f303da 0x18ea586c4b71226 0x7b442b804105ea) (w 0x130c2628b4b008a 0x28242d98ed3096e 0x1fcc3eb85010c7e 0x27744bb8773101e)))))) (q (q (q (q (q (w 0x18343d887af0f72 0x3b541c4802d10b6 0x200c2b285950742 0x364c1318e8c805b) (w 0x190c17c8045110e 0x3b5430687af12ee 0x159401685950742 0x17419d402d9006)) (q (w 0x346442b405d80b6 0x34cc23f8da08faf 0x16541d0863b089e 0x200c016842b0996) (w 0x13245d5402d8aca 0x106c0a684f89007 0xc6402a44f991c2 0x106c2794b4b8636))) (q (q (w 0x238420d814a9757 0x16c41b6852a8297 0x242c3a1814a9da7 0x38f42c3414b8066) (w 0xc6402a83c70b76 0x10dc1d54e3d8636 0x27843b982711812 0xd642d887010e0e)) (q (w 0x62c1298787139a 0x1fac43d8e891ada 0x5e445588c9106a 0x35c402a43ab90ce) (w 0x38f418c831b0c06 0xe241d582631b26 0xb42b283a11daa 0x2ac475f8e188e0f)))) (q (q (q (w 0xc6402a83c70b76 0xeac1318d930286 0xe8476a83890e0e 0x219c5e18565005a) (w 0xbcc44643ab805a 0x34cc08d8bbd0082 0x3b541d584cb0c76 0xe8401688670aca)) (q (w 0x13e639f84f88757 0x1c1e279890b07ee 0x10dc5394bc39872 0x175c61c8bc3150a) (w 0x1fac1c48bd302f2 0x2b244338835100e 0x2cec3b9815f1156 0x1f243e6844d0dee))) (q (q (w 0x2af431f8189030a 0x233c2d388670aca 0x57e01688c90756 0x5e431f89ab158d) (w 0x169c1d0886702be 0xb446483ab119e 0x169c606864482bf 0x223443388c9119e)) (q (w 0x16542f5802d15be 0xb60af85a11226 0xf246b88d1f0bd1 0x19ec569415f8a22) (w 0x62628883c906a2 0xd5c4ee897f1049 0x191657a88808757 0x25dc33dce6d0c85))))) (q (q (q (q (w 0x10f2412c60d0f5e 0x66402a49ab84d6 0x29ce57a888c8333 0xe5a563c42b089d) (w 0x17c02c882106d6 0x57e2ca815e80b3 0x208625780e51635 0x9da5e9c2551105)) (q (w 0xb9419b4c0d8996 0x1e5c61c8d749a3f 0x2bd46b6ca371102 0x190c50485b31cea) (w 0x35c648981ed0c7e 0x14044ed8d2302be 0x1edc49587b113ba 0x1ee43b987af12ee))) (q (q (w 0x2d344524d758c1a 0x2d3625b8d75112e 0x29dc58081f71ad9 0x27744ed8af510fe) (w 0x1edc4958d230f62 0x28243dc87730a02 0x25dc321863f0b66 0x29026b6c60d0f5e)) (q (w 0x35d61ab8b0104d6 0x156c6068b4d04ed 0x181416f4b4d805a 0x386617981e51c7e) (w 0x13fc4ed8d231ae1 0x190c2d287631cda 0x25dc3b98e190c7e 0x1ebc3dc89dd1256)))) (q (q (q (w 0x128430687b10f6e 0x165448984cb093e 0x1614165863a9ae3 0x17bc3194e3d8c0a) (w 0x364c2f7c3c107e2 0x190c2d282f91c7a 0x25dc2ca83a10c7e 0x35c471ec60d0f5e)) (q (w 0x25dc6b686449d7f 0x156c75f860d0f5e 0x1edc49581888c8b 0x18ec699811b0c1a) (w 0xe8428086450856 0x6262ad8d710b2a 0x35c40c48e3d1049 0x128470c41898ab6))) (q (q (w 0x2d32322c913093e 0x2bd20c4c02d0312 0x20961ab84b7166e 0x12bc07283011635) (w 0x1c3453688b7085e 0x29cc3e487c7143e 0x22ac0af888d104a 0x62444e88c9181a)) (q (w 0x376a0afc02d0ab6 0x19142f785950c8a 0x29cc2f7c5950742 0x1f2412a869e904b) (w 0x17bc446882514e7 0x624464850102be 0x5860b08a9882bf 0xeac3ca84c50d25))))))) (q (q (q (q (q (q (w 0x29dc0fb87970b26 0x131418581868313 0x16442d785ad0756 0x2b2453b863f0c86) (w 0x225c54d8898830f 0x229c0c48b008757 0x2a6c4ed8d23105a 0x1edc49587b113ba)) (q (w 0x25dc1d587b90ee6 0x61c45241898f5e 0x20a440087e5118a 0x27744bb83ab0312) (w 0x29ac30687b10f5e 0xc2c18488e2830f 0x363c12c86431412 0x27744ed8d231b9a))) (q (q (w 0x1edc49587b113c2 0x1dcc51b87af12ee 0x3a720c4c60d0f72 0x190c31f83090b5a) (w 0x28dc0c488c50bae 0x27744bb87730cfe 0x1ec43d787b90f76 0x2d1c03b83cd0c1a)) (q (w 0xe8431d8d3305c6 0x10ac2658adf0bd6 0x29ac2ad81a7030e 0x61e0af802d1d5a) (w 0x2a14370873702c1 0x1fac1598439098a 0x2fd44464161906a 0x2b243e0859102c2)))) (q (q (q (w 0x1f1c22687490f1a 0x2a6c55e8b6b0f92 0x29ac24788ab06ae 0x169c016855b113a) (w 0x57c0c388cf1192 0x10ac1798de882c3 0x11ba0c4c4cb0c76 0x43c0c487d512d6)) (q (w 0xd041a385eb1a66 0x156c52d84ad1292 0x10ac0af8187005a 0x22a0c4c1610996) (w 0x113c69982f508ea 0x2b7c2f583a10c76 0x21421d5c4cb0856 0x10ac22784751926))) (q (q (w 0x17ac33b8a588bdf 0x22342f7803d1b9e 0x1a8445b84dd0756 0x1f243e78b3b0cfe) (w 0x58426581891536 0x232444e88cf0b4e 0x156c0af8a6b030e 0x16f40f1402d805a)) (q (w 0x373c699403d8b2e 0x18cc15a868d0222 0x5862658a5902bf 0x26da0c3c1e105b1) (w 0x3e42584189930e 0x12c612a8b3083c7 0x14aa2cbc22d05b5 0x13e22f7c5a91786))))) (q (q (q (q (w 0x17bc76686e19216 0x156c43481791baa 0x1fb441c8dd1113e 0x24ac4f085011012) (w 0x175c3dc87730f6e 0x183c3d889dd1592 0x19ba2f7c8d711a2 0x10dc0b7827104b2)) (q (w 0x1fb44348e0902f2 0x17ac31d416f9012 0x94c2f647378c6e 0x232c28087b110fa) (w 0x209676a8d928fab 0x17bc2eb816f0d1d 0x27743f6883911a2 0xf7430787b113c2))) (q (q (w 0x21a42808d19135e 0xbe43af416f91ae 0x5bc2b488250f26 0x34643ea83dd04c6) (w 0x1fb441c89af02f2 0x277457889e11012 0x30e446585010f62 0x183c3dc8773115a)) (q (w 0xb446b856510d2 0xd6a0b7c02d1c6a 0x147c29683f9182a 0x4bc10b81af035a) (w 0xf5c27d80c90186 0x214c0aa8d13156a 0x113c03b82e308fe 0x10ac26584550e6e)))) (q (q (q (w 0x19fc578816f086a 0x277449589d70ee6 0x1ec43db87b90f76 0x140440488390c1e) (w 0x15941c488691196 0x2422061c02d11ae 0x2a140b98a4100fa 0x29dc61c879703ee)) (q (w 0x1ec43dc89dd0ee6 0x22b41ab8b010c1a 0x235c40487ed1072 0x156c44f88cb0a02) (w 0x57a0b7c02d0186 0xeac45c415f8996 0x373412a8a6d111e 0xe8430687af1436))) (q (q (w 0x1cdc171815f0bd6 0x232c0b7842b0996 0x30c2ad889f11ae 0x1d8c401402d805a) (w 0x57e14989de8187 0x1b0a0b7c6650c6d 0x6b618082e504aa 0xb433284d115a9)) (q (w 0x85e5db888a835f 0xb448981af05e6 0x6bc016816e835f 0x18cc488821682df) (w 0x5bc0d7802d0cca 0xb40af802d11a6 0x5be23f844e82bf 0x57e016815f11a5)))))) (q (q (q (q (q (w 0x18d20d7c22b0349 0x373a10bc4cf168e 0xeae2288ac718fe 0xfe64a683430a35) (w 0x13442b2c9110c6d 0x14041fc45eb91de 0x17be3908d7887f3 0x2352361c07d0685)) (q (w 0x152016c15f005a 0x10cc3b5415f8642 0x1cde26d86528e43 0x1d7e1908e430ca5) (w 0x2ba23b5ce1700a9 0x1954270876b093e 0x13f432f8e410ca6 0x2ba23b5c02d0b72))) (q (q (w 0x1dae016876b1226 0x1e4e28883c91add 0x194a3eac65f0059 0x37dc69948038b72) (w 0x221c28087d6904b 0x1dae2ca876a8faf 0x2bf24b5c1551b19 0xc8c32a49af89b6)) (q (w 0x152578c5c71533 0x39046b285c7135e 0x26be21784db0e6e 0x178e32985e315d1) (w 0x2d3625a834f15fd 0x22425e1c4b10f5d 0x305645288a116e2 0x21fa689c5c700a9)))) (q (q (q (w 0x35b6443888314da 0x35b46b7cbc30c19 0x26bc30687af1436 0xb43ea876b14d6) (w 0x35942e38e3a9ae3 0x10bc39b839d1c82 0x37546588c44873b 0x220442b812312be)) (q (w 0x2054444888300aa 0x24ac3ed87f7110e 0x18343d78a1b0f6e 0x32c63ba88628e6f) (w 0x16942e38bc30e6d 0x5843068a6b0ca6 0x178c48981ed0ab6 0x24dc6b8839d0ed6))) (q (q (w 0x1b821cec02d0faa 0x16446ea8d27086e 0x381c61c8ac912be 0x220c44087d710ae) (w 0x1f6c3fb88871112 0x27844bf89dd14d6 0x286c3db892b0f62 0x1ee43b98a370f5e)) (q (w 0x5845358d6f0c1a 0xe242ad839d09b6 0xb43ea876b1ae2 0x39046898652873b) (w 0x1f541ce8d650642 0x390402a46e1805a 0x1dae18f83210e6f 0xe74689875f0ca9))))) (q (q (q (q (w 0x1f5437084e109be 0x16440c439d805a 0xc8c39b40599052 0x39dc43d46e1864a) (w 0x1d7e2e386548e6f 0x2d123eac65f1005 0x1f5e1168ab1093e 0x1b8443d825b103d)) (q (w 0x20d440387eb05f2 0x22dc44688c90a02 0xe74016865f135e 0x35946e1891a873b) (w 0x30a1cec02d073a 0x1dac32b40c3878e 0xc7c6e1476b8cbe 0x1dae3b5891b1007))) (q (q (w 0x296a1cec02d073a 0x4ec6fb4825904a 0x21ba4d7ca5b1a66 0x2f0e4408ec5176a) (w 0xdac73b892d1595 0x1cde39b88c89a27 0x20926b2c6e10ca9 0x176c32d4d719c2a)) (q (w 0x37a672a88789ba3 0x37de09a813f01c1 0x24c2357c25b0d5d 0xf1c3b14e0785ca) (w 0x1e7e1bc879e9c13 0x176a537c40d14dd 0xd4270ac051009e 0xfe270bc40d0812)))) (q (q (q (w 0x255c4814e3b8b1a 0x22045e88c5d19aa 0x25fc3ed87f7102a 0xaec11c89149c7b) (w 0x2a441728d1f02da 0x7b471e891584aa 0x12dc489862b0c5e 0x38f617c870d13c2)) (q (w 0xc9471e88ed00a9 0x3034329865b0646 0x18343dd867f0f62 0x140446f4e3d805a) (w 0x245274ec8871cab 0x194c32d862f05f2 0xbec72a88749d7f 0x167475f4ecd9d3a))) (q (q (w 0x3a7476688211226 0x1c344f08e3d1552 0x18343dd867f0f62 0x128c3b14821805a) (w 0x7a2251c6031226 0x7a631d858503fe 0x394255881b0571 0x24c40a380770242)) (q (w 0x48630182e50672 0x14041fc825911bd 0x1fdc44388151102 0x95438681208573) (w 0x18343dd867f0f62 0x18b407e82b90243 0xc8c0f4858d11de 0x1ec44ee82f90c06)))))))) (q (q (q (q (q (q (q (w 0xf7a0f4c4a30c1a 0xb8c64742b987b6 0x4821efc63b0b0a 0x3a741ef88ef0c5a) (w 0xbe430181e91552 0x128c30687b10e1a 0x303441086530cb6 0x29e441f4121805a)) (q (w 0x389c0dd41e990de 0x12d20ddc6050afa 0xb941e489071952 0x18343d8870d04a2) (w 0x6ec30482511d3a 0x1934489859d09a2 0x3b3448a402d805a 0x2784386867f1116))) (q (q (w 0x2aa430787b10f76 0x4841ce862f005a 0x772016c9130b3a 0xcdc19c8213024a) (w 0x2b540ff89068243 0x244c2ce84d1005a 0x4967658ac6805b 0x1584219802d04ed)) (q (w 0x3e425a402d873a 0x12c207cc0510786 0x6ee30787af14d6 0xe7401681dd9116) (w 0x84e191865a805b 0x18ea164c0510591 0x2a2442743c396b6 0x1ee44eb83df9152)))) (q (q (q (w 0x2bc04884a38c1a 0x29ac258888a8957 0x22cc490884c8afb 0x21e473b88648c9b) (w 0x220454488408ec7 0x218c28384b09037 0x1f448c482190c2 0x2143614919813e)) (q (w 0xb41ce88d28d87 0x12b453084b4805b 0x298649b80549243 0x323e21584cb1291) (w 0x22444378d1310b5 0x1af43508df49953 0x1a8634e86011256 0x344e45385a71159))) (q (q (w 0x389e44c85a7113d 0x38f645c85a71165 0x11ac23483471241 0x95459c4921885e) (w 0x152765c85d1d7f 0xd5c70e4ecd8b9e 0x22b41ab889e9c3b 0x22a43a6884e9dab)) (q (w 0x22b43a688529daf 0x22a449d889a9db3 0x222c5f088649db7 0x5cc0904edd8a02) (w 0x204c1928ecc8243 0x32ca766c6570ca6 0x22ca496cec7125a 0x37e40f14edf88ba))))) (q (q (q (q (w 0x22044ca887e83c7 0x21a26fcc0451106 0x2db2770c89f15ee 0x21fc5a2836b1d7a) (w 0x37e402284b71106 0x21626fcc5011c6a 0x198c6fc4ee39b02 0x2f826fcc02d0ac6)) (q (w 0x155c76e4be18a02 0x1e8276ec02d1bf2 0x114440887f1066 0x330c21c4ee58a02) (w 0x252425b8ee49dcf 0xb421785630cc6 0x3b942ab8e9a9dcb 0x6b2772c02d1dba))) (q (q (w 0x2ce427f8a6b0b2a 0x225c73f82e50dee 0x232c43082550aae 0x3b9444388c7114a) (w 0x378c22141ad805a 0x32543a74ee5916a 0x20c4a484b70d32 0x10bc4908c5f0c32)) (q (w 0x9d42478ee508b2 0x235412a889b005a 0x22a446385011116 0xb40d6855d0ab2) (w 0x317e02288868d33 0x21fc73a8c791085 0x317e6fc8c5e992b 0x317c2ab8edd118d)))) (q (q (q (w 0x14047724c5f805a 0x15742ac8df9918e 0x1a64554802d18be 0x21a41cc885298bf) (w 0x3a3c6f64edd913e 0x1564490847b1152 0x1a640168c5f035a 0x18cc5ad81e2835b)) (q (w 0x121a0f1c65d0cae 0x389234cc62501b2 0x4d404686990c3e 0x13446d78327105e) (w 0xa3449b80290bc6 0x197432b82350aae 0x4d601681ad0a5e 0x22a207cc43301f1))) (q (q (w 0x1ea417c85e39bda 0x197432b81350ac6 0x3b5a30fc1ad005a 0x1a6644582e504aa) (w 0x222c4638c2d0ec5 0x4d430f876390ca 0x187e1ab8ee6826b 0x102470d84330969)) (q (w 0x15642978e211022 0x20be016865d0cae 0x20bc62fc4331291 0x2a7a417c02d0cba) (w 0x20bc09a4ded8cfe 0x3a042274135835a 0x27f4265861908a2 0xb601681350856)))))) (q (q (q (q (q (w 0x220445085011951 0x21b44ca8870826b 0x187e280861e835b 0x1144408b231081) (w 0x27f663c8852905f 0x11ec654c2a90c4d 0x38965398af49c37 0x152740c4830c4d)) (q (w 0x39da57ec42f15fa 0x212a76bc25b19ca 0x225a772c8970906 0x3ba6430884b1b16) (w 0x20fa568c25b15a1 0xaa43114eeb85f6 0x3bbe35980a29ddb 0x2bf2778c9611111))) (q (q (w 0x194c32b8e410b8e 0x2e2e5c588a095fb 0x41c5568c611635 0x1c5c379870f17a2) (w 0x2464258869f0e8a 0xb9463c88471016 0x1d5441f41079716 0x271c083475590de)) (q (w 0x21aa083c75519da 0x22044418841101a 0x31865548a6b020e 0x39fa09ac1351149) (w 0x1bcc35e8cb30d42 0x29ac55484b10c02 0xcc41ab887e8d43 0x32ce443886b10ae)))) (q (q (q (w 0xaa424181350d42 0x123c193812318c2 0x8d417c85a50c16 0x1884311852f0cae) (w 0x1f54146802d0cba 0x1a8625886f2826b 0x195c7208daf0269 0x271410c41358cba)) (q (w 0x21bc4508845153e 0x178c1548762938b 0x4d4311865705f2 0x3e2630c02d0cba) (w 0x14bc20481e309a2 0x195c29781351022 0x19746308ecd0cba 0x21045b2886a81f3))) (q (q (w 0x3b6209ac883111e 0x17d417185a511e2 0x244c15a82470c6a 0x78e53584b709a2) (w 0x1125b2c66318bd 0x3b243318b6503c6 0x2aa407c802d026a 0x17f45cf8420826b)) (q (w 0x244c12382b503c7 0x252415584cf09a2 0x4d421789d30c46 0x11209ac663005a) (w 0x8140f14c5f8c52 0x134448982b50c6a 0xc1c40f4c61899e 0x1fdc441888f10d6))))) (q (q (q (q (w 0x317c3ed8815110e 0x274c62fca6b1552 0xb409a8b6518c2 0x210209ac66301f2) (w 0x94402288810e9a 0x8d411980b50542 0x17d45cf85e1009e 0xad431a82e3040a)) (q (w 0x2d9425b84d11226 0xb409a8bf11b6e 0x252209ac0f90cc6 0x4d421789d318c2) (w 0x71a09ac663005a 0x188415583a5034a 0x16f42fe82090c46 0x244c63082050bea))) (q (q (w 0x198c5a285950c6a 0xe942418620874b 0xe963318b4518c2 0xe946db8bf1105d) (w 0x198c09a8b45096e 0x219209ac0f9005a 0xe66427889b0732 0x178a2f0c3571be9)) (q (w 0x9546fc474d8602 0xdd4234482f9116 0xf8e1f185a296cb 0x21f25cfcef1110d) (w 0x22e4447885313f2 0x2114568886e99db 0x29ac2f64df99142 0x3a061548e809c83)))) (q (q (q (w 0x3b3607c813511a9 0x4d43a6c74d1115 0x3a0474d4ed99d9a 0x3e409a802d1db2) (w 0x210a07cc135105e 0x1d34766482f9926 0x4d407c892108f6 0x2afc35683f881f3)) (q (w 0x37ac6b7413597a2 0xd0a490c0f91156 0x240a74dc835100e 0x24045174ecd82e6) (w 0xb94137807d186a 0x3a6c71684c304aa 0x9bc5178c3500fa 0xb9441a88070fd6))) (q (q (w 0x141c12a84b10de6 0x35ca261c8c9119e 0x130a370c65f0dc2 0x29ac46f44c381f2) (w 0x24840dd84c29203 0x35cc2e38dac8377 0x130e32f89370ca6 0x24862d5818f1be1)) (q (w 0x2afc4af8a850d2e 0x21ac61a8aa517a2 0x2a6c44784c31552 0x24ac4bb88fb1436) (w 0x1ebc4ee897f13c2 0x222430887b10f6e 0x223444087f71106 0x6ec3ed8815110e))))))) (q (q (q (q (q (w 0x318c5fb41bb81f2 0x14247078c3901de 0x1a7c386877308ba 0x1f243e387cd143e) (w 0x954172830115ea 0x232445588b711ae 0x22b2716c7eb100e 0x20e409a4e9b976e)) (q (w 0x1f457a88cb1012 0x25dc4b4826f186e 0x1ebc4ee897f13c2 0x95417286110f62) (w 0x123c7168e9b0ad2 0x20e607c81bb0faa 0x2afc002809d1889 0x20543ed8569026a))) (q (q (w 0xc2c0fa409d8fee 0x27412b82590c86 0x116c61c836d0a32 0x25dc50d877308ba) (w 0x1ee44ee897f13c2 0x223c30887b10f5e 0x221c44688811106 0x1f5441c87db102a)) (q (w 0x3b3204ec0f90376 0x4d603e8bd1157e 0x116a0ddc0f911a5 0x53427b48398d4a) (w 0x27604e81ba92d3 0x2b1a01ac20d0069 0xacc76441bb8996 0x256e214895a958f)))) (q (q (q (w 0x390a5d9c20d1765 0x388413b4c378286 0xf601d803c988b 0x144a710c2b30f89) (w 0x12e427945138a9a 0x37669b80dc9c87 0x38ba69bc5071ba9 0x10cc4744dd58a1e)) (q (w 0x13c626284f091d3 0x3522527c04f149d 0x132c0924d498baa 0x315e1b68c56824b) (w 0x2bfa717c63d1d49 0x16b45f94e9b968e 0x52e51b814a97e7 0x4b2693c9a51a4d))) (q (q (w 0x27c6eb412d8016 0x162a6ebc27f0142 0x152402a822d068e 0x27dc32984e500c6) (w 0x3b262e4850d1a02 0x1d25d9c0351765 0xe0c6ea407584b2 0x38662ce8e189bab)) (q (w 0x2c6a527c143149d 0xfa42114ecd85fe 0x3b6662e83f887d3 0x28d24e2ce591389) (w 0x163437d86330ee6 0x36dc42d87510eea 0x9544228155138a 0x29924e2c66305ca))))) (w 0x51ac5570906 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1677910021),(3,1841990940500213764),(4,83570937184261),(14,188180185631259202587132502020),(15,145140366901257),(16,145140367032329),(18,11275534473),(19,13423018121),(20,13423149193),(21,15089787958356128956422),(22,1049465171914481850),(25,15089778950057228369924),(26,15906611389),(27,486426147178373161),(28,8781708634412069314734),(30,1085496716369977517),(32,13691617436),(34,17047027771),(35,14942214005766452543494),(36,1148520721666203814),(37,10920801280799883427865),(38,193141617416390632146481496068),(42,13825851550),(43,10330847757756753248281),(44,1477307135977652241),(46,21475344401),(48,229252201406500),(49,113262516822174),(50,71939646596776409353797790),(51,1148521271623344298),(58,1950105369640615955),(61,170428262178838),(64,1148538315932745878),(67,10182981046451145187346),(73,1085494518957334697),(78,69521425968615884953436280),(81,10256632915856673923090),(82,10256777031044749778962),(83,10256777044239291973655),(84,10256777044239291965458),(85,9408668240539762811033),(92,1004420376862851223),(95,1585317648047202325),(97,589330491430671611160809824443),(98,18791727109),(101,124809067028630),(102,8117526774614708134039),(110,65289373781066162262687892),(119,1270064574820999191),(124,9187514498682141180090),(129,57490956710112557385831415436753895430),(131,291316934317986542903217943246037682896926),(144,435579043755315770397467999638603014823954),(146,986405429872984219),(150,8458710629300250961646061441122310),(152,15347970310097510547478),(153,990912326558556316),(154,3969995480534830531877024887292757328061841412),(165,58487614030674031571490072207470673924),(171,10805821596),(172,65289410679062857648423062),(175,1148531167496462510),(176,140753663385813),(181,124825206662251983023669283),(183,8117526774615044030617),(184,11807285334449135616032),(187,162730741145638),(193,1058470172212977850),(195,7010609527555859275949),(196,187473981136937),(200,10846928735012546469922),(201,10847144907794660253730),(202,972895731307430036),(203,14462706750640181534754),(204,927842139895029918),(209,255039223659079492821659549700),(214,64684910866723907872399414),(215,126456052408487),(218,732949363068065809792615391240),(220,39549320100205198233345256197312585897),(221,120411020501188),(232,11275329595),(238,1080992568865931385),(241,77380144848956864285180080),(244,12544740833309257072694),(247,1342104578082299938),(248,27918327870),(249,175929175679008),(250,2089303612203088261587729672962052),(253,16107577515),(254,102266259726501),(265,1148548761762848943),(266,175925887361063),(267,1153051261811777723),(268,1396163717401862169),(269,855786745484386458),(270,8120827936),(287,1369121227842879528),(289,633902378027508740761337569438),(292,97318457409704),(293,131953275027628),(294,131953275027624),(295,131953275011240),(315,129207516233947),(317,25703448608),(320,1535757712858857494),(321,140754602025023),(322,207265190436932),(326,140204444623063),(328,71939609680754869964038323),(329,1080992568865448047),(330,13355655255),(346,16175177884),(348,195719647174733),(354,71333670855770826777927844),(356,113812272791734),(373,983013855503596981728575774744),(374,169328750338073),(390,118477608298068373619736582),(391,117659959255191),(393,14130485216627722174506),(394,21475319839),(395,122106156644342787438133278),(404,139650796044470),(405,1121514519010992287),(408,56629412683817),(409,193520221020221),(417,25692219484141622464217094),(422,9445854489602069692568),(429,1459212463857270853),(435,188022327468105),(439,1468220762757857351),(440,1468229558850879559),(445,9408884439712907468966),(457,1697913690542153753),(460,8855337967675236851762),(462,1117025214377279707),(464,129758010237125),(465,999919527893967002),(466,75264524660127665347059894),(467,75264155603631956639121576),(469,8117553799512148557976),(472,22971103372340579086237702),(477,1274576973897236555),(481,1080992568194859165),(489,186923084324941),(491,23622950944),(495,1261139851287396374),(497,1080994218401947820),(500,131957301846222),(508,881445952768732451262758518790),(510,8376949635118416141639944547467270),(511,115465034814386807874707528),(525,1513254010252525640),(528,114912791199944),(529,131955422773452),(530,131956362322120),(531,131955422757064),(544,1585317651268821061),(545,53881908805682),(546,69825565540402),(548,1144046262788374758),(550,3449189),(560,112161730027669),(580,1040453574143418569),(590,65289927183393321821347976),(593,1080980469003001878),(594,8154447284909244899501),(597,8855405545860984135801),(600,27716763707),(609,140203907596471),(612,121510733455532),(627,139652943790294),(629,139652943757487),(632,696349),(636,7951576102227283599425978381762566),(638,1062978719374074029),(649,77077913371531910118367390),(650,169332106354748),(651,1558295503815565335),(652,210015244574767),(657,1603340846676647972),(663,140204444598494),(665,124258908332215),(671,77077839584549566758051999),(690,1153051812507123899),(698,140204444549336),(702,1860118603204706490),(703,2924855),(715,6936818042713390014618),(737,132507192058014),(741,1062978720179642575),(747,23891632173),(748,8855401042261289664572),(752,767592344971099010696347295813),(753,1080980471284957246),(756,8191340770308690239662),(757,1153051812507115707),(758,27985199154),(759,4685954936511364825120),(763,140202699579566),(768,28991832114),(778,66527836299334),(783,463921344858890290),(788,1153058407294771353),(792,103916332523676),(802,8707921671313719779515),(806,767593554413274295213503209522),(807,1144030866068275284),(819,1582161660512826952449269436645382),(820,968391031162069145),(821,7971749568270409602663292363390980),(822,170428463505430),(823,1787947744971767812),(824,1805962143481249796),(825,14794631044877875544068),(826,12214804485),(827,103916332368027),(828,126038486647647109917327396),(829,1720501513976012902),(830,17180762173),(831,3547457),(832,169328817659940),(835,3252489),(836,3350793),(837,170434436251703),(838,132507057496213),(839,14610163604140780027908),(840,14794640053176776130566),(841,14942204997467551956996),(842,15827531609519291531283),(843,14351918195407746891782),(844,1080980471284957276),(845,14610172612439680614406),(846,28454961202),(847,28253634610),(848,20737441851),(849,28723396658),(850,3514711),(851,14315051718962084749330),(852,2285845),(853,14647093112288856678418),(854,32947139636540034250833924),(855,6287802019077125154196576016580612),(856,3252503),(858,3350807),(861,3449113),(862,3547447),(863,3547417),(864,3186971),(865,3136257261247286870022),(868,3514715),(869,3547451),(870,59380205125682),(872,3252519),(876,3449129),(877,3481897),(879,3547433),(880,1148550411030585527),(881,3219755),(883,186923084324937),(887,3285297),(890,4058770141606411051078),(891,3449141),(894,15168323635),(895,1148554809681027273),(897,3449143),(899,479132860288274297792284484812926407983108),(900,23019143218),(901,3383611),(902,3416379),(904,3383643),(905,69823657410009292986499225),(906,131405465313438),(912,129207314727108),(913,3416411),(915,1837514832556392517),(916,2679109),(918,3252551),(921,3449161),(922,3481929),(923,93700901641122298884218921),(925,990912328840634522),(928,1845887458651552692312483112730628),(931,1153061708312830127),(932,3449173),(934,1080980471284957311),(936,486445388631785513),(938,64079783738999408716857394),(940,8523395679380804190360),(942,8892375605649576738984),(943,1153061708514181295),(945,1080990366889853096),(949,140203907571899),(953,3514721),(954,20670013481),(956,169328817618985),(957,195720317820963),(958,1153061708514156719),(961,1022439175902396631),(963,572017632728244265),(964,1153061706769293471),(965,562164749229097570219611947317471586861060),(966,3416427),(968,3481963),(969,129758144463067),(971,193519751372873),(972,1121523314298650777),(975,9408825884671951364297),(976,441403346722037796),(977,1396148323769270310),(978,972894631594852509),(979,8043600154838470156311),(980,1153058407294886041),(981,130857454854342),(982,122609909285015),(985,4058747620859629346866),(986,15772328114),(990,120410147766430),(991,628946084324743185955758473426),(992,195720318378052),(993,1153061708111864030),(994,210019204644991),(997,3137899),(1000,23690469486),(1001,574474002033287802400930152614),(1002,140203907703006),(1003,633898146676455129764551188655),(1015,846782119921139964567833673732),(1023,1153058408301519001),(1025,140203907309743),(1030,391859900986613785),(1032,8855513644349823500479),(1033,1153061708111470767),(1035,1153061708111732943),(1037,10331131546663133855766),(1039,2089330851720246208809240014929924),(1040,15238064573652006297640),(1041,7010591510958326538409),(1042,67103500542409780936261790),(1043,567647814387152177130372270150166603939844),(1045,195720318345284),(1047,11806817010670994260027),(1049,102265856147493),(1051,4058770141606545367113),(1052,28790415430),(1053,572015983460802601),(1132,8560329690579088072873),(1133,7969961829224420925593),(1134,130857723322565),(1135,8120975410),(1136,14462598659850004201478),(1137,193132550029958606017521565700),(1138,255039224175588326885526994948),(1139,8338914725097725542596),(1140,1017933926202155204),(1141,9187519002281500098761),(1142,9408897944465281007823),(1143,15906726044),(1144,572017632392757298),(1145,8523817015),(1146,186922681532441),(1147,170428262178854),(1148,534854781291855223646099546248),(1149,3383607),(1150,3088695),(1151,4464575970687882510377),(1152,128658296479794),(1153,188180185409898270404082974724),(1154,7342702750563246543845719276347490),(1155,129758144454826),(1156,1751918947952803844),(1157,14499483139698522718212),(1158,145655974592827369775372087065332959723524),(1159,4685954936513780965446),(1160,130307900022971),(1161,14832853164),(1162,792376537183740426608500523067),(1163,129208120131762),(1164,26297272802366881110835219),(1165,140202699612334),(1166,2810197),(1167,11437445230550093021225),(1168,1612347497383387183),(1169,3481957),(1170,486442641530626098),(1171,1153061708514443471),(1172,1148548761293119647),(1173,3481959),(1174,4746653364356956512055689738895422),(1175,255041945107304749733985255428),(1176,66524480421908),(1177,66527030706212),(1178,140203907727582),(1179,140203907596495),(1180,27717001271),(1181,486445390779555913),(1182,855786745283059866),(1183,17181548747),(1184,1148554810352320734),(1185,131404995747998),(1186,990912328639176863),(1187,1724912746170343449),(1188,1153043565163274450),(1189,1769933346462285828),(1190,195720318345252),(1191,1603335349118509092),(1192,3383655),(1193,31133455732197361558257684),(1194,1153058409308414153),(1195,8120680477),(1196,8120655908),(1197,999917329072120009),(1198,1040449725718405270),(1199,188023401275471),(1200,69826169856050),(1201,3137879),(1202,572017631654625342),(1203,544982288182951961),(1204,23623073823),(1205,1261055728110739476),(1206,195719982514212),(1207,229255087161380),(1208,4686017980310621388806),(1209,66527702114372),(1210,15168348338),(1211,3383679),(1212,25301082174),(1213,25636626463),(1214,1148544913472209071),(1215,3416405),(1216,999917878962200774),(1217,46734143463444),(1218,414377898318004249),(1219,2924885),(1220,140203907727550),(1221,3514709),(1222,13208364211565834723401),(1223,139654621692086),(1224,3137657),(1225,3407993),(1226,463921344993206345),(1227,66526628192324),(1228,3547445),(1229,227057674674255),(1230,986406529182982294),(1231,1607807609510068232),(1232,2548021),(1233,968391031161823382),(1234,22817710085),(1235,1153058408234655928),(1236,1121523864994226360),(1237,1531270607113969701),(1238,1153061708514517182),(1239,67103500542409780936302778),(1240,1058466323385409690),(1241,130306155331784),(1242,20737441842),(1243,195720318345257),(1244,27717001278),(1245,15168397490),(1246,8523817022),(1247,1058466873409683610),(1248,20737679422),(1249,25636626487),(1250,616566985240912468546027159611),(1251,8053252101),(1252,1144036913717887150),(1253,3219739),(1254,170428463505446),(1255,170432825581606),(1256,8117540287063797637321),(1257,1153058409979502793),(1258,66526292525078),(1259,3514649),(1260,105015844110507),(1261,23891599365),(1262,3416421),(1263,8523817070),(1264,3416373),(1265,2302073),(1266,210015244394575),(1267,1720568580225490976),(1268,176475643199508),(1269,1153058409979633880),(1270,8781695141208057897161),(1271,22885163063),(1272,8120926233),(1273,71939794188730202729169068),(1274,1153061707843354831),(1275,1153061707843297487),(1276,441400596197990425),(1277,1148521271623344282),(1278,9371630605862749847611),(1279,8781695141208057634985),(1280,1121523864993988761),(1281,196819494158374),(1282,196819964190790),(1283,210563725353028),(1284,210015244574799),(1285,66527366266918),(1286,9445881510652829982910),(1287,23892639749),(1288,441403346721996836),(1289,71939794188723605458084010),(1290,4685752240441661882376),(1291,1603418372716699653),(1292,1121517267924459668),(1293,3383639),(1294,414379000178720788),(1295,3449175),(1296,25703407686),(1297,69824827408446),(1298,572013783363952702),(1299,2892119),(1300,27716673606),(1301,2531625),(1302,27717001275),(1303,169328817692708),(1304,1071984270165958695),(1305,210015244632119),(1306,1148554810352017561),(1307,2883601),(1308,572011032705687602),(1309,1396207697866973234),(1310,1071983720074371111),(1311,8892375605650315206863),(1312,66526158290964),(1313,51509674140279809373858833862454460420),(1314,8560329705973257519272),(1315,8560329690579020964008),(1316,77380661380308926490812592),(1317,8191340772507713487006),(1318,1017928976788938903),(1319,1053964920902049951),(1320,77380144830941916288123055),(1321,122608030023835),(1322,70126220762173494508462216),(1323,1117025214779031651),(1324,140753663336636),(1325,999920078253891738),(1326,169881795051556),(1327,7017978669840536462358482102829060),(1328,1148550411030216862),(1329,196269000269892),(1330,1148554810352271576),(1331,13758865594),(1332,1387155418501234713),(1333,15705358435),(1334,188023401275465),(1335,77077839544019371282784442),(1336,846779546229620799),(1337,25703497787),(1338,66527702040644),(1339,1603340847549161545),(1340,186923151433753),(1341,1071986469458731210),(1342,67103316034430050258829470),(1343,1071985919098437788),(1344,169337474662436),(1345,1603335349118509097),(1346,14315015698961427202052),(1347,8781690634857973596329),(1348,153937332346902),(1349,1148544913539522743),(1350,484583194241461855984767061255241351610372),(1351,6896781920933711382189141232058372),(1352,20670013476),(1353,569512868125832848445834412073),(1354,14832804012),(1355,139654083371063),(1356,1153061708312797359),(1357,210015244607591),(1358,175925820317728),(1359,175926021677081),(1360,7932955736241568293017),(1361,968391031027605652),(1362,170430141227039),(1363,169334790389810),(1364,12483739699),(1365,170427993604118),(1366,1441321209710395437),(1367,170435509993527),(1368,1085498367852232874),(1369,153933574250518),(1370,175925887369241),(1371,1328580582979977220),(1372,4685968424769788723238),(1373,572017629506977830),(1374,69826169856038),(1375,1603450799047196717),(1376,14094524594),(1377,1076469725167837367),(1378,136905372786872),(1379,139650191056955),(1380,195720251088973),(1381,13208332681418425950249),(1382,12617359453),(1383,1396148323769270294),(1384,1396163717200535577),(1385,8892402629447102578844),(1386,140753260478620),(1387,1153038615817199803),(1388,140752186941637),(1389,1544791303614152742),(1390,1117024664688066668),(1391,140753663393979),(1392,59380204978212),(1393,1765455589385273416),(1394,9187446923243293974664),(1395,66527702040612),(1396,140203907711196),(1397,175926021685273),(1398,1441221703773937689),(1399,140203907711164),(1400,1153061708514123951),(1401,463924643527991346),(1402,25636626491),(1403,441403346722037801),(1404,17181802557),(1405,15839494205),(1406,9445881516150321012951),(1407,124258908324022),(1408,544989436686442532),(1409,999919528095400138),(1410,140203907580091),(1411,186923151433801),(1412,8707921670763829485747),(1413,121510330605755),(1414,58492928381037229164771450258332975108),(1415,1400997),(1416,140203907522747),(1417,1720568580225597519),(1418,8120885270),(1419,188022327271449),(1420,66526628192276),(1421,172627486793754),(1422,3088727),(1423,8707854111820140208284),(1424,23623073817),(1425,6174711833),(1426,66523809259540),(1427,115462077104310),(1428,50583373799449),(1429,195719982514217),(1430,169328817545236),(1431,140203907670238),(1432,27716763698),(1433,2810167),(1434,1612349146650828835),(1435,210562651430980),(1436,3615944684551599964201),(1437,3449191),(1438,3137895),(1439,3137847),(1440,69822679760934),(1441,13208364209366475661353),(1442,140753663516892),(1443,13691756731),(1444,1153061707843092655),(1445,113262516986039),(1446,8191340772506639712410),(1447,1148544913472151727),(1448,188022327336991),(1449,1017933926738911415),(1450,20737482802),(1451,1769969080590188548),(1452,571990141984759833),(1453,131957302050973),(1454,69825162887200),(1455,3800470670434248237076),(1456,69827109412967),(1457,14832050201),(1458,999917878962176201),(1459,15385354707098933878834),(1460,11585127268431583174682),(1461,572013784102199369),(1462,495452590436966470),(1463,495452590436966473),(1464,1612349146651091017),(1465,8523251547150365376681),(1466,196819964190758),(1467,1148554810352115913),(1468,572017629976821792),(1469,999919527893983386),(1470,8670987643621889065156),(1471,855786745484230699),(1472,124259512541362),(1473,1148548761561784510),(1474,8670825501939333439642),(1475,1121513418693992617),(1476,1148547113099706558),(1477,7896161310237211942935),(1478,9187383865151929393302),(1479,14228349077),(1480,1396146124410462255),(1481,2924887),(1482,628943061087708306566259474584),(1483,1058450378587521197),(1484,1121518367436087494),(1485,69952712581795517110399156823844241412),(1486,8154316667875466035357),(1487,8634112156673470054450),(1488,9445818460807802511536),(1489,8523251548799699968169),(1490,486447589332951090),(1491,8670969634171383144620),(1492,122610177507483),(1493,12988021087949090816072),(1494,1022435877099028630),(1495,8560293671679284551816),(1496,972895731106488470),(1497,1121526613773295805),(1498,1396149973305188390),(1499,8523817019),(1500,1720563082667417631),(1501,1144016572148334655),(1502,8523309097),(1503,1153058408100192409),(1504,1703910586891928834940339568640004),(1505,767586904288383888701740711998),(1506,1148549310846885972),(1507,126458199302230),(1508,20871700530),(1509,77380440019353652018593846),(1510,126458065084500),(1511,66526561083412),(1512,22817710157),(1513,117660227125299),(1514,207984203502536376595909754884),(1515,195720318058537),(1516,8120655913),(1517,30830375736082308503060484),(1518,69822948122649),(1519,67103500542409781875867800),(1520,6912696361),(1521,1603422211409682500),(1522,1153045763515326662),(1523,25703497778),(1524,27918327867),(1525,206724830806106),(1526,1022421581367271574),(1527,1603340298128564265),(1528,1153058409375260825),(1529,484583194241461855984582593814504256094212),(1530,27985199163),(1531,1274537387451531268),(1532,8523224525002509721750),(1533,9445881516148173267102),(1534,27649335337),(1535,69823149604889),(1536,186923084324889),(1537,1256522988942049284),(1538,995415378645057725),(1539,571692156717827249231937126173444837261316),(1540,169328146489385),(1541,117572721930475793989894150),(1542,129207516225749),(1543,193520154026057),(1544,960747859315217389068165971972),(1545,8117535783464170193049),(1546,108207347321670099442450516),(1547,9445818464107209556049),(1548,23624032348),(1549,1261055730124251161),(1550,8191327264458147291289),(1551,999917329071923353),(1552,8892402627248079429833),(1553,13135167278297752698916),(1554,1261048030589820950),(1555,126038486647647109917327401),(1556,140203236450487),(1557,1153058409375523029),(1558,20871340073),(1559,8121049147),(1560,14499559723433250127876),(1561,5030567484122876373856105905963156),(1562,169330495340573),(1563,1148540515224379579),(1564,23623016477),(1565,382840057213894681),(1566,1153058409308299417),(1567,1531274456545697817),(1568,128657222557782),(1569,66526628192275),(1570,1058467972921155770),(1571,462798143642073377909074563627525817286660),(1572,136355146301539),(1573,19864559633),(1574,8523364151435908800665),(1575,196825936937063),(1576,1153058408234410137),(1577,1477227411921223688),(1578,414377898989207572),(1579,69825901289551),(1580,117268608628417157407047684),(1581,188023938146383),(1582,186923151433747),(1583,42540448213721505668242495977335210137),(1584,9445818460807668392136),(1585,188022327042067),(1586,32705069070835729072779641385776788362992352804868),(1587,9408915964910835785879),(1588,1121517267924459541),(1589,193519348686880),(1590,9150639029325103300719),(1591,188022326992915),(1592,25234964487),(1593,1477228511835529224),(1594,6369374852115496924540640952549399),(1595,1071986469458690091),(1596,46733405413401),(1597,69824693100569),(1598,8117526774614708166811),(1599,10403119253),(1600,1071986469458690123),(1601,162730472685576),(1602,19864559623),(1603,8781690634857772146863),(1604,990912328639266975),(1605,8117553796212875002005),(1606,190221618995229),(1607,140752388317397),(1608,1144036915529965726),(1609,175930383753241),(1610,7379535382585918791752),(1611,8523309081),(1612,186923151433757),(1613,22817710109),(1614,9482693929058885583050),(1615,23623073809),(1616,120411020501140),(1617,8117535783464169840788),(1618,990910129817329860),(1619,23622557717),(1620,1121523865060974745),(1621,8670825501388973662362),(1622,141304291860606),(1623,990910679573217483),(1624,1387237339365720123),(1625,69520614163240258890276922),(1626,15838453821),(1627,115465181492113176435327067),(1628,229255355883570),(1629,22951944199),(1630,3947986077878371893289),(1631,1261089811427696648),(1632,130304812990620),(1633,22884925490),(1634,1544752266052026376),(1635,8892389116999288766630),(1636,990910129817362633),(1637,169328817414163),(1638,9187518980837935972488),(1639,1396146124410445846),(1640,100065961246871),(1641,1148544913002586302),(1642,3416099),(1643,3448867),(1644,1459212463790161989),(1645,72544109294885952004866184),(1646,231451761541156),(1647,231454445895716),(1648,963211045192985788600021024774),(1649,231454445895721),(1650,20871659570),(1651,8117553796212875288733),(1652,77380144857964063808143528),(1653,190229135458395),(1654,76774685589762096732553314),(1655,53880029634582),(1656,9445818463005819003055),(1657,14966595740),(1658,122607761555607),(1659,9372026982013318381768),(1660,23623639132),(1661,414379000178597913),(1662,1724175665335251888982071854546948),(1663,1121515067961442473),(1664,1153061708111863998),(1665,169328817659924),(1666,22884876320),(1667,233653469216809),(1668,245135098992517561557031370756),(1669,1153058408301404313),(1670,1153058408234295449),(1671,1071983720075550886),(1672,1751954682080706564),(1673,9371999948312939389012),(1674,102266796236921),(1675,1004406083547381919),(1676,66527702040617),(1677,8892389116449197318345),(1678,1396185707164614694),(1679,175926021677104),(1680,20669939757),(1681,196819494387719),(1682,21475344413),(1683,7221379711217133128627242949279750),(1684,188022327271455),(1685,8121049138),(1686,56630687875127),(1687,56630687899698),(1688,945890769034245238156711133275),(1689,990912328840544404),(1690,120410819035284),(1691,1612347497383321641),(1692,9408807852129016660127),(1693,616566079247609641456335503534),(1694,47834460266518),(1695,1121523315305283753),(1696,130857387614374),(1697,70729207950471510334210202),(1698,1144045709810909342),(1699,10293625490892744949764),(1700,1148544913002389679),(1701,6107602969),(1702,188022327271443),(1703,8781695141206178521257),(1704,69824827285529),(1705,25703407638),(1706,130857387475110),(1707,229254751510547),(1708,169328817528867),(1709,9150553436196930125975),(1710,27985199123),(1711,855784546460942375),(1712,8486331036855090610326),(1713,1148548761762881719),(1714,9445881516151394754743),(1715,131954214576300),(1716,210015244001311),(1717,1148547112294277310),(1718,12618608891992795988026),(1719,8120975419),(1720,8191345281055881379998),(1721,140203907596478),(1722,544989436686442547),(1723,1153061708312830135),(1724,1720444883825385534),(1725,9408663729243554046105),(1726,1153061708514549950),(1727,1040442027123564713),(1728,59380540596265),(1729,8080646800015889784982),(1730,20669898772),(1731,140203907670206),(1732,1062978720179380399),(1733,46734143463449),(1734,10330568524683647590420),(1735,20669816852),(1736,188022327074841),(1737,8670956115124821647538),(1738,7010591510958125162646),(1739,1148547113099509926),(1740,481935743368331300),(1741,64382716206256697879199880),(1742,977398230617915541),(1743,8080633281519486861468),(1744,12684820629),(1745,8117526774614708428952),(1746,995399983804268701),(1747,972894631594852504),(1748,927841590474686518),(1749,8781695141208057569449),(1750,1148531167496429742),(1751,140201558532279),(1752,1121517267924459716),(1753,3137883),(1754,1153058409375260841),(1755,1153058409979240617),(1756,59380205051945),(1757,1022438076189417682),(1758,227056064061513),(1759,12988021080252375171104),(1760,196269738483785),(1761,140203907334319),(1762,25703448601),(1763,1022438075988066452),(1764,9408879927317589729454),(1765,105015575642279),(1766,66498779337643686885818418),(1767,990912328840552602),(1768,631421964218832994419017760942),(1769,13208350698567593484326),(1770,1040454124167684287),(1771,6287802019077125167707377180475396),(1772,72846488485888830205403332),(1773,129757137699003),(1774,66527634685988),(1775,1144050660902011100),(1776,20671053829),(1777,1080990367828598855),(1778,1080992568865447974),(1779,1144046262452797478),(1780,1878132998223446075),(1781,1053968770869780564),(1782,238048428646425),(1783,11806952137353191014462),(1784,1612349146919657510),(1785,7969948304128867483784),(1786,93700237423229859704143944),(1787,7969853728537095381128),(1788,93699647181460495489728571),(1789,1062978719843868847),(1790,1053944575909773375),(1791,66527634972722),(1792,954846692007182420),(1793,14094475442),(1794,1148538865957069002),(1795,66524413313044),(1796,8781708649257691111597),(1797,12618536819004387033146),(1798,963872586113998934),(1799,94909827262544455701856282),(1800,594283158134536328401124917446),(1801,75263823593768775060996251),(1802,1080995317913796767),(1803,1076484569850044612),(1804,1058456975657246874),(1805,1121523864993865881),(1806,3984938119418889068599),(1807,122608030015637),(1808,210018935758907),(1809,1071985367463542883),(1810,8523628603),(1811,9371999941715869622344),(1812,131406606360750),(1813,67103463608385938000404659),(1814,5152346127108140625469060663689275),(1815,210022828523647),(1816,1143997876692287573),(1817,1144030863786229852),(1818,139650460352638),(1819,631420755329888854089515360447),(1820,8707921672961711906989),(1821,881484940626415023053642792966),(1822,9371999949412451016790),(1823,8707921672961711890605),(1824,229263879749682),(1825,193520154091600),(1826,1117024663211049028),(1827,140202498285775),(1828,8707723493685574607012),(1829,1720503712999268458),(1830,8117553796212875280533),(1831,837769594772381754),(1832,9408879933363896836265),(1833,1062978719843958959),(1834,8121016370),(1835,1116992771199557683),(1836,954863182198333499),(1837,131953609662523),(1838,12618608891993601409108),(1839,12618608891992795955254),(1840,12618608876592048971834),(1841,12618626906388083589175),(1842,12618608891989574074423),(1843,8117540287063797244057),(1844,990912328102043799),(1845,8191322758108935348379),(1846,1035930177400258623),(1847,1053944578661408874),(1848,131953878958207),(1849,1720503715952541823),(1850,900822188578897983),(1851,1396172513293557801),(1852,8117553791813754970268),(1853,8855392010867141476420),(1854,1035927976698961979),(1855,1387235140342431803),(1856,1121523864054341785),(1857,1080990368769048647),(1858,8486340043503917629498),(1859,9372026982013318119592),(1860,1144050657008746559),(1861,70730646904592900950057044),(1862,1035927978377003071),(1863,139654084345919),(1864,9371765736944066945092),(1865,16107618355),(1866,1040455773703495846),(1867,1053942376886517823),(1868,1720507014756221055),(1869,1017928978198405302),(1870,1035930176997244978),(1871,1720503712730833002),(1872,9445818463006825767088),(1873,69823805015482680128946344),(1874,1720514711739875455),(1875,5172628539734807906794770336891055),(1876,116559507521573),(1877,1040455772025512107),(1878,1053968769125179513),(1879,1720503712730832999),(1880,8634031099579511013482),(1881,1603410121479520324),(1882,9372026984762365960366),(1883,122610245099694),(1884,8707881137267671711946),(1885,14094393464882962882622),(1886,8634112156673470488634),(1887,3615944684551600037929),(1888,121510263587013),(1889,9187528014428355788997),(1890,7822239234750920949799),(1891,886435798775245876927977603158),(1892,1153061708111864023),(1893,529889115314515766831332425787),(1894,172627285237786),(1895,1612358492499599401),(1896,1747441190875791432),(1897,13208440770560141221967),(1898,1144030867007455301),(1899,463924641648795689),(1900,7221379650771506302764221588439046),(1901,8855392028459998699612),(1902,76774168999846745152856114),(1903,1540359729783324694),(1904,76774168999832449622704213),(1905,7379454293601759592507),(1906,9187514495925509226520),(1907,441403346721996850),(1908,8486403086201045958741),(1909,819738699293483032),(1910,1153058409375146137),(1911,14757638469841804517394)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2108816 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3bb633185591dd9 0x216c3ba8a290de5 0x28d4448836b1dda 0x2dc2778c8a1138a) (w 0x36dc44883a51a26 0x198c02285590c52 0x3bcc59e8af49de7 0x228477889c5115a)) (q (w 0x2cf611c8c16938b 0xc545348eeb020d 0x95425887170de6 0x19842478db705ca) (w 0x29a43ba883c820f 0x208238bc2e504aa 0x18cc5a2858d1b02 0x305c5e88b0c982f))) (q (q (w 0x1dcc22d8a3706da 0x1bcc37d8a1b1316 0xe240838b0d8e2e 0x41e12a86610012) (w 0x211c6e182f91875 0x36f43794c3b80aa 0x15640048717161a 0x30ec083848714ca)) (q (w 0x137c330825505ca 0xd5c759410789c2 0x305c2c687771dc6 0x90a532c633168a) (w 0x13444898421056a 0x13843308a65099e 0x3b2a121c9c509be 0x90a532c89305ca)))) (q (q (q (w 0x27140838a351dda 0x2f9c3e24107813a 0x1143318db719da 0x41c0228eed04aa) (w 0x1ea41d28c5e820f 0x3bb465942438aae 0x21ac4068841146a 0x1546e182f90646)) (q (w 0x311a1d2c4df09c2 0x11343a4885717de 0x1f246db830b0612 0x18fc5548c570bde) (w 0x3af45cf888905c6 0x55425b8b450c6e 0x1f6c3fb80831646 0x223c2788663102a))) (q (q (w 0x2f8a2f7c8811106 0xd5c4ca89c593ba 0x90c6b6887f0ea6 0x198c1d285ef1082) (w 0x27408388831102 0x90e2ae8db4820f 0xa9412184870c49 0x9bc0b98bd4874b)) (q (w 0xb942ec45ef8d02 0xe943508716961b 0x41c454865d161a 0x277471d8632874b) (w 0x29b44ca8753096e 0x246427886291136 0x21e44188e5b0ec6 0x19741728255100a))))) (q (q (q (q (w 0x26544e287528d43 0x246644d835714da 0x22d4350865d0f52 0xe9608388a9074a) (w 0x41c1d28e2511a9 0x1dd44d08e76874b 0x41c1d2888a8d43 0xe96330875e820f)) (q (w 0x1d7e4298b1710f9 0x21824d0ca7910a5 0x212c7768a351526 0xbe41918875101a) (w 0x95446388a5074a 0x137c02a888705ca 0x232a406c8b109c2 0x41c443880d1c4a))) (q (q (w 0x38dc32a4107813a 0x29ac2dc8b450b2a 0x17d2406c66109fe 0x8624d9c5fb1366) (w 0x203446342199666 0x3bc0b48bf6901b 0x117415e82bb18c6 0x1f243e38a1f0e1a)) (q (w 0x232c7368af509e2 0x22c444382e5101a 0x140440088a50fca 0x27424781070bfe) (w 0x41e3eb8dc281df 0x359443d82fb103d 0x20d43f585c70cbe 0x234c48d8255100e)))) (q (q (q (w 0x274464848f1c5a 0x27607788b7111a 0x7d20b4c2a31b29 0x2a944e6845b031a) (w 0x2720c6c8fb1436 0x27607788c90a02 0x2b42077c3230749 0x1f223ebcb171666)) (q (w 0xb9c63a480d9736 0x34443378a850d8a 0x8940d2481f8a0a 0x28e24e2c1cd0392) (w 0x1b0c1364a3984b6 0x2b4628889ba9527 0x13445a382b50c69 0x2c363318adf099e))) (q (q (w 0x57a599c60b013a 0xb542c34b9b863e 0x2e7e1e4858a85ab 0x2f562e881e70a22) (w 0x32a25f1c3c90bd1 0x36325f7c4830aba 0x18ca5fbc15500f2 0x18a44274217842e)) (q (w 0x30ee53c8edb182f 0xd5c6658c171135 0x20c4402851b07f2 0x18dc17189b710ca) (w 0x26dc4328c3b096e 0x326c37b844d118e 0x305e535865d0e92 0x21e442786bf1835)))))) (q (q (q (q (q (w 0x30ec12186290e9e 0x19ac27c4c1b9db6 0x39ec1ac895f1a6e 0x219441888050fd2) (w 0x262c4cc8c9b18ba 0x1dfc3c089511436 0x306c43289b70eee 0x18a42ec44f99276)) (q (w 0x197448c4c1b8486 0x1ea4041884e9233 0x94c4cc887904e6 0x5e44db87510f02) (w 0xb8c48c8c1b10ca 0x233427c84b70c6e 0x1dc4535865d118e 0x2a3a27cc8a9182e))) (q (q (w 0x1d463a486bb0dee 0x163459984f91169 0x27432e82170bd6 0xc1c6eb44f98c16) (w 0x2ccc454491984a6 0x1574740884e982f 0x287c536889b0ea2 0x1d460d388310fd2)) (q (w 0x244c1e08e690169 0x2e5c6c9829b0906 0x3a3c13182a50c4e 0x52a05ac55d05f2) (w 0x55457583d705de 0x191c2d88bef109e 0x182c04e8389016a 0x235428c88050fd2)))) (q (q (q (w 0x2d659984f9118e 0x23d41ca81f70039 0x25fc39a851b129e 0x1e5c3a9875713ba) (w 0x378c44d845b06ae 0x1f2454d88cd016a 0x69c3a8871b0ee2 0x140441887e911aa)) (q (w 0x13e460b84f1118e 0x604641401d9666 0xa9c131801f053a 0x19ac42788790d0a) (w 0x1f404180911232 0x2f44693845d1da6 0x1bdc3818a1f1676 0x1fa422687490db2))) (q (q (w 0x2d62808831100a 0x190c747826315a1 0x2d43e48a9b119a 0x2d627888d5118e) (w 0x2d45368b93129d 0x140400e886502f2 0x2ccc305809d118e 0x203a00ecc1709f2)) (q (w 0x53427d40b59896 0x148c1718acc89f3 0x11343a48cdd160e 0x22d2291c35702f2) (w 0x13da00ecb33003a 0x3b144e7415182a2 0xc8432b45b190de 0x98c14c468589c2))))) (q (q (q (q (w 0x86e10d81ea8ea3 0x12ca407c4a705b9 0xb3e16784331582 0x1a7c12f825d0cdd) (w 0x273e6a98a9a9233 0x38fa560ccc314f1 0x2eb45a9480f901e 0x2b3623d842f015e)) (q (w 0x19163c986451611 0x1914477862b19cd 0x74568842f0792 0x17ae2f582168c8b) (w 0x157431046458c8a 0xa9c6b04b3388ee 0xd8a5a9c263015e 0x8a40e54b9387da))) (q (q (w 0x11a41a384ac975b 0x334425a4c17885e 0x10bc234846b068e 0x30ee1de8b469837) (w 0x3a5a623ceb90c76 0x3aec7468ebb1536 0x317e544883e9897 0x12d412082d30371)) (q (w 0x133c4898e9b0c56 0xd1c1bf80ad00aa 0x10bc234846b182e 0x1e342b788cc8373) (w 0x305e1498c4b0f8e 0x90416281bf01c5 0x12840468157127a 0xaa462384d11226)))) (q (q (q (w 0x6f41698236837f 0x38c25981cf0382 0x23409983b30ae2 0x2d6c3158c17119a) (w 0x1f1c3c681bf0b1a 0x6e426e8eb71896 0x342c535842f0c12 0x741548a01159a)) (q (w 0x19b443c41338526 0x18ec1f88b468373 0x18bc0f082de837f 0x19b20e0c9130942) (w 0x1f243818879060e 0x4cc06580911896 0x7446a8acd0892 0x2d4c74341338c8a))) (q (q (w 0x4ce322801d0266 0x78613183191045 0xa940f08eb70f05 0x90600e842f0a66) (w 0xb1621787830a65 0x1e0e2c6862d1209 0xbcc12782cf046d 0x1f1c3c687830c76)) (q (w 0x70414788cd0c7e 0xd2c310862708da 0x14cc1318a6b0ac6 0x7475b8319085e) (w 0x6046f241c18526 0xeb2127c3190ea2 0xd141d442cf868a 0xb3c30d821707d2))))))) (q (q (q (q (q (q (w 0x10bc29981c1049e 0x7475b84d9004a 0xb14065846711aa 0x7421785330482) (w 0x32e09986450892 0x29ac0e0c52b118d 0x312c3e48b3b0526 0x11b41b2821791aa)) (q (w 0x32c60d84dd0166 0x191400e842f0266 0x104426784268197 0x1541a78133895a) (w 0x14cc23b846f0162 0x3adc15281e1085e 0x14cc15281e10696 0x7dc4814241885e))) (q (q (w 0x226c1ab894f0a36 0x355c56489db1872 0x2cd446688a9146e 0x93e1498a6b1a46) (w 0x31c35c89dd1505 0x213c43281550036 0xd2c23742c59136 0x14cc53582c50122)) (q (w 0x3ada162c01d085e 0x2af40c082a10632 0x22a41628465119a 0x11ec22482630482) (w 0x32c23b88d5118e 0x93a120c645003a 0x1f342268b3b0ee6 0x231c62587c90f8e)))) (q (q (q (w 0x90400e847710f2 0x32e32280cb11aa 0x8d41a3834b0b15 0x2bc0b4846d045a) (w 0x93e3b986fa8483 0x904162c74d11a9 0x32c07c842f1d6e 0x8d45cf4241803a)) (q (w 0xa7c302832d045a 0x9042328199053a 0x3e426e84d9054a 0x3b720ccc01d0196) (w 0x90644788ad04aa 0xa9c500432d8e9a 0x740cc8563065a 0xa9467f41998196))) (q (q (w 0x2bc1ba846c865b 0x1d3423b842f07d3 0x38d400e81990196 0x32c0cc8477065a) (w 0x2bc1624199803a 0x2cec295836508da 0xa4c4638e990f92 0x742178a6b11aa)) (q (w 0xb120ccc0cb0332 0x74065819908f6 0x2bd42808be68333 0x23544638aa91116) (w 0x22b2065c0cb0332 0x6664478bbb13fa 0x21aa322c55d1c35 0x108a3a6c8570f0e))))) (q (q (q (q (w 0xeb61d783ad07ca 0xf960c0816d038d 0x108e7578e8d0c85 0x12d23c1c6631b6d) (w 0x108a3c3c42f1c26 0x2c34065482392ee 0x17cc11482489207 0x165c16f49058bfa)) (q (w 0x276e30282a08b2f 0x244c24f803d00a9 0x13640658663168a 0x7448180f909ba) (w 0x21fc2918856807b 0x39cc02287c91102 0x1e0c4e98c510482 0x240c065801d0cc6))) (q (q (w 0x9945c0403d807a 0x444259834f093f 0x10bc31b8633056a 0x1143a688868a47) (w 0x8142fc85a51c6a 0x108415a85590c6a 0x133c268891318c2 0xf433189d30a46)) (q (w 0x240c07c84d90196 0x11dc67f403d803a 0x250c20487868197 0x195c342831d1022) (w 0x136c32e852f0bd6 0x7401e84db01f2 0x3e43308afc81f3 0x7600e803d09b6)))) (q (q (q (w 0x3e6027805117c5 0x1a02291c25314d1 0x2dbc77445eb8de6 0x342c2b186208e9b) (w 0x82e105817e8f0f 0xfc2408c25317cd 0x141c2b843f1877a 0x78615281e09207)) (q (w 0x34b24e9ce27112d 0x10342a249fd86d6 0x14cc0d04a838a86 0x2bf648984a5159b) (w 0x102620484050a81 0x2d4e2a287150a81 0x12b4257834701ee 0x154c60bc43317cf))) (q (q (w 0x2c264778b0898c3 0x22d446a8a211465 0xd5c6cc4a2190f2 0x150c2d28a209467) (w 0x17a41a8819b06ca 0x1772510c01d0aa6 0xd1c2538541127a 0x2c245108c759226)) (q (w 0xd8c25285330c12 0x318426884cf1226 0x74287801d0aa6 0x2e8e1528ba29443) (w 0x203a630cc610039 0x244c26888ef03ca 0x17a2407c4cf168e 0xddc63a85450336)))))) (q (q (q (q (q (w 0x742a98c61101e 0x288600e850f1442 0x23406f83991151 0x186407a830f0c36) (w 0x25242578be704a2 0xa400e85330c12 0x305a046ca210866 0x23600e808d0aa2)) (q (w 0x28ca4a4c5031dc1 0x2194466889b02f2 0x203c51084b71152 0x177469d4a33811a) (w 0xd44253893d182f 0x129e48984a5101e 0x28cc2a88377148d 0x244c25285330c12))) (q (q (w 0x236510801d011a 0x234510c50f0039 0x150411985dc811b 0x362c42942338a8a) (w 0x28ce456889f10d2 0x14421987bd0959 0x31d60468c6180a6 0x385c1c087bd0265)) (q (w 0x133c4898363094a 0x4ce00e805300a2 0x21e2654c08d18ea 0x26c1404abb9576) (w 0x22e443e88530872 0x23a41a98abb115a 0x12d41878251171a 0x55c2528ba30c12)))) (q (q (q (w 0x1024268891315fa 0x1942d28a830302 0x14c0288ca90aa2 0x31d425b801d011a) (w 0x384a046c01d0a1e 0x143c140c5330706 0x8ca187c42f095e 0xa041c183a3094e)) (q (w 0x143c217880f0a66 0x11dc28781328503 0x10bc140838508d2 0x23600e808d061e) (w 0x2d4a099c38111cd 0x270c4374281868e 0x236586808c861f 0x12d458483470465))) (q (q (w 0x18245f382d309a2 0x8c42a443a38866 0x2c241a38c17046a 0xb4c25784b509a2) (w 0x10cc1d186090a66 0xb4e510808d003a 0x2d4c03189430a85 0x10cc71586088747)) (q (w 0x2c34510808d05a6 0x7942cc8584811b 0x12964d088ac85a7 0x213c4328d8b1135) (w 0x23422ccc8a9094f 0x2b32473c8ad1292 0x103c2a085530866 0x740298e950816))))) (q (q (q (q (w 0x8942a148e9811a 0x86c17042258452 0x13bc1c18b528437 0x250e1de84b28453) (w 0x311c1a883ed1d85 0x252600e84a10952 0xb744898943168d 0x37547558949127a)) (q (w 0x8a402a84ef0706 0x22d2114c01d011a 0x1f2450f894388b6 0xd9446a89499c5e) (w 0x8a426e801d0466 0x8ce299808d11d2 0x239a407c80f137d 0xd1c64484b71292))) (q (q (w 0x34ec2a9855106ca 0x50c40785dd0466 0x8a402784dd01ee 0x74474808d0a66) (w 0x103c2a0408d8866 0x2c3404642298816 0x1f24381866c811b 0x189c06780248467)) (q (w 0xdf423b82cf08da 0x143c04642cf8c06 0xe042a0408d803a 0x55c06d45dd8ba6) (w 0x14ba06dc0f5171e 0x203e00e808d0ba6 0x152474c31f12f9 0x7404688e9101e)))) (q (q (q (w 0x17541bb87aa901f 0x15418f8b489293 0x203c26f801d0cba 0x1974342480f811a) (w 0x21e2407c08d101e 0x22224d0c88b176a 0x26fe440887f174a 0x2dca140c4090501)) (q (w 0x10260ce82a50fa6 0x368a2e6c5cd1b55 0x10ac265863715b2 0x120456c81ba8fa7) (w 0x39fc44347d38fa6 0x194409d8b4c9507 0x12046854abb864e 0xd041a2858a959b))) (q (q (w 0x2bf64958a0295b3 0x2eb2513ca2709f5 0x1ed2584c0550e2a 0x14440614b0d84ca) (w 0x1f4a061c4df0b9e 0x2ac02a4b4d8cba 0x2ae5a785d30a72 0x2efa5a7c5031b71)) (q (w 0xc8c5a44b8d8cba 0x2eb62878532971f 0x15260bc65d0ca9 0x17742f447478e8e) (w 0x246c5f145e98a1e 0x3932061cbd50186 0x31145c44c478792 0x32a6177867298eb)))))))) (q (q (q (q (q (q (q (w 0x6fc0cd858d15b9 0x15428782810a86 0x28320dfc4250c96 0x2d340df87470ca2) (w 0x6fe26584df09c2 0x6fc2df865f0e8d 0x1ef20dfc4df09c2 0x12bc256865181ee)) (q (w 0x23a421584cb0e8f 0x143c2ee41bf837e 0x143c5a945dd80aa 0x6fc26f84e1067e) (w 0x23a41a085e88f7b 0x250a0dfc1bf0f7a 0x17a630687af1436 0x39443dec36511a6))) (q (q (w 0x2d340df85670a1e 0x132c25741bf9236 0x143c099805501ee 0x28360df88e90856) (w 0x2834581c3411605 0x8da0dfc1bf0856 0xd44259853b05ae 0xb8c6e642378a1e)) (q (w 0x132c58281be8a77 0x143c0998054837f 0x30e06181be8267 0xd1c0dfce4d1a69) (w 0x2d34753842b067e 0x132c48d850f0186 0xa0419f81be941b 0x137c061842b16a6)))) (q (q (q (w 0x26820dfca0d09c2 0x143c0df49a19cb6 0x28362878542837f 0x6fa659c5d50336) (w 0x197c0b041bf8996 0x2bfa0dfc1bf1987 0x35c32d85350156 0x6ec69a89af0916)) (q (w 0x6fc25683410186 0x196a055cb4d0856 0x132c0554535935e 0xb8c49888d28157) (w 0x236456e858d0c76 0xd1c304825104ca 0x2cbc69a80770a1e 0x10ac2568341169a))) (q (q (w 0x132c05581bf0186 0x30c0df8c748157 0x23a432840ab8156 0x10ac26d84af095a) (w 0x6fe26d85348187 0x6fc29b8e6b1ae1 0x12b425783410186 0x132c05584db0856)) (q (w 0x1542658e468187 0x6fe26d88e91252 0x174c28784cb17cd 0x30c26d842b037e) (w 0xe0c4ce40c38156 0x12bc1a088250272 0x2ac26d842b095a 0x102055c4cb0186))))) (q (q (q (q (w 0xd4425483bd127a 0x6ec24580891236 0xe1c5a6842b1a6a 0x30e05584db09be) (w 0x16344698a6b14e9 0xd4c5a680ab163e 0x30e0618dcf01ea 0x30a0dfcad70c6d)) (q (w 0x271456e40c3986e 0xb8c0b6863b0b1a 0x2784129826f04e2 0x157c30688790f62) (w 0x334302829b11a6 0x35c06a844f0916 0x34cc22780770916 0x2d3461b84db0856))) (q (q (w 0x30c1a280ab0186 0xb946e640c38996 0x14d6469888b04aa 0x14de0618b4d0856) (w 0x194633b83c314a5 0x18cc31b8b5b1981 0x26be3288dce91b3 0x132c06184e10a6e)) (q (w 0xa16142860c8187 0x14aa061ccc30185 0x196c2d285379d06 0x18343db892b118e) (w 0x22c23a831f14d6 0x34d40dd8825021e 0xd0402784af0156 0x43e21580c3095a)))) (q (q (q (w 0x20942e3831f0cb5 0x30c2568341009e 0x1d1a087c10f0856 0x43e061810f0856) (w 0x12b408783410a69 0x330c5a6842b0186 0x36601480d8821f 0x234a087c4cb021d)) (q (w 0x30c5a68c8f0cbe 0x2f5448d40c3821e 0x18346de87ae821f 0x226c46388b50a6b) (w 0x234c05584db0e8f 0x30a055ccc3169a 0x2f7a055c0ab181a 0x49449e40c38856))) (q (q (w 0xc7c055835d1b3e 0xd846cf412596b6 0x18ec5a382f305ea 0x34ca092c1250156) (w 0x2096215844f1b3a 0xf0a092c1251235 0x2ac69988250236 0x271633b83c2904b)) (q (w 0x49427089af1049 0xf6c1ea84f2824b 0x26be28184b087ab 0x61a092c4cb0249) (w 0x5bc0614a53863e 0x132c41240c38856 0x4942158b0282df 0x43c623412582de)))))) (q (q (q (q (q (w 0x49421584cb1a6a 0x43c06180aa821f 0x43e15781c48187 0x2ac1ae84cb0185) (w 0x15341ce40ab9986 0x49601181c68187 0xdea0b7c3210cb5 0x8c6cd42af833a)) (q (w 0x143c3de835086f7 0x1042af83e307da 0x12a411b43e389b6 0x24f41038a5306c6) (w 0x2d6c1f1855f007e 0x195431684330156 0xfc46ed4237863e 0x8de21282370742))) (q (q (w 0x12cc05d80db0b31 0x143c2a18281033e 0x32cc01480ab090a 0x136c2708433046e) (w 0x18ec5c983508177 0x2ac2548609059a 0x36e26d84df070e 0x24f41de85a31bb5)) (q (w 0x36e06d84b3063e 0x163411bca771135 0xd141f842cd8c76 0x22a41668b470c5a) (w 0x234c30687b113ba 0x195421280ab09fe 0x128449e42cd863e 0xb3406d43639226)))) (q (q (q (w 0xc7c1b180bb0866 0x1edc49585368177 0x234c535860d118e 0x136c05d85a50baa) (w 0x12cc4e28e788177 0x36e3028549068e 0x992166c50f0c11 0x10cc2ea80db033e)) (q (w 0x10cc05d82cd09c2 0x226c220894281b7 0x1ebc3dc8a1b0ee6 0x12dc469860d1c8a) (w 0x36e05584db01b6 0x36c1b1c1dd0139 0x2ee05584db0176 0x377206dc5551a9d))) (q (q (w 0xe1e0bc8d27086e 0x1c1c1c380db10c9 0x2f4464d85d706ca 0x20143f488cd1286) (w 0x286c3b98a371152 0x1ee44ee897f13c2 0x84430687b10f5e 0x175405d838909b6)) (q (w 0x21e21f1c8d30156 0x1a5c4328169154a 0x2445428387109e 0x257c2eb87070296) (w 0x250c64d8bd108ba 0x1fa445a88cd118e 0x84418f88a9100a 0x1ec44f0897f13ba))))) (q (q (q (q (w 0x28dc3d78a1b11f6 0x52e30687b90ee6 0x15f209ac1351261 0x2ac30687af0296) (w 0x136c1f180bb0712 0x378c22d40bb91a6 0x5a630687af1436 0x2e3a1c3c5531965)) (q (w 0x28ec2a343e38cba 0x110c30083650d7a 0x13fc51e43f185f6 0x287c34f827d08b6) (w 0xb9475f44258e06 0x226c1c38865086f 0xfc41f18878870f 0x140c45a85d504aa))) (q (q (w 0x140c1c38551119a 0x136c45488cd1116 0x2ec055880f003a 0x20f43eb88548177) (w 0xf8e2a78cb2870f 0x22ac4408bd910b5 0x20cc2818b0087e3 0x2234220c88910fe)) (q (w 0x4543d68c328943 0x121427088f902ae 0x12a601484db0156 0x21ec46f89f910a1) (w 0x3ac42818a6511be 0x136c55482ad0952 0xab605583f10942 0x200c15683231b85)))) (q (q (q (w 0x2522156c0bb07c6 0x30e05d82ad0186 0x370a156c8030175 0x137c32f89b3044e) (w 0x2ec061839d0b8e 0x238420d84f887c7 0x175c019890b0e86 0x35bc44040339592)) (q (w 0x95472044a19bd6 0xca254c7b1110e 0x26944ee82111872 0x116c1b68cbb12fe) (w 0x1dcc51b84a91436 0xe243d887af0f72 0xab404e84a107c6 0xce05584db0186))) (q (q (w 0x117417d809f0319 0x20b4462888910ee 0x1ebc0198a1b0fce 0x84432f8a990c22) (w 0xab404e80bb0b8e 0xce06184db0156 0x2a444e6824507c9 0x278447d88210046)) (q (w 0x1ec43d788ff108e 0xb9430882fb12ce 0x197c54c88711552 0x228444188b10b8e) (w 0xab404e80330156 0x2ac061839d07c6 0x2942019c0bb09b6 0x27ac2a389b30736))))))) (q (q (q (q (q (q (w 0x19842a58231044e 0x171c019801d074a 0xce26f80ab0176 0x22a205dcde91115) (w 0x6044d040c38156 0x250c1b28d97190e 0x1ebc47d8a1b1116 0x143426d85d117aa)) (q (w 0x636469860d0066 0x41e2e8865f020d 0x237a0c6c033031a 0x2840fa850904ba) (w 0x21ac22d845d013e 0x2863ed88871106 0xcc5ea85e90139 0x375a156c0ab09b6))) (q (q (w 0x21e472d836d04b6 0x23ec3f488b5118e 0x1ee43b98a370142 0x27430687af1436) (w 0x136c108803317aa 0x222a050c2ad0156 0x1c82156c03317aa 0x286c6378a4106a6)) (q (w 0x199a1cec60d0f5e 0xb9412a831512ce 0x1174463836d073a 0x19fc3d78a1b0422) (w 0x1ee43b98a370f76 0xd9400b82750c1a 0x136c04e85e9116a 0xcc05080ab17aa)))) (q (q (q (w 0x41c061818d055a 0x8b45cf40a18066 0x2ac00e850d0ba2 0x14342a985cc820f) (w 0x41c32e8d00831b 0xcc05080ab003a 0x28600986668067 0x292a019c0331235)) (q (w 0x2ea083c433068e 0x116c1b28d971c46 0x18443d887af1436 0x140c22140bb8baa) (w 0x23a405d88d2845b 0x25f41918231165e 0x41c2a440bb8066 0xb9c48542ad8a1e))) (q (q (w 0x171c32f865885cf 0xe961b687ee873b 0xcc18f839d1151 0x1f54250439d8156) (w 0x22ac45480330156 0xe761ce80bb0156 0x185c3d788fb0d5d 0xf962e3893487c7)) (q (w 0x11640b483890295 0x5a6019865a8297 0x2f5405d80ab0295 0x12c4443414b91a6) (w 0x110e535860d0f5e 0x116405d814b06c5 0x7d441c43638156 0x140474e8d5704ba))))) (q (q (q (q (w 0x12864bf89a510d6 0x96c3d183a508b5 0x20c4463888b10f2 0x26941b185d10426) (w 0x1ebc4bf88fb1436 0x274019860d0f62 0x2ec22c80ab0296 0x2ee01983e5073a)) (q (w 0x231a0a5c2790a61 0x9e601988e907ca 0xcc05d83e51169 0x2d0c584886486c7) (w 0x21e42af80d101a6 0x2042348a7d0166 0x13c535852b06ca 0xcc5ea842f11d2))) (q (q (w 0xc7c5c185a500a6 0x18443db892b06c6 0x9e613c803307ca 0x22d41cec0af07bd) (w 0x24430887b913ae 0x358c13187150542 0x14c05583e504f2 0xc7c01980bb009e)) (q (w 0x2ee05d88b484f3 0xab21d2c70d1635 0xcc4be85d50462 0x202118c279009e) (w 0x23ec13f8091020e 0x396c12d860d0f5e 0x2ec027888b10f2 0xe72083c03304f2)))) (q (q (q (w 0x14ac1b280810122 0x231c10985a50156 0x1ee44eb87b71256 0x233430688c70a0e) (w 0xcc05d8231020e 0xd8c6228b828177 0xcc1f280bb0ba2 0xf9446940bb84f2)) (q (w 0x214205dc0bb0066 0x1754297410798f2 0xcc05580bb003a 0x84e1ab889c8177) (w 0x2ac6308ec10265 0x8c612988de8267 0x233443c82798a06 0xcc59788d3055b))) (q (q (w 0xe761ab8a4086c7 0x174c02a80f70435 0xd8c6b1831d04c6 0x1ff21b1c0330176) (w 0xf9600b801313aa 0x12a644482fb10ed 0x1ff226dcd4d1211 0x137e00b801308be)) (q (w 0x13864458c2f1199 0xcc597836311a6 0x35cc49b8b9a86c7 0x14de258888089f3) (w 0x22a430887af09f2 0x13e601980ab1bd6 0x15f632f868514c1 0x52c22f4599918e)))))) (q (q (q (q (q (w 0x37fc12f825d03ea 0x1edc49585071062 0x34a43d8897f134a 0x24d430887af1436) (w 0x3c403a414b8b4a 0x24bc47289cb1936 0xacc247883111c2 0x52c6f8876b12fe)) (q (w 0x26943dd87b71256 0x257c69487b112fe 0x248430887af1436 0x137c30887b71256) (w 0x13e430887af1436 0xcc05d83630b32 0x1a1449b8da88297 0xcc0a588790cbe))) (q (q (w 0x2aa446f414b8176 0xd8c0a584430a0e 0x15f425888828297 0x22c428386110f5e) (w 0x2ec019814b116a 0x94c480414b86c6 0x52e1b1814b10ee 0x27422fc57d11a5)) (q (w 0x2ec01980ab0296 0x1664221409d86c6 0x36b20a5c0bb0066 0x3742221cd73126e) (w 0x36b46b944f99b5e 0x13e601980bb09f2 0x33c0698561075d 0xa8404883df0546)))) (q (q (q (w 0x37c444d81810092 0x98c18e80ab131a 0x1edc3dc892b13ae 0x169420684030c22) (w 0x13e449b814b1ac6 0x77404e803306c6 0x27401984f9126e 0x130c46640cf86c6)) (q (w 0x33c22188b48297 0x27405d80330296 0xcc37088d2819f 0x2a1204ec0cf013a) (w 0x18ac16a40cf89b6 0xf1c2198e05096a 0x5bc32d865300aa 0x2f8a0a5c0330176))) (q (q (w 0x2ec019814b0b9e 0x18ac0f285868297 0xf1c2198e05174e 0x52e0a5809c82df) (w 0x5be2e7816f0ca5 0x77617d83030941 0x1ec44bf89a507c5 0x18343d78a1b12be)) (q (w 0x2743ea80c285ab 0x2abc6cb40c38066 0x18443d788fb052a 0xcc3ea8878852b) (w 0x5a417c8295013a 0xb544634295813a 0xbe402e888b05ab 0x18343dd867f07ca))))) (q (q (q (q (w 0x52c04e80330faa 0xcc04e87d510f2 0x30e0b480c3052a 0x2f14295836d07c5) (w 0x1fec440886f114a 0x17242d287df103a 0x2ac30687b71256 0x239412f8a4282d3)) (q (w 0x221c4af8b7503ba 0x24ac3dc87b1102a 0x286c69488fb0f6e 0xb520eec60d0f5e) (w 0x1eec33f82fb00ba 0x1ec44bf89a503ba 0xd4c4cb405d8c1a 0x77613b8721096e))) (q (q (w 0xf942d2805d10f1 0x30c2e4814b02d2 0x17604e80330faa 0x196a061cdad1711) (w 0x38020b4c0331b5e 0x7f40fd83f1024a 0x144425b862b0b12 0x2ac3ea82770792)) (q (w 0x2dd460a81810cae 0xb402a88a5064a 0x24ac0a581690b4a 0x174061860d0f6e) (w 0x2ac04e80330176 0x30c3ea88c683f7 0x772061c0330176 0x18343db892b189e)))) (q (q (q (w 0x7ec0b485a50186 0x17604e803300ba 0x22d2061c9591101 0x174019809d0faa) (w 0x5a654f884480bb 0x162a0eec2550585 0x196c2868e0913b2 0x173c019814b078e)) (q (w 0x3720fdc09d00ba 0x51c14b8023090a 0x8e40e281cd00ee 0x5b4151826f0672) (w 0x5a412a82e51a3e 0x278417c83f10186 0x18343dd867f0f62 0x4d454840c39102))) (q (q (w 0x20c417282551936 0x277401987d5118e 0x1ec44bf89a513c2 0xcc3ea888b0c1a) (w 0x7ec01680c307ca 0x173c32d82c90156 0xcc04e814b00ba 0x27845498438805b)) (q (w 0x1f54469405d92fe 0xb604e8033005a 0x2b404880ab0945 0x10bc25a8347133a) (w 0xb46b9805501ee 0x2ec0af80330176 0x2e9c2ce84fc813b 0x2b3c43c40c3885e))))))))) (q (q (q (q (q (q (q (q (w 0x2e0447d82511116 0x2674048860f0f5e 0x27402a83830a1e 0x2e0c0198d730bb6) (w 0x20204ec0bb005a 0x176c04e8c670706 0x2ec0168b831ae6 0x2dec040409d8066)) (q (w 0x376217813f0276 0xb405d8055013a 0x2454445409d8066 0x1eec4f0870d0cfe) (w 0x18bc31586110f62 0x3b2417c89451226 0x1f5421780551712 0x2ec016809d0186))) (q (q (w 0xd2c24f41358066 0x4fe01680330186 0x2720a3c5771939 0x1854443413f827e) (w 0x71673e8dee8297 0x317a0b4ce5902d1 0x19fc40d8169159e 0x1ee43dd88fb13ae)) (q (w 0x2b43078aa90f5e 0x15409f899d0122 0x2ac01680bb0186 0xb0209fc09d0066) (w 0x73c304825105ca 0xd1c25a858901ca 0x1c3432b81470696 0xd94306814b0f62)))) (q (q (q (w 0x15409f80b10102 0x4d45c185a5085e 0x2ec016809d0186 0x30c62241358066) (w 0xb40198135013a 0x14423c8132813b 0x30e217838508d2 0x317a099c66d10dd)) (q (w 0x23ec4eb81330cda 0x30c30787af0f72 0x334c17c80ab0176 0x2741c280810122) (w 0x3552061c02d0066 0x2040618133852e 0xb466983850ba6 0x336c43240c3813a))) (q (q (w 0x2d0c0c080d101a6 0x231c296808108d2 0x2ec5c185a5081a 0x24ac2af8a6b085e) (w 0x24dc061860d0f6e 0x30e04e802d0066 0x12dc09acb071135 0x24dc2178405095a)) (q (w 0x1a2c040413f8066 0x22a406182f9027e 0x1ec43d7897f11f6 0x24dc05588790c1a) (w 0x30e019809d005a 0xb406184790f3d 0x123460d40c3813a 0xde453e413f8156))))) (q (q (q (q (w 0x10bc01980c3027e 0x30e04e8051005a 0x358c20684ab0101 0x27401689370156) (w 0x178a09fc0330186 0x292c2028081015e 0x4fc5378b8305f2 0x24dc028842f0186)) (q (w 0x2ac04e802d0066 0x1c340ee888a8187 0x161c0e7860d0f62 0x5bc072862b05f2) (w 0x205c4d888ed1ad6 0x10bc06185cf078e 0x2740168033126e 0x29bc1648b82813b))) (q (q (w 0x4fe2028a4a8187 0x27405d803308bd 0x52e29f8d38828f 0x15406e8d7311a5) (w 0x274019802d0176 0x144217813e81bb 0x2040578106827f 0x2e0c17c80c3027e)) (q (w 0xb401980dd14de 0x51c44680ab1156 0x2ec02a402d813a 0x74019865d13ea) (w 0x2aea040c0ab005a 0x2ac297880f0176 0x197432b8081064a 0xb62198033005a)))) (q (q (q (w 0x194a019c39b0a8d 0x28c413e40818baa 0xc7432b409d8bda 0x2ee29188408157) (w 0x22aa061c8f310f1 0xb44c740dd8426 0x4a4093827e820f 0x4a60c08546824f)) (q (w 0x64a09fc47511b5 0x2b1446a4147956e 0x12e47194169803a 0x2340cc416f915a) (w 0xaa40b788c28333 0x5bc154819882df 0x214684416f854a 0x5e4508898300fa))) (q (q (w 0x88c11382d88333 0x1e413841dd8492 0x117445a41fb84b2 0x84e1f784d683fb) (w 0x97e274802d09dd 0x9de302860706a1 0x116a14ac22d11a1 0xa5e015872f06e2)) (q (w 0x120444d86e71151 0x34466d42c18906 0x34fc0ce8bf90aa6 0x14342a9840881a3) (w 0x26545f7889a8587 0x188a16ac4b9118e 0x142c2f643518aa6 0x24241788a8486c7)))))) (q (q (q (q (q (w 0x17b466a827304b2 0xe7c014437993c2 0x54625e8150873f 0x369a1b4c36911c5) (w 0x198c61543af8852 0xcfc5cc43df8ab2 0xfc6059814107c7 0x2b3415283af1762)) (q (w 0x100e23984290c4a 0x101623984291761 0x102665084cb1915 0x92c0bf8a4d0385) (w 0x9c045803b068a 0x19fc649888a8887 0x23544278e730f9e 0x18ac1a288dd0a66))) (q (q (w 0x13b4029844308a2 0x186c32e83df0f7e 0x10141f880b10806 0x15741a084090aa6) (w 0xebc1f1842908e6 0x10a459343e388e6 0x1f2459d81c08813 0x85c1a58e3e8383)) (q (w 0xcfc6d8862b0812 0x85e32e8365068e 0x13b42038e191619 0x6ea204c03b1752) (w 0xec47784090742 0x1c0c74781b88743 0xe8446a8c4b0f92 0x11b42348091015a)))) (q (q (q (w 0x19742398429042e 0x2241af80408373 0x6e454a8db11432 0xcac0de829e8373) (w 0x6ec67984ed15ca 0x4fc202840b0f4a 0xf8c0dc80af183e 0x11cc214861b0aa6)) (q (w 0x4fe201865d07be 0xebc0dcc3f10809 0x11cc31382a508e6 0x2a720dec13f1c36) (w 0x8ca10bc2e513d2 0x85a119c9c3060e 0x2c84423421784a6 0xf7e18388728743))) (q (q (w 0xf8e42987d7111d 0x393a1f8c7a7115d 0x1932201cbbb158e 0x310470e44098a06) (w 0x2132221c8711126 0x1f2428184250b6e 0x211c12d89c3088a 0x100c41f88531082)) (q (w 0x388425c827a884b 0x5543eb887d10e6 0x16dc381809c84f7 0x270c62087c90f8e) (w 0x22e4438825b1472 0x1f5c13d886e813b 0x12e4594409d813a 0x220c440886b110a))))) (q (q (q (q (w 0x2762128403013a 0x220213dc9c310e1 0x21bc42288ad16b2 0xb9e17482e6884b) (w 0x922174c1d70575 0x10222fc421007e 0x14441f583411c72 0x15ba1f5c035023e)) (q (w 0x22e2242c3b70b52 0x18fa1f1c87d07c6 0x2d6c109412d825a 0x12866a58894893f) (w 0x10d44218c95011a 0x5045a944a3913e 0x27ac44d446788ce 0x128c01684a08957))) (q (q (w 0x1286255847b1086 0x117e4d9845f19d1 0x12ae3998c7311c5 0x136e01d81e514fd) (w 0x270a274c4b91329 0x1a5437d44ef966e 0x3ac04a80791996 0xe9409844f984aa)) (q (w 0x3a40a482ff0132 0x52625c89848263 0x5c217fc8ef0c75 0x81c125414f829e) (w 0x1a6c2d9852c840f 0x95c12c866f0346 0x25dc69843a58bfe 0x13f63b7876d0e46)))) (q (q (q (w 0x142e4bb87111a61 0x15442448baf0759 0x11821d6c47306fa 0x1186227845107da) (w 0x232c4588d5110e9 0x554427453f9096 0x158625c84f70abf 0x15f64268b2910ed)) (q (w 0x195a1f6c3ed089d 0x16661648655081e 0x3aa22d4c77510bd 0x16ce172826d0e2e) (w 0x21922e6cb310de6 0x175644d884f0c52 0x190a2f4c55303a1 0x1fd230ac63f0442))) (q (q (w 0x186e00980151556 0x2bc24e813702b1 0x15209bc023183a 0x5661918325055e) (w 0x363c13681091781 0x32da002c173000a 0x1ebc4bb87b10e46 0x15140c08ab8855f)) (q (w 0x49408743238b4a 0xdf406d8054821f 0x2b4a06dc4e309ca 0x362c45041258a1a) (w 0x1276423885d1126 0x140429f85e90139 0x1f2450f869f1c16 0x27631e8aa90f8a))))))) (q (q (q (q (q (q (w 0x172a29fc50d198d 0x10bc256811311de 0x172e4d883c709b2 0x22e4252891d0ebd) (w 0x6742a7853e8bd3 0x160c1a385408a7f 0x153c2db850d0b2a 0x1154214848a8c9b)) (q (w 0xdf4246465988ae 0x2d4a235c46f08d6 0x3a8c02a448d8452 0x11b423384688cc3) (w 0x1a2e4a688a48d0b 0x21f44348e77111d 0x10c430446959196 0x139402a46af8a22))) (q (q (w 0x2e6c4fb86571692 0x2c8c42446e193ee 0x1d2453c884e8e0f 0x38cc18386430f92) (w 0xaa445484b70dc2 0x1dcc2b0471586a2 0x1c1c4e185618f9a 0x19ba383c80f1c66)) (q (w 0x125c07686c519aa 0x50c03247218e46 0x1f0c0c6850d1a02 0x1772032c5530b92) (w 0x18d22eec321063e 0x2f9426b8b4716b6 0x86c28783770c0e 0x2d242e9825f027a)))) (q (q (q (w 0x1942ee86550cae 0xaa438a84870e0e 0x12dc2a983510c42 0x3b62032c8a9101e) (w 0x17226bc9dd12fe 0x213a2eec58d15f2 0x22a425b87079646 0x22d453688c68e2b)) (q (w 0xd5c21c87451436 0x135c2ee843a8e67 0x1ccc44d44d792fe 0x19438a86291a1a) (w 0x22d2032c8a9096e 0x22a425b889b132a 0x2c8c41f45dd918e 0x1dae31482430e67))) (q (q (w 0xd4431082a9090d 0x12dc3b585dd0aa6 0x10fa032c0651152 0x10fe04181551a0a) (w 0x17762518357109e 0x1960328d0d0e29 0x31745568d470149 0x5540a682530cda)) (q (w 0x30e43cb8a3709ee 0x1c0c3b9867f018a 0x1f3c3a486bb0dee 0xc1c4e187c90f9a) (w 0x1e0c39984a31c66 0xa346868b3308b2 0x22b46e289c28e2b 0xa3438a886f108a))))) (q (q (q (q (w 0x125238ac7831a1a 0x1b0434b80ed07ea 0xe2403c80210d06 0x2acc5528ccf09ea) (w 0x1dc4243896b018e 0x188439186bf0d7a 0x5543a9875b143e 0x1fec4228b8b162e)) (q (w 0x3bb44508253103a 0x69c15988a310de 0x19438a85590f06 0x192010c80f096e) (w 0xd5c41340799dda 0x1f243e3809f143e 0x270c27784f10466 0x17cc20f8b46892b))) (q (q (w 0x107e2ca85b90c6a 0x3b41368ca90d8d 0x10ec64d84970d86 0x262c36483590de6) (w 0x140c3518ee71662 0x262c3528c5d1a52 0x107c42685030d46 0x12542f48621090e)) (q (w 0x24424880b0fe2 0xacc305825319f6 0x211a20fc80f096e 0x12dc20f84f59646) (w 0x15643c180790e66 0x8425b80650e2a 0x3b41fa83ba8043 0x1c82032c96909e6)))) (q (q (q (w 0x1dc43818aa50c36 0x125c24983d100ca 0x317421c89a50e46 0xacc25b897f1936) (w 0x2940b28c0280cb 0x125c5a0806f0256 0x1ff445c82330bda 0x12dc39180650fc2)) (q (w 0x19612980210cba 0x1943e389c311a9 0x84331865d017a 0x203c0108663117e) (w 0x22a4010866310f2 0x342032c0210cc6 0xb5445a40798552 0x203c0108663117e))) (q (q (w 0x98c0f088a900f2 0x196010866300ca 0x34654d896314d9 0x22d446a889b118e) (w 0x98c0f08bef00f2 0x194010865d0cc6 0xb6409d832e80cb 0x125446a407985be)) (q (w 0x4ee3f48805117e 0x12dc1598879116a 0x203c010865d0cc6 0x8433180651152) (w 0x13dc13184fc80cb 0x2114594815510de 0x38cc38388a31142 0x197433184b700ca)))))) (q (q (q (q (q (w 0x19640780210c5e 0x78601086631151 0xcbe3e487490269 0x3a6475282630d5d) (w 0x34fc197c8d5065e 0x12dc154864508f6 0x194010865d0cc6 0x198c25b870703c2)) (q (w 0x222a010c1e10042 0x1965838745145a 0x230a0f0c2f916b9 0x1e6471984b902d2) (w 0x12e47184169886a 0x5a400e8bef1186 0x5a621a816f086a 0x157423e8cad0c41))) (q (q (w 0x230a0b4c169115a 0x134c56f416f8972 0x32aa1ddcb470cc6 0x20444e143198632) (w 0x96c6728bb487a3 0x26dc2bf891e87eb 0x156c087441f84a6 0x36141ee8378821f)) (q (w 0x27744f089b70a3e 0x33f21bcc1790a02 0x33f2175c68f05d6 0x363c139825905e2) (w 0x5ba24acd8504e2 0x284430988d7003a 0x147c49187b7086a 0x16ec2de805482df)))) (q (q (q (w 0xa8409c821a89fb 0x223a2bfc2631586 0x184c3d7857f0962 0x1e0c46b88d10a06) (w 0x150c2e180930a7e 0x153c0ce850f0a8a 0x150e2a98e1a8963 0xea22bfc40f04bd)) (q (w 0x301431a43a98032 0x50c12f45bb8c66 0x17a66d984968b7b 0x205c409878900a9) (w 0x18dc10986348d07 0x17b40b185308427 0x185433345098a12 0x23ac20786848d5f))) (q (q (w 0x1a1623b855106fa 0xf9c482802105ed 0x198c08f803f09a6 0x11f451085ba8e0f) (w 0x1c1c020820503c6 0x18cc31a811f0c42 0xa1c13247218cc6 0xb401e85451376)) (q (w 0x78c23e839b0b76 0x1045a382050bfa 0x47c31186210e0e 0x1c8433186330c6a) (w 0x9963bc885483c7 0x240a06cc0d9090d 0xa1e2d386490f96 0x143c30483491489))))) (q (q (q (q (w 0x23c44b28c408693 0x51417c88e70737 0x16942df85c309ce 0x29141b283811366) (w 0x34c1a4860504a2 0x1884311847b187a 0xd2676e88ac81a7 0x26144268ba51085)) (q (w 0x140c56045fd82f2 0x17f62fe8863107a 0x165425b80d30555 0x44c2d08a951226) (w 0x188c0f182b50232 0x2c1c44040d38cc6 0x1e044c589990b66 0x1c1e0bc851d0efe))) (q (q (w 0x17f628185fd114d 0x216a250c4a11121 0x1c8642b883d18f6 0xd2439085fd0e0d) (w 0xb6a1a4c4770942 0xd222fec2631a86 0x12dc2c68663051a 0xd262d08a950b2a)) (q (w 0x22e2019c0330bf5 0x151214ac39b052a 0xe6e1b283a7068a 0xcc2d285e5052a) (w 0x151214ac2f90516 0xe9c0a28345051e 0xddc3d585e50b86 0x121c2738295051f)))) (q (q (q (w 0x1540a18654852b 0x2bc42df8b2f1492 0xd24243829506ef 0x188408c8a951226) (w 0x188c06985fd17e2 0xd415a81130cc6 0xa560f185950b42 0x116a1a4c255111d)) (q (w 0x287c3b983a10736 0x179432487c90f9a 0xbe414580330b4a 0x139c1a4828f090e) (w 0x2a5425b848706ee 0x17f45f886210232 0x44c331862301a6 0x16844898035056a))) (q (q (w 0xce14a81e30b2a 0x9544408d8b1081 0xa3451984a10e42 0x17f414a803308ee) (w 0x165401a80d317e2 0xad408985a1152a 0xce331862103c6 0x221c43f893b1101)) (q (w 0x2c8c42540d3808a 0xa56251893b051f 0xa544528287114d 0xb6c16f82f9039e) (w 0x34e51980d304c6 0x21a446581890949 0x4ac24b88488313 0x116c22e81f51b22)))))))) (q (q (q (q (q (q (w 0x96406283a1016a 0x1dcc36f8ecf04ae 0x286c3888b3113ae 0x1ddc3bf878112a2) (w 0xa3c4524287936e 0x20f4591885a851f 0x11dc0c4828f050e 0x12dc2c68bf101a6)) (q (w 0xad40898913006a 0x198c31085a1152a 0x34e0f1859514d6 0x188431184830555) (w 0xd5c4e941898cc6 0xa1e53588f11dce 0xa1a0d6c1ad10e9 0x3a2c0d68253060e))) (q (q (w 0x6241a6847b11ce 0x168454a84b701a6 0x165401986630c42 0x7ac6d2418983c6) (w 0x370c17d89bf035b 0x2a0a143ca9505f2 0x26642218df514da 0x18044df87010ea6)) (q (w 0x24da147ca6b0bda 0x6b414742959742 0x1c042f041ad8286 0x195c19085ed1dce) (w 0x6b653584b7035a 0x6b4452841f10b5 0x2a543318253050e 0x24ec43641ad851a)))) (q (q (q (w 0x1540d6887510de 0x121c15389b30b8e 0x165425b82b50b1a 0x188c0f185a1152a) (w 0xa5414680330c42 0x1bca0d6c6630312 0x23144438a830f16 0x1f9441488011176)) (q (w 0x9542e6428794d6 0x26dc4c38c00851f 0xa3c42b88851082 0xa1c1478881069b) (w 0x27ec19286550b4a 0xd425b858d0556 0x29ac15a81131226 0xa1e2d08a950b2a))) (q (q (w 0x15412f85c71281 0x6b451a8287064b 0xcc0c4828d052a 0xce331862303c6) (w 0x62632a81430ca5 0x4c1f88c9f14bd 0x382c731807b0ae2 0x1d844c580c503d2)) (q (w 0x1c043a9876f0f22 0x1a7434f86a30d72 0x16fc53581ad8bda 0xa5419281890b4a) (w 0x3bb425b858d051a 0x198c31182a51552 0x244c54a80330042 0x7a60f185950b42))))) (q (q (q (q (w 0x1c5404ec09d07c5 0x3bb401082a503d2 0x12dc33186230066 0x78c2d08a951226) (w 0x7a628782248067 0x168412482ab01a6 0x11ec311803303c6 0x12dc38a86630c42)) (q (w 0x198c0f185a1152a 0xcc0f48248844b 0x34c0f4c1e30b42 0x9440ee8aa881a7) (w 0x20f4241885883bb 0xa1c4db8ee4850f 0x248c53c8ee706ae 0xa1e351898b0d3a))) (q (q (w 0x248c1438ea90d15 0x7743108a6b0d3a 0x198c0f480d3096e 0x2a5401980350b1a) (w 0x34e0f185950b42 0x846db8eed0139 0x244c331822501a6 0x2760f185a1152a)) (q (w 0x9240108db70b31 0x194c0c4822704be 0x179c04e828d0caa 0x16843318a950066) (w 0x2aa40d6403383c6 0x21ac05d8880813b 0x21cc1f8866c8177 0x180435e809d0972)))) (q (q (q (w 0x29a4775409d9552 0x1af405d8df9013a 0x16fc53586011332 0x2aa419281890b4a) (w 0xa3401686630b32 0x71c0b68a2e813b 0x18041fa89990302 0xd1457f40d39552)) (q (w 0x2bcc43641ad88aa 0x21fa0e3c87510e2 0x776441888713fa 0x71c0ee82fb01a5) (w 0x179c2df802714d6 0xc9404e818916ee 0x16542c6828d0b32 0x2aa40f1863705c6))) (q (q (w 0x3bb40198adf1b6e 0x10b40d6409d8cc6 0x18dc56f8db70d1a 0x34e0f186630066) (w 0x24944218819151d 0x26644c580c5084a 0x2aa430086a30d7e 0x2aa43aa886a83d3)) (q (w 0x213453488a6844b 0x118c2a242878a06 0x9f40488181028a 0xa1c37988fb04fe) (w 0x29ac51f809300aa 0x121c11281e909fe 0x444171858d01a6 0x3bb455481a7022e)))))) (q (q (q (q (w 0x100c19485950c42 0x18dc56f8db7013a 0x78c15a86630066 0x23ec2048b308127) (w 0xa1c51c40d39552 0x89406986f30176 0x24c23b847d02d2 0x3bb43108aa905c6)) (q (w 0x36dc04e84030b2a 0x198c019863715be 0xd543a0409383c6 0xaf441785a90fe6) (w 0x5ec0bc8eb304aa 0x113466f883302e6 0x31436c80b50dee 0x1f3c35d870d0cfe))) (q (q (w 0x27632187c90f8e 0x16fc597822908bd 0x29ac28188d115e2 0x16fc44340b589fe) (w 0xa5450d845f14da 0x2bc428e82490eee 0x2ee447888310fe 0x5e405d8a5d145d)) (q (w 0x2ee31b82e315be 0x16942df8b6f10c1 0x2bc4124829508be 0x2ec434885910ba) (w 0x16842ca858d016a 0x1204155847d08e6 0xcc31181e30c42 0x221205ac0930cc6)))) (q (q (w 0x302c62c40bb8602 0x1f2431f8ab5181e 0x2104671871b0ee2 0x20543fb87db10ae) (w 0x37f473a83010616 0x120405a809d0176 0x16542c6816108fa 0x18dc1718adf01fa)) (w 0x24c0f182b50066 0x4ec6630c42 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1677910021),(2,6247190154822749879724888392073220),(3,1841990940500213764),(4,83570937184261),(14,136904634491092),(15,145140366901257),(16,1121517817478733993),(18,11275534473),(19,13423018121),(20,13423149193),(21,15089787958356128956422),(22,2089179),(25,136905372795101),(26,15906611389),(27,486426147178373161),(28,8781708634412069314734),(30,1144051209986597076),(32,13691617436),(34,17047027771),(35,14942214005766452543494),(36,1148520721666203814),(37,10920801280799883427865),(38,193141617416390632146481496068),(42,13825851550),(43,10330847757756753248281),(44,1477307135977652241),(46,1032469801194075021734353960966),(48,229252201406500),(49,113262516822174),(50,8855274894736438763593),(51,1148521271623344298),(58,1950105369640615955),(60,76773726363573865208463530),(61,170428262178838),(64,1153061707843354799),(67,10182981046451145187346),(70,1144051209248342203),(73,136905372795049),(78,136905372795093),(80,193134968324319696343904960528),(81,10256632915856673923090),(82,10256777031044749778962),(83,10256777044239291973655),(84,10256777044239291965458),(85,1153061707239088311),(92,1004420376862851223),(93,981886981871714367),(95,1585317648047202325),(97,131953610186873),(98,18791727109),(101,1121514518205628585),(102,8117526774614708134039),(103,56826261577624181586828754441673424900),(104,572015983461064777),(108,4401812786409674590713741585858708),(109,77077802691065819533222057),(110,1117009269243183173),(119,1148554810351870127),(124,1058467972921122975),(129,57490956710112557385831415436753895430),(131,136355549765814),(135,614091104682591267289528844452),(144,435579043755315770397467999638603014823954),(146,8892402629447438123164),(147,1396146124410331167),(148,1071984270166769703),(150,1032557449865667722269186719750),(152,409875398806200345),(153,8781690619464139595927),(154,1531355828123828309),(155,534855084482626400725027332249),(157,628946083549344852536780603447),(159,1121524414750040233),(163,252553672137058329290067722244),(164,409874298690633753),(165,77077839584549566758142111),(167,96725281459807318966509593),(168,193520153632793),(171,10805821596),(172,77077581330124838779936937),(175,1148531167496462510),(176,140753663385813),(180,1144051208040030334),(181,124825206662251983023669283),(183,76775275615310293810839588),(184,11807285334449135616032),(187,162730741145638),(193,1058470172212977850),(195,7010609527555859275949),(196,140754603065503),(198,1121525515335098537),(200,10846928735012546469922),(201,10847144907794660253730),(202,972895731307430036),(203,14462706750640181534754),(204,15287846144531794306920960425854025732),(209,255039223659079492821659549700),(214,8117526774614037282964),(215,126456052408487),(218,732949363068065809792615391240),(220,9187446939738451656856),(221,120411020501188),(222,136903627808937),(223,1153042465181704379),(224,14131286950823305429062),(226,96722551909213836820660283),(227,69521130735124712843034674),(232,11275329595),(238,8486466154190296530999),(240,105011884032032),(241,136905372827880),(247,1342104578082299938),(248,27918327870),(249,175929175679008),(250,2089303612203088261587729672962052),(253,169327206801427),(254,188032596230166),(259,131957301584046),(261,1941669),(265,1153041365602893980),(266,175925887361063),(267,32439284269076),(268,1544782505105088537),(269,8633932013241554550938),(270,8120827936),(276,1044962122311393487),(278,58829711130674),(280,8120975415),(281,8523276310),(283,13135162754350181007445),(287,1369121227842879528),(288,76774611865838396774744190),(289,1153058407294886057),(292,97318457409704),(293,131953275027628),(294,131953275027624),(295,2892085),(303,122609909481630),(306,11364014096900268933170),(315,111063963566259),(316,8121049143),(317,1720492717614555222),(320,1044962122311229598),(321,140754602025023),(322,66527702081604),(326,140204444623063),(327,954855490180628539),(328,71939609680754869964038323),(329,1080992568865448047),(331,6936836650513900095544186552582150),(342,131957100298361),(343,13909417048660243087451),(346,16175177884),(348,195719647174733),(352,12544907498385669562459),(353,9187537021625664159913),(354,1144046260976042136),(356,113812272791734),(358,15503868082),(359,75264192600717190279798952),(361,8892402629447102455981),(362,616566683599559721012412735573),(371,14499483149046451929092),(372,94904624722236330264117295),(373,1814551801900633665443330343527225132521610284126330470404),(374,169328750338073),(383,129207381754012),(390,118477608298068373619736582),(391,1720491618102927444),(393,14130485216627722174506),(394,21475319839),(395,122106156644342787438133278),(396,8670811988391068295322),(401,4848070369274782550619647176532018),(402,9408961006404600709278),(405,1121514519010992287),(406,1121515067961434281),(407,628946083992620715189228765269),(408,56629412683817),(409,193520221020221),(417,25692219484141622464217094),(420,139650460008499),(422,4422090236393970556352604943433813),(424,1153058409308160169),(429,1459212463857270853),(433,229255355449379),(435,188022327468105),(436,17115291237433247915540746219387142148),(439,1468220762757857351),(440,1468229558850879559),(443,633902378027490739006876344496),(444,126034316908762856543010820),(445,64382716246792943017574548),(451,6715371531136397697064),(457,1697913690542153753),(460,8855337967675236851762),(462,66526158331924),(463,128106460676233),(464,1585384726779887702),(465,8560329705973794463902),(466,59485528932433873102612588743429767172),(468,7969930299079227113481),(469,8117553799512148557976),(470,75264487748615772428640392),(471,972895731307806872),(472,22971103372340579086237702),(477,1121528812662137019),(481,1080992568194859165),(488,8523628599),(489,186923084324941),(490,23622950981),(491,23622950944),(495,981884782848458815),(498,14362288135),(500,7969961829224622252185),(501,129207448936637),(502,8744747601617900683469),(508,881445952768732451262758518790),(510,8376949635118416141639944547467270),(511,115465034814386807874707528),(513,139650460467263),(514,1121514519011041430),(525,1513254010252525640),(527,486445388766044201),(528,114912791199944),(529,1720503715952509055),(531,131955422757064),(539,441399497625919529),(543,50583239688217),(544,70729539982847188329472058),(546,69825565540402),(548,1144046262788374758),(550,3449189),(560,71636972352453842398707867),(563,70126220951346671708127383),(565,614088083142954120394057121942),(578,109411771653785653128945743),(580,1040453574143418569),(582,8560329705974935371934),(586,762596756419273882962516557828),(590,7896161336631128948822),(591,8855504637149964878036),(593,9372067495713031495752),(595,1080973873007231061),(596,1053944579600760895),(597,573049962730044335259603216192678760857604),(600,9372031483960523825278),(609,140203907596471),(612,121510733455532),(619,8458398661156095120306473940418566),(621,1071985919098577069),(623,22952984583),(624,131957100331129),(627,139652943790294),(628,463920795237392457),(629,139652943757487),(631,572007735915741239),(632,696349),(634,963853889315717205),(636,3357699267572028088339),(638,132507192090782),(644,1878197864107655203),(645,124828527693253172456554587),(649,77077913371531910118367390),(650,169332106354748),(651,1558295503815565335),(652,210015244574767),(657,1387155418501275673),(663,140204444598494),(665,124258908332215),(666,66527366406217),(667,1860103206819610708),(669,66498779337643691449720882),(671,1085496718316200105),(673,1121523315238051993),(687,16107372577),(688,1725010608879525973),(690,1153051812507123899),(698,140204444549336),(702,8633895965198249590871),(703,131406606549150),(715,846779546229661850),(716,1153061706232447158),(728,93699573259368513571446868),(729,11364149204895264104498),(733,1153051261610393804),(734,122609909481663),(741,1058472920723677391),(746,9445854493992733179928),(747,23891632173),(748,8855401042261289664572),(750,76775977105051531883544661),(753,1080980471284957246),(756,210562651480090),(757,226503422304292),(758,27985199154),(759,51176981708695397136178038884817485828),(763,140202699579566),(768,28991832114),(778,25636626479),(781,20805238791),(783,463921344858890290),(788,1153058407294771353),(792,103916332523676),(802,1121514518205505689),(806,132506923622569),(807,1144030866068275284),(808,72544183257527922218746011),(812,74961518342876125981769876),(816,69823805015468935696679070),(819,1582161660512826952449269436645382),(820,968391031162069145),(821,7971749568270409602663292363390980),(822,170428463505430),(823,1787947744971767812),(824,1805962143481249796),(825,14794631044877875544068),(826,12214804485),(827,103916332368027),(828,126038486647647109917327396),(829,1720501513976012902),(830,17180762173),(831,3547457),(832,169328817659940),(833,1153061708111732919),(834,75264450855133672457781449),(835,3252489),(836,3350793),(838,132507057496213),(839,14610163604140780027908),(840,14794640053176776130566),(841,14942204997467551956996),(842,93701123002053386583736446),(843,14351918195407746891782),(844,1080980471284957276),(845,14610172612439680614406),(846,28454961202),(847,28253634610),(848,56628808704041),(849,28723396658),(850,3514711),(851,14315051718962084749330),(852,2285845),(853,14647093112288856678418),(854,32947139636540034250833924),(855,63473212857884364427297492266643488774),(856,3252503),(858,3350807),(861,3449113),(862,3547447),(863,3547417),(864,3186971),(865,3136257261247286870022),(868,3514715),(869,3547451),(870,59380205125682),(872,3252519),(876,3449129),(877,3481897),(880,1153061707843297467),(881,3219755),(883,186923084324937),(887,3285297),(890,4058770141606411051078),(891,3449141),(894,15168323635),(895,1148554809681027273),(897,3449143),(900,23019143218),(901,3383611),(902,3416379),(904,3383643),(905,69823657410009292986499225),(907,1387201054408089659),(912,7822257249152719118376),(913,3416411),(915,1837514832556392517),(916,2679109),(918,3252551),(922,3481929),(923,93700901641122298884218921),(925,990912328840634522),(928,1845887458651552692312483112730628),(931,1080990368769048697),(932,3449173),(934,4665449435636091079080501406507081),(936,855786745887121574),(940,8523395679380804190360),(942,8892375605649576738984),(943,12618716960788445118551),(945,1080990366889853096),(953,3514721),(954,20670013481),(957,195720317820963),(958,1153061708514156719),(963,77380440014875343441166489),(966,3416427),(968,3481963),(969,129758144463067),(971,193519751372873),(972,1121523314298650777),(976,441403346722037796),(978,972894631594852509),(980,1153058407294886041),(981,130857454854342),(985,4058747620859629346866),(986,15772328114),(992,195720318378052),(993,1153061708111864030),(994,210019204644991),(1000,23690469486),(1001,140754200256725),(1003,47832715681817),(1023,1153058408301519001),(1030,63638879601817166714106073287512604676),(1031,136903896236219),(1032,25703497783),(1037,10331131546663133855766),(1039,28683385864705849121570237621159647858507860983812),(1041,1860115304400994431),(1043,567647814387152177130372270150166603939844),(1045,195720318345284),(1049,102265856147493),(1051,4058770141606545367113),(1053,572015983460802601),(1132,1153053461707456698),(1133,7969961829224420925593),(1134,130857723322565),(1135,8120975410),(1136,14462598659850004201478),(1137,193132550029958606017521565700),(1140,1148544913472184495),(1141,9187519002281500098761),(1143,15906726044),(1144,572017632392757298),(1145,8523817015),(1146,186922681532441),(1147,170428262178854),(1149,3383607),(1150,3088695),(1153,13355938164705535516714),(1155,129758144454826),(1156,1751918947952803844),(1157,14499483139698522718212),(1158,145655974592827369775372087065332959723524),(1159,4685954936513780965446),(1160,130307900022971),(1163,129208120131762),(1164,15533946492995269345284),(1167,11437445230550093021225),(1169,3481957),(1170,486442641530626098),(1171,1153061708514443471),(1172,1148548761293119647),(1173,3481959),(1174,4746653364356956512055689738895422),(1175,255041945107304749733985255428),(1176,66524480421908),(1177,66527030706212),(1179,140203907596495),(1180,27717001271),(1181,486445390779555913),(1183,17181548747),(1185,188032596230214),(1187,1724912746170343449),(1189,1769933346462285828),(1190,195720318345252),(1191,1603335349118509092),(1193,31133455732197361558257684),(1194,1153058409308414153),(1195,8120680477),(1197,999917329072120009),(1198,1040449725718405270),(1199,188023401275471),(1200,69826169856050),(1201,3137879),(1204,23623073823),(1206,195719982514212),(1207,229255087161380),(1208,4686017980310621388806),(1209,66527702114372),(1210,15168348338),(1211,3383679),(1212,25301082174),(1213,25636626463),(1214,1148544913472209071),(1215,3416405),(1216,999917878962200774),(1217,46734143463444),(1220,140203907727550),(1221,3514709),(1224,3137657),(1225,3407993),(1226,463921344993206345),(1227,66526628192324),(1228,3547445),(1229,227057674674255),(1231,1607807609510068232),(1233,968391031161823382),(1234,22817710085),(1235,1153058408234655928),(1236,1121523864994226360),(1237,1531270607113969701),(1238,1153061708514517182),(1239,27716837435),(1241,77380144857964063674138800),(1242,20737441842),(1243,195720318345257),(1244,27717001278),(1246,8523817022),(1247,70729982767765246873911346),(1248,20737679422),(1249,25636626487),(1251,8053252101),(1252,1144036913717887150),(1253,3219739),(1254,170428463505446),(1255,572015983461064726),(1256,8117540287063797637321),(1257,9371999958214516793416),(1259,3514649),(1261,1022421581300023446),(1262,3416421),(1263,8523817070),(1264,3416373),(1265,2302073),(1266,210015244394575),(1267,1720568580225490976),(1270,8781695141208057897161),(1271,22885163063),(1272,8120926233),(1273,71939794188730202729169068),(1274,1153061707843354831),(1275,1153061707843297487),(1278,56630687899703),(1279,8781695141208057634985),(1280,1121523864993988761),(1281,196819494158374),(1282,196819964190790),(1283,210563725353028),(1284,210015244574799),(1285,66527366266918),(1286,130857454854310),(1287,23892639749),(1288,441403346721996836),(1289,71939794188723605458084010),(1290,4685752240441661882376),(1291,1603418372716699653),(1292,1121517267924459668),(1293,3383639),(1294,414379000178720788),(1295,3449175),(1297,69824827408446),(1298,572013783363952702),(1299,23018995744),(1300,27716673606),(1301,2531625),(1303,169328817692708),(1308,69825565515831),(1315,8560329690579020964008),(1319,1053964920902049951),(1320,77380144830941916288123055),(1321,9408686257138100986029),(1322,70126220762173494508462216),(1323,1117025214779031651),(1324,140753663336636),(1325,999920078253891738),(1329,196269000269892),(1330,64684910803670763907489851),(1331,13758865594),(1332,1387155418501234713),(1333,15705358435),(1334,188023401275465),(1336,846779546229620799),(1337,25703497787),(1339,1603340847549161545),(1341,1071986469458731210),(1343,1071985919098437788),(1344,169337474662436),(1345,1387235141550932070),(1346,14315015698961427202052),(1347,8781690634857973596329),(1348,153937332346902),(1349,1148544913539522743),(1350,484583194241461855984767061255241351610372),(1351,6896781920933711382189141232058372),(1352,20670013476),(1354,14832804012),(1355,139654083371063),(1356,1153061708312797359),(1357,210015244607591),(1359,175926021677081),(1360,7932955736241568293017),(1361,968391031027605652),(1363,169334790389810),(1364,12483739699),(1365,170427993604118),(1366,1441321209710395437),(1368,1085498367852232874),(1369,153933574250518),(1370,175925887369241),(1374,69826169856038),(1375,1603450799047196717),(1380,195720251088973),(1381,13208332681418425950249),(1384,15772377266),(1386,140753260478620),(1388,130857655902378),(1389,1544791303614152742),(1390,1117024664688066668),(1391,140753663393979),(1392,59380204978212),(1393,1765455589385273416),(1394,9187446923243293974664),(1395,66527702040612),(1396,140203907711196),(1397,175926021685273),(1398,1441221703773937689),(1399,140203907711164),(1400,1153061708514123951),(1401,463924643527991346),(1402,25636626491),(1403,441403346722037801),(1405,15839494205),(1406,233653133688870),(1407,124258908324022),(1408,544989436686442532),(1410,140203907580091),(1411,186923151433801),(1413,121510330605755),(1414,129206911975606),(1415,1400997),(1416,140203907522747),(1417,1720568580225597519),(1418,8120885270),(1419,188022327271449),(1420,66526628192276),(1421,172627486793754),(1422,3088727),(1423,8707854111820140208284),(1424,23623073817),(1425,6174711833),(1426,66523809259540),(1429,195719982514217),(1430,169328817545236),(1431,140203907670238),(1432,27716763698),(1433,1153058408234557609),(1434,1612349146650828835),(1436,3615944684551599964201),(1437,3449191),(1438,9445818464107208777777),(1439,3137847),(1440,69822679760934),(1442,140753663516892),(1443,13691756731),(1445,113262516986039),(1447,59380809031721),(1448,188022327336991),(1450,20737482802),(1451,1769969080590188548),(1453,131957302050973),(1455,3800470670434248237076),(1456,69827109412967),(1457,14832050201),(1458,999917878962176201),(1459,15385354707098933878834),(1460,11585127268431583174682),(1461,572013784102199369),(1462,495452590436966470),(1463,495452590436966473),(1464,1612349146651091017),(1465,8523251547150365376681),(1466,196819964190758),(1468,572017629976821792),(1470,8670987643621889065156),(1471,855786745484230699),(1474,8670825501939333439642),(1475,1121513418693992617),(1478,1148554808472821913),(1480,1396146124410462255),(1481,130306356609221),(1482,628943061087708306566259474584),(1483,1058450378587521197),(1484,1121518367436087494),(1485,140201558532283),(1486,8154316667875466035357),(1489,9187518984687434784937),(1493,12988021087949090816072),(1494,127007687401655),(1497,1121526613773295805),(1499,8523817019),(1500,1720563082667417631),(1502,8523309097),(1503,1153058408100192409),(1505,767586904288383888701740711998),(1507,126458199302230),(1508,20871700530),(1509,77380440019353652018593846),(1510,126458065084500),(1511,66526561083412),(1512,22817710157),(1513,117660227125299),(1515,195720318058537),(1517,30830375736082308503060484),(1518,69822948122649),(1520,6912696361),(1524,27918327867),(1525,206724830806106),(1526,1022421581367271574),(1527,136902687924377),(1528,1153058409375260825),(1529,484583194241461855984582593814504256094212),(1530,27985199163),(1531,1261055728110739475),(1532,8523224525002509721750),(1533,9445881516148173267102),(1534,27649335337),(1535,69823149604889),(1536,186923084324889),(1539,571692156717827249231937126173444837261316),(1540,169328146489385),(1541,117572721930475793989894150),(1543,193520154026057),(1544,960747859315217389068165971972),(1545,8117535783464170193049),(1547,140204444598462),(1548,23624032348),(1550,8191327264458147291289),(1552,8892402627248079429833),(1553,13135167278297752698916),(1554,1261048030589820950),(1555,126038486647647109917327401),(1556,140203236450487),(1557,1153058409375523029),(1558,20871340073),(1560,14499559723433250127876),(1562,169330495340573),(1564,23623016477),(1565,120410147889339),(1566,1153058409308299417),(1567,1531274456545697817),(1569,66526628192275),(1572,136355146301539),(1574,8523364151435908800665),(1576,1153058408234410137),(1577,1477227411921223688),(1578,414377898989207572),(1579,69825901289551),(1581,188023938146383),(1582,186923151433747),(1585,188022327042067),(1586,32705069070835729072779641385776788362992352804868),(1587,9408915964910835785879),(1588,1121517267924459541),(1589,193519348686880),(1590,9150639029325103300719),(1591,188022326992915),(1592,25234964487),(1595,1071986469458690091),(1598,8117526774614708166811),(1599,10403119253),(1600,1071986469458690123),(1601,162730472685576),(1602,19864559623),(1603,8781690634857772146863),(1604,990912328639266975),(1606,190221618995229),(1608,1144036915529965726),(1609,175930383753241),(1610,7379535382585918791752),(1611,8523309081),(1612,186923151433757),(1613,22817710109),(1616,120411020501140),(1617,8117535783464169840788),(1618,990910129817329860),(1619,23622557717),(1623,990910679573217483),(1624,1387237339365720123),(1626,15838453821),(1628,229255355883570),(1629,22951944199),(1630,3947986077878371893289),(1631,1261089811427696648),(1634,1544752266052026376),(1636,990910129817362633),(1637,169328817414163),(1638,9187518980837935972488),(1639,1396146124410445846),(1641,1148544913002586302),(1642,3416099),(1643,3448867),(1644,1459212463790161989),(1646,231451761541156),(1648,963211045192985788600021024774),(1651,8117553796212875288733),(1652,77380144857964063808143528),(1653,190229135458395),(1655,53880029634582),(1656,9445818463005819003055),(1657,14966595740),(1658,122607761555607),(1659,9372026982013318381768),(1660,23623639132),(1662,1724175665335251888982071854546948),(1664,1153061708111863998),(1665,169328817659924),(1667,233653469216809),(1669,1153058408301404313),(1670,1153058408234295449),(1671,1071983720075550886),(1672,1751954682080706564),(1673,9371999948312939389012),(1674,102266796236921),(1675,1004406083547381919),(1676,66527702040617),(1677,8892389116449197318345),(1678,1396185707164614694),(1680,20669939757),(1682,21475344413),(1684,188022327271455),(1685,8121049138),(1686,56630687875127),(1687,56630687899698),(1690,120410819035284),(1691,1612347497383321641),(1693,616566079247609641456335503534),(1694,47834460266518),(1695,1121523315305283753),(1696,130857387614374),(1698,1144045709810909342),(1700,1148544913002389679),(1701,6107602969),(1704,69824827285529),(1707,229254751510547),(1708,169328817528867),(1709,9150553436196930125975),(1710,27985199123),(1711,855784546460942375),(1715,131954214576300),(1716,210015244001311),(1719,8120975419),(1721,140203907596478),(1722,544989436686442547),(1723,1153061708312830135),(1724,1720444883825385534),(1725,9408663729243554046105),(1726,1153061708514549950),(1727,1040442027123564713),(1728,59380540596265),(1729,8080646800015889784982),(1730,20669898772),(1731,140203907670206),(1732,1062978720179380399),(1733,46734143463449),(1735,20669816852),(1736,188022327074841),(1739,1148547113099509926),(1744,12684820629),(1746,995399983804268701),(1751,140201558532279),(1752,1121517267924459716),(1753,3137883),(1756,59380205051945),(1757,1022438076189417682),(1759,12988021080252375171104),(1760,196269738483785),(1763,1022438075988066452),(1764,9408879927317589729454),(1765,105015575642279),(1766,66498779337643686885818418),(1767,990912328840552602),(1768,631421964218832994419017760942),(1769,13208350698567593484326),(1772,72846488485888830205403332),(1773,129757137699003),(1774,66527634685988),(1775,1144050660902011100),(1776,20671053829),(1777,1080990367828598855),(1779,1144046262452797478),(1782,238048428646425),(1785,7969948304128867483784),(1786,93700237423229859704143944),(1787,7969853728537095381128),(1789,1062978719843868847),(1793,14094475442),(1795,66524413313044),(1798,963872586113998934),(1799,94909827262544455701856282),(1800,594283158134536328401124917446),(1802,1080995317913796767),(1805,1121523864993865881),(1807,122608030015637),(1810,8523628603),(1812,131406606360750),(1815,210022828523647),(1822,9371999949412451016790),(1823,8707921672961711890605),(1825,193520154091600),(1828,8707723493685574607012),(1829,1720503712999268458),(1833,1062978719843958959),(1834,8121016370),(1835,1116992771199557683),(1837,131953609662523),(1838,12618608891993601409108),(1839,12618608891992795955254),(1840,12618608876592048971834),(1842,12618608891989574074423),(1843,8117540287063797244057),(1847,1053944578661408874),(1848,131953878958207),(1849,1720503715952541823),(1850,900822188578897983),(1854,1035927976698961979),(1855,1387235140342431803),(1858,8486340043503917629498),(1859,9372026982013318119592),(1860,1144050657008746559),(1862,1035927978377003071),(1863,139654084345919),(1864,9371765736944066945092),(1865,16107618355),(1866,1040455773703495846),(1868,1720507014756221055),(1871,1720503712730833002),(1872,9445818463006825767088),(1874,1720514711739875455),(1876,116559507521573),(1878,1053968769125179513),(1879,1720503712730832999),(1881,1603410121479520324),(1882,9372026984762365960366),(1891,886435798775245876927977603158),(1892,1153061708111864023),(1894,172627285237786),(1896,1747441190875791432),(1898,1144030867007455301),(1899,463924641648795689),(1903,1540359729783324694),(1907,441403346721996850),(1908,8486403086201045958741),(1911,14757638469841804517394)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2108816 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc044408d4b1081 0x13742878280816b 0xf421784b3095e 0x18f424380b50176) (w 0x2d612a8856807b 0x2b7c2018bf10079 0xad401986370222 0x274331862103c6)) (q (w 0x121c310403d8c7a 0xc3a05dc663013a 0x34e2f687c7124a 0x21620f4c5031cdd) (w 0x34c598887f17fa 0x2ec1538aa903d2 0x165404e8adf0b1a 0x188c019809303c6))) (q (q (w 0x325444840bb8cc6 0x2bac38b884081a7 0x3acc3c089990cfe 0x2d3c440422586ae) (w 0x34c3908225114e 0x163401e80bb08f6 0x18dc1718adf0b2a 0x188404981e30066)) (q (w 0x90201ec09d0cc6 0x2f0a05dc487051a 0x2a0c7638df5106e 0x1bcc495870105f6) (w 0x1a742f681c7137e 0x16942df8a6b1662 0x198c2cc83250312 0x2d3c43440d39552)))) (q (q (q (w 0xa9c06988d1111e 0x163401e80bb08f6 0x78c0198adf0b2a 0x198c31086230126) (w 0x140c147403d813a 0x229205dc8d1111e 0x5e445d884b0292 0x216a069c2551b02)) (q (w 0x34c41e885f1802 0x9542d986fb1316 0x22041a6888681a7 0x9241bb8a6b01a6) (w 0x163405d802d15e2 0x27456f85a10b2a 0x188401e84830556 0x198c019862303c6))) (q (q (w 0x95c47140bb8126 0x25dc598899b0c2a 0x25404c82730de6 0x1f6c4208d3d0106) (w 0x220441988150fee 0x7a4706863d008a 0xf423b84830176 0xb8c0498621013a)) (q (w 0x16540198adf0c6e 0x13ba019c66303c6 0x2ef443e403d8972 0xeec52c409390aa) (w 0x2f84425409d8cc6 0xbec49683870fae 0x1ecc43640bb83ba 0xaac05d8bcb10e2))))) (q (q (q (q (w 0x16942dc8a6b1552 0x2e542cc83250312 0x152c2ac8663013a 0x155c24380330aae) (w 0xaac33186250066 0x7205dc0330ab2 0xcc2a5866302c2 0x216c5f088a481a7)) (q (w 0x2f8444b41499102 0x22c20b0c87f10b2 0x71e441885d17c2 0x223c4348be11195) (w 0x27f401e88ba83bb 0xd5c0e38e850126 0x155c0b081dd0292 0xcc2ac854b01a6))) (q (q (w 0xaec2dc8c7683c7 0x1c2c27f8a6b0b1a 0xb943798b39006e 0x2aa44308a831cfa) (w 0x34bc532403786ae 0x58455480370a02 0x34bc44340378292 0x78c01b888310fe)) (q (w 0x152c2ab85591552 0xf342dd40378066 0x2f5c604858d0332 0x1564331886104a6) (w 0x285c1ab80d30a96 0xcc442e41998066 0x397c02c819914da 0x248c39a899909be)))) (q (q (q (w 0x1d143a5874f1436 0x152c2ac83570872 0x2b7c25b80330aae 0xbaa0ccc663006e) (w 0x9c426b807d0dae 0xd640bc8c09186a 0x89664d86ac83c7 0xcc428089b503c5)) (q (w 0x2064436889704a6 0x6643fc87dd10b2 0x2ec05e854b0ab2 0x2b7c25b80330aae) (w 0x1d5a01bc663006e 0x39740c5836b15fa 0x224442d88a510de 0x155c2ac80371142))) (q (q (w 0x21aa01bc0330a96 0x15644fe885517c2 0x2ee01b809d0066 0x16542c484b719d5) (w 0x13fc53581cf168a 0x1c2c3888b310576 0x2a0c73e82e50de6 0x198c05d88871176)) (q (w 0xcc2a580d30ab2 0x2ee01b809d1552 0x21c442e86a11161 0x152c2ac80bb1106) (w 0x2ee01b809d0066 0x2ec44b8bc91be9 0x156401b809d1552 0xde01985570a96)))))) (q (q (q (q (q (w 0x16344f08a810c69 0xc1c68e841f0e02 0x227c12981790316 0x2ee42c886d112e) (w 0x5e4641838d12d9 0x2774280818b1596 0x1c1449586db0e02 0x6644e188688333)) (q (w 0x1f2414680330ab2 0x19f44db41998e06 0x2ec0cc885504ca 0x152c2ab8037051a) (w 0x277433180330ab2 0x21ba120c70113c2 0x2aa40bc809d129e 0x2ec0cc824110aa))) (q (q (w 0x152c2ab8037051a 0x140433180330ab2 0xf20ccc70113ba 0x3b54748424186ae) (w 0x155c1e88695013a 0x15642a58037051a 0x1e842d842658066 0x198c56f809d096e)) (q (w 0x156442a81790a02 0x24c43542818066 0x2ec132887d0502 0xcc2ac854b0aae) (w 0xa340cc85010cc6 0x9044524093806e 0x152c06988bb013a 0x2ef444341998066)))) (q (q (q (w 0x2184465819904cb 0xa3405d809310ea 0x15642a58557006e 0x218201bc6630066) (w 0x24e42c885d14da 0x66606380990345 0xa064588abd1165 0x189420282891c05)) (q (w 0x1fc3564287875e 0x3246048a9b06aa 0x1bdc4bb89b70a3e 0x1dc43b6844d0d76) (w 0x193c56f84b709ee 0x1f7c0bc801b02aa 0x6ac05a4289903a 0x34bc5018395129e))) (q (q (w 0x27741b583570a02 0x1d5c49587350ea6 0xa3e77481ab94da 0x71c0d5826510c1) (w 0x996019854b0ab2 0x1174631812b0d5d 0x125c50d897706ce 0xd5c21c87450e22)) (q (w 0xbae59588b0852b 0x265414a80bd1dd1 0x137c049805905d6 0x1d2c50d89230e6a) (w 0x12dc1ab84390e8a 0x1564331826515be 0x152c01b82750aae 0x37044b640598066))))) (q (q (q (q (w 0x217c45d835702f2 0x14040b74093915e 0x21a44658ed502f2 0x152c2ac809300b2) (w 0x10d406980330aae 0x262c25b8b0680b3 0x25b4420877f15be 0xd5c6c5817917c2)) (q (w 0x198c01b805918a2 0x2b7c25b843e8127 0x10f43a28b31016a 0x1404049883d0106) (w 0xdc02c8c5106ae 0x24e01985590cc6 0x24c4308d8b1095 0x3144019854b0ab2))) (q (q (w 0x166331803700b2 0x25fc4f08c5d0cd5 0x8f400f81b70dae 0x1cfc3a1890b0d12) (w 0x287c62e88268127 0x390c3b8876f0e92 0x13c41ac80930836 0x5e44498a1118ae)) (q (w 0x58415980bb18a2 0x1f743fc86630972 0x140440c855910b2 0x225444f854b112e) (w 0xcc2ab80d300b2 0x155c02c84a3017a 0x15640b040598066 0x2ee019854b0aae)))) (q (q (q (w 0x28443a789990929 0x12dc0bc8c010106 0x198c42180bb15be 0x156442c87dd0ff2) (w 0x140406988951032 0xcc2ab854b112e 0xa6c0a08bfa82df 0x2ac1538263063a)) (q (w 0x5843318141806e 0x155c2a5855902de 0x221a0b7c0590066 0x6ae0d58861086e) (w 0x16e42c183e10b75 0x13fc5358b450b2a 0x34c019854b0cc6 0x6ae0d581c6836f))) (q (q (w 0x99631a8a670b75 0x152c2ac81b70355 0x16414684350066 0x164331814102de) (w 0x19542d2874c8283 0x127431282ab063a 0x15643318487036e 0x10d401985570a96)) (q (w 0x5040b78059051a 0x1564147849c8357 0x10d401985570a96 0x6ac0a0816f051a) (w 0x2b6c536405980b2 0x29ac5b6414186d6 0xdac0c485a50b72 0x6ae12a86a282df))))))) (q (q (q (q (q (q (w 0x71c53686a50a02 0xcc2ac854b0176 0x2d5c11d8196836f 0x13e4641804b0a0a) (w 0xb9412a86db0c02 0x6c0bc86f91332 0x2004430884b1cfe 0x15640e381b70fca)) (q (w 0x2efc13a80330a96 0x65e05d8663006e 0x65c42f8be11175 0x34c019854b0ab2) (w 0xcc2a585590292 0x2cf41cb419780b2 0x1b5439885950096 0x2dbc51488890b4a))) (q (q (w 0x12e00d836b121e 0x278435f8ccb0331 0x29b40a087530eb6 0xc9417183f302aa) (w 0x12c0ee816f14b2 0x2efc420801b1066 0x221c44088830a02 0x65c40a87db10ae)) (q (w 0x152c2ac86630176 0x12e01b80590066 0x88c07785871a25 0x24fc1f385f90492) (w 0x277461185bb007e 0xdac5b687530b4a 0x228453681790a02 0x274448885b114a)))) (q (q (q (w 0x1564331804b15be 0x34c01985570a96 0xe9201fc03700b2 0x1c8c06384970256) (w 0x1dc43b786bb1676 0x6c0aa8b6b09ee 0x22b442285010512 0x1fec451885b114a)) (q (w 0x27425b87df103a 0xcc2a5855915be 0x3144146805901a6 0x12e3318037007e) (w 0x5242398429050d 0x164019854b0ab2 0x198c01b803f18a2 0x2740b040378096))) (q (q (w 0x152c2ac80371122 0xce02c80330aae 0x1f0c0a1818304bd 0x243201bc50d1a02) (w 0x1974370403f876e 0x212c60088ba8097 0x2ccc32e816880b3 0x236424f8264813b)) (q (w 0x173c2e880548177 0x3be271892681a7 0x3b220a4c4b90bb9 0x27bc09a41618cba) (w 0x12e445f416990f2 0x5a645488d502d2 0x247c296865d0505 0x141c380878511aa))))) (q (q (q (q (w 0x94c65c818b1076 0x5be0198865119a 0x19c17082f501f5 0x103c70a85db045e) (w 0x98c18e80ab0caa 0x27d4040815e80cf 0xaa41a840818cae 0x65e3e9880e8307)) (q (w 0x6660458da10785 0x6de265842b0755 0x14cc2c68a071c5d 0x2241a98345163e) (w 0x10ac240844f1942 0xb401988d50996 0x378c0e08e98838f 0x3ad420587ab0526))) (q (q (w 0x3dc25684eb04be 0x66469a8dcf0682 0x11cc30c847d116a 0x235428181c7036e) (w 0x132c2158033005a 0xcc4664197832e 0x19442564197832e 0x10ac01983411912)) (q (w 0x65e0cb84cb1b9e 0x34d401984cb0331 0x65e0cb81bb0902 0x34fa0ccc3830f55) (w 0xa46f941b7854a 0x235411988788377 0x2bd42818a728383 0x71e46688d51116)))) (q (q (q (w 0xcc0cb802d011a 0x2954101817e832f 0x32c013817f999a 0x27b20eec553054a) (w 0x2b46c142238d0a 0x34fa117c42f08f6 0x5fa11dc4810552 0x13ea0bfc553054a)) (q (w 0x354445a424982a6 0x22fa141c8d504cb 0x22a4162880f1a96 0x213c43c8283037a) (w 0x522141c2a9054a 0xb1440788bf0196 0x152065c2831152 0x8bc0cb85cb031a))) (q (q (w 0xc6c6484149803a 0x2a8421888db183a 0x944129888b10f2 0x231c2808b310356) (w 0x4d43a2898b0a86 0x52445f84b908f6 0x32e06586451152 0x4d616784310445)) (q (w 0x236a0a4c1430745 0x636218847b0706 0x10a4217865d02d1 0x10bc01e88be82d3) (w 0x27b201ec4291152 0x88e2a8837d0646 0x88c44d83570079 0x22a430188d5152e)))))) (q (q (q (q (q (w 0x255201ec2530852 0x140c46642238cba 0x12e47648a11045f 0x88c44d816906ae) (w 0x22fc43c8179007a 0x219421488a9085e 0x31a201ec18d0a86 0x2440e04169896e)) (q (w 0x11ec01e838308da 0x11ec2ba41c1831a 0x6340258afe8447 0xf601e850f0382) (w 0xdc0c4831f0cc1 0x14342e48d010f86 0x94c0bc8ae08383 0x2334143c5030507))) (q (q (w 0x60c43288790382 0x1d2a144c03d0cba 0x22a416083571a0e 0x22fc1448bbf0ffe) (w 0x60c44d8865005a 0x1952144c65d187a 0x299c024831d0a72 0xa9c5df8bf10b76)) (q (w 0x12632e8635005a 0x94c0bc8b310bd5 0x21e40e088cd0a06 0x163431a82e30092) (w 0x19740c188650512 0x207c7774049807a 0x117433882bd0256 0x287c66b869f0e1a)))) (q (q (q (w 0xc0457a87c90f8e 0x234445825505ca 0x1f45e884b9117e 0x1fa421c843d0216) (w 0x235405e8831100a 0xf445a84350092 0x22fc25c813a8383 0x39c40e88879011a)) (q (w 0x22d43cc8bef054e 0x10d402488d5007a 0x7041ab889b0277 0x74649c86f28383) (w 0x9c2144c1790d02 0x27c37b89090d4e 0x111411987c90a0a 0x2a5c14482f11386))) (q (q (w 0x2f440287e904a6 0x21940bc88d5116a 0xf402488a90476 0x37dc04481568513) (w 0x37e14d80e101be 0x143c070c42d0a65 0x39c4144887902af 0x23540e088a90476)) (q (w 0x318c33341c18092 0x270c24b861512d2 0x222c04688bf0972 0x4ec44d8af506ce) (w 0x20c440288a908ba 0x25dc46a88b5017a 0x1dbc3a287111436 0xf402481c112fe))))) (q (q (q (q (w 0x37c04881fc811b 0xa9c13187990052 0x2bd4445828910f2 0x1d1450d897711aa) (w 0x10d401e80490382 0xf6046823b0902 0x197446a8e8f0889 0x94c01e88c70a02)) (q (w 0x135456a404990f2 0x2a54319408d8c6e 0x4ee04682f31222 0x124314876302de) (w 0x12601e88c710f2 0x25b41ee80070e4d 0x1f2412c844d129a 0x379c74c8961030a))) (q (q (w 0x231c40287e9119a 0x6160bc88d50712 0x6140e0c2630f69 0x197443288d51ce2) (w 0x10d40248bbf065a 0x4b2024c483007a 0x1dbc3b6837912ee 0xd64049841b1c86)) (q (w 0x21940bc85011422 0x20c440287e9065a 0xe2401e88c7017a 0x24e27884b90906) (w 0x3a3c75282531019 0x235462b809310f2 0x20c440287e90cba 0x7445f88a9118e)))) (q (q (q (w 0x892049c03d0092 0x1b6c4c589b702ee 0x78c37c86fb1246 0x15a419884b906b2) (w 0x21e4129818b02de 0x24c31485d50f52 0x124454801d117e 0x2f441888050fd2)) (q (w 0x1261c4803d118e 0x24e6048a2b02ed 0x1a1c4a6801f133d 0x20c43f4868f0d5a) (w 0xf9c1d48c82803f 0x2d1c31986db06ca 0x2b5447786f912a6 0x7c07e8c35010a))) (q (q (w 0x15a409d88a906b2 0xd4c0bc85010712 0x94c0c580930662 0x1ea443c876302de) (w 0x120c01e88c7017a 0x12445a864510ca 0x37c1cf8a00803f 0x2bc153826311b6)) (q (w 0x2cfc48f40938852 0x231c43c8e8f1d4a 0x140422240df91aa 0x98c14d82f902df) (w 0x231c06f80af054e 0x12445a864510ca 0x7c32e88d5007a 0x640bc8a1482ef)))))))) (q (q (q (q (q (q (q (w 0xa746f982f90302 0x2bc15380930536 0x5dc128825310f2 0x22d432288650906) (w 0x7c32e88d50092 0x7c32e88d51ce2 0x6602488b50c8a 0x101200fc4810c4d)) (q (w 0x1d444454049815e 0x50471282f90302 0x197446a88c7144a 0x2efc44d88c70a02) (w 0x6402488b5054e 0x3844454049807a 0x289467b83010a22 0x235446384591136))) (q (q (w 0x3865c68019007a 0x33cc572813f0051 0x307415386270032 0x38445a84290f4a) (w 0x37a024c0490902 0x133422840df8cba 0x5bc46340e18112 0xf443c830704a6)) (q (w 0xf42b1413f8092 0x197468541778032 0x120409f88d502ee 0x270c2ba88d4827f) (w 0x21920bbca1f0f92 0x22d470d8c2b01be 0xf4463817714da 0x94c24080191136)))) (q (q (q (w 0x12609f804910f2 0x37e05782a70375 0xf400c865d0f0d 0x64120889a827f) (w 0x12400e88bf1152 0x5de09f88d5007a 0x1dc3b88cf901c5 0xdac5368a1d143e)) (q (w 0x231c01480df116a 0x22a425c80191136 0xf4024801d117e 0xa60bb8879054e) (w 0xb54032832f1169 0x4fc46a84b90052 0x22fc45480191136 0xa601e8049003a))) (q (q (w 0xa423d84e91169 0x124454801d117e 0xf446380191136 0xf62fb84688053) (w 0x213a024c0591149 0x2bd444540598052 0x37e25c896880cb 0xc62071c5c914f5)) (q (w 0x16dc092413f84c6 0x38621580e0824b 0xf20bbc5070909 0x714443403d8862) (w 0x19e0168066830b 0x5020c5c03311a9 0x11cc12f41bb8a02 0x78e1c58438838b))))) (q (q (q (q (w 0x252c34d830d05d1 0x222a112c25b0cde 0x1f413842418066 0x11e409b428984b2) (w 0x7e428a41378546 0x2f5c28f8ddd0d5a 0xa366b484f683f3 0xb0a147c5990b79)) (q (w 0x120404542959afe 0xaa6419851e854b 0x1e6201bcec9006d 0xf6402642c1854e) (w 0x3ea026c4f309ee 0x10742f941398272 0x143c24642c38a9a 0x10c42368469015a))) (q (q (w 0x97612e836285ab 0x321a170c0450481 0xa42174c19f13b6 0x6742a342918c0a) (w 0x26d429142eb8a9e 0x87c295430d84a6 0x57c32b43198a62 0xc8e5f088c682bf)) (q (w 0x162192c11b05b9 0x17da194c8bf1802 0xcb63298655063e 0xcbe25d841509e5) (w 0x18fa05fc0bf08b9 0x2952198c97b1816 0xd5c3e0434d8aaa 0xd56203858a86a3)))) (q (q (q (w 0xd8e32e81970175 0x1dd412a86f7180d 0x1fa441888bf05ca 0x12dc4668865100a) (w 0x90417c819711b2 0x169432e8c17063a 0x29b46f6875a86cf 0x22d46f1822c86d7)) (q (w 0x17dc1208255119a 0xc74297865d1532 0x22d2116c5a5182e 0x50644d88c70282) (w 0xd9c12185530459 0x2c5a116c8d50cba 0x16445a88790432 0x305c121c2f90433))) (q (q (w 0x8b42d288d506cf 0x22a40e2862486ef 0x2aa401483990556 0x15442a9822d0312) (w 0xddc32e832d09c6 0x7162d288d50a5e 0x7142b181bd06c5 0x169446a865d065a)) (q (w 0x11dc1558624838b 0x197411681c50aba 0xd9a0e2c02911aa 0x23542d281c5045a) (w 0x22a401484a6838b 0xa4c2a98551045b 0x5446084363838a 0x39c21b3c23d0662)))))) (q (q (q (q (q (w 0x154c1b18429175a 0x11721bbc1c50526 0x1f241b34387998a 0x335c25543678ee2) (w 0x14940da8367071b 0x1b4c04a82750fd2 0x5541c38099008e 0x21942a8889b0036)) (q (w 0x65c45f82930aa6 0x20142d6883100b2 0xe560e288cd0b5e 0x303c55a82ef1509) (w 0x1dcc38e836702a2 0xe5436e86db0db2 0x22d41c380990d2e 0x20142d685af06ee))) (q (q (w 0x219400d88310fd2 0x226c0cb88bf0aa6 0x1640aa82930aa2 0x13da1b3c1c5119a) (w 0x1dcc45a80c902d2 0x1f243e68d510d76 0x5541b38e2f10f2 0x154444d801b06c6)) (q (w 0xa4c2a9886500b2 0x258c6c84169838a 0x352c02c41c592f6 0x65c1b1c8bf1152) (w 0x2541c7838c86cf 0x7f444d845b1b22 0x11cc23e84fb116a 0x16bc41887e9100a)))) (q (q (q (w 0xd9c02c8155119a 0x1f343b987c9143e 0x1a5c2eb8a8486ef 0x20c43f488051b22) (w 0x23342d685af00b2 0x286402b889a870f 0x5541c388b5075a 0x12ec25e84b700b2)) (q (w 0x11341b38197117e 0x943e48a1f0d76 0xddc0db88650052 0x3040da40258526) (w 0x1dc50c88b508ba 0x1b6437b8a1f04e6 0x8f40ba8ab50e36 0xbbc3698ba310ca))) (q (q (w 0x190c542804705f2 0x12ec012833112f6 0x201429284b7097a 0x16b42d788310fd2) (w 0x325c4458275119a 0x65c45f829306ce 0xba410d402580b2 0x24424b836501ca)) (q (w 0x98c45a81fd08b6 0x1dc43b78a1f0e46 0x5542d2819909ee 0x5a41498c971116) (w 0x9402c8197117e 0x1640aa802503c2 0x26a40de82aa804b 0x15e0b480250052))))) (q (q (q (q (w 0xb3c4f640c1845a 0xa4c0b485a50182 0x99431e80570196 0x9602c802510f2) (w 0xa41968c2b0bc5 0x15e60b82f90cba 0x30645484b90d31 0x30423e836b1135)) (q (w 0xa2c1208547118e 0x97c10c840b063a 0x1640148057116a 0x188c0c4802d117e) (w 0x188460b82f90a5e 0x9446a85a50cba 0x102c297402582d2 0x7e153801e80af))) (q (q (w 0x32e2978149182d 0x14c027825f11d1 0x26404a88e282d3 0x6d65ed849282eb) (w 0x161a0f0cb4b05b1 0x33d423641fd83fe 0x8b621484731732 0x113c04488ef163d)) (q (w 0x18ca11ec42d08a2 0xfac22942658aca 0xfec249428b88a2 0x1ca41ad429386de) (w 0x22c22942a786e2 0x10c462642cf86ba 0xdae553845086cf 0x238a0a4c2290291)))) (q (q (q (w 0x346a114c8070fd6 0xd74227436f8a1a 0x16c02f821c86ef 0x17e4f180c680b7) (w 0x16c41a80331061 0x31e2fb871280b7 0x17242a080570195 0x161202bc5530a1a)) (q (w 0x2302065cb0f0416 0x1e2105c8bf0066 0x1e6027805103c2 0x153452882271359) (w 0x184c58e8cba83c3 0x5400b8a0a843b 0xcc4024015900e 0x17a00ac015044f))) (q (q (w 0x4e008801302aa 0xb5202fcaf10bed 0xb562aa837d08f2 0xdf630988fd0c35) (w 0x46008801718a5 0x183c3db86db1909 0x31c200bc227100e 0x443fc4387844e)) (q (w 0x1cd450d84df05aa 0x5440087b70f5e 0xe1c00b87f30ff6 0xe1e00987f08023) (w 0x4611388070022 0x89c40380af07c9 0xe361138807070e 0x4e1138013100d))))))) (q (q (q (q (q (q (w 0x2fe41318af50fed 0x25dc00987f10546 0x20041c6860f0f5e 0x4e1138807002a) (w 0x4e00980170fe5 0x4423a8d49018d 0x201c1c380151002 0x4e0098809044e)) (q (w 0x1ff4113821d100d 0xdf4008842d0026 0x11b2008c227100e 0x11dc2b140138272) (w 0x223200ac6230c4a 0xcc43c40179cae 0x4e602d892e818f 0x209a0d1c05b0345))) (q (q (w 0x16c542421d8022 0xdf602d890a844f 0x1a4a1c3c05b0d1d 0x16c339438d80b6) (w 0x4402d8046871f 0x4402d8690808f 0x4402d802a872b 0x16c00886968057)) (q (w 0x4402d869a872f 0x4402d88e08737 0xe8e0088908873f 0x301a1d2c0110cdd) (w 0x252a1d3c05b0022 0x4433843a98022 0x1e00880068757 0xeb602d80111519)))) (q (q (q (w 0x2fca1ddc01116ad 0x30c21ecc05b0022 0x16c0fa43e380b6 0x16c0088ce083eb) (w 0x16c0088c6487cb 0x4402d834287cf 0x4402d83b08687 0x4402d81028763)) (q (w 0x16c00889708207 0x4402d83fc87d7 0x4402d8c0a87e3 0xfee0088d1087eb) (w 0xff6008805b0e81 0xfe2202c05b151d 0x1b0a1fcc05b0022 0x2462204c05b0022))) (q (q (w 0x16c35644158022 0x109600885ee883f 0x172050c05b0141 0x33a02ec05b0022) (w 0x51a067c01100b6 0x16c67e41478022 0x16c14b44378022 0x16c09642978022)) (q (w 0x4424a412d8022 0x16c1b4443f80b6 0x16c1bc43698022 0x16c00243798022) (w 0xb9e02d82e6800b 0xfa0fcc05b03f1 0x89201fc05b0022 0xcc2112c01100b6))))) (q (q (q (q (w 0x132198c01100b6 0x5d2026c01100b6 0x8a2008c01100b6 0xe5c113405b80b6) (w 0x8a61d1822682eb 0xcc221c501118d 0xeae1d586c688bf 0x345a23bca6d1129)) (q (w 0x13240f58c891876 0x86a0f5c04f0856 0x83468b44838636 0x322426481e51c7e) (w 0x10ac07c83c90a22 0x2d1c2d0863a81f3 0xef4527810703d6 0x132c0cb8c8914b6))) (q (q (w 0x3e607c80f70856 0x1fb43f285a70fcd 0x98c2418054820f 0x21a457a885683d7) (w 0x167c1b08dd8841b 0x396c10c43bd89a6 0x61e72481868907 0x5fe0bf8b87004d)) (q (w 0x121631d820f1529 0x12363158e6711dd 0x328a15ec2e70579 0x138c4ad42e78852) (w 0xbf617e803e892b 0x27ca24ecd1709d9 0xbe451241fd83fa 0x1286396839a893f)))) (q (q (q (w 0xfe0eb81d5007d 0x25742a685c108cd 0x6420eacc210912 0x97a0c8c39b0da2) (w 0x29b2029c053009e 0x52468041d7944e 0x182c10544678f86 0x18d45ad82128417)) (q (w 0x128e1058bea8913 0x15342df81e119d1 0x72410181ca894b 0x72e26a82b48393) (w 0x96428f80070e4d 0x2df2003c5ff04ae 0xf24673420386fe 0xbfe21584cb05fe))) (q (q (w 0xdfe03e80850451 0x129e02783210435 0x18a115c22b0341 0xe5c76840638286) (w 0xfd411344ab93ca 0x68c1d881b2899b 0x32404a8099194e 0x1b5435b83d7184a)) (q (w 0x55400d8a290eda 0x125c03780a08037 0x1c444bd861508ba 0x10e43a289771436) (w 0x25ec30a839e812b 0x10ec08084968133 0x1c8c3e487490982 0x4b421d41b38f8e)))))) (q (q (q (q (q (w 0x1d4c50f897f0f92 0x158c01b88d8825b 0x22a45aa8a68806f 0xec617282b31552) (w 0x210c42284b90c3d 0xacc55483b109af 0x137e4e1886c8763 0x1ae035810101d9)) (q (w 0x11ba0eec18d03b9 0x4ce1c284310266 0x319c218838308dd 0xa2464d83e6870b) (w 0x26643a283591a52 0x1b5c3a987851246 0x18045988ee706da 0x34b40bc85ed0d3a))) (q (q (w 0x57a1b6c2530a02 0x3be3be80ef0bee 0x32c2c182070399 0x125c4e580ec82bf) (w 0x25dc388899b0132 0x81e034827e839b 0x3b213fc3a50e71 0x16b446243e784b2)) (q (w 0x25dc14644e39412 0xa363dc87730f5e 0x124a09bc431026d 0x333a25fc3b5097e) (w 0x17442fb44e984a6 0x13be01988c689d7 0x1a435544f99192 0x2ab43368aeb070e)))) (q (q (q (w 0x1eec33f87af11f6 0x94c3d889e104de 0xc1409383388a2b 0x1eec33f87af11f6) (w 0x63c181827c824f 0xbac2058dae831f 0x148e59785bf135a 0x101c2c382c70c69)) (q (w 0x1542e28595126e 0x2c12163c321063e 0x3b5c464431f9616 0x156c2a688671892) (w 0x171c67885f50842 0x1a7c1d3432190f6 0xb446087eb080f 0x2324283888d04aa))) (q (q (w 0xc8402a8143165e 0x72c25b888d0592 0x24da164c8cf05f2 0x10866d783219d42) (w 0x16e40fe834f14fd 0x299c17184210592 0x8140e584d5063e 0x1cda0feca9503fe)) (q (w 0x69408742c9985a 0x35ca0d2c2c910ce 0x22743d988b70bee 0x26242d285c7034a) (w 0x6964d688c904aa 0xe9c64682fd0925 0x1fac0d5869f0d92 0x2bc402a812304aa))))) (q (q (q (q (w 0x233c2838321034a 0x7f44d688c91afa 0x2a540f682050412 0x230417184b70396) (w 0x69618f888d005a 0x132c17f862d0f25 0x7f628684668357 0x140450183190321)) (q (w 0x8264958509040b 0x14342a0854f10f1 0x116c72f83650b92 0x11c18b42fd90e2) (w 0x6ae0d5813a85ff 0x22f218bca4f0afd 0x8e41908595135e 0x1ebc3dd867f066e))) (q (q (w 0x197c44282e50c22 0x36bc17c820b1182 0x22f42838d6e8633 0x26b432a88bb0b72) (w 0x197c10588c10632 0x43c23b4319910a 0x85411c885f028e 0x31bc0c0815b0352)) (q (w 0x9bc47b833702da 0x23ec50d867f1522 0x1ec43d787bb13c2 0x96c3f188af0c22) (w 0x2304172887305f6 0x1bbc359410f8416 0x85403480a5047e 0x2ab419b8a9f0352)))) (q (q (q (w 0x21cc17d88f700f6 0x2bd418a88c30632 0x23ec33f8a9104de 0x1ebc3dd89e112ee) (w 0x221417282550f62 0x82c46084590c1e 0x2bd418c88c280f7 0x43c30887af12ee)) (q (w 0x221410588c100f6 0xe7a03dc8bf0566 0x25c1cb410f860a 0x56e11a8e28828f) (w 0xdda0d4c07b1109 0x96461a4239885a 0x10f41ed8227074a 0x6a211fc43b1b0a))) (q (q (w 0x361c45f41a9863a 0x25e425141a98352 0xc1623f823884b7 0x195218cc2590749) (w 0xb1e2dc865f058e 0x1ec44288c3117e 0x79454a431f917a 0xdde31d83219426)) (q (w 0xc8609d862b0641 0xe9e10588df1181 0xc5c32a43db8a0e 0x197c6b980ef062f) (w 0x94c43988bf063a 0x15a403d888507b6 0xc7418b80aa87b7 0x9fe13f83b88157))))))))) (q (q (q (q (q (q (q (q (w 0xc5e46183db063d 0x22f218fc53b0c75 0x22fc16383a70a06 0x22ec0d4887304a6) (w 0x230c03d8885062e 0xc5e1ea835a8353 0x6a2036c06d040d 0xbbc665420784b6)) (q (w 0x96e54483e30152 0xbc45598ccb0151 0x27c41eb84c686b7 0x1ac41ad83970ece) (w 0x1dcc0aa89e70736 0x81c18384590612 0x6a43d7897712f6 0x1ec44f087b913ae))) (q (q (w 0xe9e10588c10946 0x2a2412d8c430151 0xe7c1cd86b1074e 0x27843f1815513ce) (w 0x1ee43b989d70f62 0x128c3d7897712f6 0xc1c184820b1182 0x2a622c81a9040e)) (q (w 0x30e43cb835703f1 0x14f429941f982f2 0x22540fc88a31346 0xa8442f83670862) (w 0x2a442480af1542 0x277410588c10fc6 0x1ee43b987b113c2 0x221413182f90946)))) (q (q (q (w 0x6a410383df00f6 0x5cc65383d88153 0x7e61d485d71b1e 0x81c1ef81571145) (w 0x55e0d4807b110a 0x1ac403e80830145 0x33541cb839b047e 0x1f8c0ab8b151336)) (q (w 0x25ec3d889e112fe 0x230425187af12ee 0x81c18383090416 0x2a60d480a9115e) (w 0x1ebc4bb8a9b1179 0x2a445d81a90946 0xa640d38d5a82af 0xc1c13181910542))) (q (q (w 0x1ec44282f907be 0x22ec28c8a0912f6 0x25dc10581a90152 0x81e0c084a30f5e) (w 0x329c49983dd083d 0x363c0b9877b157e 0x22ba11fc50104ae 0x14a411f820708b6)) (q (w 0x27743f186430c7e 0x1dcc50d87b113c2 0x128c3d789770f72 0x230405488bb0352) (w 0x81e0ab85690416 0xea20facd5d03e9 0x28241cf8b3104b2 0x2a445d85190a02))))) (q (q (q (q (w 0x1ebc3f1897712f6 0x77a105c1a90946 0x95c0b9816b157e 0x55c2b482070416) (w 0x14641cf86e30a02 0x25ec05488bb1412 0x1ebc4ee89e112ee 0x1ec0d484a30f62)) (q (w 0x116c1fb804c80f7 0xdf457140a989e6 0xf340a9822682af 0x5ae1718b47067a) (w 0x13cc12482b9044d 0x77e178826e8353 0xf5c27b82270216 0xc2463580468217))) (q (q (w 0x34940a987950616 0x83a103c41f0b26 0x2a5411c420b848e 0xbcc0f2820a8473) (w 0x18fc2d28a0c847f 0x25dc0ce854f0962 0x19ec46542478f5e 0x1ebc4bb8b310a02)) (q (w 0x89419783fc8493 0x2c6c468831501d6 0x223c326887d05ca 0x92412384030c86) (w 0x5ec0b98179041a 0x25dc3d8870d001a 0x19fc3dc87730f5e 0x8a20b9c6110f76)))) (q (q (q (w 0x62c46b420d876a 0x926120888c848f 0x115a14cc3070431 0x22d2150c47d0116) (w 0xae61b28de31732 0x87c66a81c50321 0x5045b7801b0ea6 0x2dac15c88b51286)) (q (w 0x226c02c845f118e 0x182c12380330fd2 0xcc32e80668037 0x2d6c150801a80cf) (w 0x139c13a8633037e 0x65c0338033177e 0xb7c03c80fa8037 0x135417986350402))) (q (q (w 0x65c131801b152a 0x39424b401b80ce 0xb3a07dc07b00f3 0x1044213847d0032) (w 0xd3c07d859703d6 0x134c21689750696 0x98c25b862f09aa 0x1f1c39184e70892)) (q (w 0x182c123801b1d32 0x660cb80670066 0x6e22782a508a9 0x19e2168975068a) (w 0x36005800d04e5 0x3ee0a6830b0671 0x4d62a881dd0269 0x22a20a0ca090131)))))) (q (q (q (q (q (w 0x144429941c58066 0x1d2419488a883d7 0x2e74109421f8f92 0x203c01983628427) (w 0xa86131891684e7 0x79410781870499 0x620c3c2f30b3a 0x61c03382cf0126)) (q (w 0x11f40be82390076 0x98c2168033170e 0x64227409384e6 0x25d42168345075e) (w 0x7c3da827304c6 0x9cc01982630ac6 0x704139401f8126 0x24c00c8dba8127))) (q (q (w 0x25d4216801f037a 0xf0a00fc27304c6 0xcc00c806705ea 0x11cc3da827304c6) (w 0x661398263003e 0x5fa00fc6c1044d 0x143c00c40678476 0x66139826312ea)) (q (w 0x4ea049c0d31a89 0xcc10c417f8cba 0x13b20c3c2f90032 0xd1c1e28b991736) (w 0x61c19580930b16 0x643da851105a2 0x2b6422a40938356 0x1043028b968357)))) (q (q (q (w 0x6aa107ca7f0126 0x369410741ab885a 0x161a107c0930356 0x83c10cc3ef07c2) (w 0x2d1c50941ab8356 0x24c6d2821911de 0x22c63f8324841f 0x162c1a0844f0902)) (q (w 0x6ac049842d0c0a 0x2b420d5c7b5041e 0x132402a873b05ae 0x3e60f381e501f2) (w 0x2d7a107c70908b9 0x116c458885d178e 0x18743e481c3143e 0x9c22781af1c5e))) (q (q (w 0xd941b9833f0702 0xd7421341af818e 0x2240d782770822 0x92c273818b0196) (w 0x4ec19088ef0b36 0x6403b8033182e 0x3e40f381e5085a 0x1ed416586050126)) (q (w 0x3842065c1ab0af6 0xd7c0198c1709ce 0x24c07c827706ba 0x6be0d5857b0f6a) (w 0x6bc19f8a9508a9 0x32c0d581e5085a 0x6be240823c8197 0x113450f882b1cc9))))) (q (q (q (q (w 0x57c5238e2f0f92 0x454228861d0c32 0x6bc05b8027028a 0x4ec190818b09ce) (w 0x640638033182e 0x181404980f9085a 0x1542c682d70596 0xd741a981e70196)) (q (w 0x79413b835f0082 0x9e3da81ab0af6 0x6bc08a80b70289 0xc8447784e708aa) (w 0x154013833f182e 0x79c21680190196 0xb5c165809301f2 0x24c1bb81ab0f6a))) (q (q (w 0x9e0d587b50596 0x23741df87a50081 0xfbc1f640cb8b06 0x22454a82e6822b) (w 0x1043d2833f045a 0x9c23980cb022a 0x6ac0f287b50c0a 0x1182013c019085a)) (q (w 0xb74477803b1b4a 0x9c04985791766 0x4a08ac42908e6 0x181471f8907068e) (w 0x4e0f282d905ba 0x10a4239811505e6 0xd0471f415f8126 0x2a546d841ab8c0a)))) (q (q (q (w 0x57e0af804106be 0xf4056840f09d9 0x394c236846901c2 0x14441a0833f045a) (w 0x57c21484730f4a 0x3860138019022a 0x45601d8a9508a1 0x9dc0a2840d00a9)) (q (w 0x139c31d84470232 0x3e43da82cb1ca6 0x45424080b70b12 0x6404980270a22) (w 0x115205bc17f01c2 0x2dc1a085811b4a 0x18ea05bc093004e 0x2de05b811b023a))) (q (q (w 0x4563178b851529 0x241a08cc13b047a 0x120408c40f981f2 0x46604980b70116) (w 0x4761af81ab0081 0x47422a81150275 0x24c3da80b70232 0x15e448882dc816f)) (q (w 0x2de0138093016e 0x13f408ac2990315 0x6406380f301a6 0x23bc01380b701c2) (w 0x12646d9863e81a7 0x169425b817f0316 0x39400d807b004e 0x16241a083b301f2))))))) (q (q (q (q (q (q (w 0x1ed416b851101a6 0x369463e401b816e 0x34c2c483410036 0x24c3da851105ae) (w 0x2ca00dc42d016e 0x9e234846f08f6 0x4e2049cd3b0a81 0x22d468e845d18ae)) (q (w 0x1c0c50f8049018a 0x38bc3e487490d76 0x1260c580c70052 0xd9445a83071445) (w 0x122049c0c70126 0x62c063809304a6 0x62c10f8e2e8127 0xcc059c80f0032))) (q (q (w 0x34e00d865d016f 0xe0c4758b9304ed 0x6c05940e18c0e 0x372c16e40b38066) (w 0xcb405940f38456 0x305c04940b381a6 0xd1c2c581e705a2 0x1444019880f0a92)) (q (w 0x84477811301e6 0x244400d80d304ca 0x2e6a049c0b30032 0x195429782d106aa) (w 0x6405980930092 0x6c2888033101e 0x2e6a049c25101a6 0x61c16e40b38b9e)))) (q (q (q (w 0x99408989110af2 0x3ce04988ef01a6 0x203c2ef849d01c1 0x3862bc85770036) (w 0x144207840d004d 0x8d405980f301c2 0x181c049857905ba 0x44c48880330032)) (q (w 0x9e47780d304ca 0x182421880190485 0x144440780270426 0x34c13280331222) (w 0xa42ec40278036 0x149402440518066 0x18d417180508093 0x31c12980490cba))) (q (q (w 0x203c01380190066 0x77c07640498036 0x4ac1d286c500d6 0x1bdc391849700de) (w 0x1f243e389c702ca 0x270c11983d11682 0x1be0c5805184a6 0x6406382b30c16)) (q (w 0x24e00d880f00f6 0x231c071893f0b75 0x203c02480930cba 0x9e01380330036) (w 0x12dc132865d0229 0xcc00c80c7004e 0x2cc2758656804f 0x9c05b865d065a))))) (q (q (q (q (w 0x684687401b8036 0x12635480a4804f 0xacc30584b900a1 0x31c0c5880f00f6) (w 0x154406c40518032 0x2e404786230c4a 0xbd40148cf30556 0xcc40780190912)) (q (w 0x1974040804b0036 0x102428e4081816e 0x315434e8ee71246 0x12e42be82530a06) (w 0x1ec25c84f500f6 0x203c00d8019018e 0x18dc31982e30b1a 0x197404080210306))) (q (q (w 0x12e0e280b70096 0x64c3678bf70751 0x1af42748aab02ca 0x2c5c107875b0d7e) (w 0x69c29280590136 0x31c12980090066 0x12c11d860b0032 0xcc02581bd116a)) (q (w 0x1a7c281884c8013 0x94c50f88b5162e 0xcc012863f0f92 0x31c32e818b0036) (w 0x6e422940818032 0x2192047c4730852 0x202049c8cd050e 0x94c21240818052)))) (q (q (q (w 0x6404980c6814b 0x2601980090036 0xdaa049c09b041d 0x31c129842908e6) (w 0x1f2437b82e30102 0x62c01980250c7e 0x134c31980190cba 0x242c6804b168e)) (q (w 0x197403740258036 0x18ec31a807b096e 0x31c159860b032e 0x242c6801b0032) (w 0xc3426b4009804a 0x18dc171807b04a6 0x18f432e809d1a1a 0x29ac00c80c700a2))) (q (q (w 0x8440780090036 0x6f40e2800909de 0x5432e80508043 0x6401488a90556) (w 0xaaa012c0210012 0x6432e89a70052 0x647438021004a 0xcc00d80210012)) (q (w 0x22d404980588043 0x6401080c704a6 0xcc00d800914d6 0x15ba00cc2e10013) (w 0x19200dc571007e 0x62c00488a90ac2 0x1ea010c01d00f6 0x93c27b4025805a)))))) (q (q (q (q (q (w 0x16443281550eea 0x12dc00482410066 0x240fe88d9007f 0xda025c65d0066) (w 0xcc004865d007e 0xde00c86ff0096 0xcc00483230481 0xde0198865006e)) (q (w 0xfe01b806709dd 0x822025c30117fd 0x75c3a98757082e 0xb403d813114da) (w 0x378c0aa804b048e 0x164172889b116a 0xcc00482410c16 0x19c5c381a704ea))) (q (q (w 0x30201bc03f006e 0xdc01fc0090066 0xa5400c40518582 0x14403d802d032e) (w 0xb4060807a80a3 0x6dc01980090032 0x1460288037090e 0x14602880330051)) (q (w 0x14400e803f00f5 0xde0198029006e 0x1a0c46c84d5059d 0xcc004865d177e) (w 0x158c01b842908e6 0x149401980190aea 0x71401b81bd08e6 0x2a2c1c2852e807f)))) (q (q (q (w 0x2f740c54051806e 0x22a4033886500a2 0x2412088c700b2 0x315201fc03f0066) (w 0x164172808304aa 0x4d412a839880a3 0xfc01b818d03ba 0xde00482410066)) (q (w 0xcc00480510481 0xdc00e807b0972 0xb1201bc03f086a 0x11432280330012) (w 0x1140de80090482 0x27201fc0090482 0x1d8a028c03f0c7a 0x255401b80090066))) (q (q (w 0xfe028803f0cba 0x23c0aa8077042d 0x24120802900b2 0x14601b80c70066) (w 0xcc004865d0175 0x15c016c02d00a2 0x150c01982c480af 0x15e004805100ae)) (q (w 0x15c00c81610059 0x8200cc033118e 0x6429280330052 0x1974686402180a2) (w 0xfc01983b08053 0x64292801d00f6 0x2401b824100a2 0xaaa00ec0210052))))) (q (q (q (q (w 0x7400a85630446 0xdc01980210cba 0x5600c8525007e 0x2412080370905) (w 0x380a004c033002a 0x564298aa30852 0x25cc27683f30099 0x244056898109d2)) (q (w 0x6ac0ca833f11a2 0x1ee447d8773002a 0x328412387ed0f5e 0x2a8c1a984b708ea) (w 0x214c1738a9503da 0x663078246802b 0x6417381cb0029 0x17b200ac8d510a6))) (q (q (w 0x2a5411f88d10a06 0x21a40b682e30c76 0x2c94138826f056a 0x278400a80770112) (w 0x91c12980190f62 0x14ca00ac8d510a6 0x21f400ec6690696 0x562148853002a)) (q (w 0x233c07580e70419 0x8600487eb111a 0x832014c02b0f39 0x1414067402b84b2) (w 0x7fc2888a7e805b 0xb1c2dc811f05ee 0x1654577865f168a 0x7e00f80ec8067)))) (q (q (q (w 0x318c35186c9092d 0xe5a01bc45d00e2 0x159a01fc97b0c2a 0x2442840518012) (w 0x16600488aa80af 0x122a033c009116d 0x2444e406f8012 0x23e00488d28103)) (q (w 0x233a049c00910f5 0x24332409d8012 0x2ce00487ea815b 0xac205bc00910cd) (w 0x2452b40b98012 0x3060048dde8177 0x3a22063c0091c1d 0x2456e40d38012))) (q (q (w 0x37600480dc81b3 0x16a070c0091891 0x24235405b8012 0x5e004801681c7) (w 0x692076c0090cb1 0x2416440f38012 0x260048c6c81f3 0xa72089c2e50625)) (q (w 0x27fa08ac0af0546 0x4662a782eb0696 0xd340e48d6716e5 0x1ea08ec19d1afe) (w 0x56c237411f896a 0xa7c30283831a1e 0x1ea098c19d17f2 0x18c08a4135895a)))))))) (q (q (q (q (q (q (w 0x155408e40639542 0x10c409840238046 0x134c6644115815e 0x4c633a80b2823b) (w 0x56208ac2a30229 0x170416141458aaa 0x56e288820282b3 0x420afc00f086d)) (q (w 0x2c1bf40018002 0x4621682ce8017 0x10fa0b0c2d50eb9 0x17462a400f801e) (w 0xe001800480bb 0x1ea002c42d0195 0x10bc03d40cb8856 0x5fe219807a82cb))) (q (q (w 0x1ea0c1c3c100f5 0x136403d41878792 0x6361e3807a8317 0x1ea0c9c4dd00f5) (w 0x132c03d4195899e 0x3de07b807a832f 0x1ea07ac0f500f5 0x12bc03d41a589a2)) (q (w 0x1ee259807a8357 0x13b20d7c48f0795 0x197c29141b7891e 0x58662681608373) (w 0x12001c2570005 0x8546e940058a22 0x17c26141bd8a0e 0x16741bb405f8cbe)))) (q (q (q (w 0x2e6c5a381c38472 0x71624a811d08e2 0x1ad40518c63092d 0x7261fb83710e5e) (w 0x196c4be814b00a9 0x4ca0a5ca8b19a6 0x4ce6d785d31516 0x17b424b826107f9)) (q (w 0x153c05b41d78e46 0x100404085f315ee 0x14c0a1805502b2 0x197c5978d870b7e) (w 0x2a20a1c0250972 0x34dc3b787530166 0x9425c87850b22 0x35ec59180568153))) (q (q (w 0x14b40c081390126 0x169425c85030166 0x1e142e385c500aa 0x943a9845d12be) (w 0x8209cc5bf09f2 0x272010c24904c2 0x129a09cc08f0272 0x125c128824901ca)) (q (w 0x2cc39185ed03ae 0x68c2964159804a 0x4e401b895f016e 0x48c0ac87530f0a) (w 0x16fc2e284f900aa 0x140c05985a50b8e 0x27404785910b1e 0x922091c0250972))))) (q (q (q (q (w 0x2a404981d7063a 0x2042ad80b706da 0x17cc0a184f9132a 0x62402980550802) (w 0x163422c86550ca6 0x16442c785030166 0x2a601284b90cbe 0x75c678876f1831)) (q (w 0x19540c48249064e 0x2a4033805f065a 0x163c28180b30b1a 0x9425c865f0b22) (w 0xff415e872a8153 0x1d845028b350526 0x1a7c30f87850d96 0x5c17c85ed0c02))) (q (q (w 0x3bc6b980930492 0x15403384e500be 0x16fc2e2812309f2 0x2cc05485a50b8e) (w 0x197c2c8858f0a06 0x9425c809d011e 0x29640798ae8802f 0x163432f801700b2)) (q (w 0x7641fe4017811e 0x95438682bb1636 0x163c059830117d2 0x2a612382490b22) (w 0x5d2091c7231919 0x15ac24c80e901ce 0x23c2073c5ad0b5e 0x126a010c4970042)))) (q (q (q (w 0x12f41be839f01d2 0x16b42d7856b01ce 0xadc05440e78e46 0xacc28185730936) (w 0x1644073878d0e46 0x91c059809d0b1e 0xb8c15f40a9802e 0x8425b84910c76)) (q (w 0x1c8c07380a90ada 0x140c059858d0e1a 0xacc04e85910b1e 0x2fa400b82470602) (w 0x124a010c017048e 0xdf41cf80fb196a 0x1c8c33f80b31a4a 0x163432187c70f9e))) (q (q (w 0x2cb40b840a9848e 0x1d843b286f70cfe 0x54c17881010926 0xfd43758227097a) (w 0x163c05980a90616 0x91c2d785ad0b22 0x2a604e856b002e 0x1264391876f0099)) (q (w 0xc2c1fa8227097a 0x91c2d785ad0166 0x1c8c0f840e78ad6 0xe7c33f80fa8203) (w 0x18ec1be87cf05c6 0x126425b84bd0c86 0x15ac05480e70202 0x2cc2c685ad0b5e)))))) (q (q (q (q (w 0x91c04e85910b1e 0x5345bc40a9802e 0xdf4171839f0616 0x2cc25b84bd0c76) (w 0x39c3e8804c81cf 0x16442c780b30b1a 0x39e00b8247013a 0x3ee0a9814d02e9)) (q (w 0x124a073c0a901cd 0x18fc3e38723076e 0x5741364101813a 0xb8c37481db04ae) (w 0x12dc25e863b071a 0x1bdc3c685730202 0xedc31f87c90f8e 0x140c059858d01ce))) (q (q (w 0x91c04e85910b1e 0x39e0548021002e 0x10c24d83e70d3d 0xae015869e8087) (w 0x12f4281804319ae 0x2cc25e838f0d8e 0x1f1c39187c9013a 0x40612383090c8e)) (q (w 0x10a09cc3d10125 0x34941c786c70056 0x2cc37b85030006 0x1f3c33f87c9013a) (w 0xc2432387c70e46 0x1dcc0808b21048e 0x39c18486470f9a 0x16442c780210152)))) (w 0x8604e8017048e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,3210084774887446224919),(1,11363572693558177849368),(2,8781713157804919529644),(3,107597497341019537275125764),(4,1053968765165699183),(5,382847752721416213),(6,20670021637),(7,1387155419105099796),(8,972894630990545048),(9,39216992776766960875788799210740359324),(10,9371914380474875625496),(11,140203436998765),(12,25235013758),(13,60149798141751235799932432834730622980),(14,7933059333877008883865),(15,188184417019210815777936654340),(16,1053908290817974356),(17,72544072477964496748748953),(18,2089050),(19,71939609680764215208820904),(20,201765618565150),(22,846780910995311342739739869188),(25,17114734827),(26,15906611389),(27,12618014349764458110995),(28,8781708634412069314734),(30,1148536666665304238),(31,213880648228942),(32,13691617436),(34,17047027771),(35,222656339492894),(36,10219883542897330675730),(37,69823015378969),(38,106389493930669485815332868),(40,131957033337000),(41,14967029935),(42,13825851550),(43,10201530392),(44,14228062292),(45,4427569883752276672530),(46,1878051627853119538),(47,140203907539127),(48,229252201406500),(49,67405547471309412096090265),(50,210022828556415),(51,14362280022),(53,1270046982769172501),(54,1396149973036474387),(55,119311374549144),(58,1950105369640615955),(60,190225914232923),(61,990907380299677786),(64,13422755912),(67,10182981046451145187346),(70,140753260683452),(71,1966200),(73,12214796342),(74,2576093828137263166362375382548504),(76,215529915670606),(78,15704457322),(80,23576045938027306682605586),(81,10256632915856673923090),(82,762596453855863158769954471940),(83,10256777044239291973655),(85,9445881512301493182647),(86,17249059056),(89,983045),(90,102265856090152),(91,11275272232),(92,12416516248),(93,132507191148643),(95,12988048109547458600981),(96,139654084788444),(97,131953610186873),(98,18791727109),(99,11585393013795148234778),(101,14295916634),(102,8117526774614708134039),(103,846777283811929547590445793284),(104,572015983461064777),(105,139650191523903),(108,131957100183660),(109,77077802691065819533222057),(110,116561655300165),(111,193520154091551),(112,15704457315),(113,69823657405504044091506838),(118,8117526769117149986964),(119,1153061708514386107),(121,77380661380302879579414648),(122,102814874558554),(123,102815008776282),(124,1035927977906888745),(125,2878034374362090708996),(129,856682013125904759553542963218),(131,1144042963648503813),(133,117278792397583097444696068),(135,1765453939111026734),(137,1724912746103193642),(138,1040449723704877209),(140,1085498367583641769),(142,118211795853513),(143,999914579554418778),(144,435579043755315770397467999638603014823954),(145,229254281781277),(146,1085496718316355740),(147,1697890048558907423),(148,1071984270166769703),(150,1544804497351204949),(152,1490949),(153,1148544913002455223),(154,999920077649821786),(155,968384433085554841),(156,100064081936482),(157,140753260683451),(159,1058448729051619482),(160,215529915670631),(162,9408879919619531792553),(163,14351918200356623032343),(164,1044962122311393471),(165,9408879927316046078130),(167,96725281459807318966509593),(168,193520153632793),(171,24483625881584896529629188),(173,1058464124026609860),(175,3136257265096450080786),(176,72846340961481334525075609),(178,14430134362),(180,1148544912935313583),(181,117277611270109341191340036),(183,69825901084722),(184,11807285334449135616032),(185,76775681713908537849430053),(186,23576857594774246886965252),(187,13355929156956256428111),(191,1728602),(193,129206375243866),(194,11806952137355204690022),(195,15772246106),(196,140754603065503),(197,122609976598618),(198,129206509461594),(199,1396172513025081391),(200,23576045938032805247467550),(201,122609976205402),(202,14832738394),(203,14832803930),(204,130857454854359),(210,14832345178),(212,117278940169720461420494852),(213,999920077649428570),(214,8117526774614037282964),(215,1053955576194228315),(217,210562584322077),(218,7017966290440143667117922638249988),(219,1144036914724323419),(220,1148550411634270377),(221,56630687899686),(222,13209309967487582306351),(223,1153042465181704379),(224,129206911983799),(225,589330491061696187392824148155),(226,77077802709075819861975227),(227,139654084772026),(228,31608786473560218014321006723451639658381366722583),(229,132507057758421),(230,8376949630886769922082980747247634),(232,20737679415),(234,8892371099301170553033),(240,77380661380308376802107567),(241,12544200348022893781063),(244,1053944578661408867),(245,129206710657207),(247,1342104578082299938),(249,175929175679008),(250,8458019849992731988930737840832516),(252,65305546702355771882061440139915313156),(253,169327206801427),(258,886396200846194710691126198302),(259,7140200500497947273001259713789956),(261,72846488341756047795757220),(262,264946674236677399775751061508),(269,8633932013241554550938),(270,69292946092181662247359896258565259268),(274,52174369245522320932986849164718653444),(275,1747438439814627332),(276,2804103276281033015300),(277,100067035119783),(279,16108044387),(280,8120975415),(281,8523276310),(283,13135162754350181007445),(284,118761551634604),(286,8670960625323062288537),(291,17046683768),(292,12483231802),(301,534975061757315995620540598449098203537412),(302,229255355490339),(303,122609909481630),(306,140753260740795),(315,111063963566259),(316,8121049143),(317,1720492717614555222),(319,27203708975719460768989188),(320,8634112172066633072678),(321,59380205019177),(322,66527702081604),(324,169330495225875),(325,8670942609275084054676),(326,207266465415199),(327,77380661299234236519628982),(328,8781690619464139595955),(331,103366921104697884552839198),(336,1058472920119468215),(339,30830707804499984368853061),(340,13134919542377445621818),(342,131957100298361),(343,13909417048660243087451),(346,16175177884),(358,15503868082),(361,8892402629447102455981),(362,1040449724912836761),(371,990910129816936596),(372,71939609554649681814216854),(373,8892402627246200119465),(374,169328750338073),(382,846828064563134135568013008950),(383,38084041293694983679098910),(386,120960574890137),(391,1720491618102927444),(394,21475319839),(395,1585445195355848773),(396,218256480944132),(399,71334740884037736015536178),(400,71939757232197707773739195),(407,193520154042445),(408,213880648228971),(409,193520221020221),(417,382843903960907794),(420,139650460008499),(424,1603340848153141321),(429,762655699263944317619381968921),(435,1040449724912951449),(436,255037713608641146354984435716),(439,1085496718316462281),(443,71939794188736249976029371),(444,1878057672213954564),(445,64382716246792943017574548),(446,1769956437951479812),(451,1783467236833591300),(454,1823999633479925764),(455,1805985234970443780),(457,1697913690542153753),(458,220457316237342),(459,213860246470686),(461,217708537167902),(462,66526158331924),(463,215509513912350),(464,1585384726779887702),(465,213857293451268),(466,218255339962372),(468,216056316706820),(469,155583177179140),(470,7220852289221612453233704883683332),(477,216060678782980),(478,1085484621943619785),(488,8523628599),(489,186923084324941),(490,23622950981),(491,23622950944),(498,14352963048115160891414),(499,10404224894390134603803),(500,7969961829224622252185),(501,69827109281877),(504,124826276825642826283573278),(506,1751970081485447198),(508,13134568225871510077458),(509,213861655527428),(511,115465034814386807874707528),(513,139650460467263),(514,841892324332728440208635404292),(515,2170460491647080107710288478224388),(516,46733874995221),(522,1896233702758211588),(525,1513254010252525640),(527,4021867631413578399748),(529,1720503715952509055),(544,70729539982847188329472058),(545,16108011619),(546,69825565540402),(550,3449189),(578,8707822572877443842212),(582,77682228725395536786112665),(586,1148536116775346377),(591,860257354729054281),(592,179775386009630),(594,77380661380308376802107560),(596,1053944579600760895),(597,115457101611025164501631006),(600,9372031483960523825278),(607,1558304301049880653),(609,140203907596471),(614,314470321617926425320769159172),(621,1071985919098577069),(623,1720485021033160776),(624,131957100331129),(625,14094366441079263060047),(632,696349),(636,15436021862),(638,132507192090782),(645,124828527693253172456554587),(649,77077913371531910118367390),(650,933432179867572989856397361156),(651,1558295503815565335),(652,210015244574767),(665,124258908332215),(666,66527366406217),(667,1860103206819610708),(671,1085496718316200105),(687,16107372577),(703,131406606549150),(715,846779546229661850),(747,23891632173),(756,210562651480090),(758,27985199154),(763,140202699579566),(768,28991832114),(778,25636626479),(792,103916332523676),(806,132506923622569),(820,968391031162069145),(822,170428463505430),(827,103916332368027),(828,126038486647647109917327396),(831,3547457),(832,169328817659940),(838,132507057496213),(846,28454961202),(847,28253634610),(856,3252503),(861,3449113),(870,59380205125682),(877,3481897),(883,186923084324937),(890,4058770141606411051078),(891,3449141),(894,15168323635),(897,3449143),(902,3416379),(913,3416411),(918,3252551),(931,1080990368769048697),(932,3449173),(940,8523395679380804190360),(943,12618716960788445118551),(953,3514721),(954,20670013481),(966,3416427),(968,3481963),(986,15772328114),(992,195720318378052),(994,210019204644991),(1003,47832715681817),(1032,25703497783),(1037,10331131546663133855766),(1041,1860115304400994431),(1133,7969961829224420925593),(1135,8120975410),(1143,15906726044),(1145,8523817015),(1146,186922681532441),(1149,3383607),(1153,13355938164705535516714),(1163,129208120131762),(1169,3481957),(1172,1148548761293119647),(1173,3481959),(1176,66524480421908),(1181,486445390779555913),(1187,1724912746170343449),(1191,1603335349118509092),(1195,8120680477),(1199,188023401275471),(1200,69826169856050),(1207,229255087161380),(1209,66527702114372),(1211,3383679),(1213,25636626463),(1215,3416405),(1217,46734143463444),(1224,3137657),(1225,3407993),(1227,66526628192324),(1228,3547445),(1229,227057674674255),(1234,22817710085),(1237,1531270607113969701),(1238,1153061708514517182),(1239,27716837435),(1241,77380144857964063674138800),(1243,195720318345257),(1244,27717001278),(1246,8523817022),(1248,20737679422),(1249,25636626487),(1252,1144036913717887150),(1253,3219739),(1254,170428463505446),(1255,572015983461064726),(1256,8117540287063797637321),(1257,9371999958214516793416),(1259,3514649),(1262,3416421),(1263,8523817070),(1264,3416373),(1267,1720568580225490976),(1272,8120926233),(1275,1153061707843297487),(1282,196819964190790),(1284,210015244574799),(1287,23892639749),(1293,3383639),(1295,3449175),(1298,572013783363952702),(1303,169328817692708),(1308,69825565515831),(1321,9408686257138100986029),(1322,70126220762173494508462216),(1324,140753663336636),(1329,196269000269892),(1333,15705358435),(1334,188023401275465),(1336,846779546229620799),(1339,1603340847549161545),(1347,8781690634857973596329),(1349,1148544913539522743),(1352,20670013476),(1354,14832804012),(1357,210015244607591),(1361,968391031027605652),(1363,169334790389810),(1364,12483739699),(1366,1441321209710395437),(1368,1085498367852232874),(1369,153933574250518),(1375,1603450799047196717),(1380,195720251088973),(1386,140753260478620),(1395,66527702040612),(1396,140203907711196),(1397,175926021685273),(1398,1441221703773937689),(1401,463924643527991346),(1402,25636626491),(1403,441403346722037801),(1405,15839494205),(1408,544989436686442532),(1413,121510330605755),(1414,129206911975606),(1416,140203907522747),(1417,1720568580225597519),(1419,188022327271449),(1420,66526628192276),(1421,172627486793754),(1423,8707854111820140208284),(1424,23623073817),(1425,6174711833),(1430,169328817545236),(1431,140203907670238),(1432,27716763698),(1437,3449191),(1443,13691756731),(1448,188022327336991),(1453,131957302050973),(1456,69827109412967),(1457,14832050201),(1458,999917878962176201),(1459,15385354707098933878834),(1460,11585127268431583174682),(1461,572013784102199369),(1464,1612349146651091017),(1466,196819964190758),(1471,855786745484230699),(1480,1396146124410462255),(1483,1058450378587521197),(1485,140201558532283),(1493,12988021087949090816072),(1494,127007687401655),(1499,8523817019),(1500,1720563082667417631),(1502,8523309097),(1510,126458065084500),(1511,66526561083412),(1512,22817710157),(1513,117660227125299),(1517,30830375736082308503060484),(1526,1022421581367271574),(1530,27985199163),(1535,69823149604889),(1543,193520154026057),(1545,8117535783464170193049),(1550,8191327264458147291289),(1554,1261048030589820950),(1555,126038486647647109917327401),(1556,140203236450487),(1562,169330495340573),(1564,23623016477),(1567,1531274456545697817),(1569,66526628192275),(1574,8523364151435908800665),(1578,414377898989207572),(1579,69825901289551),(1581,188023938146383),(1582,186923151433747),(1587,9408915964910835785879),(1589,193519348686880),(1591,188022326992915),(1599,10403119253),(1600,1071986469458690123),(1606,190221618995229),(1609,175930383753241),(1611,8523309081),(1612,186923151433757),(1613,22817710109),(1618,990910129817329860),(1619,23622557717),(1623,990910679573217483),(1624,1387237339365720123),(1628,229255355883570),(1630,3947986077878371893289),(1631,1261089811427696648),(1637,169328817414163),(1642,3416099),(1643,3448867),(1644,1459212463790161989),(1646,231451761541156),(1655,53880029634582),(1665,169328817659924),(1674,102266796236921),(1676,66527702040617),(1680,20669939757),(1682,21475344413),(1685,8121049138),(1696,130857387614374),(1704,69824827285529),(1707,229254751510547),(1708,169328817528867),(1710,27985199123),(1711,855784546460942375),(1722,544989436686442547),(1723,1153061708312830135),(1724,1720444883825385534),(1727,1040442027123564713),(1730,20669898772),(1731,140203907670206),(1732,1062978720179380399),(1735,20669816852),(1736,188022327074841),(1739,1148547113099509926),(1751,140201558532279),(1756,59380205051945),(1759,12988021080252375171104),(1763,1022438075988066452),(1764,9408879927317589729454),(1765,105015575642279),(1766,66498779337643686885818418),(1768,631421964218832994419017760942),(1773,129757137699003),(1774,66527634685988),(1776,20671053829),(1789,1062978719843868847),(1795,66524413313044),(1807,122608030015637),(1810,8523628603),(1815,210022828523647),(1822,9371999949412451016790),(1825,193520154091600),(1829,1720503712999268458),(1834,8121016370),(1840,12618608876592048971834),(1849,1720503715952541823),(1850,900822188578897983),(1854,1035927976698961979),(1862,1035927978377003071),(1863,139654084345919),(1865,16107618355),(1866,1040455773703495846),(1868,1720507014756221055),(1871,1720503712730833002),(1876,116559507521573),(1878,1053968769125179513),(1879,1720503712730832999),(1894,172627285237786),(1903,1540359729783324694),(1907,441403346721996850)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2108816 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xda2015cbff048d 0x245ba8a051ab2 0x4740408bad09f2 0x2dfa021c0cb0166) (w 0xecc22a857318fe 0x2043c683bd06c2 0x2454d8b710f8e 0x2a604e850309f2)) (q (w 0x39e10d80530355 0x10c0338bad0151 0x32c37b8b3b1996 0x10e13180bd032e) (w 0x2a6c054cbad09f1 0x50e0658101813a 0x34c0a180430f91 0xac17c830b0612))) (q (q (w 0xd7c227402b848e 0x10e0cb80cb08ea 0x13e20a1c47f13a1 0x24a068c09d01a2) (w 0x34c4e0814d9a06 0x91c03b850f0a66 0x5641af845482b3 0x19c0a1808101a2)) (q (w 0x2d1c01580570086 0x18ec17180cb048e 0x1c34063402b832e 0x92418086430f8e) (w 0x65c065807b01ca 0xb8c06584550682 0x56612381970c76 0x57609a8e1f00f5)))) (q (q (q (w 0x12e171804b00ad 0x1140a6854f14a9 0x12c06a80d70c62 0xb8c32187c90dee) (w 0x1dc12382490602 0x5741a0844f0236 0x65c31d80cb02b2 0x11fc57680568097)) (q (w 0x19fc03380d10102 0x27427c8d790f9e 0x15a06ac2470602 0x113c06a84751926) (w 0xb8c065815d0682 0x13e46bc87cf0cfe 0x91c1248301013a 0x1ec09e867681ab))) (q (q (w 0x35422a8341026a 0x65c31d802b0096 0x23c2c680210196 0x1f12010c059002e) (w 0x24c18882b30226 0x2bdc1b380808057 0x15206ac115016e 0x582089c1930316)) (q (w 0x2eb406941598a9a 0x30e4266863e82c3 0x1a7c3b887c912f6 0x16442c785030166) (w 0x8404e8017048e 0xd9c04180568347 0x1d2464d822883af 0x7662d6863f0f92))))) (q (q (q (q (w 0x7641cb84f1044d 0x95c12c830b0612 0x766123809d0166 0x10ec262815f0879) (w 0x2140af8cdc83b7 0x1d240ed826904d6 0x95c12c86430f92 0x91c2c8858f03b2)) (q (w 0x68c010809d002e 0x862f4863e802f 0x68e4bb899b007d 0x304a055c65f0155) (w 0x4cc0a541d98852 0x20457980668297 0x7761ba866883b7 0x2da0efc0e505bd))) (q (q (w 0x12820f8c081197a 0x18545dc83ff18b6 0x3d403d41fd8c7e 0x82628084f88407) (w 0x83e0c385110b05 0x84e27f80bb0b09 0x16406e8a6306a1 0x85600b809d0102)) (q (w 0x85e263838f0ed1 0x2da10cc2550491 0x18ea10fc54f0506 0x10454a84510236) (w 0x5c2116c5a30447 0xe343788b3104ce 0x1fa40bc8151046b 0x1eec33f87b90ee6)))) (q (q (q (w 0x23342c881550b1e 0x377401286170f5e 0x29ac466884f12e6 0x18cc58586348477) (w 0x19fc6928514847f 0xc0c08742418f76 0x1b60368086821f 0x21e44c87e7040d)) (q (w 0x2ac2103c0ad0c6d 0x37246e8424389fa 0x12545298b9b0bee 0x15c3eb80668497) (w 0x93e14288ca849b 0x1ebc4bb806511a9 0x3ec27b40658c2e 0x32bc0ae4261981e))) (q (q (w 0xad431d42698196 0xd0403d4207840e 0x32c134845084e7 0x210457a885284d3) (w 0xa1613984548507 0x30c468827910f9 0xa4e5ad808a850f 0xa560658caf0269)) (q (w 0xa661a083450b11 0x4ec0a1848d1bb5 0xa9617a808a853b 0x44414242ab8c76) (w 0x381c44141118236 0xa8c01142b197a6 0x18546c780008047 0x2784141845d1336)))))) (q (q (q (q (q (w 0x1ebc50d89770f62 0x2d446f40018c22 0x9240708e24816b 0x46c0464283848e) (w 0x1144319829311de 0xa1a08dc06f015a 0x114c1a2808f0a66 0x1bc056813b0116)) (q (w 0xac208dc11b09aa 0x1dc04780018002 0x46c0e3808d0516 0x23605688d500de) (w 0xbe47178bed0a65 0x35c06688d50c86 0x6fc22a808d089e 0x18443d78977015a))) (q (q (w 0x8041318a70811b 0xd44bb80c30c86 0x184404687af152a 0x2b446a823f011e) (w 0xd4032808e806b 0x113c044806e806b 0x23607a827308aa 0x1bc63f8273089d)) (q (w 0x46e050845c8187 0x94c12c88710616 0x277c30a85ad04de 0x1ec44f08e9f137a) (w 0x18443d78a1b12ee 0x80605e8077038f 0x3734462825903f1 0x25ec4e98535073e)))) (q (q (q (w 0xa044ef861509c6 0x1ec44f089dd141e 0x1ee43b987af12ee 0xbe414f81810c22) (w 0x35c1008bad1372 0x18443d7844f019a 0x46a06bc0c3019b 0x2a6c12c88b11772)) (q (w 0x146c0fb808704de 0x27844ee851f0c2a 0x1ebc50d89770f62 0x1eec33f87b90ee6) (w 0x2eb4043ca6b0c22 0x1541f981c704ea 0x9cc09a80f700a6 0x2f406b83530682))) (q (q (w 0xf3417180770186 0x14e0468207168e 0xad40298b1f08a9 0x132029c035011a) (w 0x16b44b98227097a 0x361419884df181e 0x1dcc3d889e11d3e 0x25dc321863f0442)) (q (w 0x1ee44eb80c50f5e 0xd7c5a3404d8c22 0x13413182db0187 0x1bc63f844f06a6) (w 0x25dc029864305f2 0x14e03b86110f5e 0x9d45d684e3010d 0xf340668353038e))))) (q (q (q (q (w 0x22410382e3168e 0x18fc03b8053017a 0x14e30887af12ee 0x71c043c26b11bd) (w 0x1f042c6863b05c6 0x277474f85030a3e 0x18443d789770f62 0x3341a28532819b)) (q (w 0x11540378353017a 0x232a029c05308a2 0x21a443e84b114da 0x3361378b2d04a6) (w 0xc6538c6f0451 0x1dc228806f017a 0xb8c5a383cd019a 0xd421a808d040e))) (q (q (w 0x1dcc3d78a1b13c2 0x175c45c87ed0f72 0x18443d889dd113e 0x332046c05311a2) (w 0xe941c382f1194e 0x117446f807119aa 0x140c2eb808d181e 0x1fb4468889f1172)) (q (w 0x278450d877300a6 0x1ec43d787b913ba 0x24a029c0350c22 0x38406883d1175a) (w 0x204123808d80ce 0x3dc27e405380a6 0x60c03d80cd841e 0x14441df858281af)))) (q (q (q (w 0x25dc31f85a501ef 0x3da08dc6110f5e 0x22e453688cb0b6e 0x1ebc50d811b113e) (w 0x744049411b8c22 0x2784596414d829a 0xc2c18481630322 0x315c0dd81db0ea6)) (q (w 0x13e45368a250a02 0x53413a8263122e 0x25ba0b1c0670102 0x14040ed875304d6) (w 0xd0409284f914da 0x58c03b845506a6 0x46c040824700ce 0x18ec1718b4705ea))) (q (q (w 0x14e01a80530b2a 0x1ee43b98333038d 0x46e4c886430c22 0x274c08384e304c1) (w 0x22c05e811b175a 0x2a540f684d500ee 0x88430887b90ee6 0x12dc4c886430c7e)) (q (w 0x132045c053032e 0x272c16d806b04c6 0xd4c24b839f01ca 0xe842298c5b16a2) (w 0x1ec439182b300de 0x1ee43b987af1436 0xbe431f82210c22 0xdf2026c9910c86))))))) (q (q (q (q (q (q (w 0x303c27b839f020a 0x46c09885ad051a 0x1ee43b98e9f09be 0x190c31f82210c22) (w 0x1e416d41059322 0x13405e810504c6 0x190c39182f90116 0x12dc30889910f62)) (q (w 0x65c54a82f303da 0x234040404d80a6 0x3fc106404d809a 0x1dcc24b849309ee) (w 0x1ee412b82590e46 0x184428188df0f62 0x13412387ed11a2 0x2a540f68197096e))) (q (q (w 0xbe4190404d80a6 0x264431f86430b4a 0x13e203cca9505e6 0x98c48b8b97093e) (w 0x19c10983d10126 0x7940e580790102 0x1434169408b952a 0x286c53688cb0b6e)) (q (w 0x227c45c86110f5e 0x2a54026808b048e 0xc7a026c03500a6 0xad4739850f0dfa) (w 0x65c134844b0112 0x1140f482a880a7 0x39cc3e2840b05d6 0x4d409e825f0afe)))) (q (q (q (w 0x11541a9834104e6 0x1ebc4ee897700a6 0x1bc01a86110f62 0x14e026819704d2) (w 0x31c04480e50509 0x1f1c025870d056a 0xb941808af501a2 0x14c04080670492)) (q (w 0x13401a826900de 0x61c0ae404b832e 0xbdc0ff829908aa 0xd42ca863b0222) (w 0x2342029c197009a 0x12c12383491a56 0x24c2025c04d00a6 0x81c30482e304a2))) (q (q (w 0x1dc00080890a1e 0x602682831d5a 0x147c0bc81190169 0xd4000845506a6) (w 0x18fc2d287c51d5a 0x392c3d889dd0a06 0xa0c30887af12ee 0x12dc1304001809a)) (q (w 0x16b473a85d70002 0x18fc3218e4b0c2a 0x27844bb87731bc2 0x1ec43d787b913ba) (w 0x12c02682830c22 0x95448b8e608003 0x5d2029c25117a6 0x2a54589828d03da))))) (q (q (q (q (w 0xb8c084863b096e 0x14c0b9826d04e2 0x190c73a8221181e 0x286c3b98de10c7e) (w 0x1ebc3dc89e112ee 0x12c02686110f62 0x14e01a80010b2a 0x11143e38b670425)) (q (w 0x954172830115ea 0x42ca80530492 0x182000c04d006a 0x184417287b102e6) (w 0x41238349111e 0x601a804d0096 0x11d463f834101d9 0xd614a81ab026a))) (q (q (w 0x27c420c835b098d 0x20fc3b381a90d62 0x25ec4e1803f0736 0x27844ee84350bae) (w 0x275c06287730f62 0x18fc2d685030f72 0x137c30887af12ee 0x18443d789771d3e)) (q (w 0x12c1a785328097 0x84422c8c7f00f6 0x12e0cb80350226 0x76404480c3040d) (w 0x12e00081970096 0x80c05682b5163d 0x12c22a8341037e 0xf5c10b404b832e)))) (q (q (q (w 0x60c6ed404d89ee 0x79c05682430b2a 0x22029c1970276 0x18631f864302c2) (w 0x1482037c3910f81 0x1154026835302f6 0x1bc0648077194e 0x1ee21a815509f6)) (q (w 0x2241038043168d 0x15a021c19705ce 0x1aec3b9804300f6 0x1843e487cd089a) (w 0x20400b809d01c2 0x44c029804b0166 0x40cb80350326 0x24c412982fe8087))) (q (q (w 0x2acc692810d025e 0x13ec0268417194e 0x275c3b9867f0bae 0x1ec43dc87bb13ba) (w 0x227c30889f102aa 0x234412387ed002a 0x44c10880530086 0x10d40cb80350326)) (q (w 0x165a021c2b30002 0x12e1318c7f054a 0xcc441f8151044d 0x137c60785d71386) (w 0x1dcc3d889dd1d3e 0x275c06287af12ee 0x86a029c6110f72 0x12e1318c7f0096)))))) (q (q (q (q (q (w 0x2a5427b81ed01f5 0x303c0258dc7096e 0x1dcc5d684e313a6 0x1ee44eb80c50c2a) (w 0x190c17c80530a66 0x18443d789770c7e 0xb8c242404b8086 0x153c137817d0456)) (q (w 0x664128823f0be2 0x22430482b51a82 0x146a029c0770a1e 0x2a8c25b8353055e) (w 0x27744f0805305ce 0x38bc281860d0f62 0x40258e9f0846 0x14e021863f0b4a))) (q (q (w 0x1ee299834b11b5 0x4025847500a6 0x2e441cb404b9322 0x31ac08580538676) (w 0x1bdc38187730cfe 0x1f243e687cf05de 0x94c1198097128e 0x2cc04980d31386)) (q (w 0x1dc6e3408b82aa 0x13ec25b806f0192 0x113435d877309ee 0x14cc08087c90f9a) (w 0x20402b81550116 0x1be025809d002e 0x1bc23a807b0271 0x12e000804b01c2)))) (q (q (q (w 0xeec0bd81f315cd 0x31ac01f8099044e 0x2d1a037c15102aa 0xbe42d2837701ee) (w 0x1ebc4bb86430c7e 0x4ec05685950c22 0x7ac045407b8096 0x12045c08100ae)) (q (w 0x4e427f80bb05a6 0x2dc0b6820a800b 0x12046cc270cf2 0x11d409d80ad0b2a) (w 0x4025807b0116 0x14a002c04b03d6 0xdf41f2810f012e 0x94c0a88c0f0216))) (q (q (w 0x23ec4f087ed10fa 0x31ac3dd867f0f5e 0x175c0aa87b90ee6 0x18443d889dd113e) (w 0x12ec1c9404b848e 0x346411a8ae680a7 0xe7c0978c2480f7 0xb8c57581bd02e2)) (q (w 0x232c03d858d0c76 0xe341be86f10a1e 0x27c40a88c0f096e 0x140c2eb804b0a66) (w 0x1ec44ee87af0fda 0x19fc4eb87b71256 0x1ee43b98c6b0f76 0x10c44f81550c22))))) (q (q (q (q (w 0x141238001002a 0x19346c480268087 0xf92013c5b70a1a 0x63c025c10b028e) (w 0x94c69080271196 0x278446a87ed10fa 0x31ac3d788fb0f62 0x55430887b90ee6)) (q (w 0x7044688247113e 0x235402188d10b2a 0x160008005002a 0x9e00284031379) (w 0x15c37b8aa705cd 0xb9457a89470f92 0x100c01382490126 0x40cb80051552))) (q (q (w 0xbe42d282e8804f 0x25dc73986430c7e 0x119423186110f5e 0x10e089819704d2) (w 0x222c27e8595041d 0x7641a0815c80f7 0x1ea045c19705ce 0x9c021819315ea)) (q (w 0x1ebc4bb8197006a 0x9e00080050c22 0xbb4517817b0099 0x1c6c38f86f70ee6) (w 0x9240aa82e51926 0x22c01380570166 0x9e0028001086a 0x3ec01ac4bd09ed)))) (q (q (q (w 0xcc42eb85ad044e 0x222a021c6150c7e 0x1bc12c81fb02e6 0x1eec33f87b113c2) (w 0x1f6c3dc8773181e 0x18443d7897715ea 0x13c01c860880df 0x3074205834b036e)) (q (w 0x1bc420847511b6 0x1f6c2d280431112 0x1dcc57a863f181e 0x1ebc3dc89dd12ee) (w 0x9c68a86110f62 0x21fa01cc001000a 0xe60028039176e 0x1a403683150091))) (q (q (w 0x8cc38181230cfe 0x325c3e487c70f9e 0xb943e28093029a 0x812024c2490602) (w 0xc542808b6b0006 0xd9427c8aad181e 0x1bdc59d87730cfe 0x1f3c23a88db022a)) (q (w 0x11402b87c90f9a 0x10d45de8c9715ea 0x92413a830104aa 0x20421a84590092) (w 0x1400080270072 0x55403f804c8007 0x1fb421a808b10a6 0x1dcc5488d2102e6)))))))) (q (q (q (q (q (q (q (w 0x1ec43dc893113c2 0x223c46a82e50032 0x1400182470692 0x2d1a000c42d0002) (w 0x2b42ca863b01ae 0xb6a001c1970276 0x160cb820701ea 0x50c22a8c7f01cd)) (q (w 0x65c0028b4706c2 0x22410340058006 0x11fc0a18451168e 0xe6177804c804f) (w 0x7f2024c50103e9 0x1242da404f9d5e 0x11c3cd804f0ad2 0x116c5a88cd51336))) (q (q (w 0x41c4813104f6 0x18fc1108a1b0f62 0x18443d789770c86 0x41c66a81f4808f) (w 0x1cb41ff85250a4e 0x116c5a8899b0736 0x13e1108a1b12ee 0x13c71e8bad1161)) (q (w 0x13e30887af0f62 0x1b61b082ab08a9 0x9c2ca863b168e 0x13c09d8079015a) (w 0x25dc321863f008e 0x41c486110f5e 0x38bc28781d4808f 0xfa4008404f8846)))) (q (q (q (w 0x11c402782390076 0x18fc17c85a50386 0x4745a384710c86 0x464c88001008e) (w 0xbac14d80bd0171 0x11741b280910146 0x349401c403b88b6 0x98c00282f915d6)) (q (w 0x15c6a881550126 0x2cc21a8197004e 0x19fc3e6877300ce 0x99c19b40478f9e) (w 0x1c940f78cd90a42 0x15bc1d283a30dca 0x10d45d680090ae2 0x5c05982b30712))) (q (q (w 0x19fc3e3878d089a 0xf440498cd70f9e 0x1f2404e869f04b2 0x16b42b7404f80c2) (w 0xedc02d406f8206 0x13c184830b00de 0x11c66b869f04b2 0x1f243e387230f1a)) (q (w 0x5c04e80e100c2 0x11e00882b30002 0x2d1c317830500d9 0x18fc17c85a506ee) (w 0x4ec05685950c86 0x11fc26d8238809f 0xf4402b84ff0176 0x7940ef40619aa2))))) (q (q (q (q (w 0x12dc54a862f092e 0xc240fa406d8276 0x15c6c88aeb08b6 0x1404036802715f6) (w 0x24c13182a109f2 0x335c391867f00c2 0x1f243e387cf143e 0xc0568595009e)) (q (w 0x403380470276 0x24a001c0110166 0x11e4e18a9b0152 0xb7c63f835d08a5) (w 0x15c405b81cf026e 0x143c27c8009136e 0x1e3409c82630a66 0x11c3e487c7089a))) (q (q (w 0x4400b809d01c2 0xc08e8b4708e2 0x16941bb40478002 0x13e321863f05f2) (w 0x11c404982530119 0x13c3e381c10a02 0x165427c822303ca 0x11c09d80ad06de)) (q (w 0xc08e8471168e 0x132001c0010022 0x94c04d8d211566 0xe4575401182aa) (w 0x98c00282f912ae 0x214c0aa801110fa 0x1fb421a8197004e 0x7a002c8b9048e)))) (q (q (q (w 0x175c25d84bd0256 0x14945ed84930936 0x163c12740118fda 0x1c940d483170836) (w 0x175c1d483a30e7e 0x96400888cb12be 0x1fb42818cd50bda 0x117422d872313ba)) (q (w 0xf3c2494011848e 0x13cc0a983f702ae 0xa7469084b709ee 0x21f43af825308fe) (w 0x22e422d87ed0712 0x5540298dbe803f 0x9c1d488530e7e 0x3354598806d04b2))) (q (q (w 0x1c8c3d787ed0712 0x643dc87730f62 0xa84465895f0a02 0x44468801f04c6) (w 0xe2421a88b9000a 0x1c8c4f082b30002 0x275c3d78a1b0f62 0x1eec33f87b90ee6)) (q (w 0x3292002c0030032 0x14000801186ba 0x91c002801516c6 0x7f2001c42d0006) (w 0x220c22d8cd50092 0x37841108af512f6 0x25dc50d86430c7e 0x18443d887af13c2)))))) (q (q (q (q (q (w 0x1600180010712 0x12dc4f881dd1081 0x143e28af50022 0x164c880010006) (w 0x4623f819704d1 0x2940498d7f122d 0x48c075850109f2 0x31c0088283088a)) (q (w 0x1f1c02b86f70e1a 0x11457a8bff0f92 0x9540598001086a 0xc12482e50602) (w 0x132002c42d000a 0x11fc429815505da 0x1fb421a819708a2 0x1ee43b988d502e6))) (q (q (w 0x1dc1238d211522 0x643d889e104de 0x461a4888f05ca 0x2a4400881730195) (w 0x235400c87b113c2 0x141238349111e 0x33a000c0010006 0x233443c8c0f0bae)) (q (w 0xe01281311136 0x6040d089cd05f9 0x33541b280031b2e 0x22d44ee8b1108b6) (w 0x23ec3d88b111a4a 0x1ee43b987af1436 0x1630787bb0cfe 0xe7a008c1530069)))) (q (q (q (w 0xc0c01683a9065e 0x34842f682fd013e 0x245c6cb82510342 0x33541b280110006) (w 0x9422d845d16a2 0x1ec44f089dd1622 0x1ee43b987af1436 0x22d400281310c1e)) (q (w 0x2eb400081691622 0x23c0008b110e8e 0x682001c0011622 0x17242868d97150e) (w 0x39410d40058542 0x21e45ed831d0936 0x237c128825304b2 0x1fa401288cd0a06))) (q (q (w 0xe240b480050a4a 0x2c4466a83650e46 0x89c0bd8006800b 0x96410e83a30976) (w 0x14463850111be 0xe24159843519aa 0x1fa4012845b13ba 0x1dcc3d880111622)) (q (w 0x401280030f72 0x22d430887af1436 0x23a001c0011622 0xc002c0011622) (w 0x458882ac8007 0xf423a8758800f 0x3504028819b0bee 0x172449483830332))))) (q (q (q (q (w 0xc0008b11000e 0x1c131814a800f 0x12a003c0010006 0x94c0c78c6b157e) (w 0x21e42af884f118e 0x23ec3d889e113ba 0x183c3dc87730f5e 0x183c3d889dd141e)) (q (w 0x458880071136 0xe4465f8454802b 0xd4c4f884fb096e 0x1ee43b989d70476) (w 0x2c44427855f0c1e 0x98c3da80070002 0x4588889b002a 0x7e1298cb8802b))) (q (q (w 0x1ec443c88c7119a 0x56c5cd40278c1e 0x18bc0f280130532 0x123411e8a9509aa) (w 0x9a009c4750276 0x2c4400a8013003a 0x1e00380030002 0x92c1ae837504ed)) (q (w 0x2c44012822d035e 0x4745a3849508e2 0x7143258b648027 0x1c23880130276) (w 0xe00280010006 0xa002c0fb09f5 0xb940524003885a 0x21dc58b809f191a)))) (q (q (q (w 0x22d4695845d1112 0x37843d78a1b0e46 0x1e30887b113c2 0x197c4d6828f165d) (w 0x10d455480070027 0x1e0008003004a 0xb3200ac00309c1 0x16fc6d7840b0522)) (q (w 0x5432f84c3135a 0x1e21680070002 0x5658d80eb0149 0x12a41728d2515d6) (w 0x1c34695888910ee 0x27846f087bb0cfe 0x7655486110f62 0x196c1c18c6708dd))) (q (q (w 0x72013ca8b0266 0x89200ec025086a 0xcbc137866d00d2 0x1c3412e88fb0ee6) (w 0x1ee4093824113c2 0xb9430887b10f5e 0x10a4013801c805b 0x1e0018001000e)) (q (w 0x7600380031619 0x21941b2819d1b2d 0x222c45a877508b6 0x1ebc4f08a1b0066) (w 0x9a01ac6110f62 0xc00e80350852 0x52003c001000e 0x39f417280bd1a4a))))))) (q (q (q (q (q (q (w 0x14044438875030a 0x1c3433f8a0f0bda 0x1ec43dd89dd13c2 0x401284350c1e) (w 0x560018aa9000e 0x6f4106851703e9 0xb8c22d845d0022 0x197c02f8a591106)) (q (w 0x9412b82591116 0x286c3db892b0e46 0x19fc3dc87730f5e 0x1ec44ee85d70f76) (w 0x1ec42f688890c1e 0x2fd453588870c1e 0x183c3d889e11bc2 0xcc445401194d6))) (q (q (w 0xc00380150022 0x110c5fa401d8002 0xcc30787b1003a 0x1c00180010022) (w 0x9144d94007802a 0x153c4fb85f701b6 0x197c59785bf0026 0x1dd405b808f0023)) (q (w 0x1c001824913c2 0x6e404740158002 0x27843ba80b7002a 0x400380030492) (w 0x76003808e802b 0x4c0dc8db9016d 0x2ba402b868d05ce 0x5c17c80f315d6)))) (q (q (q (w 0x197c01989ad14b2 0xc12482e5003a 0x5438c8001000e 0x384019808e802b) (w 0x560008007002a 0x76c1bd809119dd 0x10a40d64027849a 0xad43468117004e)) (q (w 0x197c52c80f315d2 0x24c280824904aa 0x92407c80b7011e 0x5427c80010006) (w 0x3a47664027800e 0x175c1ea837c806b 0x6c2d5839f0d9a 0x248c07e895f006a))) (q (q (w 0x1d4c3b7870f0f1e 0x17b434f869d056a 0x27403380f315d2 0xcc02f8a59002e) (w 0x1404013801d0cbe 0x92412a801509f2 0x9400180070166 0x95c18c40018002)) (q (w 0x1e17d802c8007 0x5146d7841d0949 0x226a00acd870026 0x233428188df1aea) (w 0x30d4113401d9152 0x190412983f5155a 0x23543f48e8f10f2 0xa601485b4804f))))) (q (q (q (q (w 0x99c1a186ed029d 0x20c0078d850006 0x278433f884f11ea 0x1eec12c802312fe) (w 0x184446f88790f62 0x36428181a70462 0x8e3f488cd1152 0x147c0af8085001d)) (q (w 0x140c0bc8cd50512 0x277446688650b22 0x130464c400f93c2 0xe62eb8226805b) (w 0xe6c4f080031a41 0x17b44d58520807b 0x22a2023c9dd12fe 0x8c00e40498002))) (q (q (w 0x8e202884e803b 0x12e000858d0039 0x1362c881a3044d 0x7445a8c9b119a) (w 0x1ec44f0800d12fe 0xf3430887af11aa 0x12c31c82e3168e 0x3602480ad0002)) (q (w 0x6545a3804b0c69 0x22d200ec0ad001a 0x190c042830b039a 0x26446218b190f5e) (w 0xacc00684b70c22 0x36024801d11aa 0x8dc53b82d50045 0x69c3f488cd0a06)))) (q (q (q (w 0x1ec44f0897f13ba 0x22a430887b913ae 0x42c6801d81b2 0x1012011c0c1001a) (w 0x9c08a884f187e 0x3c2c781a712f6 0x27844bf87e9119a 0x275c3d789770f62)) (q (w 0x18443dd867f0f72 0x22a400e8023096e 0x19400688d50002 0x1ebc4bb8e98801b) (w 0x3630688d5001a 0x23a007c0d30c81 0x2d1c56a400d801a 0x222c13281a5032a))) (q (q (w 0x25dc05683eb15ea 0x22a4006860f0f5e 0x252006c8d50002 0x2c8c096829706ae) (w 0x7602c84b900ce 0xe2006c00d011d 0x24440d40239592 0x3134220402781c6)) (q (w 0x9e5d68027022a 0x3774017838b054d 0xbac42d8ea9075a 0x175c0d4845b06ca) (w 0x21bc28187df0a4a 0x25ec1fa85ad0b4a 0x25dc50d87730c7e 0x1ec43d787b913ba)))))) (q (q (q (q (q (w 0x445088f3001a 0x2eb4440402f8c1a 0x26440b2800115ea 0x229c479886f005e) (w 0x12ac27d402f8002 0x1340508a7702aa 0x11742f68bd100e2 0x270c4bd827b0b5a)) (q (w 0x2774281863f0c2a 0x26943d78a1b12ee 0x1dcc61c87b112fe 0x1ebc4bb8e9f0f72) (w 0x96c59040398c1a 0x1dcc4eb87b113c2 0x21c1ce404b8f72 0x20fc0ac886d1602))) (q (q (w 0xe541cf86b30096 0x18544bd87d90b5a 0x3428189c30c7e 0x25dc01c816508b2) (w 0x1ebc4bb8e9f0f5e 0xbac05c40398c1a 0x116c04883650536 0xfd4011404d88ba)) (q (w 0x277431f897b0047 0x1dcc61c87af12ee 0x1ec44bf89a50f72 0x25ec4cd8028809f) (w 0x22cc4bb863f0c2a 0x13e3d78525009e 0x9c089819f1a81 0x594000863f0b4a)))) (q (q (q (w 0x25dc4eb8af5009e 0xbc01c87af0f72 0x2d8445240278c1a 0x208c3d7402f914e) (w 0x1f9401140398c1a 0x277454d863f12f6 0x30e43d789770f62 0x282011c7b90ee6)) (q (w 0x12ac03884fb02aa 0x29b45e8897b0bda 0x9d44598edf12be 0x1dcc50d87b112fe) (w 0x8c46285190f72 0x4535802f0072 0x13e3d78977004e 0x3c405380750749))) (q (q (w 0x1b1c359804b19aa 0x28241ca839b073e 0x1eec3d8827512f6 0x1ee43b98c3915ea) (w 0x8c46285190fce 0x9c000802f0072 0x13c22c87af12ee 0x357401d40238c1a)) (q (w 0x10a013c86f1142 0x1dcc3d889dd07ae 0xbe3d789770f72 0xd9c4488c0f0085) (w 0x9c0178155108a 0x2294440886f04c6 0x277400680010fbe 0x1ee43b98a1b0f62))))) (q (q (q (q (w 0x2bd432182f90b4a 0x1acc54d85031386 0x185431f85ad072a 0x9e3d7897712f6) (w 0x25fc25c86e71755 0x12fc3dc87730f62 0xcc42d6873d004e 0x25dc31f87b10e46)) (q (w 0xfac45340278f5e 0x18340118001004e 0x10ec03584968047 0x9ac6ee40278e46) (w 0x17b412c815f087a 0x335464d85d7005f 0x445688d10a06 0x8c3d8897f13ba))) (q (q (w 0x140c66a802e8047 0xbe4ee85d712fe 0x1112011c0230c19 0x91c069809304a6) (w 0x9641a1851c8073 0x13c44ee85ed008e 0xa5c03489828077 0x1acc05b80bd0146)) (q (w 0xe541758263009a 0x16942d6824905f2 0x2bd4321861506ca 0x2ee422e845b0c7e) (w 0xf4401d87530f8e 0x16400680670072 0xee29282470002 0x3740af81d71b09)))) (q (q (q (w 0x33540238c9b04b2 0x1644bf89e10bda 0x2bd45d682488087 0x59401c80430f8e) (w 0x400b82470076 0xe601180e1013a 0x240c2b7816704fd 0x1f1c3a4878d17a2)) (q (w 0x2a6c62b80710f92 0x2cc0338961139e 0x24c408800e8077 0xd5c202400f848e) (w 0x1aec37b804706f2 0x2a6c3e487c70e92 0x202021c0b30106 0x11bc23c83650dea))) (q (q (w 0x2da023c0af183a 0x9442268063136e 0x62c54d89610f92 0x3c0218057008e) (w 0x5c02c803b02ca 0x13e4070809d0002 0x8c12380390012 0x125c06f806a801f)) (q (w 0x1c8c3b9843b0d8a 0x1f1c3e68749082a 0x24c3218a390f92 0x12e412380b301a6) (w 0x18542d6801c8073 0x6d200ec97b0c7e 0x1d2466b87230dce 0xdc00e87c90f8e))))))))) (q (q (q (q (q (q (w 0x354033812d08b6 0x2cc2928b2300ae 0xe413a84b9048e 0x16a00ec00100b2) (w 0x13cc0ab816703a6 0x2f440bb890301be 0x1cc3a4878d0ee6 0x1f243e387cd0366)) (q (w 0x2a6c4b0893b0042 0x27405984f90012 0x38400b801d0972 0x1640078247013a) (w 0x9a004c0230002 0x272c4c9800f92fe 0x7625c814112f6 0x83a010c77301bd))) (q (q (w 0x34011c5950b6e 0xc2f640278012 0xc24504839b0a02 0x4c44bd86431d1a) (w 0x18443d789770f62 0x14041184039804e 0xe443e80271196 0xe60d28040804f)) (q (w 0x1040c681a50405 0x5fc18d81e500aa 0x98c5a382db05be 0x5fc06b403b827e) (w 0x33401d8041832a 0x14fc022403b8b2a 0x3954001839a8087 0x18443d789771412)))) (q (q (q (w 0xc2c3ed8023110e 0xec4de83010612 0xe0068009004e 0x1f41fc8bd1083d) (w 0x348461a82e504de 0x27744bf89e10692 0x10c30688cb0f62 0xc3f688ad111e)) (q (w 0x9c01d85690002 0x47a001c00d0012 0x8e2ca80cd030e 0xb740f280390c75) (w 0x14446fd4027968e 0x5fc01180271392 0x240068595019a 0x3400485950082))) (q (q (w 0x2da46ab81208047 0x84c3408c35155a 0x73c37b870d0cfe 0xac3e487c70f9e) (w 0x8c12482e50c86 0x15a4069809304a6 0x91c00680090b2a 0x8e001800100b2)) (q (w 0x9e01d80430491 0xc04013816f09f1 0xec1248255048e 0x2400680030046) (w 0x25dc1f5830e8007 0x2b9a011c6110f5e 0xd6420f822707f6 0x1744cb834305de))))) (q (q (q (q (w 0x94c3d8808500fa 0x21f400c8bcf0972 0x15a401187ed115a 0x2ec64084928033) (w 0x1f1c1e8872309fe 0x16404989c30972 0x16540008019048e 0x66001800d0012)) (q (w 0xa344bb801d07e1 0x6c200ec4b90f5e 0x228419a80b11abe 0xfcc4cd89e700aa) (w 0x3624014885b1d52 0x1b6c2b485250a7e 0x1dcc3d789770f6e 0x98c17c86110f72))) (q (q (w 0x50401e837c8047 0x1ec401188a51412 0x25ec31f86150c86 0x15a400e88810fbe) (w 0x18443d7897715ea 0x237a00ec4bb097a 0x272c280849707ce 0x13dc04c802902a6)) (q (w 0x25ec57a801d1626 0x1dcc3d887230ad2 0x25dc31f86150f72 0x242ca86110f5e) (w 0x400c8003001a 0x33541d5800e803b 0x27842048a91001f 0x1ee43b980df0fda)))) (q (q (q (w 0x12e421c8bcf00fa 0x18443d8897f115a 0x760018001003a 0x3ec280817b129d) (w 0x2c4c27b8c0f07e2 0x248c3b7897b0c2a 0x1d143a5897f12ee 0x3a011c4b90dce)) (q (w 0x142a007c97f18ba 0xc41e9874502d6 0x13cc01f83350956 0x1c643b78b1309ee) (w 0x25ec30a8643001e 0x3a013c2b30972 0x9c3e387cd0042 0x8625c82b304c6))) (q (q (w 0x14fc3e382090bd9 0x9240228af504aa 0x2cc2b480230042 0x6400e8059048e) (w 0x400680090006 0x2fc0f181c88007 0x10ec22d845d1c86 0x3606f80098972)) (q (w 0x1a0200cc65f01dd 0x6a00ec17b05de 0x1e3c3a28035005a 0x2cc34f8b310e1e) (w 0x9e4437401b84aa 0x344384021914e 0x17b450d877304a6 0x1ebc3dc897f0e46)))))) (q (q (q (q (q (w 0x94006c6110f62 0x372a011c0030a4a 0x2e6c0a48e950a9e 0x13fc1178d87165e) (w 0x400180210046 0x4c117800c8047 0x9400080210046 0x22a2006c5250006)) (q (w 0x94c00388810032 0x43ef88a710de 0x21da003c003004a 0x18443d88253005e) (w 0x34840058bce8027 0x27844bf850507a6 0x18443d885ed0017 0x1ec44bf802d0026))) (q (q (w 0x9400680070c22 0xbc3d840078006 0x94c43b861109e2 0x18443d88a6b0bda) (w 0x1e00080070042 0x1ec2006c0331151 0x2e2ff86110016 0x1ec40058e930bd9)) (q (w 0xcc012800d0c22 0x1e0018001000e 0x35dc45389af1101 0x22a432f80330b7e) (w 0x430887af0006 0x30a445a400b800e 0x9d401280df0012 0x1ebc50d87230a4a)))) (q (q (q (w 0x1ec44bf87b90ee6 0xbc65840098c22 0x184c3d889e10882 0x184c3d8897f005a) (w 0x16fc0dc8d77002a 0x2432f803300be 0x2c0018007004a 0x17c05585368013)) (q (w 0x1c00180490066 0x45e686110f5e 0x269400740078012 0xd0c548897f0972) (w 0x12e406f8c430872 0xb43dc877313c2 0x9430887b112fe 0x3152003c0070006))) (q (q (w 0x144a004c08505e2 0x25fc37380810a1e 0x87c094400b804a 0x94c12f840b04fa) (w 0xb940f8400d8126 0x17dc124801103c2 0x24c129800d0032 0x400b8b2f00b2)) (q (w 0x3842df865f0312 0xcc04e8d8705f2 0x852006c003000e 0x104c00681b9094a) (w 0x2c380876f09e6 0xcc6c385bf0312 0x16425c808f0cbe 0xc01280070002))))) (q (q (q (w 0x36003808e8017 0x3e27c801f0125 0x17c05582191971 0x27400584f9001e) (w 0x1c001800d0066 0x740ab8004801f 0x1e444cc835902ee 0x1a7430080091dce)) (q (w 0x2cc0498253031e 0x13e425c893b0a02 0x6c1108406800b 0x924050825505ca) (w 0x2c8c4af803708ba 0x9d402f80670156 0x13e428084b90166 0xcc04e80170016))) (q (w 0x1dbc06f8753001a 0x1640018025001e 0x1dbc00280070002 0x5c04e800f0e02) (w 0x94005800d0066 0x1c00080590006 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h26 h28 h32 h41 h44 h47 h48 h50 h52 h56 h58 h59 h61 h64 h90 h97 h114 h122 h123 h125 h126
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u81 := (R u97 (R u65 Z33 65) 97)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u33 := (R u97 Z1640 97)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2108816 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3967,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u70 Z1093 70),(R u71 Z1993 71),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z434,Z4079,Z434,Z434⟩,(R (R Z1346 u28 28) u59 59),Z2265,Z3341⟩,⟨(R u6 Z638 6),(R u32 Z1538 32),(R u57 (R u50 Z2490 50) 57),Z3574⟩,⟨Z898,(R u97 Z1784 97),Z2742,Z3783⟩⟩,⟨⟨⟨Z164,Z3995,Z164,Z164⟩,(R u7 Z1130 7),(R Z2059 u112 112),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z493,Z4113,Z493,Z493⟩,(R Z1374 u123 123),Z2306,Z3390⟩,⟨Z682,Z1576,(R (R u50 Z2566 50) u58 58),Z3619⟩,⟨(R (R Z945 u67 67) u81 81),Z1837,(R u126 Z2794 126),Z3833⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z4018,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,Z1190,Z2145,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z529,Z4137,Z529,Z529⟩,(R Z1453 u61 61),Z2336,Z3441⟩,⟨(R u71 Z730 71),(R u97 (R u65 Z1673 65) 97),(R Z2641 u123 123),Z3692⟩,⟨Z996,Z1886,Z2838,Z3875⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4042,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 Z1234 57),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3295⟩,⟨Z578,(R Z1480 u125 125),Z2424,Z3517⟩,⟨(R u1 Z804 1),Z1730,(R Z2695 u114 114),Z3737⟩,⟨Z1032,(R u70 Z1940 70),Z2858,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3977,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1100 70),(R u71 Z2000 71),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z460,Z4085,Z460,Z460⟩,Z1351,(R Z2272 u112 112),Z3359⟩,⟨(R u6 Z650 6),(R u32 Z1543 32),(R u57 Z2503 57),Z3579⟩,⟨Z905,Z1799,(R Z2751 u125 125),Z3789⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4003,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u71 Z1146 71),(R u121 Z2093 121),(R Z3103 u123 123)⟩,⟨⟨Z500,(R Z4119 u56 56),Z500,Z500⟩,Z1421,Z2317,Z3413⟩,⟨(R u7 Z694 7),(R Z1582 u96 96),Z2613,Z3642⟩,⟨Z952,Z1847,Z2818,Z3840⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4023,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1210 u96 96),Z2156,(R (R (R Z3237 u47 47) u59 59) u61 61)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4155,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1457,Z2360,Z3462⟩,⟨(R u32 Z745 32),(R u97 (R u65 Z1681 65) 97),(R Z2646 u123 123),Z3710⟩,⟨Z1001,(R u97 Z1895 97),Z2843,Z3883⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4047,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u26 Z1275 26),(R Z2217 u123 123),Z3318⟩,⟨Z596,(R u32 Z1484 32),(R Z2430 u112 112),Z3524⟩,⟨(R u1 Z811 1),Z1752,Z2700,Z3746⟩,⟨(R (R Z1051 u69 69) u81 81),(R u70 Z1947 70),Z2890,(R Z3931 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3982,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1110,Z2005,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z474,Z4102,Z474,Z474⟩,Z1359,Z2285,Z3376⟩,⟨(R u70 Z667 70),Z1547,(R u121 (R u97 Z2531 97) 121),Z3596⟩,⟨Z919,Z1812,(R u50 Z2760 50),Z3806⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z4007 u56 56),(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1153 71),(R u121 (R u97 Z2104 97) 121),(R u126 Z3204 126)⟩,⟨⟨Z519,Z4126,Z519,Z519⟩,(R (R Z1427 u90 90) u96 96),(R Z2326 u125 125),Z3425⟩,⟨(R Z709 u47 47),(R u32 Z1589 32),(R (R Z2618 u52 52) u59 59),Z3652⟩,⟨(R (R Z973 u28 28) u52 52),Z1851,Z2823,Z3859⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4029,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1216,(R Z2166 u122 122),Z3257⟩,⟨⟨Z562,Z4161,Z562,Z562⟩,Z1465,(R u126 Z2365 126),Z3501⟩,⟨(R u48 Z752 48),(R u97 Z1687 97),Z2681,Z3716⟩,⟨Z1005,(R u6 Z1912 6),Z2847,Z3895⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4067,(R u1 Z382 1),(R u1 Z382 1)⟩,(R (R (R u26 Z1293 26) u28 28) u58 58),Z2251,Z3323⟩,⟨(R Z604 u5 5),(R u32 (R u26 Z1493 26) 32),(R u48 Z2450 48),Z3550⟩,⟨(R u50 Z849 50),(R Z1769 u33 33),(R Z2722 u61 61),Z3760⟩,⟨(R u6 Z1069 6),Z1952,Z2903,Z3943⟩⟩⟩,⟨⟨⟨⟨Z141,Z3991,Z141,Z141⟩,(R u7 Z1120 7),(R u48 Z2022 48),Z3095⟩,⟨⟨Z481,Z4108,Z481,Z481⟩,(R Z1370 u123 123),(R (R Z2300 u47 47) u61 61),Z3384⟩,⟨(R u70 Z674 70),Z1571,(R u50 Z2560 50),Z3615⟩,⟨Z929,(R (R Z1825 u44 44) u52 52),Z2783,Z3823⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4013,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1163,(R (R (R Z2138 u41 41) u44 44) u58 58),(R u126 (R Z3208 u125 125) 126)⟩,⟨⟨(R Z525 u67 67),Z4131,(R Z525 u67 67),(R Z525 u67 67)⟩,Z1449,(R u48 Z2330 48),Z3433⟩,⟨(R u71 Z723 71),(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2627,Z3665⟩,⟨Z981,(R (R Z1874 u5 5) u33 33),Z2834,Z3863⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4036,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u57 (R u26 Z1226 26) 57),Z2170,(R Z3261 u125 125)⟩,⟨Z574,(R Z1476 u125 125),Z2419,Z3510⟩,⟨(R (R Z790 u96 96) u112 112),(R u50 Z1710 50),Z2691,Z3722⟩,⟨Z1022,(R u6 Z1921 6),Z2854,Z3909⟩⟩,⟨⟨⟨(R u26 Z424 26),(R Z4073 u56 56),(R u26 Z424 26),(R u26 Z424 26)⟩,Z1336,Z2258,Z3333⟩,⟨(R (R Z627 u69 69) u73 73),Z1534,(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3568⟩,⟨(R u50 (R u26 Z860 26) 50),Z1777,Z2730,Z3776⟩,⟨(R u6 Z1077 6),(R u7 Z1968 7),Z2909,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3969,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u70 Z1095 70),(R u71 Z1994 71),(R u121 Z2942 121)⟩,⟨⟨(R u26 Z437 26),Z4080,(R u26 Z437 26),(R u26 Z437 26)⟩,(R (R Z1347 u28 28) u59 59),Z2269,Z3351⟩,⟨(R u6 Z642 6),(R u32 Z1539 32),(R u57 (R u50 Z2493 50) 57),Z3575⟩,⟨Z900,(R u97 Z1786 97),(R Z2747 u125 125),Z3784⟩⟩,⟨⟨⟨Z187,Z3996,Z187,Z187⟩,(R u71 Z1139 71),(R Z2061 u112 112),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z495,Z4114,Z495,Z495⟩,Z1409,Z2307,Z3408⟩,⟨Z686,Z1578,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3620⟩,⟨(R (R Z947 u67 67) u81 81),Z1839,(R Z2802 u114 114),Z3835⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4020,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1193,Z2150,(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z4139,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R Z1454 u61 61),(R u48 Z2340 48),Z3443⟩,⟨(R u71 Z732 71),(R u97 (R u65 Z1675 65) 97),(R Z2642 u123 123),Z3696⟩,⟨Z998,(R u97 Z1889 97),Z2839,Z3880⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4043,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u121 Z1255 121),Z2201,(R u126 Z3301 126)⟩,⟨Z579,Z1481,Z2425,Z3519⟩,⟨(R u1 Z806 1),(R (R Z1745 u66 66) u114 114),(R Z2696 u114 114),Z3739⟩,⟨Z1034,(R u70 Z1941 70),Z2886,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3979,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1102 70),(R u71 Z2002 71),Z3052⟩,⟨⟨(R (R (R Z468 u66 66) u73 73) u90 90),(R Z4086 u56 56),(R (R (R Z468 u66 66) u73 73) u90 90),(R (R (R Z468 u66 66) u73 73) u90 90)⟩,Z1353,(R Z2274 u112 112),Z3372⟩,⟨(R u6 Z651 6),(R u32 Z1544 32),(R u57 Z2506 57),Z3589⟩,⟨Z907,Z1800,(R Z2752 u125 125),Z3801⟩⟩,⟨⟨⟨(R u6 Z258 6),Z4004,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u71 Z1148 71),(R u121 Z2096 121),(R u126 Z3198 126)⟩,⟨⟨Z506,Z4120,Z506,Z506⟩,(R (R Z1422 u90 90) u96 96),Z2320,Z3415⟩,⟨(R u7 Z697 7),(R Z1583 u96 96),(R (R Z2615 u52 52) u59 59),Z3644⟩,⟨Z954,Z1848,Z2819,Z3841⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4026,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1213 u96 96),Z2158,Z3245⟩,⟨⟨Z556,Z4157,Z556,Z556⟩,Z1459,(R u126 Z2361 126),Z3477⟩,⟨(R u48 Z746 48),(R u97 (R u65 Z1682 65) 97),Z2678,Z3712⟩,⟨Z1002,(R Z1902 u69 69),Z2844,Z3884⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4063,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u26 Z1277 26),(R Z2219 u123 123),Z3319⟩,⟨Z599,(R u26 Z1486 26),(R Z2431 u112 112),Z3545⟩,⟨Z814,Z1754,Z2703,Z3756⟩,⟨(R (R Z1053 u69 69) u81 81),(R u70 Z1949 70),Z2896,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3986,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1113 7),Z2011,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z477,Z4103,Z477,Z477⟩,Z1360,(R (R (R Z2297 u41 41) u47 47) u61 61),Z3378⟩,⟨(R u70 Z668 70),Z1549,(R u50 Z2547 50),Z3611⟩,⟨Z921,(R (R Z1820 u44 44) u52 52),(R (R Z2777 u56 56) u62 62),Z3810⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4008 u56 56),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1155 71),(R u121 (R u97 Z2107 97) 121),(R u126 (R (R Z3205 u122 122) u125 125) 126)⟩,⟨⟨(R (R Z521 u67 67) u73 73),Z4127,(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,Z1428,(R Z2327 u125 125),Z3427⟩,⟨(R u71 Z714 71),(R u32 Z1590 32),(R (R Z2619 u52 52) u59 59),Z3654⟩,⟨(R (R Z975 u28 28) u52 52),Z1852,Z2824,Z3860⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4031,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 (R u26 Z1220 26) 57),(R Z2167 u122 122),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z563,(R Z4162 u56 56),Z563,Z563⟩,Z1466,(R u126 Z2372 126),Z3505⟩,⟨(R u48 (R u32 Z755 32) 48),Z1693,Z2682,Z3718⟩,⟨Z1008,(R u6 Z1915 6),Z2849,Z3900⟩⟩,⟨⟨⟨(R u1 Z385 1),Z4068,(R u1 Z385 1),(R u1 Z385 1)⟩,(R (R (R u26 Z1295 26) u28 28) u58 58),Z2252,Z3327⟩,⟨Z609,(R u126 Z1516 126),(R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64),Z3563⟩,⟨(R u50 (R u26 Z854 26) 50),(R u97 Z1773 97),(R Z2726 u61 61),Z3762⟩,⟨(R u6 Z1073 6),Z1958,Z2906,Z3945⟩⟩⟩,⟨⟨⟨⟨Z161,Z3992,Z161,Z161⟩,(R u7 Z1122 7),(R Z2034 u56 56),Z3096⟩,⟨⟨Z484,(R Z4109 u56 56),Z484,Z484⟩,(R Z1371 u123 123),(R (R (R Z2302 u41 41) u47 47) u61 61),Z3385⟩,⟨(R u70 Z676 70),Z1572,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3616⟩,⟨Z931,Z1830,(R u126 Z2787 126),Z3824⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4014,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u32 Z1168 32),(R (R (R Z2140 u41 41) u44 44) u58 58),(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩,⟨⟨(R (R Z526 u67 67) u73 73),Z4134,(R (R Z526 u67 67) u73 73),(R (R Z526 u67 67) u73 73)⟩,(R Z1450 u61 61),(R u48 Z2331 48),Z3434⟩,⟨(R u71 Z726 71),(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2630,Z3666⟩,⟨Z986,(R (R Z1875 u5 5) u33 33),Z2835,Z3864⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4037,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u57 Z1229 57),(R (R (R (R Z2191 u41 41) u44 44) u47 47) u59 59),(R (R Z3263 u123 123) u125 125)⟩,⟨Z575,(R Z1477 u125 125),Z2420,Z3512⟩,⟨(R u1 Z795 1),(R Z1715 u33 33),Z2692,Z3724⟩,⟨(R Z1025 u5 5),(R u6 Z1923 6),Z2855,Z3911⟩⟩,⟨⟨⟨Z425,Z4074,Z425,Z425⟩,Z1339,Z2259,Z3335⟩,⟨(R (R Z628 u69 69) u73 73),(R u32 Z1535 32),(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3569⟩,⟨(R u50 (R u26 Z863 26) 50),Z1778,Z2736,Z3778⟩,⟨(R u70 Z1086 70),(R u7 Z1971 7),Z2910,Z3957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3971 u56 56),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1097 70),(R u71 Z1997 71),(R u121 Z2943 121)⟩,⟨⟨(R u26 Z440 26),Z4081,(R u26 Z440 26),(R u26 Z440 26)⟩,Z1349,(R Z2270 u112 112),Z3352⟩,⟨(R u6 Z644 6),(R u32 Z1540 32),(R u57 (R u50 Z2497 50) 57),Z3577⟩,⟨Z902,Z1789,(R Z2748 u125 125),Z3786⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3997,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u71 Z1142 71),(R Z2062 u112 112),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z496,Z4117,Z496,Z496⟩,Z1410,Z2309,Z3410⟩,⟨(R u7 Z688 7),Z1579,Z2594,Z3632⟩,⟨(R (R Z950 u67 67) u81 81),Z1843,Z2806,Z3837⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4021,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1196,Z2152,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z4153,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1455,(R u48 Z2342 48),Z3445⟩,⟨Z735,(R u97 (R u65 Z1676 65) 97),(R Z2644 u123 123),Z3707⟩,⟨Z999,(R u97 Z1890 97),Z2840,Z3881⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4044 u56 56),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R (R Z1263 u73 73) u81 81) u90 90),Z2203,(R (R Z3315 u96 96) u112 112)⟩,⟨Z580,(R u32 (R u26 Z1482 26) 32),Z2427,Z3521⟩,⟨(R u1 Z808 1),Z1746,(R Z2697 u114 114),Z3741⟩,⟨Z1039,(R u70 Z1944 70),Z2888,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3980,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1103 70),(R u71 Z2003 71),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R (R Z472 u66 66) u73 73) u90 90),Z4087,(R (R (R Z472 u66 66) u73 73) u90 90),(R (R (R Z472 u66 66) u73 73) u90 90)⟩,Z1354,(R Z2275 u112 112),Z3373⟩,⟨(R u6 Z653 6),Z1545,(R u121 Z2525 121),Z3591⟩,⟨Z913,Z1803,Z2753,Z3803⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4005,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1150 71),(R u121 (R u97 Z2098 97) 121),(R u126 Z3199 126)⟩,⟨⟨Z507,Z4122,Z507,Z507⟩,(R (R Z1423 u90 90) u96 96),(R Z2323 u125 125),Z3417⟩,⟨(R u7 Z700 7),(R Z1584 u96 96),(R (R Z2616 u52 52) u59 59),Z3645⟩,⟨Z957,Z1849,Z2820,Z3854⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4027,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1214 u96 96),Z2161,Z3246⟩,⟨⟨Z557,(R Z4158 u56 56),Z557,Z557⟩,Z1460,Z2362,Z3479⟩,⟨(R u48 (R u32 Z749 32) 48),(R u97 (R u65 Z1684 65) 97),Z2679,Z3713⟩,⟨Z1003,Z1905,Z2845,Z3885⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4065,(R u1 Z376 1),(R u1 Z376 1)⟩,(R (R (R u26 Z1291 26) u28 28) u58 58),(R Z2220 u123 123),Z3320⟩,⟨(R Z601 u5 5),(R u26 Z1487 26),(R Z2432 u112 112),Z3547⟩,⟨Z845,Z1763,Z2710,Z3758⟩,⟨Z1057,(R u70 Z1950 70),Z2897,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3987,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1116 7),(R u48 Z2013 48),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z478,Z4104,Z478,Z478⟩,Z1362,(R (R Z2298 u41 41) u47 47),Z3380⟩,⟨(R u70 Z670 70),Z1550,(R u50 Z2548 50),Z3613⟩,⟨Z923,(R (R Z1823 u44 44) u52 52),(R u126 Z2781 126),Z3816⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4009,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1156 71),Z2117,(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩,⟨⟨(R (R Z522 u67 67) u73 73),(R Z4128 u56 56),(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,Z1431,(R Z2328 u125 125),Z3430⟩,⟨(R u71 Z720 71),(R u32 Z1595 32),Z2621,Z3656⟩,⟨(R (R Z976 u28 28) u52 52),Z1860,(R Z2829 u56 56),Z3861⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z4033,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,(R u57 (R u26 Z1223 26) 57),(R Z2168 u122 122),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z568,(R Z4164 u56 56),Z568,Z568⟩,Z1468,(R u126 Z2374 126),Z3508⟩,⟨(R u48 (R u32 Z758 32) 48),(R u50 Z1705 50),Z2683,Z3719⟩,⟨Z1013,(R u6 Z1918 6),Z2850,Z3903⟩⟩,⟨⟨⟨(R Z391 u41 41),Z4071,(R Z391 u41 41),(R Z391 u41 41)⟩,Z1322,Z2253,Z3328⟩,⟨Z616,(R u126 Z1517 126),(R u48 (R (R Z2457 u44 44) u47 47) 48),Z3564⟩,⟨(R u26 Z856 26),(R u97 Z1774 97),Z2727,Z3763⟩,⟨(R u6 Z1074 6),(R u7 Z1962 7),Z2907,Z3949⟩⟩⟩,⟨⟨⟨⟨Z162,Z3993,Z162,Z162⟩,(R u7 Z1127 7),Z2043,Z3097⟩,⟨⟨Z487,Z4110,Z487,Z487⟩,(R Z1372 u123 123),Z2303,Z3386⟩,⟨(R u70 Z677 70),Z1573,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3617⟩,⟨Z933,Z1833,(R u126 Z2788 126),Z3825⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4015,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u32 Z1174 32),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3211⟩,⟨⟨Z527,Z4135,Z527,Z527⟩,(R Z1451 u61 61),(R u48 Z2333 48),Z3437⟩,⟨(R u71 Z727 71),(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2636,Z3689⟩,⟨Z987,(R u97 Z1883 97),Z2836,Z3866⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4038,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u57 Z1231 57),(R (R (R (R Z2193 u41 41) u44 44) u47 47) u59 59),(R u126 Z3291 126)⟩,⟨Z576,(R Z1478 u125 125),Z2421,Z3514⟩,⟨(R u1 Z798 1),(R u97 Z1721 97),Z2693,Z3733⟩,⟨(R Z1027 u5 5),(R u6 Z1924 6),Z2856,Z3915⟩⟩,⟨⟨⟨(R u26 Z431 26),Z4076,(R u26 Z431 26),(R u26 Z431 26)⟩,(R (R Z1344 u28 28) u59 59),Z2263,Z3337⟩,⟨Z633,(R u32 Z1536 32),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3570⟩,⟨(R (R (R (R Z895 u66 66) u81 81) u90 90) u114 114),Z1780,Z2738,Z3780⟩,⟨(R u70 Z1089 70),(R u7 Z1974 7),Z2911,Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3973,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u70 Z1099 70),(R u71 Z1999 71),(R u121 Z2944 121)⟩,⟨⟨Z443,Z4084,Z443,Z443⟩,Z1350,(R Z2271 u112 112),Z3353⟩,⟨(R u6 Z648 6),(R u32 Z1541 32),(R u57 Z2499 57),Z3578⟩,⟨Z903,(R Z1797 u67 67),(R Z2750 u125 125),Z3787⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3998,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u71 Z1144 71),(R Z2063 u112 112),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z499,Z4118,Z499,Z499⟩,Z1411,Z2311,Z3412⟩,⟨(R u7 Z691 7),(R Z1581 u96 96),Z2606,Z3641⟩,⟨Z951,Z1846,Z2817,Z3839⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4022,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1202,Z2154,(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨⟨(R (R Z552 u28 28) u44 44),(R Z4154 u56 56),(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1456,(R Z2354 u62 62),Z3446⟩,⟨Z739,(R u97 (R u65 Z1679 65) 97),(R Z2645 u123 123),Z3708⟩,⟨Z1000,Z1892,Z2841,Z3882⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4045,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u26 Z1274 26),Z2214,Z3317⟩,⟨Z590,(R u32 Z1483 32),(R Z2429 u112 112),Z3522⟩,⟨(R u1 Z809 1),Z1751,(R Z2699 u114 114),Z3742⟩,⟨Z1045,(R u70 Z1946 70),Z2889,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3981,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1105,(R u71 Z2004 71),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z473 u66 66) u90 90),Z4089,(R (R Z473 u66 66) u90 90),(R (R Z473 u66 66) u90 90)⟩,Z1356,Z2276,Z3375⟩,⟨(R u70 Z664 70),Z1546,(R u121 (R u97 Z2528 97) 121),Z3593⟩,⟨Z916,Z1806,(R u50 Z2759 50),Z3805⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4006,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1152 71),(R u121 Z2102 121),(R u126 Z3200 126)⟩,⟨⟨Z510,Z4123,Z510,Z510⟩,(R (R Z1424 u90 90) u96 96),(R Z2325 u125 125),Z3424⟩,⟨(R u7 Z703 7),(R Z1585 u96 96),(R Z2617 u52 52),Z3651⟩,⟨Z963,Z1850,Z2821,Z3858⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4028 u56 56),(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1215 u96 96),(R Z2164 u122 122),Z3247⟩,⟨⟨Z561,Z4159,Z561,Z561⟩,Z1462,(R u126 Z2363 126),Z3500⟩,⟨(R u32 Z751 32),(R u97 (R u65 Z1685 65) 97),Z2680,Z3715⟩,⟨Z1004,(R u6 Z1909 6),Z2846,Z3886⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4066,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R (R u26 Z1292 26) u28 28) u58 58),(R Z2222 u123 123),Z3321⟩,⟨(R Z602 u5 5),(R u32 (R u26 Z1492 26) 32),(R Z2433 u112 112),Z3548⟩,⟨(R u26 Z847 26),(R Z1768 u33 33),(R Z2721 u61 61),Z3759⟩,⟨(R u6 Z1060 6),(R u70 Z1951 70),Z2902,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3988,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1118 7),(R u48 Z2016 48),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z480,Z4107,Z480,Z480⟩,Z1365,(R (R (R Z2299 u41 41) u47 47) u61 61),Z3382⟩,⟨(R u70 Z673 70),Z1560,(R u50 Z2551 50),Z3614⟩,⟨Z924,(R (R Z1824 u44 44) u52 52),Z2782,Z3817⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4010,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1158,Z2135,(R u126 (R (R Z3207 u122 122) u125 125) 126)⟩,⟨⟨(R (R Z524 u67 67) u73 73),Z4129,(R (R Z524 u67 67) u73 73),(R (R Z524 u67 67) u73 73)⟩,Z1436,Z2329,Z3432⟩,⟨(R u71 Z721 71),(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2626,Z3661⟩,⟨(R (R Z977 u28 28) u52 52),Z1866,Z2833,Z3862⟩⟩,⟨⟨⟨Z315,Z4034,Z315,Z315⟩,(R u57 (R u26 Z1225 26) 57),(R Z2169 u122 122),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z569,Z4166,Z569,Z569⟩,Z1471,(R Z2377 u112 112),Z3509⟩,⟨(R (R Z789 u96 96) u112 112),(R u50 Z1707 50),Z2690,Z3721⟩,⟨Z1019,(R u6 Z1920 6),Z2853,Z3905⟩⟩,⟨⟨⟨Z421,Z4072,Z421,Z421⟩,Z1334,Z2257,Z3331⟩,⟨Z622,(R (R Z1528 u90 90) u96 96),(R (R u48 (R (R Z2458 u44 44) u47 47) 48) u64 64),Z3566⟩,⟨(R u50 Z858 50),(R u97 Z1775 97),Z2729,Z3775⟩,⟨(R u6 Z1076 6),(R u7 Z1965 7),Z2908,Z3951⟩⟩⟩,⟨⟨⟨⟨Z163,Z3994,Z163,Z163⟩,(R u7 Z1129 7),Z2049,Z3098⟩,⟨⟨Z490,Z4112,Z490,Z490⟩,(R Z1373 u123 123),Z2304,Z3388⟩,⟨(R u70 Z679 70),Z1575,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3618⟩,⟨Z942,Z1835,(R u126 Z2793 126),Z3830⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4017,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1186 u56 56),(R (R Z2143 u44 44) u58 58),(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64)⟩,⟨⟨Z528,(R Z4136 u56 56),Z528,Z528⟩,(R Z1452 u61 61),Z2334,Z3439⟩,⟨(R u71 Z729 71),(R u97 (R u65 Z1670 65) 97),Z2639,Z3690⟩,⟨Z993,(R u97 Z1884 97),Z2837,Z3868⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4039,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 Z1232 57),(R (R (R Z2194 u41 41) u44 44) u59 59),(R u126 Z3292 126)⟩,⟨Z577,(R Z1479 u125 125),Z2422,Z3515⟩,⟨(R u1 Z800 1),(R u97 Z1724 97),(R Z2694 u114 114),Z3735⟩,⟨(R Z1028 u5 5),(R u6 Z1925 6),Z2857,Z3917⟩⟩,⟨⟨⟨(R u26 Z433 26),Z4078,(R u26 Z433 26),(R u26 Z433 26)⟩,(R (R Z1345 u28 28) u59 59),Z2264,Z3339⟩,⟨(R u6 Z635 6),(R u32 Z1537 32),Z2488,Z3572⟩,⟨(R (R (R (R Z896 u66 66) u81 81) u90 90) u114 114),(R u97 Z1783 97),Z2739,Z3782⟩,⟨(R u70 Z1091 70),(R u7 Z1977 7),(R u57 Z2927 57),Z3961⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
