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
private def s2108267 : Store4 := (node (node (node (node (node (lf 286725) (lf 20670021652) (lf 1810525) (lf 3391803)) (node (lf 30238650343447) (lf 4228341807) (lf 136904835670185) (lf 3473791)) (node (lf 10805829787) (lf 1477224663142154308) (lf 9372026984762365821102) (lf 102265856147496)) (node (lf 8560118005452542083208) (lf 5436465225) (lf 3187075) (lf 139654620758136))) (node (node (lf 109961364504713) (lf 105015642742935) (lf 140202699612375) (lf 3391829)) (node (lf 1261025489527685140) (lf 140200551866527) (lf 131407546245291) (lf 1187847)) (node (lf 270361) (lf 8560262142083443753096) (lf 1859763) (lf 128655075131446)) (node (lf 1417261) (lf 5704818709) (lf 3260685) (lf 1417261))) (node (node (lf 1433759) (lf 1414164371881812010) (lf 1892579) (lf 3375461)) (node (lf 1269787) (lf 1859781) (lf 15906726093) (lf 11275477032)) (node (lf 1409189) (lf 5436448837) (lf 136904768684216) (lf 126457259802696)) (node (lf 3288719403) (lf 122060287959238) (lf 3424537) (lf 3288719403))) (node (node (lf 188435) (lf 855787295844221082) (lf 131407277777063) (lf 3482023)) (node (lf 6241361941) (lf 56630687899719) (lf 132507192090831) (lf 1966225)) (node (lf 126455515512999) (lf 1695823) (lf 210015244632126) (lf 136353804124246)) (node (lf 16040583343) (lf 1117012018962432152) (lf 3178801) (lf 16040583343)))) (node (node (node (lf 172037) (lf 1499191) (lf 6241820749) (lf 3408193)) (node (lf 47832447049751) (lf 4228309023) (lf 1117020816129196200) (lf 10200743941)) (node (lf 10671579287) (lf 128106595147973) (lf 132507192107185) (lf 119858042454056)) (node (lf 58827831877675) (lf 941365585509941392) (lf 3260675) (lf 58827831877675))) (node (node (lf 1417361) (lf 855785096552431766) (lf 140202699579599) (lf 3359063)) (node (lf 101715094462613) (lf 1144019321196298414) (lf 1071986469458690250) (lf 12482723847)) (node (lf 2885984291) (lf 1486237360290627659) (lf 3080313) (lf 109963645616186)) (node (lf 7315234853) (lf 121510599237781) (lf 3211535) (lf 7315234853))) (node (node (lf 1187857) (lf 1414164371814563866) (lf 23891640356) (lf 3539301)) (node (lf 50031738707987) (lf 124258371551428) (lf 1080994218401956012) (lf 13422960712)) (node (lf 30239724216359) (lf 7315497029) (lf 17248788669) (lf 139651399532616)) (node (lf 3154468903) (lf 122060220711062) (lf 3244315) (lf 3154468903))) (node (node (lf 5704425491) (lf 1548349) (lf 1044962122311188646) (lf 3424633)) (node (lf 14832345243) (lf 15503794375) (lf 132507192058031) (lf 17046839422)) (node (lf 22542605918217) (lf 7449731147) (lf 140203773386943) (lf 16107913306)) (node (lf 11215841098488869093392) (lf 6241869851) (lf 3375413) (lf 11215841098488869093392)))) (node (node (node (lf 188423) (lf 1396149973036613654) (lf 14832853205) (lf 3547567)) (node (lf 100615985504407) (lf 34638576148527) (lf 61030211084331) (lf 14227767301)) (node (lf 14966579351) (lf 128107132035269) (lf 141303419314385) (lf 136350717116456)) (node (lf 10994520702001000833058) (lf 712789) (lf 3514795) (lf 10994520702001000833058))) (node (node (lf 1679533) (lf 136901614297241) (lf 1144036915530088606) (lf 3178845)) (node (lf 119309428007063) (lf 4228358193) (lf 1071985919098699946) (lf 14630469639)) (node (lf 2751766563) (lf 14698537163) (lf 3080313) (lf 126456320278586)) (node (lf 15906218155) (lf 120960776315028) (lf 3195157) (lf 15906218155))) (node (node (lf 663569) (lf 103916399648939) (lf 61029808136231) (lf 3457383)) (node (lf 120409073885339) (lf 5704884293) (lf 61030076833839) (lf 14362484822)) (node (lf 56628540203047) (lf 15906480331) (lf 17181671612) (lf 128657088397396)) (node (lf 11879702695) (lf 136903762043081) (lf 3211559) (lf 11879702695))) (node (node (lf 5704491029) (lf 4094124061) (lf 132506789404873) (lf 3539321)) (node (lf 14832345237) (lf 15503843527) (lf 131407411994799) (lf 109961363914776)) (node (lf 1333088032240467976) (lf 13893198023) (lf 1153061708313116862) (lf 16108011622)) (node (lf 132503030833321) (lf 122610379350171) (lf 3506485) (lf 132503030833321)))) (node (node (node (lf 79790579942186610048679940) (lf 105015777091735) (lf 14832804045) (lf 3457357)) (node (lf 100066162573463) (lf 105015911309487) (lf 1630362445917274154) (lf 15704342533)) (node (lf 2214846489) (lf 7969930299079227113608) (lf 8892402629997261095088) (lf 116560447045686)) (node (lf 129205167038635) (lf 712723) (lf 3211529) (lf 129205167038635))) (node (node (lf 9961593105864873607174) (lf 136351858475160) (lf 23623073824) (lf 3408225)) (node (lf 7969714099905612644488) (lf 175926021586976) (lf 1639370194860736556) (lf 16643981319)) (node (lf 3020234789) (lf 1053962173398221003) (lf 136904835801273) (lf 139650460008506)) (node (lf 15906218149) (lf 188022327394326) (lf 3227927) (lf 15906218149))) (node (node (lf 1712273) (lf 105015911276699) (lf 196819494158374) (lf 3309933)) (node (lf 1286173) (lf 117111747322053) (lf 69826438291503) (lf 15436226662)) (node (lf 127005338443943) (lf 14832738501) (lf 210015244632126) (lf 119861129461846)) (node (lf 12819226795) (lf 119311307448473) (lf 3522857) (lf 12819226795))) (node (node (lf 14228357269) (lf 12685107357) (lf 128108608430249) (lf 3359103)) (node (lf 2214846487) (lf 1646665) (lf 140203773452463) (lf 16107372568)) (node (lf 128104447385737) (lf 16040714439) (lf 141304358969585) (lf 136355146301546)) (node (lf 1080961228892078224) (lf 122060556427418) (lf 3424567) (lf 1080961228892078224))))) (node (node (node (node (lf 286739) (lf 20669825044) (lf 6241869909) (lf 3522875)) (node (lf 47830836387863) (lf 4228341791) (lf 1117024664621465800) (lf 3506559)) (node (lf 10805829783) (lf 1477220814650114056) (lf 9372026984762097385646) (lf 109962437656616)) (node (lf 8560118009301034123400) (lf 5436448841) (lf 3195139) (lf 8560118009301034123400))) (node (node (lf 109962438246537) (lf 855785096552530086) (lf 122610245099679) (lf 3424597)) (node (lf 1261021641035644936) (lf 140200551833775) (lf 130307900137643) (lf 10200743943)) (node (lf 88521290514576) (lf 1663051) (lf 1851570) (lf 16107618358)) (node (lf 3288703013) (lf 51132995510293) (lf 3293453) (lf 3288703013))) (node (node (lf 1695903) (lf 1414164371881811994) (lf 1925347) (lf 3391845)) (node (lf 32437673631771) (lf 1663175) (lf 15906726061) (lf 12215001142)) (node (lf 1368103) (lf 6241787981) (lf 1153058409375531192) (lf 128656283091016)) (node (lf 3288719399) (lf 122060287959190) (lf 3490073) (lf 3288719399))) (node (node (lf 1220629) (lf 855787295844155546) (lf 131407143297191) (lf 3252619)) (node (lf 6241624093) (lf 56630687948871) (lf 132507192090799) (lf 16643981329)) (node (lf 126456052433063) (lf 5436465223) (lf 141304358887647) (lf 139652339056726)) (node (lf 8781505959783715651750) (lf 1117012018828214424) (lf 3244337) (lf 8781505959783715651750)))) (node (node (node (lf 303109) (lf 170428463505446) (lf 6241820701) (lf 3440961)) (node (lf 84022336846697872777953286) (lf 8523341879) (lf 1117024664621220008) (lf 11274616837)) (node (lf 12819095707) (lf 119311039013063) (lf 141303419363561) (lf 126455112319016)) (node (lf 58827026554915) (lf 1080978823360118928) (lf 3416479) (lf 58827026554915))) (node (node (lf 1679505) (lf 855784546461073558) (lf 140202699579551) (lf 3359067)) (node (lf 119307280507029) (lf 1144019321196298398) (lf 1071986469458690218) (lf 13422362631)) (node (lf 2886000675) (lf 14698520779) (lf 3080313) (lf 116560715481146)) (node (lf 7315365933) (lf 119311307415701) (lf 3244303) (lf 7315365933))) (node (node (lf 139273) (lf 105016045559987) (lf 23891312676) (lf 3359079)) (node (lf 10404224882845128286226) (lf 1613893) (lf 1957999) (lf 14227767313)) (node (lf 56628003282983) (lf 7315628109) (lf 15906611389) (lf 117661971955796)) (node (lf 4228243495) (lf 119311441764553) (lf 3277083) (lf 4228243495))) (node (node (lf 1946361877) (lf 499771) (lf 1071984270166769830) (lf 3449251)) (node (lf 10805813397) (lf 118211393167559) (lf 140203907735759) (lf 92369177608216)) (node (lf 26940786663433) (lf 7449731143) (lf 140754603065566) (lf 136354072559706)) (node (lf 97318524526761) (lf 6107521051) (lf 3391797) (lf 97318524526761)))) (node (node (node (lf 319495) (lf 105015777091763) (lf 121510733455517) (lf 3178821)) (node (lf 118208171548823) (lf 34638576148511) (lf 59930564976683) (lf 14362001413)) (node (lf 14966841503) (lf 128107668906181) (lf 141303419314353) (lf 139649252048936)) (node (lf 10994736874783114616866) (lf 745557) (lf 3547567) (lf 10994736874783114616866))) (node (node (lf 112161730035856) (lf 136901614182553) (lf 1144036915530023070) (lf 3277149)) (node (lf 119307280490633) (lf 4228358177) (lf 1941613) (lf 15435874311)) (node (lf 3020202019) (lf 15772278987) (lf 141303956185305) (lf 128655343566906)) (node (lf 11879686309) (lf 118761551593620) (lf 3227925) (lf 11879686309))) (node (node (lf 1187977) (lf 103916399648923) (lf 196819964190790) (lf 3391851)) (node (lf 120409073901723) (lf 11953868503918762827780) (lf 69826438324303) (lf 14630469649)) (node (lf 88858040197222780681601030) (lf 14027432133) (lf 15839494332) (lf 16107864148)) (node (lf 12819243183) (lf 119311441666201) (lf 3227943) (lf 12819243183))) (node (node (lf 83418980732527781374738436) (lf 499757) (lf 132506789404841) (lf 3187075)) (node (lf 14832607389) (lf 15503909063) (lf 140203773485263) (lf 116558433779736)) (node (lf 1333091880732491784) (lf 14966972619) (lf 140203706269886) (lf 136354877866086)) (node (lf 797232803100295312) (lf 121510733373595) (lf 3522869) (lf 797232803100295312)))) (node (node (node (lf 79791760605864921497911300) (lf 101717107859607) (lf 14832803997) (lf 3178833)) (node (lf 117659959230615) (lf 105015911309471) (lf 1630363545428901930) (lf 1966085)) (node (lf 270367) (lf 8560226109437932765320) (lf 9445818464107209818288) (lf 117659958689846)) (node (lf 129205167055019) (lf 745491) (lf 3178765) (lf 129205167055019))) (node (node (lf 1302673) (lf 136351858360472) (lf 193520221159456) (lf 3440993)) (node (lf 7969822186296669536392) (lf 175925887369248) (lf 16175177963) (lf 17046683655)) (node (lf 335909) (lf 1679437) (lf 140754200363224) (lf 116561655005256)) (node (lf 15906349229) (lf 122610110881991) (lf 3277079) (lf 15906349229))) (node (node (lf 1543675923) (lf 105015911211163) (lf 1612349146650951718) (lf 3342701)) (node (lf 2214830107) (lf 116561924391109) (lf 13503584176538181550126) (lf 15704342545)) (node (lf 127005875314855) (lf 15906480325) (lf 25636626494) (lf 126458199326806)) (node (lf 16040452267) (lf 136903762026649) (lf 3244331) (lf 16040452267))) (node (node (lf 116558702772373) (lf 103916332482716) (lf 136905372803273) (lf 3383707)) (node (lf 4228128799) (lf 44535120453701) (lf 9372026984762366017742) (lf 136349643374616)) (node (lf 128104984289417) (lf 16040845519) (lf 17249018097) (lf 139653681234026)) (node (lf 12550856883) (lf 999920078253801626) (lf 3473719) (lf 12550856883))))) (node (node (node (node (lf 1161947396767268868) (lf 169328817504276) (lf 6241869901) (lf 3350935)) (node (lf 47832447000599) (lf 8523341883) (lf 1117024664621465768) (lf 3539327)) (node (lf 12819112095) (lf 1477224663142154248) (lf 9372022478413690945710) (lf 116559507521576)) (node (lf 8560118009301034107016) (lf 12396576851988690042896) (lf 3219847) (lf 8560118009301034107016))) (node (node (lf 9887797121271134814212) (lf 855785096552530070) (lf 140202699612367) (lf 3473749)) (node (lf 1261025489527685128) (lf 140200551833759) (lf 131407411962027) (lf 11274616839)) (node (lf 88521290481808) (lf 58829979623499) (lf 2039929) (lf 136351656640566)) (node (lf 7315267629) (lf 1531274456545656852) (lf 3326221) (lf 7315267629))) (node (node (lf 1695919) (lf 11584834534455803985946) (lf 7315431461) (lf 3424613)) (node (lf 50031738724379) (lf 1859783) (lf 16175177933) (lf 12483436602)) (node (lf 30239321546787) (lf 7315529805) (lf 17248919773) (lf 16107765832)) (node (lf 4228259887) (lf 118761685827734) (lf 3162395) (lf 4228259887))) (node (node (lf 1677893651) (lf 846779546229620890) (lf 1071984270166999238) (lf 3375481)) (node (lf 10537361557) (lf 13893181639) (lf 140203907735783) (lf 16644186232)) (node (lf 1384489) (lf 7449747535) (lf 141304358887615) (lf 126458467762266)) (node (lf 1450033) (lf 1794139) (lf 3260721) (lf 1450033)))) (node (node (node (lf 565253) (lf 170428463505430) (lf 12839352759550854397980) (lf 3506497)) (node (lf 84023517438318590189256710) (lf 8523341871) (lf 1925227) (lf 12214255621)) (node (lf 14966579355) (lf 128107668906183) (lf 141303419347177) (lf 128654135607336)) (node (lf 58827831894059) (lf 1080978823360086160) (lf 3449251) (lf 58827831894059))) (node (node (lf 1417373) (lf 101717107875993) (lf 1144036915530088654) (lf 3391835)) (node (lf 101715094462601) (lf 1144019321196232862) (lf 1071986469458493610) (lf 14227767303)) (node (lf 1306066984232058915) (lf 15772262603) (lf 3080313) (lf 117660227125306)) (node (lf 11611234469) (lf 121510330671253) (lf 3260687) (lf 11611234469))) (node (node (lf 270353) (lf 105016045559979) (lf 195720318058532) (lf 3408231)) (node (lf 10404368998033204142098) (lf 5167980613) (lf 69826438324327) (lf 14228267092)) (node (lf 56628540153895) (lf 100344827939109294114947140) (lf 17181802716) (lf 119860995244116)) (node (lf 7449468967) (lf 136903762043093) (lf 3391779) (lf 7449468967))) (node (node (lf 46731190542357) (lf 4094124061) (lf 1071983720075411622) (lf 3473785)) (node (lf 14832378013) (lf 127008023060679) (lf 140203907735727) (lf 100065759117336)) (node (lf 26940786647049) (lf 14966989007) (lf 140754603065534) (lf 139652607492186)) (node (lf 132503030849709) (lf 1558296054712582170) (lf 3424565) (lf 132503030849709)))) (node (node (node (lf 581639) (lf 101717107957927) (lf 14832853197) (lf 3457353)) (node (lf 118209782161559) (lf 69823216705591) (lf 1630363545496281162) (lf 14630469637)) (node (lf 8191210140627843104918) (lf 128107668971721) (lf 9445818464107210014928) (lf 102266795671606)) (node (lf 102816082665643) (lf 696339) (lf 3383707) (lf 102816082665643))) (node (node (lf 647199) (lf 101717040758936) (lf 1144036915261587614) (lf 3318163)) (node (lf 119309428007061) (lf 175926021685296) (lf 7315742797) (lf 15704342535)) (node (lf 303139) (lf 129207314800843) (lf 141303956185273) (lf 16107651130)) (node (lf 12685025453) (lf 120960574849172) (lf 3277077) (lf 12685025453))) (node (node (lf 1319057) (lf 103916399583387) (lf 196819964190758) (lf 3457387)) (node (lf 102265185861787) (lf 14295834821) (lf 69826438324271) (lf 14630920282)) (node (lf 88859811120685952419553286) (lf 14832771277) (lf 2089087) (lf 136353669906516)) (node (lf 16040468655) (lf 136903762043033) (lf 3408169) (lf 16040468655))) (node (node (lf 117108525703317) (lf 499741) (lf 136904835915977) (lf 3219847)) (node (lf 8117414157133615939732) (lf 127008023109831) (lf 140203773485231) (lf 117657945423896)) (node (lf 128104447402149) (lf 16040714443) (lf 17249067257) (lf 139653412798566)) (node (lf 1080961229026328720) (lf 122610245001371) (lf 3359031) (lf 1080961229026328720)))) (node (node (node (lf 110512261243017) (lf 105015642841239) (lf 995415378645057692) (lf 3211601)) (node (lf 1253401) (lf 140200551866551) (lf 131407546245347) (lf 16643981317)) (node (lf 2214830105) (lf 8560262138234951729288) (lf 9445818464106941382832) (lf 119858981978166)) (node (lf 102266259734699) (lf 1744981) (lf 3195149) (lf 102266259734699))) (node (node (lf 1433745) (lf 1531963) (lf 23622975520) (lf 3490145)) (node (lf 7969822190145161576584) (lf 1630405) (lf 132507057873101) (lf 10201735192)) (node (lf 368677) (lf 5167996997) (lf 140754200363192) (lf 117661166649416)) (node (lf 8707709976289488486564) (lf 122610110881943) (lf 3375385) (lf 8707709976289488486564))) (node (node (lf 1812111379) (lf 102816351084699) (lf 131407277777123) (lf 3244399)) (node (lf 2214830101) (lf 1630279) (lf 132507192090855) (lf 15704662122)) (node (lf 127005875364007) (lf 15906611405) (lf 210015244632126) (lf 128657222615126)) (node (lf 12819226791) (lf 136903761928345) (lf 3260715) (lf 12819226791))) (node (node (lf 1237015) (lf 1564735) (lf 136905372803241) (lf 3408255)) (node (lf 2080595991) (lf 40136939708425) (lf 9372026984762366017710) (lf 139648178307096)) (node (lf 6789194545579406164104) (lf 8781650092566125297862) (lf 141304291852528) (lf 16644964472)) (node (lf 12483739827) (lf 120960977551514) (lf 3506487) (lf 12483739827))))) (node (node (node (node (lf 73733) (lf 169328817504276) (lf 6241869853) (lf 3375425)) (node (lf 47832446984211) (lf 4228309039) (lf 1080992019110232232) (lf 1187845)) (node (lf 14966595743) (lf 1477224663142137864) (lf 132507192107241) (lf 117659019165736)) (node (lf 1400875) (lf 132505178579145) (lf 3227907) (lf 1400875))) (node (node (lf 1286289) (lf 828762948696850582) (lf 140202699612319) (lf 3539285)) (node (lf 1261025489527668744) (lf 860289795624386718) (lf 131407411765419) (lf 12214255623)) (node (lf 2617548835) (lf 58829979639883) (lf 3080313) (lf 139650191573046)) (node (lf 4094009381) (lf 121510599237829) (lf 3162383) (lf 4094009381))) (node (node (lf 113261375897744) (lf 1414163272302936090) (lf 23891640388) (lf 3457381)) (node (lf 50031738740763) (lf 1859787) (lf 16175177901) (lf 13422362641)) (node (lf 56627600613411) (lf 6241755205) (lf 17248919741) (lf 136352864600136)) (node (lf 7449485359) (lf 999917878962077846) (lf 3195163) (lf 7449485359))) (node (node (lf 46730922074131) (lf 855786745484361882) (lf 1071984270166999206) (lf 3408249)) (node (lf 12684861595) (lf 14430052551) (lf 132507192058063) (lf 17046683665)) (node (lf 26940786663461) (lf 5302214727) (lf 141304358756543) (lf 128657491050586)) (node (lf 3288703017) (lf 6241869899) (lf 3309873) (lf 3288703017)))) (node (node (node (lf 73735) (lf 170427993604118) (lf 121510733455565) (lf 3522881)) (node (lf 84023517546408279781031942) (lf 8523341855) (lf 61030211084363) (lf 12482723845)) (node (lf 12819095703) (lf 128106595147913) (lf 132507057856721) (lf 16107503656)) (node (lf 58827831861283) (lf 1080978823225868432) (lf 3482023) (lf 58827831861283))) (node (node (lf 1679517) (lf 136901614297257) (lf 1004422578034032798) (lf 3490139)) (node (lf 119307280507017) (lf 1144019320927797406) (lf 1062978719843958954) (lf 14362001415)) (node (lf 1351717) (lf 129207314784459) (lf 3080313) (lf 119859250413626)) (node (lf 12684992683) (lf 120960776315076) (lf 3178773) (lf 12684992683))) (node (node (lf 401425) (lf 105016045559963) (lf 1892455) (lf 3424615)) (node (lf 102815008792731) (lf 5704851525) (lf 61030076833871) (lf 14362001425)) (node (lf 56628540137507) (lf 14832738507) (lf 17181802684) (lf 126458065109076)) (node (lf 7449600047) (lf 119311441764505) (lf 3522851) (lf 7449600047))) (node (node (lf 5704458261) (lf 4094124077) (lf 136905372803303) (lf 3506553)) (node (lf 12684861589) (lf 14430101703) (lf 140203773485287) (lf 102264782405656)) (node (lf 1333091880732508196) (lf 16040730831) (lf 140754602934462) (lf 128658296356966)) (node (lf 132503030849705) (lf 122610379350219) (lf 3473717) (lf 132503030849705)))) (node (node (node (lf 40134926082057) (lf 101717107957911) (lf 14832853149) (lf 3244363)) (node (lf 118209782210711) (lf 69823216705567) (lf 1630363545496281130) (lf 15435874309)) (node (lf 1318945) (lf 119311039013001) (lf 9445818464107210014896) (lf 109963377180726)) (node (lf 129204361732267) (lf 745559) (lf 3178761) (lf 129204361732267))) (node (node (lf 647215) (lf 136351858475176) (lf 23623073872) (lf 3375457)) (node (lf 6789122479188201341064) (lf 175926021685280) (lf 7315742765) (lf 1966087)) (node (lf 3020234789) (lf 15772377291) (lf 141303956054201) (lf 136351925076026)) (node (lf 12684992677) (lf 1761367) (lf 3211543) (lf 12684992677))) (node (node (lf 1450129) (lf 105015911276715) (lf 1612349146650951718) (lf 3178861)) (node (lf 119857371906203) (lf 14295867589) (lf 69826438291535) (lf 15435874321)) (node (lf 100617059377319) (lf 15906513101) (lf 25636626542) (lf 139652204838996)) (node (lf 11745452199) (lf 136903762026697) (lf 3457321) (lf 11745452199))) (node (node (lf 10470228117) (lf 12685107373) (lf 136904835915945) (lf 3416479)) (node (lf 2214846491) (lf 1035945575865450695) (lf 140203773452495) (lf 119856968712216)) (node (lf 128104447402121) (lf 14966972615) (lf 17249067249) (lf 16108044394)) (node (lf 1080961229026295952) (lf 122060556427466) (lf 3408183) (lf 1080961229026295952)))) (node (node (node (lf 92369178460297) (lf 100617327796375) (lf 122610245099727) (lf 3342673)) (node (lf 18143619768341) (lf 140200551866543) (lf 131407546245323) (lf 17046683653)) (node (lf 270365) (lf 8560262142083443769480) (lf 9445818463007429755056) (lf 126456051843126)) (node (lf 128654538801323) (lf 6241820693) (lf 3244301) (lf 128654538801323))) (node (node (lf 1695889) (lf 33539064422427) (lf 15772475619) (lf 3514795)) (node (lf 7969822190145161560200) (lf 1663173) (lf 132507057873069) (lf 11274616849)) (node (lf 1376421) (lf 7315497035) (lf 140754200232120) (lf 119860189937736)) (node (lf 1433647) (lf 122609976533143) (lf 3408153) (lf 1433647))) (node (node (lf 172051) (lf 855787295844221098) (lf 131407277777095) (lf 3285391)) (node (lf 4093878293) (lf 56630151028807) (lf 140203907735787) (lf 1966097)) (node (lf 100067236446375) (lf 8707854109071898132676) (lf 210015244632126) (lf 16107880534)) (node (lf 16040452263) (lf 977398781112287384) (lf 3309867) (lf 16040452263))) (node (node (lf 30238247673875) (lf 4228341815) (lf 132506789159081) (lf 3441023)) (node (lf 4228112407) (lf 44535120437257) (lf 8855513644349823500462) (lf 100066832859176)) (node (lf 8560081976655523119240) (lf 5436465229) (lf 3162371) (lf 17047617662)) (node (lf 20670021668) (lf 122060489179290) (lf 3359035) (lf 20670021668))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf123c1c15b08d1 0xafc2544785812a 0x16a401c47878582 0x160c33a85a88f13) (w 0x5443c5c0050072 0xcc4164478d829e 0x1e4617683c08f1f 0xfda3c1c5210f05)) (q (w 0x1e5619a8793884a 0x1e5e26184c10065 0x16543ccc6650a4d 0x1e7633d85f48f37) (w 0x14b4105879f8cca 0x15fc339859a8f43 0x1e9600287a3804a 0xcdc25747a780e2))) (q (q (w 0x15fc00247a98886 0x942c2859c8f57 0x15ba2d4c5a90b3b 0x9e43cb47ad8aea) (w 0x1ec620a80328f5f 0x1e8e002813d0f45 0x1ece2138425008d 0x8323dac14d0415)) (q (w 0x163c32347b7810a 0x1eee03182028f73 0x1ef6150842b0ae5 0x1e323dfc6610ca1) (w 0x199a3e0c089010e 0x1f1632187c38cee 0x13ac3e3c5770ad5 0xa8414f80468f93)))) (q (q (q (w 0x1f360ca82628f97 0x11a1a8c3510a99 0x8323e7c37903c2 0x17e410082b7013e) (w 0x16542c685e90c0e 0xf0a04fc6790cfe 0x160c00247d1879a 0xd3c1a847d38b0a)) (q (w 0x1f56167844a86a3 0x17a43ebc67b0c95 0x1f660a6820308b2 0x172c2eec65f0bb9) (w 0x1f0e3e185ea8fb7 0x139428e47dd8a5a 0x1f861e583c48fbf 0x1f823f1c66b0cfd))) (q (q (w 0x2410147e185da 0x16542ff47e58016 0x174e33185d28fcf 0x14b23f4c4210791) (w 0x1f5c33247eb8f8a 0x19ec33c47ed88a6 0x15643f8c6650fdf 0x1ee42f747f38a62)) (q (w 0x1fde33b86208feb 0x1fe632386610c49 0x199c33b85eb0405 0x9ac12047fb8a5a) (w 0x17fe2f485950bfe 0x14aa3fec7f10a55 0x17ca3ffc58b0cce 0x1f740ff45f38b26))))) (q (q (q (q (w 0x200e21183c89003 0x14fa402c79d0bd1 0x1fbc2f44807879a 0x202e272856c9013) (w 0x20362ca86790aad 0x203e20f833507fd 0x8922ebc58f0bad 0x19e42ad481183f6)) (q (w 0x156a40ac5951027 0x206629588178fe2 0x1a6a40dc8150bd1 0x20760a6869708de) (w 0x16fc2c585eb0fc9 0x171e33a85c6903f 0x82a410c28b0ab5 0x44c15748238516))) (q (q (w 0x1c40f80a6904b 0x14a240fc1210012 0x209e305858d0cd2 0x19a22e2c6730b89) (w 0x19ec30348298b1a 0xb641d746078bea 0x20b623d853a9057 0x170a3f1c7e30ab1)) (q (w 0x131c019482f8c7e 0x20ce33b86429063 0x17aa41ac7fd0aad 0x19bc29548378cee) (w 0x155a41cc5c30b22 0x20f621e883b86ca 0x14ea41fc8370c11 0x163431d484188de)))) (q (q (q (w 0x21160ee80469087 0x155c423c7ef0c6d 0x212e17684649093 0x10a4426c4f70ad5) (w 0x21460ad8466909f 0x20c2429c3910d21 0x2c2254831898a 0x1fbc3204855801a)) (q (w 0x216626b855690af 0x11622ecc5930bb1 0x216e3cc85950c96 0x1a6a42ec121014d) (w 0x1484255485f8af6 0x2c00487fa90c3 0x218e17084528ff7 0x191c2ac858f0d01))) (q (q (w 0x219e3eb864090cb 0x18a240ec81d02e1 0x19ec32046298cf6 0x217e42f869c90d3) (w 0x207240ac2851029 0x14ec40ec00b000e 0x80c2f5858b0baa 0x8c4119868d0d16)) (q (w 0x1a241ea800b0012 0x1a241ea853f103e 0xf6c429486b903e 0x175440e853b10a7) (w 0x1a2c10185eb0b16 0x2411882330d1a 0x214c29f481d8016 0x1a244358693103a)))))) (q (q (q (q (q (w 0x207634e885f103e 0x1a4a429c3d50a81 0xa2c2ac485f8722 0x21b6200843890d7) (w 0x2072437c2950ab5 0x198430a47fb8ff6 0x21c623884668c2b 0x1ec2439c3cf0789)) (q (w 0x105c06a47b1882e 0x29a43ac3ff07ee 0x13a428e4877802e 0x11a4274815e90f3) (w 0x60a43dc2f308ca 0x106c418487d82b6 0x157243fc5510a9e 0x1bc100455d850a))) (q (q (w 0x220e28f86e09103 0x97a3d5c5810f55 0x1fac223488584fa 0x22261678446910f) (w 0x149c372488b8d92 0x223e09d87d4911b 0x1b52448c59b0049 0x1b44449c4210726)) (q (w 0x15dc3ef489585c2 0x2823efc05900ae 0x1b8244bc06f0242 0x132c2b688998aee) (w 0x227613581fe9137 0x14b4372822f02c5 0x115c32585950cca 0x614265814305ba)))) (q (q (q (w 0x11fc28e817f0636 0x16402b8053007a 0x17ec107489f889e 0x1b0c32880850b1e) (w 0x132c0a1822f08ae 0x14740bf818505c2 0xf6c23e86d10d7a 0x16402b8053079a)) (q (w 0x228609080a488af 0xf3c35e81210879 0x228e17082fb0da2 0x17410048a588a6) (w 0x160c1358243000a 0x9f414e85850d8a 0x8240a9856d0ba2 0x18042f586a10d0e))) (q (q (w 0x1f04368458582ca 0x12411c820d079e 0x9f436186a10d0e 0x133444d86e88f83) (w 0x132c09385850f82 0x133437484cf09a2 0x1f0613582b68b0b 0xa74362889b8242)) (q (w 0x9f410586c3114f 0x1b441e786bd0ada 0x1ba42c2845905c2 0x17d445284cb099a) (w 0x182c33285950c96 0x14b4334858d0c76 0xb3c36684570dca 0x4bc165889f0d92))))) (q (q (q (q (w 0x228c22c45858dba 0x18ec2c2817d0286 0x19a42ca858d0c96 0x15c029852d0cca) (w 0xb3c36684570dca 0x4bc165889f0d92 0x11543cd864a88af 0x190c22b84468b0b)) (q (w 0xf2405883e288af 0x1b4416e86cd112a 0x8023cdc6c905c2 0x166c012889580d6) (w 0xe6c002857f0b02 0x1af435086870092 0x1e6c20883cf0daa 0x114c09382e10da2))) (q (q (w 0x19942ca864b08aa 0x1b9436485eb0a5a 0x50c2c2457f84d2 0x153c2a6857f02fa) (w 0x141423e847f0dca 0x12d428d851f0996 0xf422b84b3096e 0x16402b8053007e)) (q (w 0x115e227812f0dba 0x115426685770dd1 0x149c33285950c96 0x6140a185330dca) (w 0x15fe02b805302fa 0x161608d82890571 0x126c24b833f0651 0xcfe26685568653)))) (q (q (q (w 0x19e42bb879b8dd2 0x1b9429386650b2a 0x1b7422b857f0a6e 0x10442174457825e) (w 0x115e22b86e08aff 0x69e0d381a30575 0x19e43ef88210dd1 0x1b0c29886650b2a)) (q (w 0x14c239817f02b6 0x4bc22b86d900ae 0x228e0d182b4913f 0xe2452c86d0aa5) (w 0x22a608f85a98b52 0x22ae035811d0141 0x160a456c1210575 0x160e00285d10cea))) (q (q (w 0x17e244fc89f0dc1 0x132c145820b0fc6 0x15c3ef851d0dd2 0xb3c36648af80b2) (w 0x22c61e883cd0d92 0x14dc36188af0dc1 0x5fc0c2814302b6 0x1b6444f86e508ee)) (q (w 0x4bc02b805308ae 0x227e2bd854c88af 0x1e92457c2c70a45 0x1a1c024806700da) (w 0x12cc44140678d42 0x16f2036c05900ae 0x4ec36045bd8cf6 0x111a22bc4571107))))))) (q (q (q (q (q (q (w 0x1e92459c4b505a2 0x22de20588b5872a 0x83245cc14d08b1 0x133422a48bb84fe) (w 0x1ffe3ff8456917b 0x61445fc47d0dc1 0x15ba460c05700a6 0x1ba41e686cd1126)) (q (w 0x21413e828b0da2 0x1af40a1820f0416 0x8bc119817f0d86 0x15c029813b0d82) (w 0x17dc29c8537025e 0x1ffc37284570b16 0x224c46088829127 0x1ffe09787ff0dca))) (q (q (w 0x220e1348063040d 0xb84449c4cd08a5 0x163c2f788829183 0x230e3ff84490c8e) (w 0x1122462c5050a39 0x231e33c85950c82 0xadc2c9c5930c1d 0xea403d460f8d0a)) (q (w 0x12cc370889f00f7 0x230e04e80271186 0x81a464c7eb0891 0x9a403187ff0fba) (w 0x1532461c8c30dca 0x48415b48cb8aee 0x153a467c285119b 0x12cc2a748d18aee)))) (q (q (q (w 0x156a46ac8c311a7 0x18ec45248d7850a 0x48429586690b1a 0x1b8446a857b0dca) (w 0x1122452c8c30966 0x22963f588a50ffe 0x15ec264807b0aa5 0xa401388a50dca)) (q (w 0x2296461809d0056 0x1122463c8c70aad 0x1fe41d2486590ca 0x9c03d85508ff3) (w 0x1ee04e88c3114a 0x229623788c10db1 0x154a08cc1190879 0x1124259820704d2))) (q (q (w 0x199c2c585eb0c86 0xf6c1d486e50a4e 0xe4436643a980c6 0x1ec35e83a91183) (w 0x19ec2f448c38ffe 0x23663f587d491ab 0x230c36883d30d92 0x1ec35e83a90d9a)) (q (w 0x1b42461c6e50ffe 0x230c1ea88db8722 0x1ec35e83a90d9a 0x15ec036407b8ffe) (w 0x11bc282851a80db 0xf4259806d0a66 0xea602c8057007e 0xed2461c27d0ab5))))) (q (q (q (q (w 0x94c06a48dd8822 0xafc16083fd0a46 0x15e420883b50aa2 0x1b8403d803b004e) (w 0xe5c36a83910d9a 0x238620883f691bf 0x132c471c57b0a39 0x19e445288e58aae)) (q (w 0x112432085950c96 0x237c37486e10752 0x1b743ff805900ae 0xf5c46048e78d92) (w 0x114a473c8e711d3 0xe5c36a48eb8996 0x112443388a491db 0x1b8423d83a90d92))) (q (q (w 0x1ffc36e88df0dd2 0x229613481fe8753 0x19042ca867911c9 0x15c370806d0892) (w 0x1ba41d487ff00b2 0x239603686e091bf 0x114c17088e90d91 0x1f7c28e86d90996)) (q (w 0x237c02c80570af2 0x112432085950c96 0xea63ff83a911ca 0x137c46fc4bb0a35) (w 0x1992474c05900ae 0x230436848ef8c52 0x23c609084389183 0x112a479c13b0405)))) (q (q (q (w 0x210c33448f58276 0x210e090852b0872 0x1b0247bc4b70049 0x9ac12148f9829a) (w 0x23f60a7845491f7 0x208247fc0950179 0x1e64480c5950cf2 0x240e25d85048f33)) (q (w 0x7fc482c7f50fa9 0x193a484c13b120f 0x243633f890b8cd6 0x19fc2fcc66b0bf1) (w 0x24460a68454921f 0x1af2489c06f0405 0xf4418f491591e2 0x16402982ed08ea))) (q (q (w 0x24662598446922f 0x193c2c6867f0aad 0x115c458844c9237 0x1b6246806d0a76) (w 0x141416789190a35 0x1b423d846f0d92 0x16402b803f007a 0x149c372857b091a)) (q (w 0x16542c586410cca 0x1472036c6790cfa 0x15c2bd845788de 0x151428c450580b2) (w 0x247602c80570a3a 0xe940d480dd0049 0x22cc16787d51112 0x166c48e84710d92)))))) (q (q (q (q (q (w 0x3ec01c85a70b02 0x1884321863b0872 0x199c334858b0b1a 0x1b6428286e50a4e) (w 0x132c0e784d3099a 0x12403685570ab6 0x1ba420086a10d0e 0x20d437246218dba)) (q (w 0x2474265851f0af6 0x247e25d805900ae 0x9842ca827d1025 0x1484293819d0cca) (w 0x15ec25684a90dca 0xf401485490a16 0x1b02409c91f0976 0x11ec23e86c9111e))) (q (q (w 0x190433285270dca 0x148c25282669243 0xa2c36286c303f6 0x19e42af827d050a) (w 0x132c48f89210b2a 0x15c02c84bb0a36 0xfc437086211026 0x9c374841d07de)) (q (w 0x129646086cd0056 0x230425284210839 0x17d2252c02b004e 0xb14291462190d2) (w 0x84e10c8213078a 0x19442c785fb0415 0x163e36c82dd08b2 0x1904409c13b0891)))) (q (q (q (w 0x1f410885f50b2a 0x1b0c0a6858f078a 0x15b4259827d0426 0x14fc02c80570a36) (w 0x11bc36c847d0d82 0xb2c1d942118a76 0x1904225888310d3 0x67c133491f8bd2)) (q (w 0x53436181fb01ae 0x247c2ca864b08aa 0x141c108491f8276 0x15dc25283cd0a76) (w 0x163c3c686d88423 0x2a41e2839b08e6 0x10e435e83810236 0x11fc3648843086e))) (q (q (w 0xecc10986c3046e 0x190c31d84470596 0x19a413e858b0b1a 0x141c294856d0cce) (w 0x12cc35086870092 0x28c35e42138dca 0x1f4054806305fa 0xc7c1e283b30d92)) (q (w 0x114c22382dd0596 0x164432586430b86 0x199c33785950b16 0x132c36c85290cca) (w 0x14c109891d0fbe 0x1b54252840100b2 0x84437285770966 0x1ffc46440a38842))))) (q (q (q (q (w 0x8de15984388427 0x17ac31d820d0402 0x16542c5858d0bea 0x14ac33286670cd2) (w 0x1f404a80630d86 0x210c35e80bd017e 0x100402a80530146 0x12cc10886e50426)) (q (w 0x111a051c57711d2 0xbec1c1859b11ee 0x11fc2d386c90b02 0x5340a886c10072) (w 0x46c1e280950d86 0x10e416e8363023e 0x18ec22a8453086e 0x162c2c6864b0c86))) (q (q (w 0x199433386690b2a 0x1a8434380490a4e 0x1af41e788430d7a 0x247c13d42119086) (w 0x1b941e6847d0d82 0xec01480270422 0x21ca108c6dd007a 0x84436c4213812a)) (q (w 0x146c265856909ca 0x23a405188d10a3e 0x100402c80570aee 0x15b2051c421094a) (w 0x82c22a827d0996 0x21a2108c5f50c96 0xb74475458180c6 0x163613488d28b17)))) (q (q (q (w 0x7fa051c0a30dc1 0x1044219458f8276 0x1646252803f0076 0x2542cac2310179) (w 0x16422cdc05500a6 0x140c25440a38146 0xfc01d857e8b23 0x802051c0a3094a)) (q (w 0x9741ff44a580c6 0x8322bfc3370f52 0x18fc31e45eb80fa 0x190e44c856e8c7b) (w 0x10e2434c4cd1069 0x10044214847908e 0x114a475c6bd11a7 0x1b4247bc6610ca2))) (q (q (w 0x1b941e6891f872e 0xf3c48f48eb91d6 0x9c015841d11d6 0x1fb4293402b8daa) (w 0x16ae2d580388fdb 0x982475c8f908a9 0x1b0c36281fb01ae 0xec013828b050a)) (q (w 0x15ec37048f984fa 0x1b6426686dc9243 0x132c28d85050976 0x2452491c05900ae) (w 0x11f447549158462 0x2474481851e91d7 0x16402b803d007e 0x1b0c48a853e9207)))))))) (q (q (q (q (q (q (q (w 0x193c31b890311d6 0x19fc33c866b0cf6 0x248c42086d90aae 0x248401584010dc2) (w 0x235410846798aaa 0x4ec361814d03fe 0x153c134827b053a 0x11f428386d90d82)) (q (w 0x14ec2b586e109ca 0x248433c86e90ade 0xac0518029004e 0x17d42f583c28cf3) (w 0x14a4332867b123e 0x1b54051856f04fa 0x1ba433c86e50056 0x235633c86e50f32))) (q (q (w 0xa74283827b0a9d 0xa4013856f0ad6 0x235646a86c30146 0x133428d84bb0db9) (w 0x19fc2ab88eb8996 0x1ba429486690cd6 0x1b9402c805711aa 0x15c47546698cf2)) (q (w 0x7f429148d580b2 0x1b62481c2c511d7 0x23e440c46698cd2 0x1b942a485770dd2) (w 0x1fb2334c6690cf2 0xac05183c105ba 0x132c33c86e50db2 0xc82334c669123a)))) (q (q (q (w 0x19e602c805305aa 0x19a636a8669123d 0x1b562bb84e50ad5 0x23b436882f30781) (w 0x1b8401580a30cd2 0x19a603780a08057 0xf22476c2cf0749 0x21d247cc2f30132)) (q (w 0x35248ac1fb066e 0x247601d802703f6 0x247e01d802701a9 0x1b0a321c0a30c85) (w 0x83436149258516 0x22bc43a492780fa 0xf24493829d043a 0x19442fa845305ba))) (q (q (w 0x19b433286610cf6 0x1b6413e84cb0a4e 0x15dc36a856f0ad6 0x1b8401580a30076) (w 0x87e10f85228beb 0x19bc31f85c30cd1 0x25435e852b0242 0x104436686d100fa)) (q (w 0x24741ff45c38056 0x28c16282c30a46 0x28c2e183c90056 0x19fc2ad45c38da2) (w 0x249649288188cd3 0x1b442fa86e90b86 0x17d61e587908b87 0x1b823ecc13b0fb1))))) (q (q (q (q (w 0x1984328845b1246 0x1b040a6820d0bf6 0xec36c80990466 0xbcc36182dd00fa) (w 0xf0c1e0828b0a7e 0x28c36885c30dca 0xb0c1ff445b8d86 0x23de47b86808ca3)) (q (w 0x170c372892108b5 0x2474328445b8dd2 0x170633585c0923b 0x192c09085bd0141) (w 0x1b64266845300de 0x148c22186dd0882 0x116c2cd86bd123a 0x1f420886cd0dd2))) (q (q (w 0x1b941e082dd0786 0xac36880a30b86 0x16f616283c088b7 0x1942325c6d10146) (w 0xa9c325852304b2 0x15d42b7853f0432 0xec1e183c108b6 0xac36880a3007a)) (q (w 0x21aa10cc5c30dca 0x1b7426686e100da 0x1b4401584110d9a 0x12ec281406d8dd2) (w 0x1b6403684b10f52 0x96412e864305e6 0x1b0c16183ff123e 0xf401f8523123a)))) (q (q (q (w 0xb1401586d10146 0x189403783a480db 0x1ffc22586470cc2 0xf5435e86cd1162) (w 0x86420884010886 0x1b442e186e50056 0x22c43fc844a88b7 0x1bc48a84010ffe)) (q (w 0x1b41e4803b0132 0x1af422d85230146 0x170c372821907aa 0xac20886cd0da2) (w 0x1b633586448077 0x1b82051c1fb0a45 0x19ac311421988de 0x1b341c8803a88b7))) (q (q (w 0x15aa015c02b0822 0x197c2dd45c38aea 0x188e01c808b0b5a 0x111a312c0ef1061) (w 0x1cfa321c45310ce 0x190a322c76b07ae 0xff4322876505c2 0x20c415f83b101ce)) (q (w 0x12cc1cb83b50596 0x1fd40ff46438c4a 0x169e33985a68c8b 0x132c27286431195) (w 0x192e07383fc8c87 0x1d32339c7b307f1 0x20c40738673072e 0x190e27686431196)))))) (q (q (q (q (q (w 0x1fe608789030791 0x15bc13c8867854a 0x11c465842b1062 0x245627684eb0e96) (w 0xaf42b7810f0791 0x17bc2c7491d8856 0x191c11786610e0e 0xb04291844703fa)) (q (w 0x247e16587610a7a 0x9e448f891d008d 0x13b427583b51062 0x189428384b304d2) (w 0x190c2bb89151196 0x4ec32288128c87 0x24561c9873e8c8b 0x13b441880e70ce6))) (q (q (w 0x50c10846739196 0x84117817f0dda 0x7fc037812f0dd6 0x19ec33085ef0402) (w 0x242422386410c8e 0x12cc1348673059e 0x232c283853d0a12 0x10ac2b742118aee)) (q (w 0x1422323c2a50a13 0x1b02284c0470f96 0x147423e86738c8a 0x247602c80570af2) (w 0x1bc32485f30401 0x1ffc36686bd089a 0x14ec1e683d51162 0x12cc474891d0a0e)))) (q (q (q (w 0xec2a882691196 0x153201dc579076e 0x143e287838906aa 0x1c12458c3cd0761) (w 0x191448ec7090726 0x152c31288b1123f 0xa9c0e9851b0966 0xa8c023454b84d2)) (q (w 0x11f4287854b124f 0x10a4215842108f6 0x15e401d856d0ad6 0x152e49382348a1f) (w 0x145c28e84c50711 0x152c11782a703a6 0x14f429d83d507a2 0x15b4214842b0a1e))) (q (q (w 0x143e01d85790ad6 0x139410883930ec9 0x352108c5250c86 0xfe4085854b81ce) (w 0xf5410884210ade 0x143c46585070a76 0x9ea108c5790076 0x1072321c21101e6)) (q (w 0x10ac2b7810f0fa2 0x13b43218031008e 0x15e401d850f09d6 0xf22108c21101e6) (w 0x42c08783ff0586 0x10842b780470c87 0x13ac01d85790422 0x20b2108c50f09da))))) (q (q (q (q (w 0xe4c397450f87a2 0x247c135882d8e56 0x15ac210887f123f 0xec29d847d0a0e) (w 0x143c10888d10966 0x10a402349298af2 0x12cc48f492b8856 0x15e4287821111a2)) (q (w 0x147248fc929079a 0x15ba494c1ef09da 0x1fe6023842b0ff2 0x1fe2496c4290f91) (w 0x14f41c4822f1252 0x1544468847d06ba 0x143c01d8211123e 0x15b2108c92d0af2))) (q (q (w 0x247e27687f9853e 0x15e401d82110a12 0x219c0234211925a 0x15bc2b587cb09da) (w 0x15e401d82110842 0xbec21b403b925a 0xbee13f820a8423 0x14ea284c3570711)) (q (w 0xc413d47cb8af2 0x10640194867805e 0xa6c3e749298836 0x193e3f1864e925b) (w 0xb8429388ef0771 0xaac02082a88fc7 0x43c08987d08553 0x39c1a880328557)))) (q (q (q (w 0x1f461fc83f70376 0x1322477c4110aa2 0x90a017c02f005a 0xccc164492f852a) (w 0x24ce0c382669263 0x98a49ac4210ae5 0x13bc2b949378332 0x12041ee85429273)) (q (w 0x24ee13484a48a87 0x24f60e281c30415 0x83a430c86104bd 0x168a49fc14300fa) (w 0xe22d1c0250c6a 0x66412f45a78b4e 0x12f425f80328c6b 0x12fe0868260897b))) (q (q (w 0x17b2329c6770ca5 0x198432a45ed8cd6 0x145c1b7851e8cab 0x48e02a812286df) (w 0x4920fac05703e9 0x15c0fc412580aa 0x7de02b81f683f3 0xe2a0f9c05703e5)) (q (w 0x1641c4438b80b2 0xe3e02c838e8713 0x23a21c6c0590719 0xf542cd466b8aee) (w 0x142602c85088b37 0x6a0d6c1ad0281 0x1441c2401b800e 0x1e0038018870b))))))) (q (q (q (q (q (q (w 0x55200cc00d05a5 0x4c0a941558026 0x22e008808a82a7 0x1ca047c011011d) (w 0x13c0f440738012 0x236008808c83d3 0x1e32169c2330a85 0x161c00245438026)) (q (w 0x162c480048b0f 0x922c4c5a10049 0x1694012459f8b3e 0xe62d68038804b) (w 0x4b22d0c5cf0259 0x18641a6412d8b9a 0x18fc317434d8cc2 0x16b630886028b4b))) (q (q (w 0x18aa2d0c6110b41 0x19dc30045cd8cf6 0x180633b862c8b9f 0x16c2096c6770259) (w 0x198c2d945b18cea 0x16e633185b88b67 0x17922c3c6630b0d 0x197c00245e58cbe)) (q (w 0x162632f8588800b 0x9201cc65f0071 0x3c00d40258c0a 0x1e00780068037) (w 0x1a00dc04b0035 0xac44f40078096 0x1816220887a8c07 0x12c209cc1390891)))) (q (q (q (w 0xeba308c4a90362 0x8a30cc3b301e2 0x1104232402380a6 0x18b622185228c57) (w 0x18be285850d0951 0x10b621880430859 0xf12218c0410869 0x104088850308be)) (q (w 0x18fe216837b0866 0x1c4c3ba88b90e4d 0x198641087148cbf 0x1982331c10d01a9) (w 0xdb41c6466191ae 0xddc1b982c8871b 0x12c4308819c8ceb 0x19ee25e84a88cef))) (q (q (w 0xee23c6c10d01ad 0x22b4375487b810a 0x23a616283c4913f 0xecc4a0c2bd0789) (w 0x65e0cb84ac9287 0x19924a2c26b0b1d 0x16a240ac52b102a 0x251e21c883d0812)) (q (w 0x25122e3c5c70f11 0x1cdc4a4c2851036 0x1db44a487089297 0x253e2f98944929b) (w 0x1c124a8c67d11ad 0x8c429e49539292 0x255e2c385c892ab 0x1daa4acc3930eb1))))) (q (q (q (q (w 0xe444ac495b8a52 0x25761cb874a92b3 0x14fa4acc9590e9a 0x10f24afc23107ba) (w 0x1c9a4b0c051009a 0x16cc2cf496384fe 0x259e06487a492cb 0xf6c4b4c2310a7d)) (q (w 0x1cc00285b492d7 0x25361cb894c92db 0x25343b189490e0d 0x252440a8710929b) (w 0x1f763ee894492df 0x25bc3c089718e26 0x1e2425a859c92e7 0xa5410649758892))) (q (q (w 0x25e62c9868492ef 0x10724bdc55b119a 0x31c3c5497d81e6 0x4dc0ff497f8736) (w 0x260604a8224826f 0x10144c1c383086d 0xeba4c3c891130b 0x169c3094989879e)) (q (w 0x262e13582008c27 0x26360a581470f15 0xf3c4c7c0950785 0x112c2c082029323) (w 0x25fa2c0c833106e 0x123c0a383ed099e 0x844229845909a2 0x100410185e90b9a)))) (q (q (q (w 0xb2c1d983af00c6 0x193431c84490896 0x19222e6c13b0b02 0x1aec34f85cd129e) (w 0x11bc3bf45cd8dce 0x14ec2e6894f8eea 0x11ec3bf45cd879a 0xf3429d85cd0e92)) (q (w 0x195c0a387aa8b9b 0x68410884b908b2 0x1534079827b0802 0x12cc1a4887f0736) (w 0x113c32284870896 0x1d241e6853b0276 0x1dfc420850f0eea 0x17c43dc87bf0c7a))) (q (q (w 0x17344a2826b0bde 0x8f44b88781079a 0x1c4c37486bb0d3e 0x173600b88a08423) (w 0x8464a682110ed9 0x16a24b8c13b0b01 0x14ea4bfc6d70d66 0x25241084993879a)) (q (w 0x1fbc14b855a932b 0x135426986650b56 0x21ba14bc8350a4e 0x1fc637f85290fe2) (w 0x161c09a818f0259 0x174c0aa86670736 0x20d4293829709aa 0x1afc43487f10412)))))) (q (q (q (q (q (w 0x227a096c6a50d16 0x54c11881c304d6 0x174403e89770dfe 0x4d416e87d3078a) (w 0x16042c988bd08a6 0x19f434285f91216 0x13342ab839b0cfe 0xa5e1e686a50d16)) (q (w 0xa5c38588410e1d 0x4b438883cd0a7e 0x8444a689950e12 0x64c2ee85b4825b) (w 0x68c49e813500e6 0xad40ff82010dfe 0x1bac135853f0462 0x68c29587108347))) (q (q (w 0x31406486eb079e 0x164c1218241119a 0x17b42fc88290b9e 0x156c33f867d0d0a) (w 0x2534384828504d6 0x4b60968211073a 0x68e25c80250cb5 0x4b610889490259)) (q (w 0x260a108c39b0b0d 0xe543d542978812 0x17762f689448ba3 0x20144a2465b8cfe) (w 0x80c1d0844a8fe3 0x102c204859c913f 0x4b44a4891c929b 0x260e1c9876c92ef)))) (q (q (q (w 0x4b44bb89958eae 0x16b62d68684825b 0xd6c01982bf0c95 0x192e0dd8411076a) (w 0xcc1a8866307f9 0x6ec477864b01de 0xd4620885510a9a 0x6ec11e802704f5)) (q (w 0xd4420885510a9a 0x1e5c2a7464b847a 0x15443e8854c91df 0x192e32589528fa3) (w 0x192c37483510ead 0x2002325c12d047a 0x13544ba49538276 0x3340e085c692eb))) (q (q (w 0x90410082b500ba 0x17b4142826b0486 0x164c33e85cf0cfe 0x1c410045c78d0a) (w 0x10e24cbc27112ef 0x7a24ccc40b023e 0x17406685cb0bca 0xad41218201006e)) (q (w 0x173c142826b0b8e 0x265c34285930cfa 0xada01bc67f0bda 0xda02ec26b0236) (w 0xf940ff805d027a 0x9ac14286a50d7e 0x1a142c9867f0bda 0x80201bc2850ab6))))) (q (q (q (q (w 0x1bc46685c7907e 0x265e03788ec907f 0x64e06687db0325 0x1b4201bc949006d) (w 0x166e36186bd0b36 0x227a3edc83b086d 0x199c41b88330276 0x5ba4cdc52b1077)) (q (w 0xf120e3c1c7039a 0x267604a83d305da 0x1dfa4b4c3d512d1 0x20bc43b87490a1e) (w 0x1bc09082010be2 0x9fc39389690dfa 0x9ac483487784d6 0x14fc1ee87490276))) (q (q (w 0xe443b149078462 0x266c3c08877133f 0x5344a748778e26 0x25142f4879d0416) (w 0xf544b4853b0e4e 0x36c4ab80cc929f 0x17415b8087028a 0x1824106820b0486)) (q (w 0x17a441b879d0fce 0x241c393894504d6 0x1a7c1f2894f0ec6 0x1c4c4cd87810d76) (w 0x9ac41f408790ee 0x21dc04386fd01b7 0xde325812d006e 0x1f4a043c67d0ab5)))) (q (q (q (w 0x11c4425412d872a 0xc0e16783028c97 0x263a3f3c1350259 0x1c4102487787aa) (w 0x241e1c0843c840b 0x22a4a7c4cd0ee5 0x1ca045c3b900c2 0x14ac35c495792ca)) (q (w 0x1e860a687a092cb 0x23ca4d0c06311e5 0x23ce2958667106e 0x22524d1c28501b5) (w 0x3941da489584e2 0x269e0728076934b 0x4c0b8c13b02e1 0x57423649a9801e))) (q (q (w 0x10f41a184389357 0x26b608683fc8687 0x226a4d7c9a707f9 0x26ce2c989b1850a) (w 0x16cc03949b58d0a 0x26b64d683f68b67 0x1e424dac9b511ad 0x15141fb479187a2)) (q (w 0x177430589b0936f 0x2541ea85948bbb 0x25bc2bd870e8b2b 0x21624b7c949006e) (w 0x23de26b82df11ee 0x1c8c37c88770ebd 0x26ee20883b09373 0x1eea4dec3cf0761))))))))) (q (q (q (q (q (q (q (q (w 0xf2c1d747bb825e 0x47c0708438937f 0x61c06082469383 0x25cc2bd877e9387) (w 0xed201bc96f006e 0xeba4b9c3f9134e 0x51c22a49c5857e 0x8161388204938f)) (q (w 0x218a4e4c0250c3d 0x6ec13d49cb9216 0x14ac3e18200939b 0x119a4e7c06f0f87) (w 0xb644df49d189ba 0x19de290867693a7 0x602032c0650401 0x83a4eac15b045e))) (q (q (w 0x2624ebc20d0396 0x13dc2b949d98212 0x4d43d149db8852 0x275c14485a68f47) (w 0x4ac0c849dd841a 0x6bc133412b8392 0x3441fe41c984c2 0x9e41ad803293bf)) (q (w 0x10442a8854d04ee 0xd6c2a649e186a2 0x9dc13c89290066 0x2796171878a93c7) (w 0x48a4f3c13d0891 0xdcc1fe49e9820e 0x4044f483f893d7 0xb443d241018246)))) (q (q (q (w 0x27be240854093db 0x27c622c80831319 0x48a4f9c4ef0ad9 0x40e05f80bb0206) (w 0xf544fac2330a7d 0x27e631e843c93ef 0x241609d89050405 0x484413c827056d)) (q (w 0x27f63fe866093f7 0x27fe089810d04c5 0x12aa500c13b1191 0x9cc0ff4a038336) (w 0x9d415b4a05827a 0x172504c11f140f 0x134c2d3405d8506 0x28360af846c9417))) (q (q (w 0x1502482c06f1209 0x9fc3e04a0f88ee 0x25de13a89768f83 0x4ce139813303fd) (w 0xaba508c19f04c9 0x16742db4a1383c2 0x285e0cd8266942b 0x209a50cc5f90cd1)) (q (w 0x7fa50dc275023e 0x4da451c2731146 0x19fc410413784e6 0x15ec4204a1d8bf2) (w 0x28860e182b4943f 0x2882511c12703fd 0x25411d4a218396 0x5860ee81608477))))) (q (q (q (q (w 0x15ba512c29d0ae5 0x156a513c5730a16 0x10942b94a2981f6 0xdec2544a2b89e6) (w 0x2752517c3f7145b 0x138425449d588ee 0x15dc2b74a31866a 0x16a614785a89467)) (q (w 0x8aa51ac4cd0ab1 0x9ac3224a37812e 0x9cc09e82069473 0x28f62bb856c9477) (w 0x13c621f84f11405 0x115251fc1350405 0xed20e3c14b038e 0x1e8a49dc5531276))) (q (q (w 0xf6405c47a385a2 0xed41ec80769483 0x3bc03b4a43875e 0x98a523c3b5148b) (w 0x6a524c0f301d2 0x28fc053812d0b32 0xfe200dc06f0242 0x44404c412d93d6)) (q (w 0x11cc0ac84668b33 0x292e036844a93d7 0x15442a682791061 0xd740798032949b) (w 0x29461e683ae949f 0x114a2d2c5a50d05 0xe644f84a538fae 0x18a452983b909ae)))) (q (q (q (w 0x58411247d78fae 0x8bc29e4161844e 0x11c437049f188fa 0x295e22086d894ab) (w 0x18c0bf893f0171 0x14c4008201025e 0x199c41b805700aa 0x15629486650f3a)) (q (w 0x24fe01d83a90da1 0x236a52cc063014d 0xb041d786cd0076 0x190252dc02b0dc2) (w 0x248c2598447101a 0x296c374802b0a9a 0xb041d786cd059e 0x14ec015847b0d92))) (q (q (w 0x183c2af480d8dc2 0x248e40986c08c1f 0x2032423c121108d 0xb041da480d9242) (w 0xc6e162831a94b7 0x239437484cb118d 0x11bc3ff87df0a0a 0x231e370880d087e)) (q (w 0xfc2bd803b1189 0x1b8402c8057007a 0x15ec28f403f918e 0x1b8402c8057093a) (w 0x127425d8518893b 0x1b8402c8057007e 0x141c2a6403f91b6 0xfc40685330056)))))) (q (q (q (q (q (w 0x16402b88df0dc2 0x1b8401f880d0a66 0x1b8401d879a807f 0x1fbc36e88c70db2) (w 0xea43ea86d10c82 0x1b84406803f0ffe 0x1b2423d831a807f 0x14c36682c1007e)) (q (w 0x1ea01fc6e100b2 0xfc52d831b8886 0x23d201fc80d0056 0xea629386671066) (w 0xeba24ec9c90709 0xc6e01583b50636 0x1e6e29387c50895 0x1ffa18dc2c10635))) (q (q (w 0x20cc3e2c4490886 0xad2406c5270cce 0xc6c46048c5834a 0x14c16283189183) (w 0x1af2463c2c100b2 0x1b9418d86cd139e 0x1ba246dc269007e 0x154241828b1196)) (q (w 0x1b0c09d86c1041a 0x154c13488db012a 0x22241e284b300fa 0x231c36482c50faa) (w 0x199c33288330f3a 0xc6c366802b0a4e 0x230401f86e5089e 0x6a424681a280ab)))) (q (q (q (w 0x1f5444482970ffe 0x199c41980490d0e 0x154293866f0c7a 0xfc372831b0d9a) (w 0xa3c0d28946918f 0x9a415b82bb051a 0x12434384b30aa6 0x48433885930d42)) (q (w 0x231c36483d30d7a 0x1fbc337863d1332 0xc6c36685270cca 0x1b9402a88c10056) (w 0x199c41987c5007e 0xfc37280550a4e 0x1b9440680548637 0x232c370403f807e))) (q (q (w 0xc6c374803f0966 0xfda01fca570056 0xa2c3db4055866e 0xa3426c85588637) (w 0x15c27284568f8b 0xfc051445780b2 0x11dc0b1817c901b 0x21ae43586c29183)) (q (w 0x4bc11989130d79 0x82c0a1817f0306 0x17e42f6805700a6 0x1af41198182918f) (w 0x14c10587b70286 0x1eec45848db80ae 0x50c36686d102fe 0x14c10588c711b6))))) (q (q (q (q (w 0x17e42f6802b00ae 0x11f4361828b0cfe 0x12ec2a647bb8dc2 0xa2c3dd8558918f) (w 0x1ff443547bb8d86 0x1eee3dd886b8dca 0x238a46dc8210d85 0x132c49286e508fa)) (q (w 0x16402b86e10f76 0x237e28286e08f77 0x20a429486e50996 0x2352471c8db0cfe) (w 0x1b6246ac6e10af6 0x14a437288d511c6 0x236e46d867f1052 0x147c3ff84b310c9))) (q (q (w 0x11bc2bd8a1f09ba 0x1b8402c80570a0a 0x236c361828b0a0b 0x193e327845490cb) (w 0x21aa471c28b029a 0x236c47186d910ca 0x1eee36187bb0d82 0x20a429485050dc9)) (q (w 0x1b12282c5590cfe 0x1a142c9880d1362 0x8241db859b0ab2 0x166e3f986e50f76) (w 0x120416588f50d81 0x1b341eb86790632 0x1b4402c80530722 0x218c22982dd0d92)))) (q (q (q (w 0x157c33f806d1216 0x1fcc372859b0da2 0x148a282c5050db2 0x20343dd459b807e) (w 0x141433cc2850d8a 0x1eee147855a8a0b 0x156a3f9c80d0d89 0x149c33287ef0cf2)) (q (w 0x6ac15d46798dca 0x235428241a5834a 0x237c36c480d8cf2 0x14142658679101a) (w 0xc7e15e831e8a0b 0x21c203dc07b0769 0x15d429d467989ca 0x50c33c86e0901b))) (q (q (w 0x19e628286e9007e 0x1fca432c27d114d 0x4f422547f39136 0x10f41a182ff0b3e) (w 0x5542e980490d0e 0x29445587f30396 0x164c432822b00fa 0x19c4419882f0c7a)) (q (w 0x48429886670cde 0x1b241048143089e 0x55628286e90cf2 0x288c510858302a5) (w 0x19c441b859300ca 0x1b14135852b0cce 0x1a84343815503f6 0x251436241558412))))))) (q (q (q (q (q (q (w 0x15dc2a841cb83f6 0x9f415b82690dc2 0x29403e81cb0456 0x19c441b882f0b26) (w 0x48429886670cde 0x141437481430056 0x19e43648155002e 0xfc10c846682ab)) (q (w 0x5560aa86e50286 0x5540e5c4e50dc1 0x1ba20aac5050dd2 0x11220e5c5050396) (w 0x1fc3c54219824e 0x1a8402486870102 0x20bc18283811142 0x14b4336866f0c2a))) (q (q (w 0x1b940a28149002e 0x1b84239846f0d82 0x72c236846705ba 0x19e43648143007e) (w 0x115a0a4c1550d86 0x175c0b841558af2 0x5c0a4852d0cda 0x15c28e84730d82)) (q (w 0x55437284e500b2 0x1ba42bb85050dd2 0x27e433741498a0a 0x52437041558a62) (w 0x1ee03d83ae8293 0x12cc27284710a31 0x16402b84490dc2 0x1fac09d85050dd2)))) (q (q (q (w 0xc820e5c1490d92 0x11d436888e7063e 0xc7e02c8053122e 0x1b0423c87df0dc1) (w 0x1ba418f86e50396 0x72e0a486c90a0a 0x295401f82e908c9 0x72c27781490d92)) (q (w 0x14f201fc5050dd2 0x11ec4454149917e 0x180c49f84b30f96 0x72e28286e90cd6) (w 0x222418fc4b31195 0x1b3437085050dd2 0x141418f86e888af 0x5a4033885c863f))) (q (q (w 0x1b0422c81390262 0xc8418c847f05ba 0x112422387ff0596 0x14c22b86c9063e) (w 0x19ac36e88b300b2 0x19bc417866d0f7e 0x1b640e586e50a5a 0x1b8428286e9007e)) (q (w 0x1ea033c02b0d9a 0x153425984470596 0x1ba4015866b0aee 0x19e03386e10a0a) (w 0xadc15d81c503d1 0x1ba42ba888c8273 0x19c3dc866d0a0a 0x1b444f2887a82d3))))) (q (q (q (q (w 0x18c03786cd1162 0x8bc36182890402 0x12434381350292 0x18a401f86d90d42) (w 0x17cc03281690c82 0x4ec36080670c92 0xaec0e285f303fe 0xac2a88269056e)) (q (w 0x1b9432485930242 0x19c3dc866d0a4e 0x1ec366403f82d2 0x12cc22388890596) (w 0x199c419802b0a9a 0x1414374866b0a4e 0xc8423f89228093 0x111c22482cb0ffe))) (q (q (w 0x124364854d0966 0x14c29386671066 0x1ba4335802b00b2 0x12637286e10a0a) (w 0x12202cc833088d 0x12628286e91132 0x7ec13d85511242 0x9e0158029004e)) (q (w 0xf411988c10309 0xfc35e805700a6 0xa40a086730092 0x9a42a684b3004e) (w 0x141437485750aa2 0x19da013c0490056 0x9c2cd40298586 0xae00b8172804f)))) (q (q (q (w 0x7fa01ec11b1151 0x9c422403f906e 0x11e01380468093 0x25fa029c4e913d5) (w 0x4c4c640578d2e 0x1ee2aa896e80cf 0x13f20a4c00b0f45 0xca0b4c4fb008a)) (q (w 0x279a0e5c02701ca 0x9c49542bb896e 0xc860ef8046863f 0x15b222bc1e109fd) (w 0x13cc2b544fb89ea 0xa8c27d44fd8852 0x3ac00e80ba89f7 0x88a092c123024a))) (q (q (w 0x4d43d3450582ae 0x160e08782a68a33 0x238a2cdc13b0e01 0x61c24b4603899a) (w 0x7b60f6851a8cd7 0x15aa339c1870379 0x42c1fc467789d6 0x1a1e17583c08cf3)) (q (w 0x35233cc1130cf1 0x13e42b946a18212 0x1b060ec819c8d7b 0x12b22dbc5b10b6d) (w 0x76c0ce46c18d82 0x57a0cec4af0952 0x1b0e234862b03be 0x82c0b782b103fd)))))) (q (q (q (q (q (w 0x19243ce85d90be6 0x53409d844b0c82 0xb7c1c0830482df 0x12fe08984be8563) (w 0xfdc2ecc0e90d41 0x19061ba83ff0fd2 0xf24362c3d30131 0x1e5c25546c98782)) (q (w 0x44c49346cd804e 0x9c2b6856b109e 0x10dc4e0849c8da3 0x1b66145877e893b) (w 0x260236ec0270f65 0x30c2d546e1845a 0xf3c1d940c38b3e 0x104c20780328dcb))) (q (q (w 0x12ec256440f804e 0x1e8e11688fe8dd3 0x4f422481ab03fd 0x1ebe01387ae8f4f) (w 0xca3cbc0270f2d 0x9c3e74033804e 0x8601380208f67 0x1ec200fc027003d)) (q (w 0x9c41847b1804e 0x1f7e013887e8f9f 0x12f2312c0270c49 0x9c49644bd804e) (w 0x1fce01389288fd7 0xd4233dc0270cf5 0x9c3e84351804e 0x1ffe01388ee8fa3)))) (q (q (q (w 0x2782418c02713c5 0x9c5264845804e 0x9e0138a4e90bb 0x2312432c1451045) (w 0x15dc42e41ab8356 0x21c613b87f290d7 0x21ee2bb886b0fbe 0x9e443fc2770065)) (q (w 0x223627c856c9117 0x226646789791041 0x2286266891b1179 0x1502453c2a30d79) (w 0x22a624083d7045e 0xf0231ac2770c69 0xcbc01948bd879a 0x22fe1fc83f701a2))) (q (q (w 0x2944077835b0065 0x14340de48c19162 0x56c11348c58a26 0x236e26a8a0a91ab) (w 0xf2246fc8490875 0x13e402348e5863e 0x6cc0fa48e789ee 0x97a477c1830302)) (q (w 0x118c472466b8cd6 0x11a231c0970082 0x146a274c4e709d2 0x19d419c48ff83a6) (w 0xbcc23646758592 0x246e1528a36922f 0x239c490c441122d 0x25c47349239236))))) (q (q (q (q (w 0xa94048822891cf 0x11c17788e48123 0xed405583ae924b 0x249e0ab82288157) (w 0x24a61d9861900ed 0xa8c495c2a5008d 0x1a1e1e58686925b 0x15ba49fc4ed1479)) (q (w 0x11b24a3c84f125a 0xbcc22089250442 0x159615182a50aca 0x1af447382f311c9) (w 0x15964a385650ae6 0x1b442b284f9063d 0x1b460ae89228acb 0x5743688521122d))) (q (q (w 0x15942b1831f0da3 0x12fc0d7819e8acb 0x12fe08681fb04ce 0x17d2472c44108d9) (w 0x3144b34923863e 0xbd40498046924b 0x1f0a4a3c3c10786 0x25be1da896780c6)) (q (w 0xe924bcc2bf07f9 0x14663ea83950a32 0x1e22268c4d108a9 0xca148c2910526) (w 0x93c2a9429384f2 0x25fe4458552849f 0x1df24c0c57d0a99 0x1d124c6c70f1402)))) (q (q (q (w 0x1dda4e4c77105c2 0x1dfc4f0c7711142 0x1e041d4871293c7 0x253e4a787788753) (w 0xc2618983090781 0x279639683910e55 0x1d4c4f3c3910ebd 0x1cd406d86f893d7)) (q (w 0x282e07280d493f3 0x287e089810b07f5 0x28de0f081d90955 0x20a4526c5270ef9) (w 0x25e2414c55b0cfe 0xd4c16d424f849e 0xb042914a4f8622 0x20a6414877e94ab))) (q (q (w 0x148a52bc0370e55 0x11dc5064a5d84b2 0xc441a98388941b 0x154c2a589788623) (w 0xa9a127c24f0cf2 0x207c3444353808a 0xb8448688928d13 0x1d1c3b08773146a)) (q (w 0x1cda40fc7810ef2 0xe3c1be4a5f8486 0xf041ea89d894c3 0xafc1fb4a638792) (w 0x7840cb86c094cb 0x12b412d83fc8d83 0x3a408580d494cf 0x109449688ea94d3)))))))) (q (q (q (q (q (q (q (w 0xf1410e852294d7 0xaa40898045086a 0xffc5358113055a 0xb0416d831314d2) (w 0x93c1ac82bf057a 0xaa615f83fe843b 0x29a41ff4a6b8216 0x2e605c823494d3)) (q (w 0x87612784110439 0xf1e1e386a107fd 0x11a47fc1e111fd 0xdc4f24a6d86f6) (w 0x29c651a874e94df 0x1d54539c3910ec1 0x1d44538875694eb 0x11c0f0846c94e3))) (q (q (w 0x29de089841f0092 0x29a253cc0370e71 0x92c0de4a7b866e 0x96c1ff424b84ae) (w 0x29f621083c084b7 0xdf2535c11314d5 0xa84023842509d6 0xdf40234a7f853e)) (q (w 0x1dcc30187249503 0x1e6c3c087790e22 0x74c14c81bd025e 0x28c1574a8383b2) (w 0x29ac13b8a7f1506 0xb0415e82bf0596 0xb6c23f8471149e 0x87412787b106b2)))) (q (q (q (w 0x2a0e0cc84ae94ff 0x87412787b114fe 0xffa53fc2c1057e 0x10441274a5d94ba) (w 0x10940234a7f94fe 0x29f44f54a85853e 0x9dc2be854e950f 0xaf410e8a870f62)) (q (w 0xd6416d831314fe 0x44c5364a7f849e 0x93c2088a7e94db 0xa640fd8a1094ff) (w 0x7640e981bc9423 0x29765428a5c950f 0x9dc157813f150d 0x120452e87b10146))) (q (q (w 0x29fc127835905b6 0x87453582c1057e 0x1dda10ec24f0822 0x1cca127c771099a) (w 0x166c22542af850a 0x215e42b844694bb 0xa42535c10d1415 0x82c09887d306d6)) (q (w 0x1e74225865f08aa 0x19b433288330f7e 0x1c9c0a6852d0cce 0x1ce43c087750e26) (w 0x4c6373869f0d76 0xff21b5c2af0ab5 0x90232fc3f714d6 0xa2c38a4a7f8b5a))))) (q (q (q (q (w 0x235c2d682449513 0x5642364245850a 0x21bc39a4a8b89f2 0x76c2574a8d8e46) (w 0x9fc38c4a8f8952 0x2a4e13f87229523 0x28ba516c3351459 0x1d41d84a2f866a)) (q (w 0x267e4cf8756952b 0x1cc254bc1090791 0xa1440f4a99850a 0x258c39c481f8e6e) (w 0x1ee03d873492c7 0x156c15784cd1531 0x2a6e1428728855f 0x35254ec14d05f5))) (q (q (w 0x164254fc3fd135a 0x197a2c8ca8f145e 0x27243af4aa1857e 0x2a9632f83b09547) (w 0x140a218c0450861 0x1c92281c4a9151e 0x180c38d4aa78516 0x180e3ad87070eba)) (q (w 0x1c8a38fc28b0e3d 0x5d40f14aa98db2 0x1c4c0b7872682eb 0x20a655488289557) (w 0x2ab61bb837b08d9 0x155a557c28b0e41 0x13343864ab1849e 0x20d4225813b0e16)))) (q (q (q (w 0x2ace29586671066 0x11a55ac11f0271 0x28be4d68a2f151e 0x146a390c8210e41) (w 0x6f21b6c36d06f6 0x1d720bac19502ea 0x2ae63a88ab78722 0x231255dcaa90ab5)) (q (w 0x2a2c24548c5827e 0x154c16b887e957b 0x2afe09d870490ff 0x76e0eb81db08d9) (w 0x1ff4157c2af0aad 0x155c26687209583 0x19fc0368a5c9587 0x1d42562c2af006e))) (q (q (w 0xdec2804ac78722 0x107c21180469593 0x148c129854a9597 0x94e2a983fd135a) (w 0x1044566c2bf0582 0x2b460cc87b0959f 0x29ba317c62f0a9d 0x18bc28182db08f2)) (q (w 0x2b3c568819d035e 0x2a3c5658047084e 0xfbc1ac87a9145a 0x1c920cec2c1159a) (w 0x140e3b9871102de 0x7240fd83a91566 0x1fbc157899e8753 0xea453a85270cca)))))) (q (q (q (q (q (w 0xb2c16d847108fe 0x11c27681ec8753 0x109c2bb831103db 0xc4656687b1084a) (w 0xfc41ac821d0751 0x2b343d88acf033a 0x9dc3e643a98622 0x1f361658ab28c5f)) (q (w 0xe5437e87850261 0xb2c3e687571086 0x4c456287808263 0xb6c189847108fe) (w 0xaf41ac84010596 0xea4565862f159e 0x87456683f10f62 0x27ac098c19d0622))) (q (q (w 0x22340234311959e 0x1dfa1d4c425084e 0x293433287ef1562 0x155c26589aa8f9b) (w 0x19943f7877f151a 0xaf43be87cd0a4e 0x2b2c31781310582 0x87456683f10f62)) (q (w 0x4c60ce83110842 0xd6423d841105b5 0x180a0cec131159a 0x1dc455587530722) (w 0x180e03d8a788623 0x674566841113d5 0x1c8c0a689e28f9b 0xb6a4f1c70f0ee2)))) (q (q (q (w 0x2b3c5668a2d86b2 0x180c31787b0949b 0x108c5268481008e 0x6743e68421083e) (w 0x4c456683f1043a 0x67623d82da8263 0x2a023e6c47505b5 0x53438c4a4d832a)) (q (w 0xa144b14a818e0a 0x142c52688c4951b 0x231647a87108a17 0xaf423f850b0a9d) (w 0x1ec413b82db149e 0xd6409883ff01a6 0x142e56782bf159a 0xdf402381eb02e9))) (q (q (w 0x34c285848502d2 0xaf410e82771506 0xffc3d88a4f0582 0x2b3c15f8acd0262) (w 0xb6c23f8a6e890b 0xaf416d8313078e 0xd640988417090a 0x27ac56782bf159a)) (q (w 0xc4c15e8485078e 0xd64098841705b6 0xf1e56782bf159a 0xf1c53e8a2713d5) (w 0xb6c18982bd043a 0x2b3c56683590262 0x2a0c0518310878f 0xafc3d882c10596))))) (q (q (q (q (w 0xf1c184819d0902 0x2b3c566835905b6 0x12040ce86030262 0x2b3c566835905b6) (w 0x8741e387ad078e 0xf044f5419d8262 0xaf416d831308e2 0x10440ce813106b2)) (q (w 0x34c1ff4131959a 0x224c3bc421d808e 0xcc402343098ee6 0xc4e2718a028623) (w 0xca1acc40f1485 0xfe41fb80d10656 0x121617382c8878f 0x142e12c833107fd))) (q (q (w 0x1e4a3d6c4250ced 0x2a9c3c048f58662 0x293612785589407 0xc361e4830d0785) (w 0x269a32ac6550d01 0x81a527c3b507b2 0x25d4103c07104ea 0x20d4269855b051e)) (q (w 0x20cc34b86b30dae 0x19943f78667106e 0x220c2a949758a52 0x25d2441c411076a) (w 0x220c3a7870b0276 0x14a40988667106e 0x280409d84b3096e 0x281a4bac8690e16)))) (q (q (q (w 0x19642d385a31452 0x6ae0d584b90cae 0x169c32b87a70971 0x281c14781aa940f) (w 0x1fbc41b883509ae 0x71c33885930cca 0xd2433687bf0bae 0x199c419844b1402)) (q (w 0x1c340d5c13b0a52 0x1b6c35a86990ede 0x24640ce41c792ea 0x28a421e46b58596) (w 0x167430f8789070a 0x1ec445f470d804a 0x5400984589233 0x281e0cc803292eb))) (q (q (w 0x2462553c34b088d 0x2a6438f81fb0c6a 0x6643d44ab384fa 0x97c0688a06958b) (w 0x18d41494a0784c2 0xe1c1af4293940e 0x6ae24681aa940f 0xe141688345088d)) (q (w 0x10dc51485a70c36 0x10541af4acd8872 0xe1e25d832f070e 0x21544ba89610355) (w 0x19bc41987bf0c7a 0x6ae29486670cda 0x1c0401982790aa5 0x102c38680370342))))))) (q (q (q (q (q (q (w 0x136456684010812 0x1a94345855710b2 0x20cc3f7863d0d7e 0x149c33386650cde) (w 0xe1c17c81ab0e0a 0x71c24484bb0262 0xa4c0fd871e8357 0x156c13e80370e62)) (q (w 0xe1c29386650fde 0x12240d584bb0262 0x13c15c41ab838e 0xf64522404f809a) (w 0x4c42a983af076a 0x71c0d584110976 0xcdc24241ab8912 0x103c45f41c78886))) (q (q (w 0xe1408d843a890b 0xe1408c443b8f12 0x942ce861f0f12 0x138412d84ac804b) (w 0xa6c14c8047066a 0x4dc1d1849c8233 0x17f441b863d0406 0x82c16884d70bee)) (q (w 0x280c281814d11c6 0x1dcc371869d0e4a 0x96e388813b0eaa 0x96c0fd81190525) (w 0x1224098838705f2 0x2b4453341198356 0x11c19a84e10dd2 0x7ec14981130532)))) (q (q (q (w 0xe1c17c811904b6 0x252c24481ab0262 0x1cda08cc1ab0e22 0x3bc4a4803304ee) (w 0x4642088553076a 0x6ac3888489070e 0x187421d41198262 0x10dc2ce836304b7)) (q (w 0xe8c10142d19332 0x231409d82bb05a2 0x1b8c35c869d05f2 0xc243aa88b30e22) (w 0x1b42f6890b0c7a 0x155c0a5867f0d06 0x133438884891142 0x6ac3b981190ef2))) (q (q (w 0x155c40488828297 0x4c4388814b0276 0x1dcc08c8779099a 0x196c2ae41198356) (w 0x1c443b98779099a 0x14340d5885d0e6e 0x46426387b10976 0x28c4189821c8233)) (q (w 0x19ea0a5c443066e 0x110c19b82c90b16 0xe9403888b48357 0x20cc3fb851885a3) (w 0x235c3954309859e 0x1fbc54c855a8627 0x11a1b1c5270cca 0x235c39b415782ae))))) (q (q (q (q (w 0x1b3c1708304870f 0x52a025c0510096 0x104402a414b8976 0xe8e13582b4860b) (w 0x10ee41987e70895 0x1cac14b89990b51 0x2a6c46b849d92c2 0x155c2ad885909b2)) (q (w 0x52c281c7b10342 0x199c419885512ea 0x19943f7866d0f7e 0x1466293866f0c7a) (w 0x1fbc28c8ab30ab5 0x127228cc5270cca 0x1ca444488d90352 0x199c419885511ae))) (q (q (w 0x18f433687bf12ea 0x155c26c88590cde 0x149c33287ef0ab6 0xc1428c8054893b) (w 0x99226cc11908fe 0x9dc0cc8a830a42 0x21544ba85028a33 0x18f428c855b1532)) (q (w 0x19bc41987bf0fde 0x149c333866d0cca 0x1ec420883ef07e2 0x9442a945038976) (w 0x15322c5c5210956 0x1446197835f0a22 0x132c13e858b0526 0x12ec09885570ab6)))) (q (q (q (w 0xa4e29386650fde 0x1274189458b8a06 0x162c29386650fde 0x1efc0d5431388fe) (w 0xed407785270cda 0x12ec09883130aa6 0xd8a0d5c47f0a06 0x11fc28181ab0526)) (q (w 0xfbc1f885188357 0x6ac26c42938f62 0x3740d141ab8232 0x18f41d282970872) (w 0x19f4341845b00b2 0x1ec40d088d70cfe 0x1b8c34e848d0802 0xa1447d4059859e))) (q (q (w 0x19f42e783f90182 0x52c39b8059070e 0x6ac3a383050eaa 0x25fa0a5c11908fe) (w 0xa4c28884bb0526 0x1d52189c4bb0262 0xe1a02cc41100b2 0xa5c25c43638626)) (q (w 0x1a7409a85d10cae 0x1f5422381a90d72 0x1d521c3c06d059e 0x17b431e83871276) (w 0x1641b1867f0d06 0x1d1c0a583130e6e 0x123425d81310356 0xca202cc11908fe)))))) (q (q (q (q (w 0x102c2d1414b8256 0xa5c25c83090cb2 0x15a0d5c8890352 0x134c184840b051e) (w 0x155c2ad84b709aa 0xc2202bc8b31112 0x1d0a184c135116e 0x2362189c741067e)) (q (w 0x25d436d87510356 0x199c419833f10aa 0x19bc31e866d0f7e 0x6ae33287ef0626) (w 0x1a5c3b780570e9d 0xc4c0d586d70d66 0x199c33288330fde 0x9a44b740578a4e))) (q (q (w 0x143409881ab8aa6 0x11fc02b841110ba 0x15e02c81191582 0x1f5422384b70611) (w 0x19fc33e806d1166 0x1a743aa82cf067e 0x11fc3a386e30d72 0x15c3bc87730232)) (q (w 0x9dc1e3431380b2 0xf221b1c4110aa6 0x3941b1881f0d42 0xafc161850d076a) (w 0x11fc1fc83f70fa2 0x104402c80570232 0xf3c03b43638626 0x154c1d783b504f2)))) (q (q (w 0x104442e850d0262 0xf3c4d886fa870f 0x152c3ef43c7875e 0xf1c0ce89790a1a) (w 0x1d8421183870e6e 0x1a14485859310c6 0x10441b1833f0cfe 0x1d1c3bc84cd0626)) (w 0x11fc02c80570ee6 0x578232 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805962143481249796),(3,145138219417609),(12,1459212463857270853),(13,762655692143438047075794731012),(15,11275534473),(16,13423018121),(17,13423149193),(18,479130534139281666633646671523600431890436),(19,130306960498860),(20,8781708634412069314734),(21,10920801280799883427865),(23,131957302050973),(25,13691617436),(27,17047027771),(28,14794640053176776130566),(29,140204444623063),(30,193141617416390632146481496068),(31,27984887844),(35,13825851550),(36,113262516822174),(37,1477298332434505745),(39,21475344401),(41,1085494518957334697),(42,129207516233947),(43,76775940216085131269202047),(46,21475319839),(50,169328817414163),(51,255039223659079492821659549700),(54,3449189),(57,10182981046451145187346),(61,131953878958207),(67,27918327870),(69,103373414358607431060406296),(70,10256777031044749778962),(71,10256777044239291965458),(72,9408668240539762811033),(79,1724912746170343449),(81,15168135351),(85,990909029164458135),(92,534846016505812990894424621192),(97,65798368007487139863547262943834980356),(109,46733405413401),(128,120960977215644),(129,7969822187946138304648),(145,10805821596),(146,65289410679062857648423062),(149,1342104577746755623),(150,120960977592474),(152,129758010237125),(153,20669898787),(155,20669898793),(156,11807285334449135616032),(164,25692219484141622464217094),(165,60154260742282161122271816837945983015),(169,10846928735012546469922),(170,8120827936),(171,927842139895029918),(176,8486331036855090610326),(180,1144046262788374758),(183,56629412683817),(184,162730472685576),(186,39549320100205198233345256197312585897),(201,17614096474918247351157474233877225490),(203,8781713157803979694253),(209,32947139636540034250833924),(210,175929175679008),(211,175924880646176),(213,1062970472634286201),(214,1400997),(227,1058466323385360580),(228,855786745484386458),(229,112161730027669),(237,1040455772025512107),(244,1369121227842879528),(246,633902378027508740761337569438),(249,97318457409704),(250,131953275027628),(251,131953275027624),(252,131953275011240),(258,1387155418434011165),(259,169330495225885),(264,1787979082126901252),(265,968391031162069145),(268,195720317820963),(270,8191340770308690239662),(271,124257096229015),(283,193520221020221),(285,9150553436196930125975),(290,571990141984653338),(293,71333670855770826777927844),(295,1080992568865448047),(297,1062973771639120074),(301,7951576102227283599425978381762566),(328,118477608298068373619736582),(329,8707921671313719779515),(331,193519751372873),(340,122060489138330),(341,1121514519010992287),(343,1720503715952541823),(344,1477237307928551432),(349,23891632173),(360,56494056013015239330133498997078278148),(361,1153058407294771353),(381,170428262178854),(385,1477227411921223688),(386,129207516225749),(388,8457975277501709076924178194546692),(390,1049460773398061206),(392,120410147766430),(397,1396185709312139289),(399,140202699579566),(400,131405465313438),(404,109419962021667377538252842),(415,210015244607591),(417,23622950944),(422,128452353245149422426865732),(424,140752186941626),(425,932350138709885086),(428,8080633281519486861468),(437,1720503712999268458),(438,9445818463006825767088),(439,9445818463007429746864),(450,1513254010252525640),(452,114912791199944),(453,131955422773452),(454,131956362322120),(455,131955422757064),(465,175926021677104),(468,9445881510652829982910),(519,121510733455532),(534,139652943790294),(536,139652943757487),(541,15386354518861130285060),(555,8855513644349823500479),(557,3449173),(561,77077839584549566758051999),(578,8670969634171584471212),(594,20670750780),(606,132507057873052),(607,70730388551099427000271007),(616,1612347497383321638),(628,132507192058014),(632,1062978720179380399),(637,1153061708111470767),(638,1153061708111732943),(642,7010591510958326538409),(644,130306155331784),(645,8191340770857707856051),(647,1153058409979502793),(652,8707921659766565609626),(673,255039224175588326885526994948),(677,103916332368027),(686,210015244632123),(690,1148544913539522743),(703,8707921670763829485747),(704,229262671650852),(705,860289795624386711),(706,175925551824927),(707,1787947744971767812),(708,14794631044877875544068),(710,17180762173),(711,20670021673),(712,5152326321881675633144492078096586),(713,3547457),(714,9187446923243293974664),(716,122607761555607),(717,102265856147493),(718,14499483139698522718212),(719,14610163604140780027908),(720,1950081730946039843),(721,14942204997467551956996),(722,3137883),(723,14351918195407746891782),(725,14610172612439680614406),(726,3137851),(728,3219733),(729,14647093112288856678418),(731,2285845),(732,3252503),(734,124809469690071),(736,3449113),(737,140204444598494),(738,3186971),(739,21542436884),(742,1261048030589820950),(743,3416379),(744,1751946986573053956),(745,3252519),(747,3481897),(748,121508518387863),(750,69822948122649),(754,3285297),(757,170434436251703),(758,3449141),(761,3547445),(762,1040453574143418569),(764,3449143),(767,169878707724330),(768,3416411),(769,139654084378792),(770,8892375605649576738984),(771,2629943),(775,572017629976821792),(776,1071985919098699949),(777,11990734953972924284934),(778,3481929),(780,118761551593629),(784,2924855),(785,1582161660512826952449269436645382),(786,132507057496213),(788,3383639),(789,130857454854342),(790,1925298),(791,855786745283059866),(794,1058450378587521197),(798,3514721),(799,76775645059172752191865048),(800,631421661544606689548570247354),(801,999919528229462175),(802,7248248873),(803,1153061706769293471),(805,8892402627248079429833),(807,572017632728301606),(808,122060489154714),(809,3416427),(810,3137899),(815,990912328102264981),(816,210019204644991),(817,122608030023835),(820,28186763326),(821,896326019355865056621791903851),(825,8707709976289488437291),(826,70730499380199700800520388),(827,1153061708514443471),(828,120960977461407),(835,999917329072120009),(836,1245189),(848,102265051635863),(858,1603409575885365445),(862,1148544913472209071),(864,8707921659766834151599),(865,8560329705973257519272),(866,8006855312422963757207),(868,8191322753161133211806),(870,1071985919098437788),(872,9408911461311208415407),(874,140203907670238),(876,139654083371063),(878,140202699612334),(880,7932955736241568293017),(882,968391031027605652),(884,1085498367852232874),(911,1035927978377003071),(912,1720503712730833002),(961,8560329690579088072873),(962,972895730301067417),(963,130857723322565),(964,14462598659850004201478),(965,193132550029958606017521565700),(966,122610177507483),(967,1017933926202130628),(968,1121523315708190921),(969,1148538865957069002),(970,1148547112361484495),(971,15906726044),(972,8523817015),(973,8120729636),(974,3383607),(975,3088695),(976,544992183921860649),(977,65289927183393321821347976),(978,188180185409898270404082974724),(979,23893278765),(980,129758144454826),(981,1751918947952803844),(982,1153061708514418895),(983,130307900022971),(984,14832853164),(985,131404995747998),(986,1396172513494884393),(987,1396163717401862169),(988,3481957),(989,25636626463),(990,1148548761293119647),(991,3481959),(992,175925820317728),(993,8120664084),(994,210015244574767),(995,140203907727582),(996,140203907596495),(997,1148554810352271576),(998,9187528014428355788997),(999,16175177884),(1000,140752388325595),(1001,1769933346462285828),(1002,195718774595620),(1003,68623971403457890512896667250684116996),(1004,463909248217456660),(1005,1720568580225597519),(1006,8120655913),(1007,140753663336636),(1008,1040449725718405270),(1009,544992185599729686),(1010,2523141),(1012,1148538315932745878),(1013,1076469725167837367),(1014,66527836299334),(1015,3383679),(1016,20871340073),(1017,14832804012),(1018,2924853),(1019,3416405),(1020,1153061708312830127),(1021,5),(1022,3137657),(1023,140753260478620),(1024,8120664100),(1025,986406529182982294),(1026,2548021),(1027,1153058408234655928),(1029,1153061708514517182),(1030,140204444549336),(1031,1058466323385409690),(1032,855786745887121558),(1033,23891640361),(1034,8523817019),(1035,25301082174),(1036,8523817022),(1037,20737679422),(1038,983045),(1040,25636626487),(1041,170432825581606),(1042,1144036913717887150),(1043,66524614721568),(1044,139654621692086),(1045,990910679573176521),(1046,119860996030522),(1047,3514649),(1048,1153038615817199803),(1049,3416421),(1050,8523817070),(1051,3416373),(1052,2302073),(1053,25300738089),(1054,1720568580225490976),(1055,46733405421593),(1056,1153058409979633880),(1057,8120926233),(1058,140752186941637),(1059,25703448601),(1060,23690469486),(1061,8781695141208057897161),(1062,1153061707843354831),(1063,1153061707843297487),(1064,8781695141208057634985),(1065,1121523864993988761),(1066,2916357),(1067,25703579716),(1068,210015244574799),(1069,66527366266918),(1070,140753663393979),(1071,14361993221),(1072,71939794188723605458084010),(1073,1612349146651091017),(1074,1396185707164540963),(1075,13758865594),(1076,69827109412967),(1077,140203907580091),(1078,23624130592),(1079,210015244214327),(1080,121510330605755),(1081,968391031161823382),(1082,999919527357005982),(1083,1121518367435841689),(1084,77380144830941916288123055),(1085,140203907522747),(1086,70126220762173494508462216),(1087,8707854111820140208284),(1088,169330495422489),(1090,846779546229620799),(1091,8121057348),(1092,195720318197833),(1093,13691756731),(1094,1153061707843092655),(1095,195718774595625),(1096,14315015698961427202052),(1097,1612358492768493638),(1098,169328750338073),(1099,153937332346902),(1100,571990141984759833),(1101,175926021677081),(1102,20670013476),(1103,195733739970596),(1104,69826169856038),(1105,175942530482221),(1106,20671078436),(1107,1148544913472151727),(1108,1121513418693992617),(1109,153933574250518),(1110,175925887369241),(1111,1663154),(1112,1121517267924459668),(1113,195720251088973),(1114,210472777892553940955178254340),(1116,1612345296145539113),(1117,170428262178838),(1118,1121518367436087494),(1120,75264377018611734270156972),(1121,25637150847),(1123,140753663516892),(1124,8121057316),(1125,140203907711196),(1126,175926021685273),(1127,1441221703773937689),(1128,140203907711164),(1129,14832050201),(1130,8523224525002509721750),(1131,25636626491),(1132,66526158331940),(1133,117572721930475793989894150),(1134,120410819035284),(1135,572017631990251552),(1136,122060489269450),(1137,572017632728244265),(1138,130857387475110),(1139,9408915964910835785879),(1140,124809067028630),(1141,15168127158),(1142,1531274456545697812),(1143,72544109294885952004866184),(1144,23623073817),(1145,8120508436),(1146,140202498285775),(1147,69825901224009),(1148,8523395679380804190360),(1149,172627486793754),(1150,1612349146650828835),(1151,9445818463005819003055),(1152,27717001271),(1153,13356187830),(1154,46734143463449),(1155,193519348686880),(1156,46734143619113),(1157,3449191),(1158,3137895),(1159,3137847),(1160,1612349146650828841),(1161,169330495225881),(1162,119860189896776),(1163,1071983720075550886),(1164,1058467972921122988),(1165,9408807852129016660127),(1166,119860995883048),(1167,1153061708514156719),(1168,130857387614374),(1169,9408879927317589729454),(1170,1845887458651552692312483112730628),(1171,7010591510958125162646),(1172,118761551593624),(1173,1148531167496429742),(1174,140201558532279),(1175,11585127268431583174682),(1176,1058470171139162308),(1177,855786745484230699),(1178,1148548761561784510),(1179,8670825501939333439642),(1180,1148547113099706558),(1182,170427993694255),(1183,140203907334319),(1184,118761685819542),(1185,972895731307430036),(1186,20670013481),(1187,8523395679932774727833),(1188,8523309097),(1190,14499559723433250127876),(1191,9150639029325103300719),(1192,27918327867),(1193,8120664105),(1194,1153058409375260825),(1195,1703910586891928834940339568640004),(1196,14631485652),(1197,206724830806106),(1198,117661971996756),(1199,1153058407294886041),(1200,2883601),(1201,1144016572148334655),(1202,25234964487),(1203,10000212028),(1204,1153058408234410137),(1205,1153058408100192409),(1206,207984203502536376595909754884),(1207,990909029164195900),(1208,229262671650857),(1209,8191345281055881461912),(1210,24025817095),(1211,20670226461),(1212,120960977510554),(1213,69823149604889),(1214,995415378645057725),(1215,129757137699003),(1216,1144050660902011100),(1217,139652607492181),(1218,193520154026057),(1219,960747859315217389068165971972),(1220,990910129817288857),(1221,20670013460),(1222,136355549347948),(1223,999917878961954969),(1224,999917329071923353),(1225,1153058409375523029),(1226,139652608196734),(1227,1531274456545697817),(1228,23623016477),(1229,8120868905),(1230,1040449724912951449),(1231,139652339761278),(1232,20670750761),(1233,69824693100569),(1234,990909029164490907),(1235,10403119253),(1236,19864559623),(1237,8781690634857772146863),(1238,120960977551519),(1239,990912328101986453),(1240,175930383753241),(1241,238052790722585),(1242,8523309081),(1243,1157555411262070986),(1244,9187559534669488111640),(1245,120411020501140),(1246,990910129816936596),(1247,990910129817329860),(1248,23622557717),(1249,1414224301640876091),(1250,120960776315083),(1251,1612349146650714147),(1252,1080990367828598855),(1253,1896075923175432265),(1254,130304812990620),(1255,66526158225433),(1256,8892389116999288766630),(1257,990910129817362633),(1258,9187518980837935972488),(1259,170427993677846),(1260,100065961246871),(1261,1148544913002586302),(1262,117579473290159396143366150),(1263,990912328102273181),(1264,1080992568865447974),(1265,9372026982013318119592),(1266,117661972774970),(1267,16107880533),(1268,14966595740),(1269,16107880660),(1270,1724175665335251888982071854546948),(1271,1121515067961442473),(1272,1153058409979240617),(1273,1153061708111863998),(1274,1153058408301404313),(1275,1153058408234295449),(1276,1080966175351545918),(1277,66524614721561),(1278,102266796236921),(1279,1004406083547381919),(1280,8121057321),(1281,1144050657008746559),(1282,2523181),(1283,72846488485888830205403332),(1284,21475344413),(1285,102265185853589),(1286,616566079247609641456335503534),(1287,1121523315305283753),(1288,70729207950471510334210202),(1289,1144045709810909342),(1290,10293625490892744949764),(1291,8670825501388973662362),(1292,20871897150),(1293,8120680477),(1294,20871897143),(1295,990912328102305951),(1296,175925887361063),(1297,169328817528867),(1298,1148548761762881719),(1299,1148550411768807614),(1300,210015244001311),(1301,1148547112294277310),(1302,121510263587013),(1303,8707921672962920112330),(1305,140203907596478),(1306,1720444883825385534),(1307,1062978719843868847),(1308,7248240681),(1309,20669898772),(1310,140203907727550),(1311,20669816852),(1312,64382716206256697879199880),(1313,990909029500354716),(1314,12684820629),(1315,990909029164753048),(1316,995399983804268701),(1317,28253388836),(1318,14094393464882962882622),(1319,8117544790662820954267),(1320,1121517267924459716),(1321,227056533954630),(1322,1614002),(1323,1144030866068275284),(1324,1261089811427696648),(1325,124809335447700),(1326,1603383733200126010),(1327,94909827262544455701856282),(1328,594283158134536328401124917446),(1329,9187478466035421986971),(1330,122060556427461),(1332,8191349784654770593978),(1333,122608030015637),(1334,131406606360750),(1335,1144031967324881064),(1336,115461787773155301506318398),(1337,136353804124245),(1338,136353804877944),(1339,69823805015489279413502143),(1340,139650460352638),(1341,8670969635271498784954),(1342,1148538315999994054),(1343,1724912746170376234),(1344,7822239234750920949799),(1345,8707921672961711890605),(1346,9408843900718117511326),(1347,8707723493685574607012),(1348,837769594772381754),(1349,9408879933363896836265),(1350,1144016572147818555),(1351,1062978719843958959),(1352,954863182198333499),(1353,131953609662523),(1354,990910679572783257),(1355,999917328065093787),(1356,1035930177400258623),(1357,900822188578897983),(1358,1396172513293557801),(1359,990912328102264988),(1360,990912327766720661),(1361,1080990368769048647),(1362,8117553799512148492474),(1363,195719311499332),(1364,139654084345919),(1365,9371765736944066945092),(1366,1040455773703495846),(1367,1053942376886517823),(1368,1720507014756221055),(1370,11807285334449135616029),(1371,128657222615125),(1372,128657223483498),(1373,1720514711739875455),(1374,5172628539734807906794770336891055),(1375,116559507521573),(1376,1053968769125179513),(1377,1720503712730832999),(1378,1062978719374074029),(1379,128657088397399),(1380,9372026984762365960366),(1381,122610245099694)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2108267,get4 s2108267 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2108267 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1664198837113d 0x46625e84e3032d 0xed20cbc3910e31 0x1894073819d92f2) (w 0x1f7c189c54d0f9e 0x65412f43638822 0xf1e06a83fa870f 0x19321fdc1d904c1)) (q (w 0xa0c066449d80b2 0x154a25cc241048e 0x1c4a25ec5510a1a 0x17c03944d99076) (w 0x14a426c875680bf 0x6226cc0570f02 0x112c22a83650c26 0x3fc0e2816d02d6))) (q (q (w 0xd0c21e80a70142 0x1bf409089fb115a 0xebc031826907b2 0xe7420883b5097a) (w 0x18f42c986b509b2 0x19c441987bf105e 0x14a4333866d0cde 0x1c4c3ba86bb0dce)) (q (w 0x15c3c0848905f2 0x224409a85d08033 0x22244cc82970352 0x199c33788330c7a) (w 0x1b9c3ab88d90a4e 0x1d243c086bb0d3e 0x6602b801908fe 0x25ba0b5c4110625)))) (q (q (q (w 0x9a40b5850d0262 0x1e0400c8411097a 0x4f4184401980ae 0x121202bc8330faa) (w 0x93c41a416b8c22 0x7162be855082db 0x642be84170ffd 0xc4e40a87348613)) (q (w 0x643d8830904ee 0xc2400c81c48613 0x15343d78312838b 0x71418480190afa) (w 0x640b680190efa 0x7161ec83ae82db 0x5b600c816d0ef9 0x153a184c1d702c5))) (q (q (w 0xfe2189c4151116 0x269c4bc44858a96 0x111a25ec3b1075e 0x15420a4c4490292) (w 0x1e5c20b84d98f5e 0x5b400c877e8a07 0x5b615080468033 0x15aa286c4210ad5)) (q (w 0x1d3a288c2a1150a 0x16a63f1858b8722 0x232a2fec6c1008d 0x15b421385fd07de) (w 0x2b142bb87ad0ad6 0x232a2fec01909be 0x17f600c85fd0f62 0x18462218337145d))))) (q (q (q (q (w 0x15aa309c5770031 0xe2428d461d89be 0x187e3d8841503e2 0x17f232bca0b0769) (w 0x108432145fd8976 0x196e151856c8cb3 0x1964023467b89da 0x14343d68a2709da)) (q (w 0x141c465450d8842 0xb1c47545078ad6 0xa9434ec3ff0d17 0x289c27680470216) (w 0x6430987ad0ad6 0x1afe27680468d6b 0x187e3d884c70c3d 0x1a4c357829700ad))) (q (q (w 0x18f44b086670e96 0x1e9202bc5270cde 0xb3415d81350732 0x1f3c464844701b2) (w 0x443fd88cb0966 0x199c41980570b52 0x149c337863d12c2 0x1cec1c8873c80af)) (q (w 0x2ae435f861f00ae 0x143435a8425084e 0x184c1b185fd0912 0x251438240578032) (w 0x1d2c4cd87068b53 0x17f41c885a88bfb 0x199c41b836313ca 0x11fc35a84210a4e)))) (q (q (q (w 0x15e00c861300ae 0x15aa2a1c54308b1 0x289c15087ad0d7e 0x16a600c861300ae) (w 0x15c35f85110ad9 0x184c2d48427084a 0x12c36340578032 0x13b42b6404b8dae)) (q (w 0x16a62bb861c8a23 0x76437483ef118d 0xd8c1c887548bfb 0x642bb850d0ec2) (w 0xcd40b5405780ae 0x143614f893e82d7 0x282a309c65707f1 0x18761fc83b50216))) (q (q (w 0x29f230fca650c25 0x13fc2b9465785ce 0x41408780bc8d6b 0x1b1e13587c28d83) (w 0x190236bc2eb14f9 0x10427f464186f2 0xdd416446db8086 0x79433946e786f2)) (q (w 0x9ac1d1812f0482 0xe4438d4673913a 0x1c364f28a9104fe 0x27923f3c347154d) (w 0x270c1ff41c7838e 0x173c13583370f52 0x120c0e385270cce 0x130c098841100ae)))))) (q (q (q (q (q (w 0x3dc0c941c78f62 0x3de15a82b70382 0x90a0c9ca4f075d 0x71c02a41c18e1a) (w 0xcc406a83fe838f 0x15ca198c4170086 0x196449a470d854a 0xcc402389eb0cb3)) (q (w 0x202620880570032 0x195a151c2a30ae5 0x195e4f5830d0d8a 0x6440480410546) (w 0x1b1620880570906 0x154a1a9c04306a5 0x152c06a8809805e 0x2022386c70d01ab))) (q (q (w 0xc3432c86a1090a 0x173c0e0448587f2 0x70639a85290cce 0x12140e0826b0e69) (w 0xfe406081930e1a 0x120c00c86c514ca 0x1b220e0c057038e 0x225c37c448585ce)) (q (w 0x19bc41786598ea6 0x25403e86a18a4e 0x27ac208830d0d8b 0xc3602b84830822) (w 0x1b6c18680d507f1 0x35602b81c70382 0x120c00c84110cad 0x15c0e381c10db6)))) (q (q (q (w 0x187c4f5401981aa 0x120c06a8019090a 0x15c0e381c10db6 0x1c8c54e870e8033) (w 0x1cac44b86ee81ab 0x1c141c887068383 0x6402b877c838f 0xfdc2ec83fe8033)) (q (w 0x12163e48046861b 0x1d5a2ecc4110fa1 0x1d2232bc751099a 0x1d7236dc743099a) (w 0xc32266c763099a 0xc361e183c10586 0x11a386c9090e0d 0xb3c3a4474389e6))) (q (q (w 0x4d407b481f8eae 0x13ec152874281ef 0xf1a3a1c56f0ad6 0x241437743c7943e) (w 0xdc39587010e52 0x20ee00c8877106b 0x20ec43bc47b0c05 0x189a41dc01914de)) (q (w 0x1f4420088ed1366 0xc344dc853300de 0x6410489e7076e 0x1d4c39a877f0e8a) (w 0x6441d848108fa 0x2a6c06d86f08c4f 0x11f44f546f18e52 0x1bf241dc01914de))))) (q (q (q (q (w 0x220e3a48713120a 0x20ec18683d51069 0x20d600c88770032 0x21de3a98aa913f1) (w 0x20d423e830d07aa 0x189e31380191076 0x15bc2a6802f078d 0x2dc1ef43c78aea)) (q (w 0x14e405c40b78a7e 0x160c0828079016e 0x141c20b892d054e 0x11ec01d87c90046) (w 0x170c2ba856f03c2 0x1d4a05bc0190c4e 0x257c13e80b993f2 0x15d42b780b7090e))) (q (q (w 0x352082c6270032 0x1c3c39a87710fe2 0x2de05b810501ab 0x29ec22b837514d1) (w 0x15d42b7847d0b86 0x642ba87d10032 0xeba05bc627016e 0x104429983b11542)) (q (w 0x6600c80b706a2 0x2de1ea82330a81 0x1bca082c643008d 0x14f21a8c757136a) (w 0xe643d545078466 0x1eb427681048a73 0x332082c56b0ade 0x36c37646278b8a)))) (q (q (q (w 0x42c34e46438e32 0x15bc0f082a70d3b 0x1eb449685750b86 0x1eda3d6c5750ade) (w 0x1d2c379889b0c0e 0x8cc06a46078e32 0x14f42b7827d0172 0x1ede00c85750f5a)) (q (w 0x170c1ba8331078d 0x15bc2e187ad08ae 0x15d43db87430aea 0xe4403786f48663) (w 0x156433f85ed0402 0x145c13484cb133e 0x1ec43e781f10a9e 0x15ec3e843c7882e))) (q (q (w 0xd461e383508e87 0x2a342bd8743006e 0xf1e198801913ca 0xdbe28f836f0711) (w 0x105c3d881f10f9e 0x14f43e88235082a 0x15ec00c83c70a1e 0x1eb61698036878f)) (q (w 0x1f3c2a781b506dd 0x1ede20a84170f62 0x1edc28787ad13c9 0xcc400c83c70e86) (w 0x27c453743c78af6 0xf1e198857b078e 0xf1c28787b70fa1 0x5fa00cc57b0032))))))) (q (q (q (q (q (q (w 0x14ec11a831702c6 0x138c28f81b70a7a 0x1ec43db81b50a2e 0x15ec46384bb0a9e) (w 0xc5c1ee853a862f 0xc5e2bd88c70f6e 0x1be43a289050e1d 0x1d0e14280b8878f)) (q (w 0x1bd23d6c2e70781 0x16b447d47d1919e 0x1dfa2aec2850aba 0x1cd2198c3310032) (w 0x644f545ad8e86 0xf542d683308e87 0x6600c8743061a 0x1bcc4fd827d1465))) (q (q (w 0x178455a8072861b 0x1e9c09a85390b5e 0x164c419826b12a6 0x199c41b889d0ce2) (w 0x274198c3990a56 0x8043568691061a 0x14ac333883704d6 0xa14538430d8e96)) (q (w 0x19943f7830d0eae 0xc3600c87550a56 0xb422d7c01914e5 0x1e9c09a87439166) (w 0x1abc3ae839f0742 0x1fdc41983910d9e 0x14ac33388370fca 0x199c41b889d0402)))) (q (q (q (w 0xc342d7826b0a56 0x28cc276892a861b 0xe862bb87c90ad6 0x267a186c30d13c9) (w 0x14ac33287ef11ae 0x6418685a914ea 0x643be430d93ca 0x46c413430d861a)) (q (w 0x6ec01342838506 0x16be20883ae804f 0x23023f8c23d1519 0x44c54248278376) (w 0x15653d8054906b 0x29da08cc02d0231 0x10425f483b8882 0x1b4627c86d0897f))) (q (q (w 0x2aea0c9c4110325 0x222c475489f8aaa 0x964b08024915b 0x11c0ec82c30961) (w 0x15ac215804908da 0x13bc21f89f3109e 0x209e0138826916f 0x146241dc2f31075)) (q (w 0x44c25f45198986 0xd5e1ab838a897f 0x21b21c5ca910c0d 0x12cc2f8854d0c7a) (w 0x27c43828645128a 0x9ac37981210716 0xf743e5438b8af6 0x11f4283460788f6))))) (q (q (q (q (w 0x133c03345078af6 0x1ba43a844cf8732 0xfbc3d881af099e 0x234435f845900ba) (w 0x1efc52986090a9a 0x17bc2f488370966 0x141c38289451472 0xe2c303873b05c2)) (q (w 0x15ec348874b0d96 0x218a267c427084a 0x27c439d83170cae 0x15ec01b847d05a6) (w 0xb4c48688d685a7 0x1d2c267838b0eae 0x22044a286ea85a7 0x28e40e3431784d6))) (q (q (w 0x20fa1c5c54d0966 0x11c37a893f04fa 0x109c212826b0722 0xe243e781ec899f) (w 0xe2c20a84170f62 0x7b621284270af2 0xe2e39e826b0e19 0x133c303850703d9)) (q (w 0x1f420f6c30d05a6 0x9a434285930722 0xd444cf85510cc2 0x15ec4f887f108fa) (w 0x7b401b8507006e 0x7b64f2830d05a6 0x7fc100813512d9 0x7b60f689ea85a7)))) (q (q (q (w 0xc364a288051539 0x1d6a1a8c5790a21 0x145a0f6c1ed0b16 0x1bf2267c51d0a12) (w 0x17f449f45099102 0x7b60f68a748a23 0x58a28ec22d124d 0x6060c2818103a2)) (q (w 0x105c44587cf0a9d 0x6162bd885d082a 0x5b20e8c52503da 0xcdc258458b853e) (w 0x13d40cd84430bfb 0x182619b821c8c0f 0x27aa189c3130a99 0x7ec31641d183a2))) (q (q (w 0xb3c09d8a4a8caf 0x47608e84388d7f 0x1c3638c8a811045 0x1f2e21382a10add) (w 0x67a3e8c1fb0445 0xfcc13141c98392 0x95445783fc900b 0x20164028a8284ab)) (q (w 0x20fe04a88e90145 0xa4c2bf486d87aa 0x15144ef42938c22 0x18b419b82930f2e) (w 0x140e28183128527 0x120429d42938526 0x8c40b048af87a2 0x60a0b0c1fb012a)))))) (q (q (q (q (q (w 0xb0c1fb418383aa 0x27641ff48bf8782 0x23061e083c30586 0x154c462c32b1115) (w 0xcfc557425384a6 0x233e526871f149a 0x5d2476c8970dd9 0x15141ff81eb04b2)) (q (w 0x11c20a87b1115a 0x22fc16182ef0126 0x1dda0bac3c10786 0x233c33e8653092a) (w 0x5e405f48ad849e 0x48c31781eb0496 0x105c3d883f100f2 0x78a0bcc23304a6))) (q (q (w 0x61c0bd817704b2 0xc8c24b80bf07fa 0x22b43bb80790202 0x5e4259802f0a8a) (w 0x2b2c467867d0ca6 0x27d429181750846 0x744119885310da 0x8343914079849e)) (q (w 0x154c1af888a817f 0x15240ca82648203 0x8320bac7b107e2 0x19fc2fc87230516) (w 0x1e4474807d119e 0x7443bf886d02d2 0x5844f140798526 0x1e614981d100f2)))) (q (q (q (w 0x5860fd82990a09 0x8bc0b08acb0b79 0x28a0bcc1d10146 0x151c335417b8b7a) (w 0x9540f141958966 0x6542a9827703f2 0x1ddc2ab867d0ca6 0x15041e281750436)) (q (w 0x7ec24382c50a76 0x74456582990146 0x50c4f04175849e 0xc720cac2990fa2) (w 0xb0418c41f98582 0x7e429a831306ae 0x7c0518175032a 0x1dfc0e88acb083e))) (q (q (w 0x5e40bd88e9077e 0xa4c0b481d10146 0x114c3b8417580f2 0x19fc485824f02f3) (w 0xb740bdc77f119e 0x23042118099078a 0xa4c0e8807902ea 0xdf420a838e80f3)) (q (w 0x11c163817587ee 0x28c1e883c9012e 0xb14565822f02c2 0x586051822f02c2) (w 0x1f5422381a90f49 0x21544cc8745059e 0x1d4c4b083951166 0x93c4ba88fd0eee))))) (q (q (q (q (w 0x16fc419888e832b 0x1c3c0908017014a 0xf220d4c7450df2 0x28c0d4807d058a) (w 0xa6456541a983a2 0x1ddc45081430456 0x5843a981a9077a 0x1dc41ea816903f6)) (q (w 0x74403c83d10efe 0x18f40ca41618526 0x19fc341806d1216 0xf443918771119e) (w 0x1e43bf816103a2 0xb1425840798526 0xf140ec81e10586 0x1dfa0b0c0950a3a))) (q (q (w 0x2b2c0b081698b5a 0x5860e880790032 0xab40ec81e10bf9 0x55c11382290a42) (w 0x107c1178161077a 0x74403c80190846 0x586441875682af 0x8c442941958b5a)) (q (w 0x7440ab8487032a 0x8bc4f7415780f2 0x25417383c4832b 0x1e42d683d10353) (w 0x65453c81d102ae 0x74403c815707a2 0xf1404a816882af 0x19fc485845305ba)))) (q (q (q (w 0x1dfc12787711562 0x55e03c815703a2 0x1e40ab83d502d1 0x28843c4415783a2) (w 0x17e42c9820b00ba 0x19fc33e86850876 0x1d1446b82cf11ee 0x1b7c35b869b0e46)) (q (w 0x1dc439a8a9304d6 0x1e40ab877f0ea6 0x86e24080b683b3 0x1e40e881d910ee) (w 0x238c38a415782ae 0x1e430141d98e02 0x4bc0bf407982ae 0x1c7c2ad41578286))) (q (q (w 0x15ec4f8417f9586 0x95653183fe8497 0x7ca149c18500f1 0x75628f851503aa) (w 0x8aa0f9c3fb04c9 0x46402342ad8a42 0x15ec46387b107de 0x64211841f00f2)) (q (w 0x1c0208cc1d10526 0x19fc39587290d7e 0x25a40b082af006e 0x7442bd824b0a1e) (w 0x46608c829300f2 0x1f3c073868b07f9 0x1cc2189c5510a9a 0x132c53c803703b2)))))))) (q (q (q (q (q (q (q (w 0x11f42a781b50a36 0x1ec43db83890f9e 0x143c1898415082e 0x107c03c81190af6) (w 0x1e60e882930032 0x46647d80f70481 0x9520ecc3d113dd 0xa7422b87b306ea)) (q (w 0x170c281856f0f96 0x108400c84210aea 0x41200cc1d100f2 0x1e421080190af2) (w 0x10c304401983a2 0x65c38d41058082 0x746243853a832f 0x1d020dcc1b90281))) (q (q (w 0x28c0af42558db6 0xdd41b884648527 0x11a41908464853b 0xfe416180d30627) (w 0x1e5c2bf431987ee 0x1e5c0cc8804863b 0x105444587b1082e 0xd7e2808a0c86af)) (q (w 0xd5c16483f30c5e 0x110400c43758f62 0x11940ef850087df 0xc441fb41df88d2) (w 0x5d21f9c0450086 0xb6c37382f10622 0x640228043082a 0x28c1798a6282eb)))) (q (q (q (w 0xfee1fc844105b7 0xbcc154837503bd 0x11041ab80a305b6 0xf4422081748553) (w 0xfec15482f50782 0x1e3a0bac01913d6 0xb0c18942a985e2 0xd5e410871885b7)) (q (w 0x77a0bac18502e9 0x105c1ff831d0586 0x77e291831904b2 0xd7c0f081dd08d9) (w 0xffc20b831d0586 0x148c051825907f2 0x19542ac41df83be 0x77c00c4259892a))) (q (q (w 0x119a0efc3ef02ea 0x12618980490f66 0x5d40ef850b0a45 0xa4a0bac18507de) (w 0xddc1bd846508ee 0x5d400c8045155a 0x7260e4826683bf 0x99e21a82f30625)) (q (w 0x1f32149c32b07f9 0xfd412982c906b6 0x222a129c01907e2 0x18bc13187b10526) (w 0xbcc41d81db04a6 0x5d41338047086a 0x108c4f541db8032 0x5d60ba81df03b6))))) (q (q (q (q (w 0x76e1bb837b08c9 0x8320bac18502e9 0x7a0c2c67f0bf2 0x7e41e28541015a) (w 0x5d200fc2ed07a2 0x1192056c0190882 0x170a0bac4f705e2 0x77e00c80ad09ee)) (q (w 0x11a0fcc29f0d79 0x6405681f903be 0x13e4174862a83bf 0x11c14f888c84a7) (w 0x77c21280190aea 0x15d43e541df815a 0xb6a0efc0ad03be 0x21145234267853a))) (q (q (w 0x16ba149c4110aa2 0xa4c1ed829d908a 0xa9c2b4869c8527 0xb6e1ed89f4854f) (w 0xba615f82c10961 0x60e02383210305 0x14e218ec1fd0c59 0x110c0b5435f826a)) (q (w 0xa4a0b5c42509e6 0x24402343758aea 0x24645384f708c2 0x15b21f8c4410145) (w 0x1fe402343fb8aea 0x11040ba821c8877 0x87622088ea82eb 0x181c0b586dd0c11)))) (q (q (q (w 0x115e19b865e82d7 0x2632230c59b0899 0x119c08081590966 0x158c023844104ce) (w 0x15a41d44501871a 0x109c1ba85010876 0x10ea1d4c411084a 0x109c1d484e50aee)) (q (w 0x34c18843a9884a 0x10ee1fc83f70623 0xea61d481f90822 0x109c15e84410625) (w 0x5d2280c3a9084a 0xea428081f9057e 0x1adc29c875e82eb 0x9d43bb82bb1122))) (q (q (w 0x1f94419896f147e 0x18f44b08667106e 0xcec3be85270cde 0x9740f181eb0992) (w 0x2374291810100c6 0x110454582c307fa 0x122c0ac84f9071a 0xdd414f841102ea)) (q (w 0x2a2c36e41018dba 0x122c08082bd0582 0xfe2080c17506ea 0xaa402380d30822) (w 0x5d608081f90882 0x5d40f1c2bf11c1 0x406208886b0202 0x5d622082a9008d)))))) (q (q (q (q (q (w 0x2372080c16b0201 0xaf4161816b8cbe 0x11040808375157a 0x5aa0f5c4110dba) (w 0x4041898267057a 0x11040f58427084a 0x7ae220846682d7 0x5aa154c4f902b2)) (q (w 0x15dc1b1416b8822 0x23aa0b5c16b071b 0x2d42b9845d0122 0x16bc46e861d07c2) (w 0x5ac1fb82bf0202 0x18742b9409186ea 0x24620880908753 0x154c13487c30ef9))) (q (q (w 0x7f43c1898d0966 0x18c22082c30a46 0xafc1ba86d511ba 0x2440b5810107ee) (w 0x7e418840918822 0x40621083f907ee 0x187a0b5c4210751 0x4040b5845f152e)) (q (w 0x10841fb83f9057e 0x23d2080c4110122 0x7e43de80470822 0x104418c416b8842) (w 0x10840b584f70882 0x200a080c0910202 0xafc309810905e6 0x24421083f707f2)))) (q (q (q (w 0xca048c4110202 0xb241fa832b0c5e 0x16bc1f080750dba 0x109417b837511ba) (w 0x1df2080c0910842 0xdd443f84b3110e 0x4044bc80d10596 0x5ae41885508203)) (q (w 0x2632080c8350201 0x4bc2a984b30302 0x20dc100820304d2 0x1df424185270cce) (w 0xf840558521044a 0xf8405a80b3075e 0x10841da83af00c6 0x2440808375106a))) (q (q (w 0x2ce20881010582 0x1df439a826b12dd 0x60605983750203 0xbde2a588090cc5) (w 0x15342a8802f1399 0xbde17b89788623 0x104405984270302 0x2a8c22940b3871a)) (q (w 0x1efc3b885730996 0xf3c14f85270cda 0x16bc30980e500ee 0x1041fc809111ba) (w 0x39605983f7057e 0x184c276829f0ae5 0x2cc1fb82bf0082 0x396059843b01ca))))) (q (q (q (q (w 0xfdc07282bf0201 0x10441c683750166 0x17642bb877c81cb 0x2ce07280b306ea) (w 0x150a072c6070db9 0x294c030808906ca 0x185417087e30602 0x149c332866d0f7e)) (q (w 0x20dc3f287230ebe 0x19b430a804b0cce 0x92423040898a4e 0x12a425884b3030e) (w 0x188c290822d01fe 0x50c0e6822b0452 0x441cc836508b2 0x1f8c1808a5300fa))) (q (q (w 0xb2c1fe80c105c2 0x274208865f11ba 0x185433385cf1066 0x149c332866d0f7e) (w 0x12c044875f0412 0x1dc4293866d0c2a 0x104432f88dd0596 0x104455283e10e8a)) (q (w 0x159c2b180e5066e 0x2cc1ba80910842 0x39c077819c8097 0x12c2a685510f2e) (w 0xdd43be80b30822 0xc14059404b871a 0x64c317404b8096 0xa7c02582d506b2)))) (q (q (q (w 0xb641ac4089805e 0x154c445827704f2 0x22636e80890096 0xed452180ef1011) (w 0x152c40440918096 0x109c17b80908167 0xd0421b40898112 0x10440444101868e)) (q (w 0x60614f83868113 0x2420c9c1c512e5 0x2240f140918822 0x39422b40898122) (w 0x226044841111ba 0x104404481930095 0x12e1c6804b05aa 0x2902044c47100ad))) (q (q (w 0x12c4f54091803a 0x1d120c9c42101cb 0x2cc54f419d9112 0x71623982a88167) (w 0x1d5439587dd0e09 0x1ca42cd88d883c7 0xe2a17bc7370553 0x78c17b84210722)) (q (w 0x64c0e2850d0096 0x7140448252838b 0x14340c940898326 0x133c0e9893e838b) (w 0x15c27684250aee 0x4e20f1c1930112 0xd7c19885e10242 0x164c41989450576))))))) (q (q (q (q (q (q (w 0x20dc100889d0ce2 0x1cac135852b0cce 0x94e34886ad0ea2 0x12c0e281ed0722) (w 0x12e217bc0890842 0x17141cc8539031e 0x82c0f781568603 0x1e740e3801d113a)) (q (w 0x19943d086f5106e 0x14ac13f89cf0cce 0x15dc32d871b04d6 0x1d2c396875b09da) (w 0x7140f682f70096 0x12c044805703c6 0x21e202bc1930842 0x210423584cf0616))) (q (q (w 0x15e423781dd03a6 0x13b402b801906a2 0x15e212804b0326 0x1442044c04b0ea5) (w 0x15c0c984f50aee 0x55e008862280af 0x21d202bc0570db9 0x110423681938586)) (q (w 0x13b42bb8570838b 0x12c02b829f0ea6 0x12c2d48252838f 0x12c3aa875300ae) (w 0x13b43e341c7838e 0x71e1c881c683a7 0x15c0fc81d30ee1 0x71c0e9875e83c7)))) (q (q (q (w 0x60c38741ef80ae 0x120c05780b11222 0xf0436480990e46 0x10422982dd0fd2) (w 0x132c022805703f2 0x1efc0f7829f126a 0x15c0e9852b0cda 0x25432c418383c6)) (q (w 0x19bc417875f03c7 0xc84115807d0a56 0x74c0c18a2503f6 0x71c02080450096) (w 0x1d7a0c1c29f00ae 0x7740e241c7838e 0x10402b86bd09f2 0x64c3f441c58306))) (q (q (w 0x19943ce820d00fa 0x1cd43918a930a4e 0x15c0c181c70082 0x1fa403e81e28307) (w 0x132c025845305ba 0x19b43df87710546 0x60c293866f105e 0x74c02b81c7038a)) (q (w 0x74c3be418380ae 0x1bea0c1c18300ae 0x13e42e1419381b6 0x15c02581830032) (w 0x71616787468307 0x12c1f98a2d02e9 0x15c36a80e482eb 0x71e1c886ae81cb))))) (q (q (q (q (w 0x74e51987c90b15 0x5440f483010bc1 0x9ac50d88a30746 0x1cac13f820b153a) (w 0x173c3ce859303a6 0x199c3328671106e 0x1d3c3a987190a56 0x12c1f286910d5a)) (q (w 0x1f2c24241d380ae 0xe440e941dd8aee 0x22cc45a41d381ca 0x9fc17d88a3029e) (w 0x164c4bb81dd0e5a 0x19c441988370f3a 0x1d6c29586670cca 0x1abc3a5871b0ebe))) (q (q (w 0x12c0e986930d9e 0x74e072818300ae 0x74c3ae804b158d 0x7760ee877c83a7) (w 0x15c02581d303da 0x1ad20e9c0e50306 0x24ac51941e3925a 0x78e02b818303c6)) (q (w 0x15c0f187c913d5 0x39607281d30096 0x62413780cd048d 0x1eac2c388910b92) (w 0x15140cc84ac8313 0x15ac19a87931232 0x16a404441d389e6 0x2261c8805701ca)))) (q (q (q (w 0x15c07285a90ebd 0x226c37940898112 0x1f402586a081cb 0xffc16188030126) (w 0x224519804701a6 0x60c0b680570306 0x24642618ac483c7 0x1cd445d872283db)) (q (w 0x1f429486650f3a 0x78c02382f31006 0x24d402b8a3309fe 0x1fa20f1c1830112) (w 0x13fc0f188e705e6 0x60c04489351466 0x19443f441e380ae 0x78c085c10f0216))) (q (q (w 0x15c0448183008e 0x164c3398734821f 0x199c33888370b9e 0x1ec42a485450a56) (w 0x24e445b827d0cf2 0x43c0f685a9008e 0x78e02b81830112 0x7be02b81ed1205)) (q (w 0x43a0fcc49f136d 0x1fb439841ef83de 0x39654880e484a7 0x70407288bb11d9) (w 0x19c43ce882f0b26 0x24c29486650cde 0x11c0f7880300fa 0x12c044818303da)))))) (q (q (q (q (q (w 0x91a072c10f00ae 0x12bc060818704d6 0x7e416282c307fe 0x94c33385cf0ade) (w 0x25c3f482dd0a4e 0x24d4265804701ca 0x22408781ed03c6 0x152072c0570306)) (q (w 0x15c072810f03da 0x10c1e9817480ab 0x1c62072c2f50782 0x834476410f841a) (w 0x19bc3ce882f021e 0x60c07285290cca 0x1f44ed827d0096 0x15c02a82f50fd2))) (q (q (w 0x88447240e58112 0x13dc3f480e5021f 0x15404489db05ea 0x2c4477870e81cb) (w 0xf044888143015e 0xde43b884550fd2 0x120c0c189350996 0x394293866d0f7e)) (q (w 0x15404480570f92 0x6841678742815f 0x1ec40a7869b0e8a 0x13c22c89750802) (w 0xdc43bb877107ee 0x9f402b87c905ba 0x13c2f587e8809f 0x164c3a980af04fa)))) (q (q (q (w 0x20cc3fb87bf0f3a 0x199c33686650ce2 0x39402587230a4e 0x15c02a80890f92) (w 0x13c1e986d6809f 0x2302027c0550112 0x1b22057c04b07c6 0x15c02780af05d6)) (q (w 0x13e02a80430112 0x28941bc86c50fd1 0x15404487c90096 0x2e2057c057009e) (w 0x21d41b887e9012a 0x2bc320893504fa 0x15c3e48043009e 0x13e02580550112))) (q (q (w 0x199c2e782490e69 0x9f425681870a4e 0x28ac0e980c10a8a 0xcd427e880f0f2a) (w 0x15c3e4804f09e6 0x24d2027c0550112 0x21d202ac64106a6 0x15c0ee40af86e2)) (q (w 0x246a058c04f0306 0x28cc3be40e588c6 0x2240c180470216 0x2ba085c04f00ae) (w 0x2540c940438086 0x9f402a80430fd2 0x15c0858641126a 0x1cdc02587550112))))) (q (q (q (q (w 0x11a021c04f0162 0x15c2ba884d0306 0x13e02580430032 0x170c0ef8183054d) (w 0x15bc02782a50096 0x10e02b80430aea 0x52a025c18f0481 0x1bba027c5db0c2e)) (q (w 0x1e6439140559102 0x2260e2875480af 0x832057c0431051 0x1d5a058c0fb01f2) (w 0xe5c3af40f98726 0x1072085c76901f7 0x10c21a414b86ba 0x14841644175885e))) (q (q (w 0x64e08881748307 0x4720e9c30f0045 0xb7c3c5411d880e 0x11f42bd899283bb) (w 0x7b615e88bc83c7 0x250404cc0990222 0xb6c11781ef9252 0x25020fcc3cd0a7e)) (q (w 0x10444d74221879a 0x87c0be42479376 0xb416081f50282 0x1cd210fc02100ee) (w 0xabc34285931362 0x1e1c051877f0df2 0x87c1d885450582 0x78c31f8433008a)))) (q (q (q (w 0x25c0fc85350aea 0x91c23b82210132 0x7b41e68481057e 0x5e204bc3cd1252) (w 0x2a0a0bcc67f1216 0x1514481817b058a 0xb7416182bd14a2 0x146418e417b8aea)) (q (w 0xb43c6843306e6 0x7b409885ae83db 0x2fa0f6c02d0f2e 0x19fc2fc80bf9552) (w 0x24c0f6877f119e 0x5ec1e283c100fa 0xca0bdc575079a 0x2944458807505ae))) (q (q (w 0x8a20bdc17b0fe6 0x10cc2ca82ab02ee 0xddc30c85af13d2 0x2544c882130442) (w 0x14d423b809702f6 0x7e42ba81e3079a 0x26604c8220812f 0x150411783cd03dd)) (q (w 0x5de04b80b7079a 0x5ee13585c70f81 0x616410828b0309 0x1c720f1c8f10de9) (w 0x1fc454441ed8516 0x10c4ac41ef92c6 0x208438d41f9933e 0x1d5c44c872a843f))))))))) (q (q (q (q (q (q (q (q (w 0xc6a123c7190de6 0x94e410867f0bf2 0x52a137c18d0481 0x2b448a414b805e) (w 0xa8e3a4839d0de2 0x4461df81110625 0x72a152c7970aa5 0x72e1d783b106b6)) (q (w 0xeba153c1210df1 0x251438442db86b6 0x7fc18b8abe85bf 0x73c2ad42eb84d6) (w 0x83c35342f78aae 0x492107c0110026 0x263c04a87a3020e 0x37c4ab401d803a))) (q (q (w 0x4d40018a3f03fe 0xc063f7886e824b 0x56c239843f13a1 0x12a41618464860b) (w 0x11cc26e843f0976 0xf0c17683e2861f 0x76c18943198792 0xf1408883c083b7)) (q (w 0x1c4c54e87388627 0x11a18dc7750e4e 0x213c2b7888d0856 0x1da218ec84f0b16) (w 0xcc63a983218726 0x77c190434183be 0xd1e1c9871c8643 0xe544518a150119)))) (q (q (q (w 0x10e4090811b041a 0x1a244cc829712c2 0x17b42fc863d0b26 0x208433f86830d0a) (w 0xd1c15189830516 0x27dc45783b70496 0x211c41042a38076 0xa8c38c86f30eae)) (q (w 0xa8e12589f70076 0x10041a0834792b2 0x4cc2c4435183be 0x4ce2e485cb0b0e) (w 0xd661a8857b0ea5 0xd641a8857b0641 0xd4615f85908643 0x222c2bd841910b9))) (q (q (w 0xa6614c8a1686b3 0xd6e40986210f69 0xd9627084e3008d 0x1fac11581090391) (w 0x18c46e437183f6 0x7e41cb82010eda 0x20dc1b8873904d6 0x1e043b1852d0cce)) (q (w 0xaf402983050496 0x11a4179846709d2 0x14e239815b0882 0x5d2125c477016d) (w 0x25f42a7430586f6 0x191c02343718a9a 0xc4a1bac4fd09f6 0x11d4176879106f6))))) (q (q (q (q (w 0xc8413d431387a2 0xc420c835503aa 0xdc2018c57b01e6 0x6d41b783d707de) (w 0x3cc29d80310066 0x7562bd854d0a9e 0x11a4291821503f9 0xc2c1b8804300f2)) (q (w 0x6d428f836f07ae 0x14ec01880331116 0x15342a780f30a7a 0x1bfa018c1d50af6) (w 0xa5451a41d58b1e 0x14ec1ea895883fb 0x131c3f987b1046a 0x8562bd853d0062))) (q (q (w 0x20b2185c3930e55 0x112432485f305d6 0x268c38242eb8276 0xbac190c7010dd6) (w 0x982175c3d102c2 0xbaa1aac1fb1422 0x1fcc3d884b30076 0x1fcc3d88959098e)) (q (w 0x8541aa89550a76 0x9c3e780e90af6 0x3a601884bb098e 0x8562b681130ad5) (w 0xbae2aa803b03f1 0x10042bd834701d1 0xc426387f30f62 0x15602a872a81d3)))) (q (q (q (w 0xd1e1da82c111d5 0xc42a8862505d6 0x15ec074885d13e2 0xd56321871485d7) (w 0x286210ec21d00f1 0x156c4ca438b83de 0x1b4c09980cc871b 0x91c201840901fa)) (q (w 0x17b42e78055125e 0x26541aa867f0cfa 0xe34030801103de 0xa8c1c5820d103a) (w 0x256413480d90a4a 0x7bc10e899506aa 0x15444f8850705d6 0x3a442e80310f9e))) (q (q (w 0x189442e83470af6 0x27c401880e90aa2 0x9a432240558af6 0xe5c38340618aa2) (w 0xd8c0308709019b 0xc429d83cd0966 0x18602a857b01d2 0xc2a06cc2850e5d)) (q (w 0x11041334133850a 0x1e41fe83f90846 0x15541ef813301b2 0x39c42e81ef12aa) (w 0xc43e780e90aa2 0x1554030857b0a76 0x1841ef853a80f3 0x8744ac40d98af6)))))) (q (q (q (q (q (w 0x155442e80d90462 0x15ec29e80e900c2 0x4ce378873a81b3 0x164c46683170ddd) (w 0xb3c22386490be6 0x87451c872a843b 0x3641ea81330642 0x9a442e84b300f2)) (q (w 0x15401880e90aa2 0xc6030857b0a76 0x1e61ef803b02c1 0xc403c83d503f1) (w 0x1842bd853b00aa 0x1e61c9874e8063 0x1840fc40d98eca 0x15ec29d803107a2))) (q (q (w 0x4cc2aa8a6e8267 0x14ec030803107a2 0x15ec074885d00aa 0x156108859e8063) (w 0x18637f89490e4d 0x3a62bd83590fbd 0x11bc2bd83630031 0x5864ac81338062)) (q (w 0x20dc1cb82df0e5d 0xe5c384421d8c9a 0x3a410e82e11172 0xc423e813302c2) (w 0x8741cb871c843b 0xe5c3b2421d8266 0xc42378133043a 0x1c1c186875a843b)))) (q (q (q (w 0x11f410e872d0e36 0x584074803108de 0x1cf41cb873e82c3 0x4cc018847b02c2) (w 0x20dc452854e82c3 0x208c1ad85f70966 0x1d2409d814d0516 0x87638187170e82)) (q (w 0x4ec0b882fd0895 0x17dc419814d1172 0x91e2fd87bf0bae 0x11f412388210e25) (w 0x17e433f803b0062 0x7542c6881284cf 0xec10e82670dfe 0x11f4237847b02c2))) (q (q (w 0x20dc419857b0062 0x3a438241d58bee 0x1c2401b87010726 0x1ed4099803108fa) (w 0x2aaa10ec03b0516 0x87418d80e9103e 0x11bc0b0803b08f6 0x1c3210ec03108fa)) (q (w 0x4cc38e80e90726 0x1c52133c03108fa 0x874393826700c2 0xec0ea803108fa) (w 0x3a403c406182c2 0xc423781330eca 0x1e44a4873080f3 0xec030870b0eea))))) (q (q (q (q (w 0xc423e846f02c2 0xac4041806680c3 0x185441780a502e2 0x4842f785f10bae) (w 0x1cbc3b28945002e 0x1c2434a86f70da6 0x19e1cb83990e7e 0x51c0f3806b00a9)) (q (w 0x5c401580a7059a 0x1ee42eb882f0896 0x251409085ef0be2 0x1cb437a80170276) (w 0x1abc39e87070eb6 0x19c34987590d9e 0xc423d846f08fa 0x1844b580e90266))) (q (q (w 0x85c52a402b8af6 0x25ac494853f0442 0x18401583cd0af6 0x1bcc1c986f68057) (w 0x1cfc1c9873a80ab 0xb3403581a280c3 0x112c0538137067e 0x17042f687ef1026)) (q (w 0x10e431d863700da 0x48452b885d0802 0x1b2c348813b002e 0x11ec030803b132a) (w 0x25a402a846f01b2 0xac48e857b12b2 0x19e018847d0266 0x19c3ea87f51225)))) (q (q (q (w 0x18423e891d0276 0x25a402a803108f6 0x4cc015857b12b2 0x1c6450e870c80ab) (w 0x256401d847d132a 0x11bc099802b01b2 0x208a033c0550062 0xe4c38e814d048e)) (q (w 0x18406c805500ce 0x256401d8995123a 0x11ec237847d0056 0xdc2015c1330062) (w 0xc72018c54f10ce 0x52c018403b8aea 0x13d402340318622 0x10a433b405589e6))) (q (q (w 0x19e2ba88b680c3 0x202203cc29303bd 0x12f2041c077148a 0x215c44f40d98822) (w 0x21fc05184b301d3 0x26ec03a82cb0582 0x1dfc20883db075e 0x2ac2099c0430056)) (q (w 0x18ac12789c902f2 0x10c40ba8ac906ee 0x25e415f80d307ee 0xf5c3af808311ba) (w 0x4cc06c83cd0a66 0x104401580430efe 0x26b405940d980f2 0x10444bc802b057e))))))) (q (q (q (q (q (q (w 0x104404140b381b2 0x16bc1ed88dd0056 0xbcc31540838166 0x10c05686028167) (w 0xac04189ea81b3 0x4cc12580d88267 0x1c8a06cc0830032 0x362099c77f030a)) (q (w 0x2b40b440d98056 0x364021802b0106 0x21f40d981408107 0x76401080ad93aa) (w 0x212a06cc477045e 0x8cc50741378626 0x8bc056414187b6 0x47c21e40ad88ee))) (q (q (w 0x7e00f8136828f 0x1e12024c1130091 0x4ca0a5c3d505e6 0xbcc1e2813380fa) (w 0x4da0b0c14b07aa 0x23aa09bc4750882 0x11040b0814b0076 0x5c61cb876882c3)) (q (w 0x5840bcc75f0086 0x7560b089e68367 0x7fc0ecc9010bd1 0x1d415242178276) (w 0xf6c04184111376 0x85c1348171043b 0x504387877f0ebe 0x5860b081b30ea6)))) (q (q (q (w 0x2ec36080750245 0x1c8a05dc225017a 0x50403d816107e2 0x6cc3bf81d50ea6) (w 0x1cd418085e8817b 0xb64134888b0402 0x26ec2d7821d00c6 0x15d43bf83970ed2)) (q (w 0x1ffa091c72307ba 0x15320b0c5510836 0x58413b87af0fe6 0x48c14e81708367) (w 0x20c0b8412387ba 0x15d43bf807b0cae 0xf74091896b032a 0x21ca091c3b713d6))) (q (q (w 0x1934054845905ba 0xe4c3a985810dca 0x5bc03c82cb0ed2 0x1c8c06a814d0276) (w 0x2f43b8895f0a7e 0x1d7c10d870f07ba 0x74c42940798246 0x8c40fd87850176)) (q (w 0x243c3da40a9812a 0x1dc43918aa91576 0x16404340bb8efe 0x8943a9827d0276) (w 0x25411881fb0152 0x86c38783dd0176 0x1dfc05e81230ebe 0x1dfc03d80790aea))))) (q (q (q (q (w 0x1d7c10d80790aea 0xf6c2a040798246 0x35604a822080f7 0x1da410e85470261) (w 0x8c42a0896b072e 0x35606a875f07b6 0x3541ed85af02e1 0x165404b80228247)) (q (w 0x8c42a0807913d2 0x48c3af8619131e 0x42a04bc0d507b6 0x3561ed81770b5e) (w 0x1c3c1ed89a10765 0x15d40e8412381aa 0x1dc40a6820b0db2 0x48a098c7230e1e))) (q (q (w 0x2f409885f7106e 0x35404b83db00f2 0x2ee2ba80ba81ab 0x48e03a84130761) (w 0x3ec2aa81330441 0x121a098c0d5012e 0x27d203cc079017a 0x4c43bf80790aea)) (q (w 0x2ec387407987b6 0xe5c3af80b71326 0x1e603c8097017a 0x10443cb844306a1) (w 0x10c06a80bd0106 0xf6c03c87690246 0x25e1c9875280f3 0x2f403c80190661)))) (q (q (q (w 0x2de18f83c080f3 0x1cd205dc0790df1 0x7ec14c40bd91ae 0x4c6015877e81ab) (w 0x9ba099c3cd02e9 0x161c3e985ab0522 0x5be0158734829b 0x720b8c0690405)) (q (w 0x10e200ec22d07a6 0x48441e41959452 0x16609a805883a3 0x1a0e9c3db00ed) (w 0xd141d2830700de 0x17442cb88910696 0x222409d813d026a 0xf2003c2cf0f36))) (q (q (w 0xf621b8439068a 0x76a06bc10901ad 0xf141e080930882 0x75601b816e8213) (w 0x76e0ae82ad1355 0x85e239815b08d5 0x114a10dc9710bed 0x15ba0e6c459039a)) (q (w 0x3bc131416d82da 0x15b414f831e843b 0xdfc21b42218ad6 0x236c2ab4225880a) (w 0x20c018422f8f76 0x20c08542338aea 0x15d432d831f048f 0x99e3bf84cb0b86)))))) (q (q (q (q (q (w 0x8d43a981330a7d 0x99c10a8079078e 0x15d4214847508ee 0x132c3bf85c3048e) (w 0x121c0bb82328267 0x1dfc2ba82210266 0x8d429f41338996 0x99c099848107a2)) (q (w 0x91c03c877f0aea 0x8bc08e89868267 0x18e433e817303ce 0xf3409d85810baa) (w 0x2ec387875f002e 0x11dc35b869b0dbe 0xe5c12784750e8a 0x20c3b483930ea6))) (q (q (w 0x42a00bc7770266 0x5c12784cb0166 0x264c05c41338106 0x9f42ba80790442) (w 0x132c021810b07f6 0x5e00b81330efe 0x2e61e682c10765 0x1ea099c3770b85)) (q (w 0x1241fd407b8462 0x16641e240498b86 0x21fa0b9c3cd117a 0xec41d780750f2e) (w 0x856208855283cf 0xeca110c4d90a99 0xec2118c2d500ee 0xb541d74233894a)))) (q (q (q (w 0x1340288154849f 0x14641c80a4809b 0x134371802b0dbd 0x29618f8946809b) (w 0x13bc23281330091 0x12aa024c477087e 0x1daa099c1ad0372 0xee20aac7690056)) (q (w 0x216a0d6c011002a 0x4e35c8013002a 0x4c0dcc02b0d6d 0x4409080508027) (w 0x19ec18f4011801e 0xbb41e9810880a3 0x1e7c107410988f2 0x54181420f8a5a))) (q (q (w 0x175c4d4400f801e 0x6e435c85290cda 0x99e0dc8964802b 0x71c084800f0d55) (w 0x4c359866d0c2a 0x99c00a86a50d5a 0x71e00886a2801f 0x3e0dc86b9001e)) (q (w 0x149c33286290359 0x6e435c80950d5e 0x6b60dc86b9038e 0x460dc80110d71) (w 0x23540fd88d70d51 0x1fbc00886a3045a 0x1acc0d685290cca 0x460dc86b90026))))) (q (q (q (q (w 0x4600880150d49 0x3c1e786d10149 0x1ae40e380130d66 0x3e00886bb0372) (w 0x1aec02183970d61 0x83c00786af0022 0xf12007c1b90d72 0xac391401181ae)) (q (w 0x564e5867e8027 0x167206bc04d1121 0x1342cf41ad809a 0x71e02685a28373) (w 0xe2107c04d0b11 0x169a01cc00f009a 0x16aa133c04d001e 0x1e22137c00f009a))) (q (q (w 0x1eaa148c00f009a 0x3c2c34293801e 0xa7600787d28533 0x2532002c00f0009) (w 0x3c2e842a3809a 0x13400789dc855b 0x13400787d68563 0x8460078210859f)) (q (w 0x30e026800f0185 0xbae007804d11b5 0xbb6007804d1249 0xb46026800f05a1) (w 0x96a012c00f0049 0x6a12dc00f009a 0x3c0a4401b801e 0x1340d14149809a)))) (q (q (q (w 0xb4e00782d28347 0x55a17ec00f0a71 0x3c1af4157809a 0x13400781888603) (w 0x3c02689ec8313 0x3c02681dc8607 0x496026812483bb 0x536007804d0299)) (q (w 0x8be007804d045d 0xf6007804d0079 0x1e007804d000d 0x35a007c26701ad) (w 0x189c06b404d8526 0x6e2183c11f0236 0xc2e1f68211080e 0x67c4d688c513fd))) (q (q (w 0x27fa0cfc041081e 0x103c0cc8a830376 0x41419b8443135a 0x222c2638552820b) (w 0xcac25f80af033e 0x104404189ad07f2 0x3d2057c10501a6 0x235c38040f580ea)) (q (w 0xb6450341058e26 0xe1a0cfc419098a 0x22a401041bb950e 0x6f43f940ad815a) (w 0x2a543cb430d8aa6 0x10a434343138a8a 0x58e0208162862f 0x1f8423884e70221)))))))) (q (q (q (q (q (q (q (w 0x54a088c64b0bea 0x5d20a9c26f0ba6 0x552022c0450082 0xc6e4ad81558a4a) (w 0x179a18ec5b904dd 0x106c3e74321838e 0xbbe17789308657 0x277a198c2cd01ad)) (q (w 0xa9620882a5066e 0x1a603480710099 0x1ed2038c1d702bd 0xbdc14841d78436) (w 0x208438b421b8f76 0xd461c981548697 0x3621aac4d70435 0x43c1e440d98296))) (q (q (w 0xbcc1e4410f85ea 0xc7c0b642f591ce 0x832030c91f00c2 0x134c3b7416d80b6) (w 0x1fbc0ca435990b2 0x656337863d0cca 0xd6e3b9802b0ee1 0x23340dc805b0b65)) (q (w 0x19943ce88a3041a 0x20dc10086710b26 0x2c415b420d8cce 0x164c332879d0512) (w 0xa1c10540b18ce2 0xe4c3aa415182a2 0x12b4126854e86bf 0x13ac25d87c906e6)))) (q (q (q (w 0x936150829f008e 0x1dca14fc87110d5 0x11c418a871103ae 0x23fc28b838908fe) (w 0x75e392827d09da 0x840b1817d0911 0xf3c1e5823906de 0x1dac1cb87610786)) (q (w 0x160c08986d50086 0xcac1a981d7008e 0x58e1b687c88227 0xa7c4338113125a) (w 0x1fcc0db81b50656 0x1d8418f8a328227 0x1dac51e84ed072e 0x1842089c1130086))) (q (q (w 0x6d620882a50a8e 0x6de22c81cd02a5 0x1d920dac1b50365 0x73626584e514a6) (w 0x9041b0818d02ad 0x15b413e892d119a 0x15dc1cc83b9039a 0x199431485cf0eb2)) (q (w 0x9ac338859300ba 0x35a0abc2090cce 0x12cc18084470202 0x228c15a81e502c6) (w 0x20dc31e8593113a 0x199c33786711066 0x1a54135852b1436 0x19ec18f87590e5e))))) (q (q (q (q (w 0x9f40aa876b0aee 0x92080c3a1125a 0x226c0d383430502 0x24416f40258242) (w 0x18c4e080250dee 0xb8c44e82010e7e 0x20dc31e859305c2 0x19bc33881570e9a)) (q (w 0x9ac29583910cce 0xc143b38193020e 0x15b43b284df09d6 0xc7c3ac81011016) (w 0x1dac34a867b0742 0x96397857702aa 0x28840f482fd0bc1 0x228c15a812702ce))) (q (q (w 0x1e742c9889d05f6 0x199c3328671106e 0x9fc34a87590a56 0x5543b5826b0e3a) (w 0x7a42f285ba8123 0x59c510805b011a 0x22ec45182b51136 0x9438e827f05f6)) (q (w 0x80446b805d0eda 0x1fbc3ce8593113a 0x199c3328671106e 0xedc294872f04d6) (w 0x1db2080c1550ed6 0x19943f788d7004a 0x1dac08080910a56 0x1d32012c72f02aa)))) (q (q (q (w 0x8f401240918722 0x86410540258ed2 0x41e14482908203 0x29b2093c08104cd) (w 0x205c18d415783c2 0x15dc126856c82c7 0x26640a4416789be 0x21840cc87f28327)) (q (w 0x69a0e6c553034f 0x2420d3c1b30a8a 0x15dc030875910f6 0x1db4012872f0ed2) (w 0x1920b1c1630123 0x225c151808f04e6 0x22ac032808e83af 0x51c20641e184ea))) (q (q (w 0x7b20f2c385086e 0x94397816307e2 0xcfc3b341638122 0x24418d86650fde) (w 0x8ea11cc1630eca 0x54c115822302ca 0x9f40f6828b03f6 0x21643dd80250e5e)) (q (w 0x2440b187650f8a 0xc6c33287ef02aa 0xd240d141ed8286 0x8643d389c10f36) (w 0x22a10cca3f026a 0x7b40a98759059e 0x20842ab84510432 0x20dc41986950ab6)))))) (q (q (q (q (q (w 0x19bc31e86290cce 0x1f1442c826f0b72 0xc6c33287ef0f76 0x1dac0b187650122) (w 0x22e11c848d02aa 0x1cbc0fd862d0471 0x22c411871d004a 0x24418d86650f3a)) (q (w 0x51c3f380d6804b 0x9d4100408b886e 0xd0c21c80d701c2 0x3860f881bc8123) (w 0x3820a3c7f3049d 0x7aa0a9c2770332 0x11cc02985570996 0x14e33287ef02b6))) (q (q (w 0x156c2ab83551531 0x48408f807282ab 0x1ce413581390402 0xa7400285b502aa) (w 0xe4c108839b0bc6 0x19943f78667106e 0xbb2002c6710b26 0x174064814d044a)) (q (w 0x1c9c13588fb0ef6 0x7bc2ad8739061e 0x4ec082800500a6 0x173c005813d026a) (w 0x18f433287ef0cce 0x14ac33885930cde 0xc9426d8494800b 0x19740dc8225096a)))) (q (q (q (w 0x19bc31e86670ca6 0x14e192804c8017 0x1cda064c1310f01 0xac07d410582de) (w 0x58e0418155804a 0x74e1d781d30769 0x7ae08d828f056d 0x7e23a80d9003d)) (q (w 0x1d4a0f6c3930049 0x1d4a0f8c02b06a2 0x77c0f842198056 0x6f40dd81f683bf) (w 0x6ee13b84c30332 0x6ec11880a902c5 0xf5c09f8147005a 0x77c0fd802b1152))) (q (q (w 0x148c16089288153 0x121c03d81df03f6 0x1ee05481df0056 0x1ec0bb865702c5) (w 0x18b40b1407b83be 0x77c0fd807b079a 0x2a62e280d680f7 0x1ea056c1410159)) (q (w 0x1ee0fd85230882 0x6ca02ac0551425 0x6d40aa41418aea 0x22f42c5843282ab) (w 0x15425882c30666 0x110c12b81550556 0x1560da807b0c5a 0x18d20aac2e90769))))) (q (q (q (q (w 0x1b3402a80330a42 0x6d602a81551492 0x6ee1ae834f0959 0x21820aac155036a) (w 0x29240dd87971116 0x269c10e41b580aa 0xafc1d783db00ee 0x55402a85210962)) (q (w 0x18b20aac62d036a 0x103c023812d04ba 0x2be0cd8199015e 0xe5c3ad87d90e0d) (w 0xebc184853702fa 0xb9415e82f10042 0xe3a010c01305ba 0x840c1837d05aa))) (q (q (w 0x7d4216813300ea 0x6cc0d387970982 0x1ec031802b07f6 0x2bc012819b0332) (w 0x18b4128852100aa 0x2982010c1550946 0xb5c01583fb085a 0x154057818305aa)) (q (w 0x4b60aa84a30c5a 0x4b415e87f30769 0x8601081550332 0x4c2096c3db03cd) (w 0x1ec01583fb01d2 0x60c16584b300aa 0x3a631681550946 0x4b4075809b0229)))) (q (q (q (w 0x69c3cb842d076a 0x11c07482bd07f6 0x2bc0cd807b0042 0x18b412e825100aa) (w 0x94402a81cd02aa 0xca010c1550c5a 0x12a43c3832d0c32 0x3ae1ae82da81d3)) (q (w 0x5cc03a87f31379 0x3ac0198619057a 0x148401083cd01d2 0x1ec0aa81990c5a) (w 0xb452481ca8043 0x128441382630f2e 0x3a61e6802100aa 0x2a0c3d482c30021))) (q (q (w 0x66412f82630a42 0xf3407482770023 0xafc54140eb80aa 0x1fcc528412d8a42) (w 0x3ae075803305ae 0x2dc049837b0865 0x2a3c1e283c10246 0x110c15f82bd02e6)) (q (w 0x3a407583cd0c32 0xec2074c02100f6 0x11a075c02d0fe6 0x3b40c1811506f2) (w 0x2a3c2168553074e 0x12bc057862d04a2 0x110c07583db0136 0x3a403d80550042))))))) (w 0x9b8282 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,9372031459217350811685),(3,881516078767467093850547519492),(5,65804432571767144817624442097174282244),(7,23576857594774246886965252),(8,4787230563570185563709720277393564),(9,16711598134),(10,1724939137335353417),(11,136905305702511),(12,136904634491092),(13,93097618669853277230931972),(14,968384433085554841),(15,1121523315238314167),(16,1121527164871286971),(17,13423149193),(18,1785946),(19,15906611389),(20,8781708634412069314734),(21,2040049),(23,131957302050973),(24,9445813958307351265466),(25,13691617436),(27,17047027771),(28,220457316237342),(29,1148554809681043643),(30,106389493930669485815332868),(31,27984887844),(33,2089179),(34,14967029935),(35,13825851550),(36,1148554809949610153),(37,11585037197538614534179),(38,2804103276281033015300),(39,8032730504883912151203065933168679),(40,9445881516150388089015),(41,264946674236677399775751061508),(42,1121525514127270075),(43,131953610186873),(44,27985092643),(46,21475319839),(47,1243039678521868309),(48,1153061708514386107),(50,169328817414163),(51,1148554809949610199),(52,3136288790293841616900),(54,3449189),(56,100067035119783),(57,10182981046451145187346),(60,16712073369),(61,16711639223),(65,16712024283),(67,27918327870),(68,1117009269243183173),(69,14316276876185371508740),(70,10256777031044749778962),(71,10256777044239291965458),(72,14316258837595190198276),(75,16107864155),(76,9187446939738451656856),(77,5050904370040059760217421843218580),(79,1724912746170343449),(81,15168135351),(82,9408879927867479539865),(84,1274560478940725252),(85,990909029164458135),(86,1121523315103948969),(87,1058466323251028139),(88,207261968818207),(89,130857454854359),(91,1148536666665304238),(92,1121521116215156884),(93,16712073240),(94,210022828556415),(95,1396255538569199638),(97,980472087971674499862600310788),(100,17046683768),(102,117659019206696),(106,1058448729051619482),(107,1747438439814627332),(108,1121523315238166697),(109,46733405413401),(112,72846488341756047795757220),(114,77077839584549566758142111),(116,1121525514261668027),(122,66498779238544706291056793),(123,435579043755315770397467999638603014823954),(124,139652204839003),(125,16107880539),(128,13135477955743474704419),(129,7969822187946138304648),(130,12483231802),(131,1765453939111026734),(132,1040449724912836761),(133,16107913430),(135,71939609662749818377199799),(136,8892371099301170553033),(137,633902378285785682938703618168),(140,435613604007794057115843484379836900933650),(142,193520153632793),(146,93090387505628592942022660),(147,14351918200356623032343),(149,1342104577746755623),(150,8707921657017786589357),(152,17047691390),(155,136904701567177),(156,11807285334449135616032),(160,1148554809949462715),(163,118761551634604),(164,1603340846676279314),(165,1121523315238166681),(166,52174369245522320932986849164718653444),(168,170431214968879),(169,72846488553432927064891556),(171,16040845503),(176,140753260683452),(177,16712024278),(179,140203907702971),(180,1144046260976042136),(181,1153042465181704379),(182,1396149973036474387),(183,16711630906),(184,169330495225875),(186,122609909481630),(187,136903627808937),(188,17114726614),(189,32439284269076),(191,1720503715952509055),(192,9408686257138100986029),(194,8523276310),(196,52174369275237717579019856487664205828),(201,1603474988638838802),(202,207266465415199),(203,117661972742198),(206,1603413422161887317),(207,1085484621943619785),(209,4021867631413578399748),(210,175929175679008),(211,71939757232197707773739195),(212,972895730502394009),(213,1062970472634286201),(214,1769956437951479812),(217,140753260683451),(219,886396200846194710691126198302),(220,1783467236833591300),(224,10331131546663133855766),(226,1117002666804420677),(227,1823999633479925764),(228,8633932013241554550938),(230,71939794188736249976029371),(232,1720568580225490969),(233,1121517267790102684),(234,139654688358568),(235,534975061757315995620540598449098203537412),(236,20737679415),(237,71939609554649681814216854),(238,255037713608641146354984435716),(239,16711844027),(240,762655699263944317619381968921),(241,1585384726779887702),(242,871614976599831573951188402248),(243,8670960625323062288537),(244,1369121227842879528),(245,175930383761439),(246,1785941),(247,139650460467263),(248,16711893204),(249,846779546229661850),(252,14363033726),(254,14093884488297558270007),(258,1387155418434011165),(259,169330495225885),(262,933432179867572989856397361156),(263,1805985234970443780),(264,218259165298692),(265,968391031162069145),(266,129757070663868),(267,8892402627246200119465),(268,16711843924),(269,215529915670606),(271,1720492717614555222),(272,140753260740795),(274,193520154042445),(279,213880648228971),(280,972894630990545048),(281,1387229646006427708),(283,193520221020221),(290,571990141984653338),(291,136905305702614),(293,1121523315238051993),(297,69824827285529),(298,9371999958214516793416),(300,4685968450062046019646),(301,118487717244435602417975342),(307,213860246470686),(311,217708537167902),(321,66524480495647),(328,215509513912350),(329,213857293451268),(331,193519751372873),(332,218255339962372),(334,216056316706820),(339,16107372577),(340,7379535391381609160762),(342,213860716134404),(343,1720503715952541823),(344,1752070684584370198),(349,23891632173),(360,841827035144198526891075059716),(361,93090387433562202072825860),(373,1751970081485447198),(374,27505866567068587129004036),(375,1058470171676106948),(378,9408915964911305810103),(379,25636626479),(385,25692219515670119061798916),(386,131406606549150),(387,27203635044604887640981508),(389,856682013052117772811733516292),(390,8707822572877443842212),(391,132506923622569),(392,1153053461707456698),(393,9482693936205509861529),(395,1148536116775346377),(396,74961924211786391649190038),(398,153387106943006),(399,140202699579566),(400,1373639670742876164),(404,109419962021667377538252842),(408,14315002201907514277892),(415,210015244607591),(416,136905305522363),(417,23622950944),(419,990909028493607060),(421,1720485021033160776),(422,128452353245149422426865732),(427,1720491618102927444),(428,14094366441079263060047),(429,15436021862),(431,136353669906523),(434,132507192090782),(437,1720503712999268458),(442,1153061708111732919),(464,140203907596471),(483,1080973873007231061),(504,15503679671),(557,3449173),(590,24092778532),(594,20670750780),(614,9371999949412451016790),(616,1612347497383321638),(632,1062978720179380399),(644,11364338347281776025660),(686,69826370822170),(690,1148544913539522743),(704,229262671650852),(706,175925551824927),(709,140201558532283),(713,3547457),(720,1950081730946039843),(722,3137883),(728,3219733),(731,2285845),(732,3252503),(736,3449113),(737,140204444598494),(742,1261048030589820950),(743,3416379),(750,69822948122649),(758,3449141),(764,3449143),(767,169878707724330),(768,3416411),(770,8892375605649576738984),(775,572017629976821792),(778,3481929),(786,132507057496213),(790,1925298),(798,3514721),(807,572017632728301606),(809,3416427),(811,15772115127),(816,210019204644991),(820,28186763326),(826,70730499380199700800520388),(836,1245189),(858,631421964218832994419017760942),(862,1148544913472209071),(865,8560329705973257519272),(867,8120655892),(870,1071985919098437788),(876,139654083371063),(880,7932955736241568293017),(882,968391031027605652),(884,1085498367852232874),(911,1035927978377003071),(912,1720503712730833002),(962,972895730301067417),(971,15906726044),(972,8523817015),(973,8120729636),(974,3383607),(979,23893278765),(980,129758144454826),(982,122060287959241),(983,130307900022971),(989,25636626463),(990,1148548761293119647),(991,3481959),(993,8120664084),(994,210015244574767),(999,16175177884),(1002,195718774595620),(1005,1720568580225597519),(1007,140753663336636),(1008,1040449725718405270),(1010,2523141),(1015,3383679),(1017,14832804012),(1019,3416405),(1021,5),(1022,3137657),(1023,140753260478620),(1024,8120664100),(1027,1153058408234655928),(1030,140204444549336),(1032,855786745887121558),(1033,23891640361),(1034,8523817019),(1036,8523817022),(1037,20737679422),(1038,983045),(1040,25636626487),(1041,170432825581606),(1042,1144036913717887150),(1045,990910679573176521),(1047,3514649),(1049,3416421),(1051,3416373),(1055,972895729562869913),(1057,8120926233),(1060,23690469486),(1064,8781695141208057634985),(1066,2916357),(1068,210015244574799),(1071,14361993221),(1073,1612349146651091017),(1074,1396185707164540963),(1076,69827109412967),(1079,210015244214327),(1080,121510330605755),(1085,140203907522747),(1087,8707854111820140208284),(1090,846779546229620799),(1091,8121057348),(1092,195720318197833),(1093,13691756731),(1097,1612358492768493638),(1098,169328750338073),(1102,20670013476),(1103,210022828523647),(1105,175942530482221),(1109,153933574250518),(1113,195720251088973),(1121,25637150847),(1123,140753663516892),(1124,8121057316),(1125,140203907711196),(1126,175926021685273),(1128,140203907711164),(1129,14832050201),(1130,8523224525002509721750),(1131,25636626491),(1135,572017631990251552),(1144,23623073817),(1145,8120508436),(1147,69825901224009),(1148,8523395679380804190360),(1149,172627486793754),(1155,193519348686880),(1157,3449191),(1163,1071983720075550886),(1168,130857387614374),(1169,9408879927317589729454),(1174,140201558532279),(1175,11585127268431583174682),(1177,855786745484230699),(1179,8670825501939333439642),(1182,170427993694255),(1185,972895731307430036),(1186,20670013481),(1188,8523309097),(1191,9150639029325103300719),(1192,27918327867),(1198,117661971996756),(1203,10000212028),(1205,1153058408100192409),(1207,990909029164195900),(1208,229262671650857),(1211,20670226461),(1213,69823149604889),(1215,129757137699003),(1216,1144050660902011100),(1218,193520154026057),(1220,990910129817288857),(1221,20670013460),(1222,136355549347948),(1223,999917878961954969),(1227,1531274456545697817),(1228,23623016477),(1230,1040449724912951449),(1234,990909029164490907),(1235,10403119253),(1240,175930383753241),(1242,8523309081),(1245,120411020501140),(1246,990910129816936596),(1247,990910129817329860),(1248,23622557717),(1250,120960776315083),(1251,1612349146650714147),(1257,990910129817362633),(1259,170427993677846),(1261,1148544913002586302),(1263,990912328102273181),(1265,9372026982013318119592),(1267,16107880533),(1278,102266796236921),(1280,8121057321),(1281,1144050657008746559),(1282,2523181),(1284,21475344413),(1293,8120680477),(1296,175925887361063),(1297,169328817528867),(1306,1720444883825385534),(1307,1062978719843868847),(1309,20669898772),(1311,20669816852),(1316,995399983804268701),(1324,1261089811427696648),(1325,124809335447700),(1326,1603383733200126010),(1327,94909827262544455701856282),(1333,122608030015637),(1337,136353804124245),(1340,139650460352638),(1343,1724912746170376234),(1357,900822188578897983),(1364,139654084345919),(1368,1720507014756221055),(1371,128657222615125),(1376,1053968769125179513)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2108267 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xafc2538a490769 0x26e02a80210136 0x26c07780f10aa5 0x152449b87f28137) (w 0x3b60d981e701d7 0x3b2057c0af0f51 0x15404d807707b6 0xb5c096803281db)) (q (w 0xed407581b281e3 0x18b404d80ed01e2 0x1ebc131409b80aa 0x8402a809b0942) (w 0x33c1b2810a8137 0x127c04d80e913be 0x1e5a067c7970042 0x18b412e80cf1492))) (q (q (w 0x155a067c0550136 0x50409883ed0b4a 0x9401084cb0802 0xc8c05780c103a6) (w 0x110c06784af057e 0x8604d862d04ba 0xafc0108a491349 0x110c12e80cf095e)) (q (w 0x77c04d80550c5a 0x1560af89168043 0x92046c5b70119 0x84041809b872e) (w 0xac0ef81770ebe 0x33e0108162815f 0x3a61e680990765 0xb340dc807f0531)))) (q (q (q (w 0xaec05f88651412 0x1b643878745088e 0x164c3bb869b0176 0x19fc342806d0bf2) (w 0x8400b80af0aae 0x4dc03d80130262 0xac01082470076 0x33c1e682328077)) (q (w 0x155c33f85ed04d2 0x15d4098802b002e 0x77c44584190a9a 0x5e010803b0966) (w 0x110417986750781 0x10640108083075a 0x5c01d84b30aa6 0x1b0a03fc1df079a))) (q (q (w 0xf341d980b9057a 0x26401181028173 0xecc05c84750a6a 0x2bc03d83cd00fe) (w 0x12cc2a9841b0a9e 0x3ec0ef803b002e 0x840158083004a 0x8e0bb81de802f)) (q (w 0x15d440380790469 0x278c011834100f6 0x84011801700f6 0x20c01280fb0056) (w 0x75400bc02b0042 0xc2c20283ec8043 0xee02180248047 0x25ea03dc0430135))))) (q (q (q (q (w 0x1ec064407f850a 0x2ec135875f00fe 0x1ee00b816f0a4a 0x106c118407f8056) (w 0x15d44b583750622 0x1fc1e6802b002e 0xac010880d090e 0x1fc0bb83cd089e)) (q (w 0xbd42e140838432 0x4c204cc07f0aca 0x2b438780990bba 0x5bc3b880bb0ea6) (w 0x20e041802b002e 0x52c06c801f078d 0x7e015808300fe 0xe7400f801903d9))) (q (q (w 0x18c0bd401f8106 0x1e405d80e90242 0x4c015801702de 0x15d40184013803e) (w 0x10c009802b002e 0x5a2018c049003f 0x4c018824b0056 0x19c00f4017802e)) (q (w 0xac3b880170042 0x113c00c81f0802f 0xac03d8013002e 0x10cc1b0803c8027) (w 0x24c1e089d7110e 0x18f44a182bd00fa 0x1a7c332866f0f3a 0x10041e789bb0192)))) (q (q (q (w 0x1fcc0d086e50596 0x32200bc6fd137a 0x5e00b80198a52 0x14c0dc84b50931) (w 0x1dec0c3839b0422 0x943f9815301c2 0x9a413a82150aa6 0x8043e78713025e)) (q (w 0x1d44798203147e 0x194c502801700c6 0x1a7c00c8667106e 0x5e3bf86fd0192) (w 0x7e10982c50145 0x5e37e80170e4e 0x1b32010c2d50591 0x3cc13d81af0886))) (q (q (w 0x15dc463816709be 0xfb2015c4bb11a2 0x101419e85850196 0x17242f181b903d2) (w 0x4f40a8839b0422 0x1e743008a01026a 0x112433885930cca 0x14a43338833088e)) (q (w 0x10e05480ca8063 0x4e408f812105a5 0x12609a82110bc6 0x19e1cd83931002) (w 0x1e63dd82f704cd 0x1bea03dc0130915 0x4c3aa407f8026 0x24e00987608107)))))) (q (q (q (q (q (w 0x1d1a04cc01307c1 0x4c3be409b8026 0x2b600987248153 0x15f2057c0130ef1) (w 0x4c38840b98026 0x2fe00989808177 0x280a065c01314bd 0x4c53940cf8026)) (q (w 0x3a6009898c81b3 0x222075c0130389 0x4c18c40898026 0x3c6009835e81db) (w 0x253a079c0130225 0x9ac53f40138026 0x254116822681f7 0x85c16288508207))) (q (q (w 0xffc012410b88e6 0x245c0ab83c88227 0x2354114852105e6 0xfdc012411582b6) (w 0x45604a81148247 0x452096c41913a5 0x110c1774115845a 0x3600683028263)) (q (w 0x1812004c00900d1 0x409240698212 0x49619780248003 0x92099c3370049) (w 0xcd40124137883e 0x52e21180248283 0x920a9c4150049 0x34c01241558822)))) (q (q (q (w 0x346068802481a7 0x920abc4170049 0xff4012415b87f2 0x57e1f28338804b) (w 0x1a20b1c3e50865 0x28842684069933a 0x15dc02883a082cf 0x51c26181cc80a3)) (q (w 0xf2c2c5888b02d3 0x11a0b7c317025a 0x276c2b986bd01ca 0x159408740e58aca) (w 0xea087c92d09ee 0x3cc46541738726 0x15dc0b980830fbe 0xbb20bbc0a90966))) (q (q (w 0x173c12088fb031e 0x12d440e828512a2 0x5ee0648105096e 0x5f62e780c50485) (w 0xfb406380c5001d 0x31626984d5091e 0x9220c1c3eb0491 0x101c0d68291018e)) (q (w 0x134c26a8491018a 0x5ea062c6010b9e 0x126c0c78023047e 0x3143298601047a) (w 0x207405784b5096e 0x3160bb80c9050a 0x173c06284930305 0x5dc0648285015e))))) (q (q (q (q (w 0x3160bb80c912a2 0x2824063c2110371 0x100412d417b8002 0x3f40f485530b9a) (w 0x179c14882b904d2 0x71c0d68121119a 0x164c40e8a0902f6 0x1a142e085ed0c7a)) (q (w 0x12cc2ad867f0d06 0xfc406740fd8192 0x12dc25a80fd0307 0x4c26980c5020a) (w 0x2bc0bb80c909aa 0x180431c803c81fb 0xbac06b840707da 0x1354269881d051e))) (q (q (w 0x21a0dac48f0192 0x164c0f540878c02 0x6b434282690522 0x1004203855b0aa6) (w 0x3f40da808707da 0x12cc26984d5091e 0x2bc25b84b5103a 0x183a043c1770192)) (q (w 0x9a4148828f0236 0x10042038553035a 0x212401e40fd903a 0x12d440e84b301fa) (w 0x5dc06480af096e 0x47c08d800e81fb 0x3f604380fc8237 0x8629082e70041)))) (q (q (q (w 0x4b4445815f04ca 0xe5c06081870126 0x194c04d83ed0936 0x237c33e83810c02) (w 0x2bc19383610aae 0xe6c08f8042836b 0x41440e83ed036a 0x19f43008327006a)) (q (w 0x7fa01ac0af0aae 0x9a42ef81910252 0x10042038553038e 0x17b4329849b006a) (w 0xc9c2ab867f0cfa 0x12d440e84b301fa 0x5dc06480af096e 0xd60438083018a))) (q (q (w 0xf9c24d818b0421 0x2bc40e84070372 0xa342af867d0ca6 0x20740bd40438192) (w 0x3f62f6817a818b 0x24c22a81430205 0x207407e410390c6 0x157c34285930cfe)) (q (w 0x10c47880c9051a 0xa342af86830c7a 0x12dc25a8087006a 0xd605781770192) (w 0x772021c97b0191 0x4c22a84531446 0x4b404d83f106b6 0x269c4994087903a))))))) (q (q (q (q (q (q (w 0xb6419183b50936 0x19f404d8653033e 0xd6c009833f10c6 0x1140ad40fd815e) (w 0xfc407e40458392 0x242c03280870126 0x7ec04e81550bda 0x21e1f8835a80cb)) (q (w 0x19fa07ec0af067e 0xa3406780fd00ca 0x324021827d051e 0xf3c16b83ae8087) (w 0xf64415406582aa 0x4c00a833e8253 0x80200ac0af06b6 0x28c067817b9036))) (q (q (w 0x62e06480630882 0x540c582d70769 0x19404981290136 0x324445804300fe) (w 0x560aa855304d2 0x156c33e85cf0195 0x940608105050a 0x9a41da82bf02aa)) (q (w 0x10e06481550aa6 0x62e0918a6b0049 0x414142826902f5 0x154c02180630192) (w 0xd400a804382aa 0x20c0bb80a90966 0x241c14c80c2806b 0x90404d818d031e)))) (q (q (q (w 0x173c31e807f003a 0xe5406d830701b2 0x9ac2ae867d0d06 0x8f41578037050a) (w 0x2bc06480130726 0x5dc01a84b5103a 0x16820bdc0af096e 0x6360c78135029e)) (q (w 0x2406b82710401 0x12d440e818d055a 0x19fc2f68685096e 0xd6c0bd80ad03fa) (w 0x2bc0bb80350192 0x35c31e89988013 0x20742b082ad0d06 0x30c136824482f7))) (q (q (w 0xe54156829901ae 0x134c26a8491103a 0x30e056829502f6 0x154c20083070871) (w 0x18f4120824904d2 0x21bc33e86830b9e 0xc14a881d0726 0x12d425980c3031e)) (q (w 0x1982001c0ad096e 0x2b414a823d01f6 0xe00180c88187 0x102c102844505a1) (w 0x19fc06b845b0bda 0x3ee40e8561055a 0x251403f81150175 0x12d407d417b81b6))))) (q (q (q (q (w 0x63c24880c9096e 0x5ea07dc0c9050a 0x3ec06c82850bfe 0x11a001c0030192) (w 0x2207dc14b026e 0x2bc0bb80350006 0x2623880688007 0x207416881350fa9)) (q (w 0x22404d845b00da 0x28fc1564069873a 0x35c044c5ed073e 0x207400480690816) (w 0x28fc15680d680d3 0x1fc09bc06f12ee 0x20742f6806902f7 0x4da034c4b7096a))) (q (q (w 0x1a43344137906e 0xd40bb80c9015e 0x4140bb81830152 0x1a601a80d90006) (w 0x193c0a78299009d 0x20742b0867d0ca6 0x13e1ca8393096e 0x4ac24d83671125)) (q (w 0x20740a782990bb6 0xe54009835b015e 0x242c329864f0192 0x13c2b0867f0cfa) (w 0xd6c00180af096e 0x5dc06480690026 0x20740bd404f806a 0xd405784b7096a)))) (q (q (q (w 0x74081809a81b3 0x1a4009835b01b2 0xe4404981770192 0xc08281fb006a) (w 0x126c1b3832881b3 0xa642ed86170256 0x2ec4e3845508a6 0x17b4485865301b2)) (q (w 0x207451a867f0cfa 0xd6c0098393096e 0x5dc064800300d2 0x2b401a8395015e) (w 0x127422a404f809e 0x8ac05d81430276 0x23a04ac0950dc2 0x19f40508859063a))) (q (q (w 0x48409b806f0b7e 0xa3c0fd809500fe 0x9f4067828b051a 0xe541c88093009e) (w 0x2074034835b0026 0x5dc06484b7096a 0xc0828035015e 0xd608780e48007)) (q (w 0x84a027c3970125 0x344012406985ce 0x23e06880f480df 0x25609984430951) (w 0x286206820f0c65 0x1fcc1d880ef0aa5 0x39626480d98066 0x1a6c09a811d018d)))))) (q (q (q (q (q (w 0x12dc25a866f0c7a 0x1e6c01d85310eee 0x153a07ac6f9110e 0x832081c54d10e2) (w 0x43e33885931412 0x1ca083c287020d 0x2e42a8407382da 0x4de1b286e88257)) (q (w 0x162c18f89230d69 0x7a20a1c3170302 0x4040a284b50642 0x199c419800b0422) (w 0x4060e186650f3a 0x19943f780bd0efd 0x46c21c41458a62 0x27140c5416d930a))) (q (q (w 0x4ac3e7855282ef 0x5ee15f80248257 0xed20bbc1770761 0xe5c3b1418182f6) (w 0x1da0c7c057031b 0x269c0bd402f805e 0x67e4e281228323 0x6d615f82c1095d)) (q (w 0x154c0dcc27900ed 0x3bc07381808377 0x6f6363872c81cf 0xbc3cb80ef02c1) (w 0x3be0a2804e805f 0x2e41d8802f0a99 0x28c0c7402f8132 0x1dc1d982c10152)))) (q (q (q (w 0xbc20d81550132 0x5861cb81bc80ef 0xbc0aa807701dd 0x9f4408889e805f) (w 0x2d4055877f0ab6 0x5ac1da802f075e 0x14ac33287ef0172 0x6c40fd8884805f)) (q (w 0x9c3f780570ab6 0x14ac01786650fe6 0x2e43bf81030152 0x9c0a280a8804f) (w 0xebc03a8098804f 0xbe068817b076a 0x15e095826912cd 0x21fc1da4077805e))) (q (q (w 0x9c01787cf00ee 0x35c203803c80ef 0xd2c4c284d3110e 0x20dc3908a3b045e) (w 0x155c0e7863d0cce 0x1a2433287ef0ab6 0x222a01ec52b0cde 0x7ec13080ab85ae)) (q (w 0x269c1d782cb007a 0x1dc2ad827d0132 0x18c29586650fde 0xf403a8056807b) (w 0x1fbc1cb821e807b 0x28a02bc52b0cca 0xf41da80570582 0xe64026403d80ee))))) (q (q (q (q (w 0x26404e80011382 0xcec10080630762 0xbc09582691116 0x19bc31e8837073a) (w 0x20cc15d87630d3e 0xf43bd852b0cce 0xf601e8763072e 0x9c01787cf0029)) (q (w 0xf40498397007a 0x2540698364802b 0xf60928025005f 0x136221832d0951) (w 0x19943f785570996 0x1de01e818d0a56 0x2d610081d90159 0x222c01e8077009d))) (q (q (w 0x9c00a84bb0aa6 0x18f411b87c2802b 0x1ff42ad852b0cde 0x18f41cb81e280ef) (w 0x6b2069c52b0cde 0x261421c829101ba 0x1dc3fd84d3032a 0x19bc31e87210696)) (q (w 0x156c2ab81cf0a56 0x414e40778ffa 0x1f9439e821b130a 0xfb41cd839706d2) (w 0x1dc0fd82610182 0x18f413e80d3013a 0x155c2ad88370c02 0x14ac3fe86670cde)))) (q (q (q (w 0x9dc0d08401073a 0x13c00a81550fe6 0x5540c6801502aa 0x9f40d34077802a) (w 0x1ff42ab855b0996 0x13c069c7f304ee 0x55403b818d02aa 0x1f3c0d54015802a)) (q (w 0x5540bb83ab00ea 0x85c01b8a5c80ef 0xc14157866106ee 0x5ec091810d02ea) (w 0x1dc1da82cb057e 0x199c33288330fde 0x5dc04c80270a56 0x60203bc01502aa))) (q (q (w 0x1f3c06580750182 0x235c33e80430b9e 0x1dc082826b050a 0x5401381770132) (w 0x4cc0c5404382aa 0x9ec0d781b5076a 0x9c25d855301ce 0x62203bc155002a)) (q (w 0x111c09a84b51382 0x18f41658399113a 0x1f0c41988370b9e 0xa0c333866f12de) (w 0x1dec3b1852b04d6 0x10c064869f0e72 0x10e00a815500ee 0x10c027806302c1)))))))) (q (q (q (q (q (q (q (w 0x42c0664077802a 0xed4165844b0276 0x1984560802700ee 0x199c41985570996) (w 0x13c29586650fde 0x5b203bc0150086 0x2a6c15d80770802 0x156c1b582f709a6)) (q (w 0x1fbc31e87e50aae 0x19943378833106e 0x54027852b0cce 0x68400740778086) (w 0x10043f987db032a 0x80c13480df0aa6 0x73c4c2800503fe 0x1f942ab855b1536))) (q (q (w 0x19bc41b87ef0c7a 0x5429586670cca 0x9c03b84bb0086 0xfa007c043009e) (w 0x14ac1358667000a 0x10c00780c90e72 0xed2007c027002a 0x48c1e789a7057e)) (q (w 0x103200ac19f02b6 0x16e4421838303c2 0x9bc37686310116 0xaec3dd882100f2) (w 0x199c41b8833073a 0x19bc41786890c7a 0x19943f7855709a6 0x1fbc390834b0a56)))) (q (q (q (w 0x28a013c52b0cca 0x269c0128027058e 0x5407d81bf076e 0x2ac095402582aa) (w 0x554012898900ea 0x1f3c43f4025801e 0xafc0b5806f0172 0x960aa8025076a)) (q (w 0x9e21c83430141 0x4dc25d812512fd 0x5540d9819b0172 0x156c0c18012807f) (w 0xbfc22340438aae 0xb2c09e844c80ef 0x18c4e083b5004e 0x48421e8077014e))) (q (q (w 0x1944454099873a 0x5544de80750256 0x19404c807e80cb 0x1a0c03685c10c7a) (w 0x26c00180430cfe 0x3ec01f8025103a 0x3c0aa80150296 0x270407187c2804b)) (q (w 0x20cc31e82bb004e 0x210c09086670cde 0x32434f80170a56 0x3ec01f80250ef6) (w 0xe740aa80150296 0x6e40f94025801e 0x35a01fc1fb134e 0x208411786ed023a))))) (q (q (q (q (w 0x1c841a589850576 0x1fbc31e86671066 0x14ac33786890cca 0x269c01f81c880cb) (w 0x68408d403f83f6 0x296c20087f30872 0xd6412a8985007e 0x1a2417b863d07e2)) (q (w 0x9f403280a30cde 0x19943f785570ab6 0xc3201fc0250a56 0x80409f807104d2) (w 0x2cc081851308e6 0x18c03a87cf1242 0x654108826e80cb 0x403289bd0802))) (q (q (w 0x20dc31e82bb130a 0x1fec333866f1066 0xd2c44f84d30a4e 0x2741ce872102fe) (w 0x132c17b800f007e 0xf3c41f80250aae 0xfe3fe800f007e 0x19615c893d04cd)) (q (w 0x18f42c989070122 0x1a1413985ed0bf2 0x20404f867f0d06 0x2b40678821030a) (w 0x296a038c121103a 0x100403b80a700c6 0x170431e8439087a 0x3f433f868300da)))) (q (q (q (w 0x1fc09080710146 0x1de01f80030136 0xc941c184050699 0x164c45180c5059a) (w 0x19fc34086850bda 0x20fc05680cf1042 0x2bc03b809d079e 0xe7401f809b0006)) (q (w 0x232201fc025001e 0x1e406b813d034a 0x1de08e8121120e 0x132c0e6804d1115) (w 0x1fbc2ad855704fa 0x2e425d852b0cca 0x1c2026c03f0366 0x1c604d807f0cae))) (q (q (w 0x17b4451839d0189 0x208434285930cfe 0x4bc0704099815a 0x2864b885810176) (w 0xcec44580d90332 0x33c410867d0132 0x6cc05c84bb015a 0x13403883cf013a)) (q (w 0x195c0078025007e 0x404105403f807e 0x164c3ce82b91412 0x199c41982bb0ce2) (w 0x204032404d8cca 0x2440d682b1020e 0x1a7c393811d130a 0x164c332879d106e)))))) (q (q (q (q (q (w 0x19bc31e89070ce2 0x20cc3a482bb0242 0x196064852b0cce 0x1c64648135018d) (w 0x4e414880ff0b99 0x154c13488cd02ce 0x11043ba80710966 0x10040e381ad0bce)) (q (w 0x28c421811d130a 0x20cc34f82bb00ca 0x20bc33687bf0cce 0x18f448386710b26) (w 0x1d24090852b0cde 0x3240078017004a 0x13c402a4025807e 0x15626e843f061e))) (q (q (w 0x19604881270561 0x281402a877502a2 0x20dc3bf869f0e4e 0x241c332879d0cce) (w 0x484295866f0c7a 0x195c3bd80c90e92 0x1dfc012877b0976 0x96007803f002e)) (q (w 0xfe01281ef1031 0x1fc2f684a51379 0x9ac46b809f0cfe 0x7bc01f8105015a) (w 0xfe0078155004a 0x155c13e84cb03b5 0x19943f782af0ab6 0x5dc1de83bb0a56)))) (q (q (q (w 0x25202ac0fb02aa 0x1cd41b280718976 0x262415f818a8103 0x20204cc155137a) (w 0xfc02a814b11ae 0x19943f78155002a 0x5600780250a56 0x22540ff813d004d)) (q (w 0x182c30685ed0c7a 0x414090826b1362 0x26400a807f103a 0x56012800f073a) (w 0x35c08d84070871 0x155c11782bb09a6 0x164c03b403f85ee 0x19bc31e89850ce2))) (q (q (w 0x19943f788d70d1e 0xa429140558a56 0xddc16281630082 0x1bbc1e78785131e) (w 0x132c01f873300aa 0x235c2ab89850d1e 0x19bc41987ef0c7a 0x27f429586670cca)) (q (w 0xa60078025002a 0x9401488150e51 0x1cc02e808c8053 0x17e40be859300b6) (w 0x19fc33e8685030a 0x198405680b5136a 0x106082828504d6 0x17447b8001036d))))) (q (q (q (q (w 0xb741ad88a3130a 0x17b4485863d0b26 0x1a141e78785022a 0xdc03f867f0d06) (w 0xe744a489b511ae 0x1fa02ac209050a 0x154082405b822a 0x26c1ce83b70082)) (q (w 0x9400780150052 0x4840358026802b 0x1a7c1ce80990dfa 0x18f444e8a05000a) (w 0x199c33787c3106e 0x1ce43bf826b0032 0x3c01280150192 0x154c01e888a801f))) (q (q (w 0x5540d980b90976 0x4ac04786ec802b 0xd0c44581170242 0x186c31881e50676) (w 0x5541ce882100f2 0xbe42ab872109a6 0x18f433287ef001e 0x982012c52b0cde)) (q (w 0xa60aa812b01a2 0x4a41da89a70089 0x554014888b05b2 0x1d40954029802a) (w 0xf6409483b11116 0x1561398026808b 0x940fd88c30051 0x5429586650fde)))) (q (q (q (w 0x6441d84025801e 0x941e5805d937e 0x960078155008a 0xe5c26683f10eb5) (w 0xb640dd83b480e7 0x11425d85531116 0x1cc0d980d30172 0x19943f7855700ae)) (q (w 0x96012800f0a56 0x5fc44f84410221 0xb40d4823080af 0x5a41e58057028e) (w 0x156c2ab827d0996 0x94096888b0796 0x152012c7fd001e 0xa413e88cd1412))) (q (q (w 0x94c09080ad03f6 0xe740aa804500fe 0x1a0c31e8093103a 0x10c1cb86850b26) (w 0xb60128093001e 0x24c01683970029 0x11402e4015804a 0x2b2016c3cb02aa)) (q (w 0x10e410833f010e 0x4c0a7805304b1 0x1f41cd87e106b6 0x28240c288231146) (w 0xc40e80cf015a 0xb541d94053815e 0x61c00e8265134e 0x4c40984970176))))))) (q (q (q (q (q (q (w 0x14c0fd80a30882 0x17b42fc86530b26 0x19fc33e868500da 0xc057802d0086) (w 0x4b444583cb004a 0x732009c00f002a 0x156c2ab827d0996 0x19f41e580a0805b)) (q (w 0x12ec06c8199005a 0x222c00981b30172 0x9400a812d0796 0x22ac0134013801e) (w 0x560908085140a 0x9f450d80551199 0x5439381fb0052 0x55402286fd0242))) (q (q (w 0x1d8c064869f073a 0x20dc0078763072e 0x19bc31e882f0cce 0x4c00c86710b26) (w 0x9616a89be802b 0x5c4698015001e 0x4e00980c9002a 0x18c4090834303c9)) (q (w 0x235c03c86ef0c36 0xdac1ec855709a6 0x55417c839d02ee 0x132c03880bc802b) (w 0x19bc31e80150aae 0x4c33287ef001e 0xe5c39640158a56 0x19943f7801511ae)))) (q (q (q (w 0x1bba00ac0130a56 0x94200884300d2 0x4c00a866111ae 0x5da00ac7fd001e) (w 0x1fc02783d902aa 0x9ac142800f12f6 0x5e00a8013020a 0x156c33f85ed1315)) (q (w 0xa140aa83b100c6 0xf2c00a8013020a 0x102012c00f002e 0x26c405d807f003a) (w 0x1a142f68593128a 0xedc012855b0cfe 0x540828285002e 0x56009800f073a))) (q (q (w 0x1bf40908895004d 0xe740aa83b107b2 0x18f43bf80050d3e 0x324502889d0cde) (w 0x199c41b820100c6 0x5439c826b0032 0x5e2002c00f0026 0x2a2007c00510f6)) (q (w 0xcc2009c00510f6 0x4d451f879b00d6 0x41c1cd8267053a 0x241c02682870512) (w 0x1c8c3bb82a70df2 0x28143fd866f0c7a 0x113c2948667106e 0x563a285550076))))) (q (q (q (q (w 0x84403382750015 0x1ddc4c2800112e2 0x164c337863d073a 0x199c41b8a050ce2) (w 0xf3c04e844f0a52 0xf3c0528745037e 0x3c01d8555002a 0x2e00287fb10f6)) (q (w 0xc7c05b83cf11f1 0x2cc490807b02b2 0x2c27787bd05e6 0x2e007800510f6) (w 0x3c00581fb0069 0x1e9c032400b800a 0x1be43b88151120e 0x20dc4198723054e))) (q (q (w 0x18f4332879d0cce 0x20cc42a85290cde 0x2c3a285290cce 0xed200ac00510f6) (w 0x10f420082ff14b2 0x20bc07a82cb1086 0xa9c294866f0c7a 0x18b4002887b0df2)) (q (w 0x21ec3a2801503f6 0x12d406b4015800a 0x4d413a82930062 0xaec2c0839b00ce) (w 0x1c8c3b8877712e2 0x164c33388371066 0x20cc42a85290ce2 0x162a00bc5290cce)))) (q (q (q (w 0x66400881b50262 0x79c3f9841b0a92 0x461e781b30626 0xf3c008801f002d) (w 0x21ec11e803b002a 0x2e005800f000a 0x3940af80210285 0xc5c1e5887b0076)) (q (w 0x1eb2008c12d1116 0x440d9816f0ac6 0x14007800b0796 0x4ec033400b8026) (w 0x15dc3ef82691002 0x20dc502803b0e6a 0x122007c6710b26 0x3c135889d128a))) (q (q (w 0xe6c1ce86710b26 0x1f9441b8a050076 0x142948667106e 0x46054800f8016) (w 0x3cc4658625068d 0x2c05485770fbe 0x13a005c00f000a 0x3c005801100a2)) (q (w 0x532002c0050076 0x173c31e82250096 0x19bc058810f0736 0x9fc135852b0cce) (w 0x228c4bb80d68017 0x1a6c554855905d6 0x81c006400f8efe 0x4ec02c81710896)))))) (q (q (q (q (q (w 0x20cc3bb870f096e 0xaec06b400d906e 0x4e00287528023 0x4a00ac01b0df1) (w 0x42400a401393ce 0x59434d819d1112 0x20bc33388371066 0x3a43a9852b0cde)) (q (w 0x4c00284b3002b 0x265c00d4017817e 0x1eec00781150df2 0x1ddc00684b502ca) (w 0x199c41b87f70d36 0x19bc41786650fde 0x100429586710b26 0x143a98015002e))) (q (q (w 0x2ac2006c0130efe 0x1dfc00686650fde 0x1ffa006c0a90a4e 0x8840ab81531116) (w 0x2e41c988d70e6a 0x3429486650fde 0x2a43bf80050ea6 0x3e4598010801b)) (q (w 0x46076807d0381 0x4408a899d0551 0xfc4395401187e2 0x1c643fe800511ae) (w 0x65a009c0050f32 0x149c33287ef1042 0x75c4784015800a 0x18f44178667106e)))) (q (q (q (w 0x1c38b40178cde 0x16ec00b86ed0012 0x1a3426980390522 0x20842ab82f70f76) (w 0x20cc00a83b7001a 0x19b430a86670fee 0x18f44cc86650fde 0x19943f787210cde)) (q (w 0xbac00740158a4e 0x20cc2ab87bb002f 0x18f44cc86650fde 0x2adc333885f0cde) (w 0x3ec0ae89208033 0x142ab84cb0022 0x1fbc41788d70032 0x4c00a86650cde))) (q (q (w 0x21a43a740118a4e 0x1a5c00b40138ea2 0x20cc19f85570f76 0x266433287ef0cce) (w 0xa6200ac66f0c7a 0x21641378059072a 0x1a6433387bb002f 0x4c00a876f0f8a)) (q (w 0x19943f78011000a 0xd0c01f40118a4e 0x19bc31e86671066 0xfa009c6650fde) (w 0x1bcc4ce873b130a 0x1c644ae80130242 0x20cc00286910e9e 0x2084337863d0cce))))) (q (q (q (q (w 0xe4c33287ef067e 0x4c1c987508027 0x462938011000a 0x1644bb82ad001d) (w 0x143ab877b0d3e 0x4433388371066 0xfc4082400f8a4e 0x23c404480908023)) (q (w 0x4e2f6881d0242 0x113406b81350559 0x2404d80eb052e 0x25dc451801300fe) (w 0x1b42f6863d0b26 0x156c33f86830d0a 0x24c064881d019e 0x16a004c0830722))) (q (q (w 0x324142803701b6 0xe4404980090022 0x3400280030106 0x18f40c94009801e) (w 0xcfc33f868300da 0x140018083072a 0x324004835b015e 0x140784003801e)) (q (w 0x12ec26e80948013 0x46001800d001f 0x14ac33287ef06ad 0x1c7c14680168027) (w 0x1fec3dd80130ab6 0x14ac33287ef0cce 0x199a008c011000a 0x14ac33287ef002e)))) (q (q (q (w 0x68c1a2808a8027 0xe5402c8149055a 0x1a7c24689770f4e 0x18f433388371066) (w 0x443ab852f0cde 0xca008c003000a 0x55c037401582ae 0x66402380330282)) (q (w 0x222c13082650536 0xf200bc0d503f6 0xbc00b801982a6 0x4c39840178976) (w 0xa3c347872b001e 0x1440c8285051a 0x340018011002e 0x1c00e8748801f))) (q (q (w 0x25dc135850903f2 0x1fdc41b861514f2 0x149c333866d1066 0x3c34f87570e72) (w 0xc0088017000a 0x4cc0894007801a 0x154a007c4bb005e 0x222c1318199002a)) (q (w 0x20942218a368023 0x12ec017800f0022 0x12ec00c8003001a 0x3da007c00d0006) (w 0x25dc451892f072a 0x17b42e7859303fe 0x30c33f867d0d0a 0x3c082826b0ab6))))))))) (q (q (q (q (w 0xc24680cf015a 0x1c00280830192 0x7fc1ca8118801f 0x173c2c989771146) (w 0x19fc33e86850bda 0x324142848d0ab6 0x3c00b810504d6 0x3400280070106)) (q (w 0x74410d40038006 0x281401181ad0002 0x101c20283e907ce 0x18f43338601106e) (w 0x1fbc1c986910cde 0x802000c52b0cca 0x47c15985b100be 0x1f6c42184390436))) (q (q (w 0x199c41b83930002 0x1fbc2ad866f0c7a 0x14001852b0cca 0x3c4001800501f2) (w 0x182000c0050006 0x140fc40038aee 0x1d4a003c0010aaa 0x1c64005872b0006)) (q (w 0xec00286910ea2 0xec00383930002 0x25c01d40038002 0x400280030056) (w 0x7e402887528007 0x1400180010aaa 0xc0b980008007 0x803b0012)))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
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
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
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
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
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
  have u105 := (R u41 Z2064 41)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2108267 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R u26 (R Z1292 u25 25) 26) u28 28) u58 58),Z2329,Z3591⟩,⟨Z480,(R u32 Z1536 32),Z2693,Z3884⟩,⟨(R u71 Z714 71),(R (R Z1820 u44 44) u52 52),Z2856,Z4034⟩,⟨Z1001,(R u48 Z2016 48),Z3318,Z4166⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),Z1365,Z2420,Z3708⟩,⟨(R (R Z550 u28 28) u44 44),Z1576,Z2730,Z3940⟩,⟨(R u48 (R u32 Z758 32) 48),Z1851,(R u121 Z2943 121),Z4072⟩,⟨Z1057,(R u41 Z2126 41),Z3376,Z1057⟩⟩,⟨⟨(R u71 Z311 71),(R (R Z1450 u25 25) u61 61),(R u121 (R u97 Z2528 97) 121),Z3775⟩,⟨Z580,(R u97 (R u65 Z1676 65) 97),(R u126 Z2787 126),Z3982⟩,⟨(R (R (R (R Z896 u66 66) u81 81) u90 90) u114 114),(R u6 Z1918 6),(R (R Z3102 u122 122) u123 123),Z4107⟩,⟨(R u7 Z1113 7),(R (R Z2217 u105 105) u123 123),Z3434,(R u7 Z1113 7)⟩⟩,⟨⟨(R u41 (R u1 Z383 1) 41),(R Z1477 u125 125),Z2627,Z3830⟩,⟨(R u6 Z651 6),Z1754,Z2835,(R Z4008 u56 56)⟩,⟨(R (R Z947 u67 67) u81 81),Z1958,(R (R (R Z3237 u47 47) u59 59) u61 61),Z4129⟩,⟨(R u71 Z1156 71),(R Z2274 u112 112),Z3545,(R u71 Z1156 71)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1322,(R u48 Z2340 48),Z3615⟩,⟨Z493,(R u32 Z1540 32),(R Z2697 u114 114),Z3903⟩,⟨(R u71 Z723 71),Z1828,Z2889,Z4039⟩,⟨Z1013,(R Z2059 u112 112),Z3323,Z1013⟩⟩,⟨⟨(R u70 Z272 70),(R Z1373 u123 123),Z2425,Z3716⟩,⟨Z556,(R Z1582 u96 96),(R Z2747 u125 125),Z3951⟩,⟨(R u1 Z798 1),(R (R Z1874 u5 5) u33 33),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4078⟩,⟨(R u6 Z1076 6),Z2156,Z3384,(R u6 Z1076 6)⟩⟩,⟨⟨Z315,(R (R Z1454 u25 25) u61 61),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3783⟩,⟨Z599,(R (R u97 Z1687 97) u105 105),(R Z2802 u114 114),Z3992⟩,⟨Z903,(R u6 Z1924 6),(R u126 Z3200 126),Z4112⟩,⟨(R u7 Z1122 7),(R (R Z2222 u105 105) u123 123),Z3445,(R u7 Z1122 7)⟩⟩,⟨⟨(R u26 Z431 26),Z1481,(R Z2644 u123 123),Z3860⟩,⟨(R u70 Z668 70),(R u97 Z1775 97),Z2839,Z4014⟩,⟨Z954,(R u7 Z1974 7),Z3257,(R Z4136 u56 56)⟩,⟨(R Z1186 u56 56),(R u41 Z2283 41),Z3563,(R Z1186 u56 56)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1347 u28 28) u59 59),(R u126 Z2361 126),Z3620⟩,⟨Z506,Z1545,Z2704,Z3917⟩,⟨(R u71 Z730 71),Z1837,Z2902,Z4045⟩,⟨(R Z1025 u5 5),(R u57 (R u41 Z2067 41) 57),Z3337,(R Z1025 u5 5)⟩⟩,⟨⟨(R u70 Z279 70),Z1411,(R Z2431 u112 112),Z3742⟩,⟨Z563,(R u32 Z1589 32),(R Z2752 u125 125),Z3961⟩,⟨(R u50 Z849 50),(R u97 Z1889 97),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4084⟩,⟨(R u70 Z1093 70),(R (R Z2166 u105 105) u122 122),Z3413,(R u70 Z1093 70)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1459,Z2613,Z3789⟩,⟨Z616,(R u50 Z1710 50),Z2819,Z3996⟩,⟨Z916,(R u70 Z1941 70),(R u126 (R (R Z3207 u122 122) u125 125) 126),Z4118⟩,⟨(R u71 Z1142 71),Z2257,Z3500,(R u71 Z1142 71)⟩⟩,⟨⟨(R u26 Z440 26),(R u26 Z1487 26),Z2679,Z3864⟩,⟨(R u70 Z677 70),(R u97 Z1784 97),Z2845,Z4020⟩,⟨(R (R Z975 u28 28) u52 52),(R u71 Z1997 71),(R Z3261 u125 125),(R Z4154 u56 56)⟩,⟨Z1202,Z2306,Z3569,Z1202⟩⟩⟩,⟨⟨⟨Z162,Z1354,(R u126 Z2372 126),Z3675⟩,⟨(R (R Z521 u67 67) u73 73),Z1571,(R (R Z2725 u49 49) u61 61),Z3929⟩,⟨(R u48 Z746 48),Z1847,Z2908,Z4066⟩,⟨Z1039,(R u57 (R u41 Z2080 41) 57),Z3352,Z1039⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z1424 u90 90) u96 96),(R (R u48 (R (R Z2458 u44 44) u47 47) 48) u64 64),Z3759⟩,⟨Z575,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R (R Z2777 u56 56) u62 62),Z3973⟩,⟨(R u50 Z858 50),(R Z1902 u69 69),Z3098,Z4089⟩,⟨(R u70 Z1102 70),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3425,(R u70 Z1102 70)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1466,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3816⟩,⟨Z633,Z1730,Z2824,Z4004⟩,⟨Z931,(R u70 Z1949 70),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4123⟩,⟨(R u71 Z1150 71),Z2264,Z3515,(R u71 Z1150 71)⟩⟩,⟨⟨(R (R (R Z472 u66 66) u73 73) u90 90),(R u126 Z1517 126),Z2683,Z3880⟩,⟨(R u7 Z691 7),Z1799,Z2850,(R Z4028 u56 56)⟩,⟨Z993,(R u71 Z2003 71),Z3295,Z4159⟩,⟨(R Z1215 u96 96),(R (R Z2325 u105 105) u125 125),Z3575,(R Z1215 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R u26 (R Z1293 u25 25) 26) u28 28) u58 58),(R u48 Z2330 48),Z3596⟩,⟨Z481,(R u32 Z1537 32),(R Z2694 u114 114),Z3885⟩,⟨(R u71 Z717 71),(R (R Z1823 u44 44) u52 52),Z2857,Z4036⟩,⟨Z1002,(R u48 Z2022 48),Z3319,Z1002⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),(R Z1370 u123 123),Z2421,Z3710⟩,⟨(R (R Z551 u28 28) u44 44),Z1578,Z2736,Z3943⟩,⟨(R (R Z789 u96 96) u112 112),Z1852,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R Z4073 u56 56)⟩,⟨(R u6 Z1069 6),Z2135,Z3378,(R u6 Z1069 6)⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1451 u25 25) u61 61),(R u121 (R u97 Z2531 97) 121),Z3776⟩,⟨Z583,(R u97 (R u65 Z1679 65) 97),(R u126 Z2788 126),Z3986⟩,⟨Z898,(R u6 Z1920 6),(R Z3103 u123 123),Z4108⟩,⟨(R u7 Z1116 7),(R (R Z2219 u105 105) u123 123),Z3437,(R u7 Z1116 7)⟩⟩,⟨⟨Z421,(R Z1478 u125 125),Z2639,Z3854⟩,⟨(R u6 Z653 6),Z1763,Z2836,Z4009⟩,⟨(R (R Z950 u67 67) u81 81),(R u7 Z1965 7),Z3245,Z4131⟩,⟨Z1158,(R Z2275 u112 112),Z3547,Z1158⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R Z1344 u25 25) u28 28) u59 59),(R u48 Z2342 48),Z3616⟩,⟨Z495,(R u32 Z1541 32),(R Z2699 u114 114),Z3905⟩,⟨(R u71 Z726 71),Z1830,Z2890,Z4042⟩,⟨Z1017,(R Z2061 u112 112),Z3331,Z1017⟩⟩,⟨⟨(R u70 Z273 70),(R Z1374 u123 123),Z2427,Z3733⟩,⟨Z557,(R Z1583 u96 96),(R Z2748 u125 125),Z3955⟩,⟨(R u1 Z804 1),(R u97 Z1883 97),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4079⟩,⟨(R u6 Z1077 6),Z2158,Z3385,(R u6 Z1077 6)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1455,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3784⟩,⟨(R Z601 u5 5),Z1693,Z2806,Z3993⟩,⟨Z905,(R u6 Z1925 6),(R u126 Z3204 126),Z4113⟩,⟨(R u7 Z1127 7),Z2251,Z3446,(R u7 Z1127 7)⟩⟩,⟨⟨(R u26 Z433 26),(R u32 (R u26 Z1482 26) 32),(R Z2645 u123 123),Z3861⟩,⟨(R u70 Z670 70),Z1777,Z2840,Z4015⟩,⟨Z957,(R u7 Z1977 7),(R (R Z3258 u123 123) u125 125),Z4137⟩,⟨Z1190,(R u41 Z2294 41),Z3564,Z1190⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1349,Z2362,Z3632⟩,⟨Z507,Z1546,Z2710,Z3919⟩,⟨(R u71 Z732 71),Z1839,Z2903,Z4047⟩,⟨(R Z1027 u5 5),(R u57 (R u41 Z2070 41) 57),Z3339,(R Z1027 u5 5)⟩⟩,⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z1421,(R Z2432 u112 112),Z3746⟩,⟨Z568,(R u32 Z1590 32),Z2753,Z3967⟩,⟨(R u26 Z850 26),(R u97 Z1890 97),Z3095,Z4085⟩,⟨(R u70 Z1095 70),(R (R Z2167 u105 105) u122 122),Z3415,(R u70 Z1095 70)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1460,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3803⟩,⟨Z622,(R Z1715 u33 33),Z2820,Z3997⟩,⟨Z919,(R u70 Z1944 70),(R u126 (R (R Z3209 u122 122) u125 125) 126),(R Z4119 u56 56)⟩,⟨(R u71 Z1144 71),Z2258,Z3501,(R u71 Z1144 71)⟩⟩,⟨⟨Z443,(R u32 (R u26 Z1492 26) 32),Z2680,Z3866⟩,⟨(R u70 Z679 70),(R u97 Z1786 97),Z2846,Z4021⟩,⟨(R (R Z977 u28 28) u52 52),(R u71 Z1999 71),(R (R Z3263 u123 123) u125 125),Z4155⟩,⟨(R Z1210 u96 96),Z2311,Z3570,(R Z1210 u96 96)⟩⟩⟩,⟨⟨⟨Z164,Z1356,(R u126 Z2374 126),Z3689⟩,⟨(R (R Z524 u67 67) u73 73),Z1572,(R (R Z2726 u49 49) u61 61),(R Z3931 u56 56)⟩,⟨(R u48 (R u32 Z749 32) 48),Z1848,Z2909,Z4067⟩,⟨Z1045,(R u57 (R u41 Z2083 41) 57),Z3372,Z1045⟩⟩,⟨⟨(R u71 Z301 71),(R (R Z1427 u90 90) u96 96),(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3760⟩,⟨Z577,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u126 Z2781 126),Z3977⟩,⟨(R u50 (R u26 Z860 26) 50),Z1905,(R (R Z3099 u122 122) u123 123),Z4102⟩,⟨(R u70 Z1103 70),Z2201,Z3427,(R u70 Z1103 70)⟩⟩,⟨⟨(R u1 Z370 1),Z1468,(R (R Z2619 u52 52) u59 59),Z3817⟩,⟨(R u6 Z635 6),(R (R Z1745 u66 66) u114 114),(R Z2831 u56 56),Z4005⟩,⟨Z933,(R u70 Z1950 70),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64),Z4126⟩,⟨(R u71 Z1152 71),Z2265,Z3521,(R u71 Z1152 71)⟩⟩,⟨⟨(R (R Z473 u66 66) u90 90),(R (R Z1528 u90 90) u96 96),Z2690,Z3881⟩,⟨(R u7 Z694 7),Z1800,Z2853,Z4029⟩,⟨Z996,(R u71 Z2004 71),(R u126 Z3301 126),Z4161⟩,⟨(R u121 Z1255 121),(R Z2326 u125 125),Z3577,(R u121 Z1255 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R (R u26 (R Z1294 u25 25) 26) u58 58),(R u48 Z2331 48),Z3613⟩,⟨Z484,(R u32 Z1538 32),(R Z2695 u114 114),Z3886⟩,⟨(R u71 Z720 71),(R (R Z1824 u44 44) u52 52),Z2858,Z4037⟩,⟨Z1003,(R Z2034 u56 56),Z3320,Z1003⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R Z1371 u123 123),Z2422,Z3712⟩,⟨(R (R Z552 u28 28) u44 44),Z1579,Z2739,Z3945⟩,⟨(R (R Z790 u96 96) u112 112),Z1860,Z3052,Z4074⟩,⟨(R u6 Z1073 6),(R (R Z2143 u44 44) u58 58),Z3380,(R u6 Z1073 6)⟩⟩,⟨⟨(R u71 Z313 71),(R Z1452 u61 61),(R u50 Z2560 50),Z3778⟩,⟨Z590,(R u97 (R u65 Z1682 65) 97),(R u126 Z2793 126),Z3988⟩,⟨Z900,(R u6 Z1921 6),(R u126 Z3198 126),(R Z4109 u56 56)⟩,⟨(R u7 Z1118 7),(R (R Z2220 u105 105) u123 123),Z3441,(R u7 Z1118 7)⟩⟩,⟨⟨(R u26 Z424 26),(R Z1479 u125 125),(R Z2641 u123 123),Z3858⟩,⟨(R u70 Z664 70),(R u97 Z1773 97),Z2837,Z4010⟩,⟨Z951,(R u7 Z1968 7),Z3246,Z4134⟩,⟨Z1163,Z2276,Z3548,Z1163⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R Z1345 u25 25) u28 28) u59 59),(R Z2354 u62 62),Z3618⟩,⟨Z496,(R u32 Z1543 32),Z2700,Z3909⟩,⟨(R u71 Z727 71),Z1833,Z2896,Z4043⟩,⟨Z1019,(R Z2062 u112 112),Z3333,Z1019⟩⟩,⟨⟨(R u70 Z277 70),Z1409,(R Z2429 u112 112),Z3735⟩,⟨Z561,(R Z1584 u96 96),(R Z2750 u125 125),Z3957⟩,⟨(R (R Z814 u25 25) u49 49),(R u97 Z1884 97),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4080⟩,⟨(R u70 Z1089 70),Z2161,Z3386,(R u70 Z1089 70)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1456,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3786⟩,⟨(R Z602 u5 5),(R u50 Z1705 50),Z2817,Z3994⟩,⟨Z907,Z1926,(R u126 (R (R Z3205 u122 122) u125 125) 126),Z4114⟩,⟨(R u7 Z1129 7),Z2252,Z3479,(R u7 Z1129 7)⟩⟩,⟨⟨Z434,(R u32 Z1484 32),(R Z2646 u123 123),Z3862⟩,⟨(R u70 Z674 70),Z1780,Z2841,Z4017⟩,⟨Z963,(R u71 Z1993 71),(R (R Z3259 u123 123) u125 125),Z4139⟩,⟨Z1193,(R (R Z2300 u47 47) u61 61),Z3566,Z1193⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1350,(R u126 Z2363 126),Z3656⟩,⟨Z510,Z1547,(R (R Z2721 u49 49) u61 61),Z3921⟩,⟨Z735,Z1842,Z2906,Z4063⟩,⟨Z1032,(R u57 (R u41 Z2074 41) 57),Z3341,Z1032⟩⟩,⟨⟨(R u7 Z296 7),(R (R Z1422 u90 90) u96 96),(R Z2433 u112 112),Z3756⟩,⟨Z569,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u50 Z2759 50),Z3969⟩,⟨(R u50 (R u26 Z854 26) 50),Z1892,Z3096,(R Z4086 u56 56)⟩,⟨(R u70 Z1097 70),(R (R Z2168 u105 105) u122 122),Z3417,(R u70 Z1097 70)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1462,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3806⟩,⟨(R (R Z627 u69 69) u73 73),(R u97 Z1721 97),Z2821,Z3998⟩,⟨Z923,(R u70 Z1946 70),Z3211,Z4120⟩,⟨(R u71 Z1146 71),Z2259,Z3509,(R u71 Z1146 71)⟩⟩,⟨⟨Z460,(R u32 (R u26 Z1493 26) 32),Z2681,Z3868⟩,⟨Z682,Z1789,Z2847,Z4022⟩,⟨Z981,(R u71 Z2000 71),(R u126 Z3291 126),Z4157⟩,⟨(R Z1213 u96 96),Z2317,Z3572,(R Z1213 u96 96)⟩⟩⟩,⟨⟨⟨Z187,Z1360,(R Z2377 u112 112),Z3690⟩,⟨Z527,Z1573,Z2727,Z3933⟩,⟨(R u48 Z752 48),Z1849,Z2910,Z4068⟩,⟨(R (R Z1051 u69 69) u81 81),Z2117,Z3373,(R (R Z1051 u69 69) u81 81)⟩⟩,⟨⟨(R u71 Z302 71),Z1428,(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3762⟩,⟨Z578,(R u97 (R u65 Z1670 65) 97),Z2782,Z3980⟩,⟨(R u50 (R u26 Z863 26) 50),(R u6 Z1912 6),(R (R Z3100 u122 122) u123 123),Z4103⟩,⟨Z1105,Z2203,Z3432,Z1105⟩⟩,⟨⟨(R u1 Z373 1),Z1471,Z2621,Z3821⟩,⟨(R u6 Z644 6),Z1746,Z2833,Z4006⟩,⟨Z942,(R u70 Z1951 70),(R (R (R Z3235 u47 47) u61 61) u64 64),Z4127⟩,⟨(R u71 Z1153 71),Z2269,Z3522,(R u71 Z1153 71)⟩⟩,⟨⟨Z474,Z1534,Z2691,Z3882⟩,⟨(R u7 Z697 7),Z1803,Z2854,Z4031⟩,⟨Z998,Z2005,(R (R Z3315 u96 96) u112 112),(R Z4162 u56 56)⟩,⟨(R (R (R Z1263 u73 73) u81 81) u90 90),(R (R Z2327 u105 105) u125 125),Z3578,(R (R (R Z1263 u73 73) u81 81) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R u26 Z1295 26) u28 28) u58 58),(R u48 Z2333 48),Z3614⟩,⟨Z490,(R u32 Z1539 32),(R Z2696 u114 114),Z3900⟩,⟨(R u71 Z721 71),(R (R Z1825 u44 44) u52 52),Z2886,Z4038⟩,⟨Z1004,Z2049,Z3321,Z1004⟩⟩,⟨⟨(R u70 Z271 70),(R Z1372 u123 123),Z2424,Z3715⟩,⟨(R (R Z553 u28 28) u44 44),(R Z1581 u96 96),Z2742,Z3949⟩,⟨(R u1 Z795 1),Z1866,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4076⟩,⟨(R u6 Z1074 6),Z2154,Z3382,(R u6 Z1074 6)⟩⟩,⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),(R (R Z1453 u25 25) u61 61),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3780⟩,⟨Z596,(R u97 (R u65 Z1685 65) 97),(R u126 Z2794 126),Z3991⟩,⟨Z902,(R u6 Z1923 6),(R u126 Z3199 126),Z4110⟩,⟨(R u7 Z1120 7),(R Z2221 u123 123),Z3443,(R u7 Z1120 7)⟩⟩,⟨⟨Z425,(R Z1480 u125 125),(R Z2642 u123 123),Z3859⟩,⟨(R u70 Z667 70),(R u97 Z1774 97),Z2838,Z4013⟩,⟨Z952,(R u7 Z1971 7),Z3247,Z4135⟩,⟨(R u32 Z1174 32),(R u41 Z2281 41),Z3550,(R u32 Z1174 32)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z1346 u25 25) u28 28) u59 59),Z2360,Z3619⟩,⟨Z500,(R u32 Z1544 32),Z2703,Z3911⟩,⟨(R u71 Z729 71),Z1835,Z2897,(R Z4044 u56 56)⟩,⟨Z1022,(R Z2063 u112 112),Z3335,Z1022⟩⟩,⟨⟨(R u70 Z278 70),Z1410,(R Z2430 u112 112),Z3739⟩,⟨Z562,(R Z1585 u96 96),(R Z2751 u125 125),Z3959⟩,⟨Z845,Z1886,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4081⟩,⟨(R u70 Z1091 70),(R (R Z2164 u105 105) u122 122),Z3412,(R u70 Z1091 70)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1457,Z2594,Z3787⟩,⟨Z609,(R u50 Z1707 50),Z2818,Z3995⟩,⟨Z913,(R u70 Z1940 70),(R u126 (R (R Z3206 u122 122) u125 125) 126),Z4117⟩,⟨(R u7 Z1130 7),Z2253,Z3486,(R u7 Z1130 7)⟩⟩,⟨⟨(R u26 Z437 26),(R u26 Z1486 26),Z2678,Z3863⟩,⟨(R u70 Z676 70),(R u97 Z1783 97),Z2843,Z4018⟩,⟨(R (R Z973 u28 28) u52 52),(R u71 Z1994 71),(R (R Z3260 u123 123) u125 125),Z4153⟩,⟨Z1196,Z2304,Z3568,Z1196⟩⟩⟩,⟨⟨⟨Z161,Z1351,(R u126 Z2365 126),Z3665⟩,⟨Z519,Z1550,(R (R Z2722 u49 49) u61 61),Z3927⟩,⟨Z739,Z1843,Z2907,Z4065⟩,⟨Z1034,(R u57 (R u41 Z2076 41) 57),Z3351,Z1034⟩⟩,⟨⟨(R u7 Z297 7),(R (R Z1423 u90 90) u96 96),(R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64),Z3758⟩,⟨Z574,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u50 Z2760 50),(R Z3971 u56 56)⟩,⟨(R u26 Z856 26),(R u97 Z1895 97),Z3097,Z4087⟩,⟨(R u70 Z1100 70),Z2170,Z3424,(R u70 Z1100 70)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1465,(R (R Z2617 u49 49) u52 52),Z3810⟩,⟨(R (R Z628 u69 69) u73 73),(R u97 Z1724 97),Z2823,Z4003⟩,⟨Z929,(R u70 Z1947 70),(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64),Z4122⟩,⟨(R u71 Z1148 71),Z2263,Z3512,(R u71 Z1148 71)⟩⟩,⟨⟨(R (R (R Z468 u66 66) u73 73) u90 90),(R u126 Z1516 126),Z2682,Z3875⟩,⟨(R u7 Z688 7),(R Z1797 u67 67),Z2849,Z4023⟩,⟨Z987,(R u71 Z2002 71),(R u126 Z3292 126),(R Z4158 u56 56)⟩,⟨(R Z1214 u96 96),(R (R Z2323 u105 105) u125 125),Z3574,(R Z1214 u96 96)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z1362,Z2419,Z3696⟩,⟨Z528,Z1575,Z2729,Z3937⟩,⟨(R u48 (R u32 Z755 32) 48),Z1850,Z2911,Z4071⟩,⟨(R (R Z1053 u69 69) u81 81),(R u41 Z2124 41),Z3375,(R (R Z1053 u69 69) u81 81)⟩⟩,⟨⟨(R u71 Z303 71),Z1436,(R u121 Z2525 121),Z3763⟩,⟨Z579,(R u97 (R u65 Z1673 65) 97),Z2783,Z3981⟩,⟨(R (R (R (R Z895 u66 66) u81 81) u90 90) u114 114),(R u6 Z1915 6),(R (R Z3101 u122 122) u123 123),Z4104⟩,⟨Z1110,Z2214,Z3433,Z1110⟩⟩,⟨⟨(R u41 (R u1 Z377 1) 41),(R Z1476 u125 125),Z2626,Z3823⟩,⟨(R u6 Z650 6),Z1752,Z2834,(R Z4007 u56 56)⟩,⟨(R (R Z945 u67 67) u81 81),Z1952,(R (R (R Z3236 u47 47) u59 59) u64 64),(R Z4128 u56 56)⟩,⟨(R u71 Z1155 71),(R Z2271 u112 112),Z3524,(R u71 Z1155 71)⟩⟩,⟨⟨Z477,(R u32 Z1535 32),Z2692,Z3883⟩,⟨(R u7 Z703 7),Z1812,Z2855,Z4033⟩,⟨Z1000,(R u48 Z2013 48),Z3317,(R Z4164 u56 56)⟩,⟨(R (R (R u26 (R Z1291 u25 25) 26) u28 28) u58 58),(R (R Z2328 u105 105) u125 125),Z3589,(R (R (R u26 (R Z1291 u25 25) 26) u28 28) u58 58)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
