import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2266840 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3457393) (lf 286725) (lf 286725)) (lf 129205167055019) (lf 12175256455500821782594) (lf 110016824881924623630434348)) (node (node (lf 401425) (lf 17046741118) (lf 401425) (lf 401425)) (lf 12550856883) (lf 6107619411) (lf 132507057856721)) (node (node (lf 50031738740763) (lf 116558433779736) (lf 50031738740763) (lf 50031738740763)) (lf 103916399583387) (lf 6241820749) (lf 3227907)) (node (node (lf 2886000675) (lf 16912449622) (lf 2886000675) (lf 2886000675)) (lf 6644342851) (lf 1892455) (lf 3359035))) (node (node (node (lf 1220741) (lf 3187075) (lf 1220741) (lf 1220741)) (lf 12684992683) (lf 5167996997) (lf 62129856929871)) (node (node (lf 12013707411) (lf 704519) (lf 12013707411) (lf 12013707411)) (lf 11437260579666835947558) (lf 14765695124) (lf 141303956185273)) (node (node (lf 2214830107) (lf 15704342568) (lf 2214830107) (lf 2214830107)) (lf 68723570860077) (lf 1826911) (lf 3293453)) (node (node (lf 303139) (lf 139653681234026) (lf 303139) (lf 303139)) (lf 5704884293) (lf 136905372803303) (lf 3211591))) (node (node (node (lf 900799099506311300) (lf 1105925) (lf 900799099506311300) (lf 900799099506311300)) (lf 7449468967) (lf 5436465227) (lf 132507192090799)) (node (node (lf 954846693886673028) (lf 10200743953) (lf 954846693886673028) (lf 954846693886673028)) (lf 3825655849) (lf 5839069209) (lf 139104127525053)) (node (node (lf 8117414157133615939732) (lf 109963645616186) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4228341791) (lf 139652943691934) (lf 3195163)) (node (lf 88858040197222780681601030) (lf 98531217785703672605851654) (lf 13355938164705535475754) (lf 3440987))) (node (node (node (lf 385055) (lf 14228168788) (lf 385055) (lf 385055)) (lf 3288703017) (lf 16040845519) (lf 9372026984762365821102)) (node (node (lf 1253401) (lf 15435874321) (lf 1253401) (lf 1253401)) (lf 136901614297241) (lf 12765570287405265141786) (lf 140754603065566)) (node (node (lf 12819095703) (lf 136352864600136) (lf 12819095703) (lf 12819095703)) (lf 140200551833775) (lf 6913024067) (lf 3309867)) (node (lf 10920724719606218129416) (lf 114912455614601) (lf 1062978719843958954) (lf 3408231)))) (node (node (node (node (lf 1335431) (lf 3424627) (lf 1335431) (lf 1335431)) (lf 1053944579064422562) (lf 120410282221763) (lf 139104127639757)) (node (node (lf 1450129) (lf 10200743943) (lf 1450129) (lf 1450129)) (lf 12550824083) (lf 6107586579) (lf 9445818464107210014928)) (node (node (lf 102815008792731) (lf 128653061865496) (lf 102815008792731) (lf 102815008792731)) (lf 102816351084699) (lf 68725718556701) (lf 3350935)) (node (node (lf 12013838499) (lf 131956025983066) (lf 12013838499) (lf 12013838499)) (lf 13624713411) (lf 131407277777123) (lf 3277119))) (node (node (node (lf 73735) (lf 3416479) (lf 73735) (lf 73735)) (lf 12684992677) (lf 100344827939109294114947140) (lf 62129856897071)) (node (node (lf 801725406134829203) (lf 15435874311) (lf 801725406134829203) (lf 801725406134829203)) (lf 105015777091763) (lf 5839151175) (lf 16712007864)) (node (node (lf 6241394717) (lf 17046683688) (lf 6241394717) (lf 6241394717)) (lf 1024061) (lf 8523604055) (lf 3244303)) (node (node (lf 368677) (lf 138555109113976) (lf 368677) (lf 368677)) (lf 117111747289283) (lf 136355549880550) (lf 3195211))) (node (node (node (lf 368669) (lf 1187973) (lf 368669) (lf 368669)) (lf 12819243183) (lf 5302214727) (lf 140203907735759)) (node (node (lf 30238650343447) (lf 12214255633) (lf 30238650343447) (lf 30238650343447)) (lf 3825655833) (lf 696345) (lf 139104060407996)) (node (node (lf 6375612447) (lf 126456320278586) (lf 6375612447) (lf 6375612447)) (lf 8523341871) (lf 778273) (lf 3227943)) (node (lf 127005338427555) (lf 127007486173379) (lf 131407546245323) (lf 3318163))) (node (node (node (lf 1433745) (lf 14630821978) (lf 1433745) (lf 1433745)) (lf 132503030849709) (lf 7583965261) (lf 62129856946225)) (node (node (lf 84122774184073) (lf 16107044881) (lf 84122774184073) (lf 84122774184073)) (lf 1531963) (lf 122610245001371) (lf 141304359002361)) (node (node (lf 1318945) (lf 119860995244116) (lf 1318945) (lf 1318945)) (lf 1144019320927797406) (lf 15504007363) (lf 3309873)) (node (lf 58827831894059) (lf 1044949476249747652) (lf 68727060930667) (lf 3359083)))) (node (node (node (node (lf 1597603) (lf 3252619) (lf 1597603) (lf 1597603)) (lf 7315234859) (lf 129206509461699) (lf 1135039063399416012)) (node (node (lf 3422724115) (lf 12214255623) (lf 3422724115) (lf 3422724115)) (lf 1387141674337452068) (lf 51132995624981) (lf 9445818464106941382832)) (node (node (lf 102815008776339) (lf 139648178307096) (lf 102815008776339) (lf 102815008776339)) (lf 846779546229620890) (lf 121510733455517) (lf 3547567)) (node (node (lf 15235080355) (lf 128658296356966) (lf 15235080355) (lf 15235080355)) (lf 15235375299) (lf 131407277777063) (lf 3440961))) (node (node (node (lf 1122439) (lf 3539325) (lf 1122439) (lf 1122439)) (lf 3288719403) (lf 15906480331) (lf 61030076833871)) (node (node (lf 1946361877) (lf 16107044871) (lf 1946361877) (lf 1946361877)) (lf 105015642742935) (lf 12617996332616565440534) (lf 208915598770236)) (node (node (lf 10537361557) (lf 12214517814) (lf 10537361557) (lf 10537361557)) (lf 139100906021021) (lf 69825364451359) (lf 3490067)) (node (lf 30239321546787) (lf 954875284410613892) (lf 1925227) (lf 3178833))) (node (node (node (lf 1679505) (lf 1089576) (lf 1679505) (lf 1679505)) (lf 16040452267) (lf 14027448523) (lf 131407411994799)) (node (node (lf 84022336846697872777953286) (lf 13422362641) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 466985) (lf 1794139) (lf 210015244632126)) (node (node (lf 6375858207) (lf 138550948364346) (lf 6375858207) (lf 6375858207)) (lf 69823216705567) (lf 663585) (lf 3408169)) (node (lf 1035923583015338118) (lf 1646665) (lf 130307900137643) (lf 3490145))) (node (node (node (lf 1695879) (lf 15704563818) (lf 1695879) (lf 1695879)) (lf 450611) (lf 132505178579145) (lf 1657386792661942320)) (node (node (lf 828750302635278484) (lf 16912449553) (lf 828750302635278484) (lf 828750302635278484)) (lf 11584834534455803985946) (lf 120960977551514) (lf 141304291885304)) (node (node (lf 88521357631641) (lf 136353669906516) (lf 88521357631641) (lf 88521357631641)) (lf 1441185969646010400) (lf 1053968771877191842) (lf 3473717)) (node (lf 96218878664867) (lf 1044949476249747592) (lf 7315742765) (lf 3178861)))) (node (node (node (node (lf 172037) (lf 3449251) (lf 172037) (lf 172037)) (lf 7315234853) (lf 1053955576194228418) (lf 1135039063399170220)) (node (node (lf 5570256915) (lf 13422362631) (lf 5570256915) (lf 5570256915)) (lf 1387141674337337364) (lf 12544200348022960848916) (lf 1859763)) (node (node (lf 837756402579759250) (lf 14227767336) (lf 837756402579759250) (lf 837756402579759250)) (lf 8389107771) (lf 139103053717661) (lf 3178765)) (node (node (lf 1351717) (lf 139653412798566) (lf 1351717) (lf 1351717)) (lf 5167947843) (lf 1071984270166999206) (lf 3178821))) (node (node (node (lf 1122313) (lf 3441023) (lf 1122313) (lf 1122313)) (lf 3154468903) (lf 15906480325) (lf 69826438291503)) (node (node (lf 117108257235091) (lf 16912449543) (lf 117108257235091) (lf 117108257235091)) (lf 855785096552431766) (lf 5839167513) (lf 1711436585126035516)) (node (node (lf 14832378013) (lf 131953610063926) (lf 14832378013) (lf 14832378013)) (lf 138551150084252) (lf 140202699612319) (lf 3277077)) (node (lf 56628540153895) (lf 56630687899719) (lf 59930564976683) (lf 3359063))) (node (node (node (lf 918828892453732484) (lf 12483338298) (lf 918828892453732484) (lf 918828892453732484)) (lf 8781505959783715651750) (lf 14966972619) (lf 140203773452463)) (node (node (lf 711652314142883974) (lf 704529) (lf 711652314142883974) (lf 711652314142883974)) (lf 8120639529) (lf 50033349713947) (lf 141304358887647)) (node (node (lf 14966595743) (lf 119860189937736) (lf 14966595743) (lf 14966595743)) (lf 105015911309471) (lf 876643) (lf 3162411)) (node (lf 10920724719606218145828) (lf 5436416069) (lf 129207851638955) (lf 3424613))) (node (node (node (lf 927837191354318982) (lf 16644087928) (lf 927837191354318982) (lf 927837191354318982)) (lf 3959873587) (lf 5839167571) (lf 141303419363561)) (node (node (lf 1269787) (lf 10200875032) (lf 1269787) (lf 1269787)) (lf 105016045559979) (lf 6241869901) (lf 3162371)) (node (node (lf 1335331) (lf 15435874390) (lf 1335331) (lf 1335331)) (lf 1597507) (lf 195720318304292) (lf 3408183)) (node (lf 129204227498147) (lf 50033081294923) (lf 68727060930637) (lf 3285391))))) (node (node (node (node (node (lf 286739) (lf 3482023) (lf 286739) (lf 286739)) (lf 129205167022243) (lf 12175328513094859710530) (lf 139104396091627)) (node (node (lf 663569) (lf 1187847) (lf 663569) (lf 663569)) (lf 12282388643) (lf 5839151171) (lf 141303419347153)) (node (node (lf 50031738707987) (lf 10201251864) (lf 50031738707987) (lf 50031738707987)) (lf 105015911276715) (lf 8389369941) (lf 3260675)) (node (node (lf 6644097059) (lf 17046683734) (lf 6644097059) (lf 6644097059)) (lf 5033746499) (lf 1612349146651181126) (lf 3391803))) (node (node (node (lf 1351813) (lf 3219847) (lf 1351813) (lf 1351813)) (lf 15906218155) (lf 6241755205) (lf 62129856929839)) (node (node (lf 10403111059) (lf 1106006) (lf 10403111059) (lf 10403111059)) (lf 11437260579666835947542) (lf 14295793812) (lf 17181909224)) (node (node (lf 1946378261) (lf 16107044904) (lf 1946378261) (lf 1946378261)) (lf 68723570860061) (lf 6376087639) (lf 3326221)) (node (node (lf 3020234789) (lf 136355548954736) (lf 3020234789) (lf 3020234789)) (lf 97926090784102505085681668) (lf 132506789404873) (lf 3227975))) (node (node (node (lf 237585) (lf 1089543) (lf 237585) (lf 237585)) (lf 7449600047) (lf 5436465223) (lf 140203907735783)) (node (node (lf 954848892909928580) (lf 10201735192) (lf 954848892909928580) (lf 954848892909928580)) (lf 3825655833) (lf 8120885273) (lf 140754468831452)) (node (node (lf 1302559) (lf 116560715481146) (lf 1302559) (lf 1302559)) (lf 8523341883) (lf 778333) (lf 3244315)) (node (lf 88859811084653856798556166) (lf 113812943986883) (lf 13355929156955920744490) (lf 3490139))) (node (node (node (lf 647215) (lf 704517) (lf 647215) (lf 647215)) (lf 7583703085) (lf 8781650092566125297862) (lf 9372026984762097385646)) (node (node (lf 18143619768341) (lf 15436226662) (lf 18143619768341) (lf 18143619768341)) (lf 12416630936) (lf 122610379350219) (lf 140754603065534)) (node (node (lf 14966579351) (lf 138551887888456) (lf 14966579351) (lf 14966579351)) (lf 140200551833759) (lf 6913024035) (lf 3457325)) (node (lf 1400875) (lf 128107132035269) (lf 1071985919098699946) (lf 3424615)))) (node (node (node (node (lf 1597575) (lf 3473779) (lf 1597575) (lf 1597575)) (lf 1417261) (lf 129206375243971) (lf 139104127639725)) (node (node (lf 1712273) (lf 10201653272) (lf 1712273) (lf 1712273)) (lf 837769598262853778) (lf 1744981) (lf 9445818464107210014896)) (node (node (lf 120407194837147) (lf 131951596797976) (lf 120407194837147) (lf 120407194837147)) (lf 855787295844221098) (lf 105181121517887267174711324) (lf 3416479)) (node (node (lf 15235063971) (lf 136354072559706) (lf 15235063971) (lf 15235063971)) (lf 15235326147) (lf 128108608643271) (lf 3350935))) (node (node (node (lf 188423) (lf 3441021) (lf 188423) (lf 188423)) (lf 15906349229) (lf 14027432139) (lf 69826572574799)) (node (node (lf 1220629) (lf 15436144742) (lf 1220629) (lf 1220629)) (lf 101717107957927) (lf 6376054855) (lf 140754200363192)) (node (node (lf 4093878293) (lf 102266795671606) (lf 4093878293) (lf 4093878293)) (lf 8389107757) (lf 8523604047) (lf 3260687)) (node (node (lf 11074289796) (lf 139654620758136) (lf 11074289796) (lf 11074289796)) (lf 117111747322053) (lf 131957033582792) (lf 3244363))) (node (node (node (lf 9887797121271134814212) (lf 10200743941) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 16040468655) (lf 7449731147) (lf 140203907735727)) (node (node (lf 47832447000599) (lf 12215001142) (lf 47832447000599) (lf 47832447000599)) (lf 8120639543) (lf 991305) (lf 2089087)) (node (node (lf 2080595991) (lf 128655343566906) (lf 2080595991) (lf 2080595991)) (lf 8523341855) (lf 6376005665) (lf 3260711)) (node (lf 127005875298467) (lf 927851487757353094) (lf 131407546245291) (lf 3375457))) (node (node (node (lf 1695889) (lf 15435874309) (lf 1695889) (lf 1695889)) (lf 97318457409680) (lf 7583965257) (lf 1657386792662171728)) (node (node (lf 101715094462613) (lf 16107315312) (lf 101715094462613) (lf 101715094462613)) (lf 33539064422427) (lf 122060556427466) (lf 141304359002353)) (node (node (lf 270367) (lf 126458065109076) (lf 270367) (lf 270367)) (lf 9371806279240076607646) (lf 15504007331) (lf 3375413)) (node (lf 58827831861283) (lf 936859236700815496) (lf 62129722712109) (lf 3391851)))) (node (node (node (node (lf 873787397950718084) (lf 3375481) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288703013) (lf 129207314800843) (lf 1135039063399415980)) (node (node (lf 5570207763) (lf 12214919222) (lf 5570207763) (lf 5570207763)) (lf 1387141674337452052) (lf 6241820741) (lf 811059)) (node (node (lf 120407194820755) (lf 12214255656) (lf 120407194820755) (lf 120407194820755)) (lf 855786745484361882) (lf 139103053766861) (lf 3383707)) (node (node (lf 12013887651) (lf 131956831289446) (lf 12013887651) (lf 12013887651)) (lf 1017924579749298371) (lf 131407143526567) (lf 3473729))) (node (node (node (lf 1237127) (lf 3359103) (lf 1237127) (lf 1237127)) (lf 3288719399) (lf 14027432133) (lf 69826438324303)) (node (node (lf 5704458261) (lf 16107233392) (lf 5704458261) (lf 5704458261)) (lf 855785096552530086) (lf 712789) (lf 208915598639164)) (node (node (lf 12684861595) (lf 119858981978166) (lf 12684861595) (lf 12684861595)) (lf 103916332482716) (lf 69825364418639) (lf 3178773)) (node (lf 56627600613411) (lf 954875284611965060) (lf 61030211084363) (lf 3211601))) (node (node (node (lf 1417373) (lf 12214255621) (lf 1417373) (lf 1417373)) (lf 12819226791) (lf 14966989007) (lf 140203773485263)) (node (node (lf 84023517438318590189256710) (lf 13422960712) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 466969) (lf 51133398278219) (lf 210015244501054)) (node (node (lf 10805829787) (lf 139650460008506) (lf 10805829787) (lf 10805829787)) (lf 69823216672799) (lf 1585318752055590944) (lf 3424553)) (node (lf 1035927981531652230) (lf 44535120453701) (lf 131407411962059) (lf 3514795))) (node (node (node (lf 1433759) (lf 16107044869) (lf 1433759) (lf 1433759)) (lf 483379) (lf 941365585509941392) (lf 1657386792527724592)) (node (node (lf 828746454143238280) (lf 16912621692) (lf 828746454143238280) (lf 828746454143238280)) (lf 11584825526706189451290) (lf 122060489179290) (lf 141304291885296)) (node (node (lf 88521290514576) (lf 138552693194836) (lf 88521290514576) (lf 88521290514576)) (lf 1441185969645944864) (lf 7315677221) (lf 3506485)) (node (lf 102816082665643) (lf 1044949476249731208) (lf 8389533805) (lf 3195245)))) (node (node (node (node (lf 303109) (lf 3473785) (lf 303109) (lf 303109)) (lf 7315365933) (lf 1053962173263995074) (lf 1957999)) (node (node (lf 82814444134824463330082835) (lf 13422878792) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1499191) (lf 121510330671253) (lf 1851570)) (node (node (lf 981871590655615122) (lf 704552) (lf 981871590655615122) (lf 981871590655615122)) (lf 4094124077) (lf 995415378645057692) (lf 3195149)) (node (node (lf 2751766563) (lf 131957099724906) (lf 2751766563) (lf 2751766563)) (lf 5704818755) (lf 1044962122311188646) (lf 3195205))) (node (node (node (lf 40134926082057) (lf 3473791) (lf 40134926082057) (lf 40134926082057)) (lf 4228243499) (lf 15906611405) (lf 132507192090855)) (node (node (lf 117108525670547) (lf 16912539772) (lf 117108525670547) (lf 117108525670547)) (lf 855784546461073558) (lf 712777) (lf 141304224653533)) (node (node (lf 12684861589) (lf 136351656640566) (lf 12684861589) (lf 12684861589)) (lf 1564735) (lf 139652943790286) (lf 3227927)) (node (lf 56628003266595) (lf 56630687883331) (lf 61030076801099) (lf 3424599))) (node (node (node (lf 253969) (lf 13422362629) (lf 253969) (lf 253969)) (lf 1450033) (lf 16040714443) (lf 9372026984762366017742)) (node (node (lf 819738705199775878) (lf 1187926) (lf 819738705199775878) (lf 819738705199775878)) (lf 8120639513) (lf 12765570287955625001034) (lf 141304358887615)) (node (node (lf 10671579287) (lf 126457259802696) (lf 10671579287) (lf 10671579287)) (lf 140200551866551) (lf 811075) (lf 3195179)) (node (lf 10920688686960707141640) (lf 4899512329) (lf 1071986469458690250) (lf 3457381))) (node (node (node (lf 1187857) (lf 16912449541) (lf 1187857) (lf 1187857)) (lf 3691405347) (lf 6107603027) (lf 132507192074417)) (node (node (lf 50029859676187) (lf 100065759117336) (lf 50029859676187) (lf 50029859676187)) (lf 105016045559963) (lf 8389369947) (lf 3187075)) (node (node (lf 2617548835) (lf 15704342614) (lf 2617548835) (lf 2617548835)) (lf 4765294659) (lf 195719646969892) (lf 3424567)) (node (lf 129205167038635) (lf 58829979623499) (lf 68727060930605) (lf 3375473))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3359091) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 837765199746654370) (lf 120410416455883) (lf 132507057873101)) (node (node (lf 1187977) (lf 1105937) (lf 1187977) (lf 1187977)) (lf 12282388627) (lf 5839151123) (lf 141303419314385)) (node (node (lf 10404224882845128286226) (lf 119856968712216) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015911276699) (lf 8389369933) (lf 3293443)) (node (node (lf 6644129827) (lf 126458467762266) (lf 6644129827) (lf 6644129827)) (lf 6644392003) (lf 1612349146651181094) (lf 3440955))) (node (node (node (lf 1613957) (lf 3375485) (lf 1613957) (lf 1613957)) (lf 12685025453) (lf 7315497029) (lf 69826572574823)) (node (node (lf 12013723795) (lf 14630469639) (lf 12013723795) (lf 12013723795)) (lf 11437233557518980268054) (lf 120960574849172) (lf 140754200363192)) (node (node (lf 6241361947) (lf 16643981352) (lf 6241361947) (lf 6241361947)) (lf 499757) (lf 8523604059) (lf 3162383)) (node (node (lf 3020234789) (lf 138554572243056) (lf 3020234789) (lf 3020234789)) (lf 112713432342723) (lf 136904835915977) (lf 3342663))) (node (node (node (lf 368657) (lf 1187845) (lf 368657) (lf 368657)) (lf 11879702699) (lf 6376005711) (lf 132507192058063)) (node (node (lf 1237015) (lf 327697) (lf 1237015) (lf 1237015)) (lf 8120639543) (lf 696393) (lf 140754468831420)) (node (node (lf 2214846491) (lf 12482953274) (lf 2214846491) (lf 2214846491)) (lf 4228309023) (lf 6376104017) (lf 3277083)) (node (lf 88859811120685952352403462) (lf 127007083520195) (lf 13355938164155175485482) (lf 3539291))) (node (node (node (lf 9961593105864873607174) (lf 1089622) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7583703081) (lf 1712209) (lf 1974385)) (node (node (lf 1677893641) (lf 15704342545) (lf 1677893641) (lf 1677893641)) (lf 16644513974) (lf 122610379350171) (lf 140754602934462)) (node (node (lf 14966841503) (lf 139651399532616) (lf 14966841503) (lf 14966841503)) (lf 860289795624386718) (lf 7181459523) (lf 3178801)) (node (lf 58827831877675) (lf 114912455598217) (lf 1941613) (lf 3457383)))) (node (node (node (node (lf 1335443) (lf 3506547) (lf 1335443) (lf 1335443)) (lf 3288703019) (lf 129207314784459) (lf 139104396091597)) (node (node (lf 1543675923) (lf 327687) (lf 1543675923) (lf 1543675923)) (lf 3825623077) (lf 5704933445) (lf 8892402629997261095088)) (node (node (lf 102814874558611) (lf 136349643374616) (lf 102814874558611) (lf 102814874558611)) (lf 855787295844221082) (lf 121510733455565) (lf 3449251)) (node (node (lf 11476983971) (lf 138553095848026) (lf 11476983971) (lf 11476983971)) (lf 13624729795) (lf 128108608643239) (lf 3375425))) (node (node (node (lf 319495) (lf 3473789) (lf 319495) (lf 319495)) (lf 8707709976289488486564) (lf 13758980293) (lf 69826572574767)) (node (node (lf 1677893651) (lf 15704342535) (lf 1677893651) (lf 1677893651)) (lf 105015777091751) (lf 52232641470487) (lf 2072701)) (node (node (lf 6241361941) (lf 109963377180726) (lf 6241361941) (lf 6241361941)) (lf 8389107741) (lf 8523603999) (lf 3293455)) (node (node (lf 11544076420) (lf 139654889193596) (lf 11544076420) (lf 11544076420)) (lf 918844288368394372) (lf 136355080093896) (lf 3342667))) (node (node (node (lf 1286289) (lf 10201636888) (lf 1286289) (lf 1286289)) (lf 11745452199) (lf 6375989319) (lf 140203773485287)) (node (node (lf 47832446984211) (lf 12482723857) (lf 47832446984211) (lf 47832446984211)) (lf 31339772715033) (lf 598041) (lf 69826438225983)) (node (node (lf 4228112411) (lf 131953878499386) (lf 4228112411) (lf 4228112411)) (lf 69823216705591) (lf 761937) (lf 3309863)) (node (lf 127005875364007) (lf 1035937878814244998) (lf 130307900334283) (lf 3408225))) (node (node (node (lf 1302663) (lf 15436128358) (lf 1302663) (lf 1302663)) (lf 131953275027600) (lf 101553901283135817486237712) (lf 1657386792662171696)) (node (node (lf 101715094446217) (lf 16643981329) (lf 101715094446217) (lf 101715094446217)) (lf 11584834534455804051498) (lf 122060556427418) (lf 141304358969585)) (node (node (lf 270365) (lf 128657088397396) (lf 270365) (lf 270365)) (lf 4228358193) (lf 15772442819) (lf 3391797)) (node (lf 10994520702001000833058) (lf 8560226109437932765320) (lf 8389501035) (lf 3441003)))) (node (node (node (node (lf 1089541) (lf 3408249) (lf 1089541) (lf 1089541)) (lf 7315267629) (lf 129207314768067) (lf 1080994218401956012)) (node (node (lf 1812127763) (lf 12482723847) (lf 1812127763) (lf 1812127763)) (lf 1387139474911428628) (lf 5704818709) (lf 679987)) (node (node (lf 120409073901723) (lf 12482723880) (lf 120409073901723) (lf 120409073901723)) (lf 1548349) (lf 139103053766813) (lf 3211529)) (node (node (lf 15235113123) (lf 136354877866086) (lf 15235113123) (lf 15235113123)) (lf 1613893) (lf 127008828350631) (lf 3522881))) (node (node (node (lf 1368199) (lf 3383707) (lf 1368199) (lf 1368199)) (lf 4228259887) (lf 14832771277) (lf 69826438324271)) (node (node (lf 5704491029) (lf 16643981319) (lf 5704491029) (lf 5704491029)) (lf 855785096552530070) (lf 5839167561) (lf 1711436585126035516)) (node (node (lf 14832345243) (lf 126456051843126) (lf 14832345243) (lf 14832345243)) (lf 138551150198956) (lf 69825364418591) (lf 3195157)) (node (lf 30239724216359) (lf 1630279) (lf 61030211084331) (lf 3342673))) (node (node (node (lf 1679517) (lf 12214902838) (lf 1679517) (lf 1679517)) (lf 16040452263) (lf 16040730831) (lf 140203773485231)) (node (node (lf 100615582834835) (lf 14227767313) (lf 100615582834835) (lf 100615582834835)) (lf 991289) (lf 51133398278171) (lf 1720444884026638398)) (node (node (lf 10805829783) (lf 116561655005256) (lf 10805829783) (lf 10805829783)) (lf 96114251522628260181950494) (lf 1859683) (lf 3457321)) (node (lf 26940786663461) (lf 40136939708425) (lf 131407411962027) (lf 3375461))) (node (node (node (lf 1695903) (lf 16107217008) (lf 1695903) (lf 1695903)) (lf 417827) (lf 1080978823360118928) (lf 132507192107241)) (node (node (lf 828750302635278472) (lf 17046683665) (lf 828750302635278472) (lf 828750302635278472)) (lf 11584834533905444192282) (lf 1810525) (lf 141304291852528)) (node (node (lf 88521290481808) (lf 139652204838996) (lf 88521290481808) (lf 88521290481808)) (lf 1441185969377509408) (lf 7315431461) (lf 3522869)) (node (lf 129204361732267) (lf 1663051) (lf 7584194637) (lf 3309933)))) (node (node (node (node (lf 565253) (lf 3506553) (lf 565253) (lf 565253)) (lf 90673421238059478307651620) (lf 1679437) (lf 62129856929895)) (node (node (lf 10134659219) (lf 14227767303) (lf 10134659219) (lf 10134659219)) (lf 30239992635415) (lf 14765695172) (lf 2039929)) (node (node (lf 981886983818403986) (lf 14630469672) (lf 981886983818403986) (lf 981886983818403986)) (lf 4094124061) (lf 1135028616763637916) (lf 3244301)) (node (node (lf 2751766563) (lf 136355146301546) (lf 2751766563) (lf 2751766563)) (lf 5167980613) (lf 1071984270166769830) (lf 3227973))) (node (node (node (lf 79791760533807327459983364) (lf 3506559) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7449468971) (lf 8707854109071898132676) (lf 140203907735787)) (node (node (lf 117108525703317) (lf 17046683655) (lf 117108525703317) (lf 117108525703317)) (lf 1515577) (lf 991319) (lf 141304224653501)) (node (node (lf 14832345237) (lf 138550679928886) (lf 14832345237) (lf 14832345237)) (lf 4228341815) (lf 122610177917086) (lf 3277079)) (node (lf 56628540137507) (lf 56630687948871) (lf 61030076801067) (lf 3359067))) (node (node (node (lf 385041) (lf 13422862408) (lf 385041) (lf 385041)) (lf 3288719401) (lf 14966972615) (lf 9372026984762366017710)) (node (node (lf 819742003801809030) (lf 14630469649) (lf 819742003801809030) (lf 819742003801809030)) (lf 3825541145) (lf 12765570287955625000986) (lf 141304358756543)) (node (node (lf 12819095707) (lf 128656283091016) (lf 12819095707) (lf 12819095707)) (lf 140200551866543) (lf 811043) (lf 3244331)) (node (lf 10920724715757726105608) (lf 128106595147973) (lf 1071986469458690218) (lf 3539301))) (node (node (node (lf 139273) (lf 16912523388) (lf 139273) (lf 139273)) (lf 3691405331) (lf 5704933443) (lf 141303419363537)) (node (node (lf 50029725442067) (lf 102264782405656) (lf 50029725442067) (lf 50029725442067)) (lf 103916399648939) (lf 6241869853) (lf 3195139)) (node (node (lf 2885984291) (lf 16107044950) (lf 2885984291) (lf 2885984291)) (lf 5033730115) (lf 1603340847549022244) (lf 3473719)) (node (lf 102816082649251) (lf 58829979639883) (lf 8389501005) (lf 3408241))))) (node (node (node (node (node (lf 1204359) (lf 3391859) (lf 1204359) (lf 1204359)) (lf 1053937981860438178) (lf 129206509478091) (lf 132507057873069)) (node (node (lf 1319057) (lf 1187975) (lf 1319057) (lf 1319057)) (lf 12550824099) (lf 6107586627) (lf 141303419314353)) (node (node (lf 10404368998033204142098) (lf 126454038577176) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015911211163) (lf 8389369885) (lf 3326211)) (node (node (lf 11208532131) (lf 128657491050586) (lf 11208532131) (lf 11208532131)) (lf 13356277955) (lf 1612345298024710182) (lf 3522875))) (node (node (node (lf 1105927) (lf 3391869) (lf 1105927) (lf 1105927)) (lf 15906250925) (lf 7315628109) (lf 62129856897103)) (node (node (lf 12013756563) (lf 14630838362) (lf 12013756563) (lf 12013756563)) (lf 11437260579666835849238) (lf 120960574849172) (lf 17181909176)) (node (node (lf 4093911069) (lf 16912449576) (lf 4093911069) (lf 4093911069)) (lf 499741) (lf 6376087583) (lf 3211535)) (node (node (lf 335909) (lf 139654083887216) (lf 335909) (lf 335909)) (lf 117111478853827) (lf 136905372803273) (lf 3162443))) (node (node (node (lf 630801) (lf 1089553) (lf 630801) (lf 630801)) (lf 11879702695) (lf 7449747535) (lf 132507192058031)) (node (node (lf 47830433718291) (lf 1187880) (lf 47830433718291) (lf 47830433718291)) (lf 3825655849) (lf 991317) (lf 140754468700348)) (node (node (lf 4228128799) (lf 119859250413626) (lf 4228128799) (lf 4228128799)) (lf 8523341879) (lf 6376103969) (lf 3211559)) (node (lf 100617059360931) (lf 127007486189767) (lf 131407546245347) (lf 3178845))) (node (node (node (lf 1302673) (lf 14630469637) (lf 1302673) (lf 1302673)) (lf 91882494582086001678942224) (lf 7583965263) (lf 62129856946257)) (node (node (lf 3825410069) (lf 15704662122) (lf 3825410069) (lf 3825410069)) (lf 16644513944) (lf 121510733373595) (lf 140203706269886)) (node (node (lf 8191210140627843104918) (lf 14227783764) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1144019321196232862) (lf 15772475619) (lf 3260721)) (node (lf 58827026554915) (lf 128106595131529) (lf 7584194667) (lf 3539303)))) (node (node (node (node (lf 1597587) (lf 3539315) (lf 1597587) (lf 1597587)) (lf 3020251173) (lf 120410416439491) (lf 139104396091565)) (node (node (lf 1812111379) (lf 1105960) (lf 1812111379) (lf 1812111379)) (lf 4094058533) (lf 5704933397) (lf 9445818464107209818288)) (node (node (lf 120409073885339) (lf 138548666662936) (lf 120409073885339) (lf 120409073885339)) (lf 855787295844155546) (lf 139103053766869) (lf 3482023)) (node (node (lf 12013854883) (lf 139652607492186) (lf 12013854883) (lf 12013854883)) (lf 15235342531) (lf 131407277777095) (lf 3408193))) (node (node (node (lf 581639) (lf 3506557) (lf 581639) (lf 581639)) (lf 1433647) (lf 14832738507) (lf 69826438324327)) (node (node (lf 5704425491) (lf 15704580202) (lf 5704425491) (lf 5704425491)) (lf 105015777091735) (lf 47834326425623) (lf 208915598770268)) (node (node (lf 6241624093) (lf 116560447045686) (lf 6241624093) (lf 6241624093)) (lf 139100906021037) (lf 69825364451415) (lf 3326223)) (node (lf 1368103) (lf 954873085387358340) (lf 136355549880520) (lf 3391821))) (node (node (node (lf 1417361) (lf 327685) (lf 1417361) (lf 1417361)) (lf 12819226795) (lf 7449862223) (lf 131407411994831)) (node (node (lf 47832447049751) (lf 12483436602) (lf 47832447049751) (lf 47832447049751)) (lf 66524279136297) (lf 991257) (lf 210015244632158)) (node (node (lf 6375596059) (lf 136351925076026) (lf 6375596059) (lf 6375596059)) (lf 69823216705583) (lf 761889) (lf 3375401)) (node (lf 819750800901554310) (lf 1035941177349128326) (lf 130307900334251) (lf 3473761))) (node (node (node (lf 1433735) (lf 15704342533) (lf 1433735) (lf 1433735)) (lf 1466419) (lf 132505178595529) (lf 13577312605488510795824)) (node (node (lf 720660063086346376) (lf 16644186232) (lf 720660063086346376) (lf 720660063086346376)) (lf 11584834534455804051482) (lf 999920078253801626) (lf 141304224751857)) (node (node (lf 270361) (lf 131955623329876) (lf 270361) (lf 270361)) (lf 1441185969646010416) (lf 15772442787) (lf 3424565)) (node (lf 10994736874783114616866) (lf 1044945627757707400) (lf 7315742797) (lf 3457387)))) (node (node (node (node (lf 73733) (lf 3424633) (lf 73733) (lf 73733)) (lf 4094009381) (lf 981897982156300482) (lf 1135037413930401964)) (node (node (lf 5570224147) (lf 12483354682) (lf 5570224147) (lf 5570224147)) (lf 1387141673934684180) (lf 51132995510293) (lf 203416228479026)) (node (node (lf 120409073868947) (lf 13422362664) (lf 120409073868947) (lf 120409073868947)) (lf 499771) (lf 139103053717709) (lf 3227913)) (node (node (lf 8338730055520019054755) (lf 138553901154406) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4899512387) (lf 1071984270166999238) (lf 3547567))) (node (node (node (lf 1630343) (lf 3408255) (lf 1630343) (lf 1630343)) (lf 7449485359) (lf 14832738501) (lf 69826438291535)) (node (node (lf 83418980732527781374738436) (lf 16644104312) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 828762948696850582) (lf 8120885333) (lf 1711436585126035516)) (node (node (lf 10805813397) (lf 128655075131446) (lf 10805813397) (lf 10805813397)) (lf 138551150198940) (lf 140202699612367) (lf 3227925)) (node (lf 56628003282983) (lf 56629748359235) (lf 59930565173291) (lf 3424597))) (node (node (node (lf 1679533) (lf 12482723845) (lf 1679533) (lf 1679533)) (lf 16040583343) (lf 13893198023) (lf 140203773452495)) (node (node (lf 100615985504407) (lf 14228267092) (lf 100615985504407) (lf 100615985504407)) (lf 3825541145) (lf 51133398212635) (lf 1720444884026638398)) (node (node (lf 12819112095) (lf 13422477384) (lf 12819112095) (lf 12819112095)) (lf 105015911309487) (lf 843875) (lf 3522857)) (node (lf 89462576903014139050622984) (lf 5436416071) (lf 131407411765419) (lf 3391845))) (node (node (node (lf 1695919) (lf 16643981317) (lf 1695919) (lf 1695919)) (lf 417811) (lf 1080978823225868432) (lf 141303419363565)) (node (node (lf 828750302635262088) (lf 17046839422) (lf 828750302635262088) (lf 828750302635262088)) (lf 105016045559987) (lf 6241869909) (lf 141304157634800)) (node (node (lf 88521156264080) (lf 14630469718) (lf 88521156264080) (lf 88521156264080)) (lf 1441184869865881632) (lf 195720318304324) (lf 3359031)) (node (lf 102815948431523) (lf 43435877294147) (lf 7584194605) (lf 3342701)))) (node (node (node (node (lf 1122437) (lf 3539321) (lf 1122437) (lf 1122437)) (lf 11879686315) (lf 5436448843) (lf 69826572574827)) (node (node (lf 10403094675) (lf 14228185172) (lf 10403094675) (lf 10403094675)) (lf 34638307581975) (lf 120960574849172) (lf 25233924152)) (node (node (lf 1286173) (lf 15435874344) (lf 1286173) (lf 1286173)) (lf 8389107771) (lf 1135028616360984732) (lf 3260685)) (node (node (lf 3020202019) (lf 138554169589866) (lf 3020202019) (lf 3020202019)) (lf 5704851525) (lf 1071983720075411622) (lf 3342661))) (node (node (node (lf 684626317392527492) (lf 3539327) (lf 684626317392527492) (lf 684626317392527492)) (lf 4228243495) (lf 1695823) (lf 132507192090831)) (node (node (lf 702645114753925252) (lf 17046757502) (lf 702645114753925252) (lf 702645114753925252)) (lf 466999) (lf 712729) (lf 141304224522429)) (node (node (lf 14832607389) (lf 139650191573046) (lf 14832607389) (lf 14832607389)) (lf 4228341807) (lf 139652943790238) (lf 3162395)) (node (lf 56628540203047) (lf 98530627489893313900199942) (lf 13355938164705535475786) (lf 3391835))) (node (node (node (lf 647185) (lf 14227767301) (lf 647185) (lf 647185)) (lf 7583703087) (lf 16040714439) (lf 8855513644349823500462)) (node (node (lf 819742003734659206) (lf 14630920282) (lf 819742003734659206) (lf 819742003734659206)) (lf 8120639529) (lf 12765570287955624935450) (lf 140203773386943)) (node (node (lf 14966579355) (lf 131954818023496) (lf 14966579355) (lf 14966579355)) (lf 140200551866527) (lf 7181492323) (lf 3260715)) (node (lf 10920724719606218145800) (lf 110514274869385) (lf 1071986469458493610) (lf 3359079))) (node (node (node (lf 270353) (lf 17046683653) (lf 270353) (lf 270353)) (lf 3959840803) (lf 5704933395) (lf 141303419347177)) (node (node (lf 50031738724379) (lf 109961363914776) (lf 50031738724379) (lf 50031738724379)) (lf 103916399648923) (lf 68725718605909) (lf 3219847)) (node (node (lf 6644080675) (lf 16643981398) (lf 6644080675) (lf 6644080675)) (lf 5570601027) (lf 195720318058532) (lf 3522871)) (node (lf 129204361715875) (lf 58829979607107) (lf 8389500973) (lf 3441009))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x4c408c806700b1 0x25fa4d7c021013e 0x259a4d8c9710966 0x26c64d884c7097a) (w 0x132e25e84cb12ad 0x26ce1c583890bb5 0x1abc4dac70d1055 0x26e63938064936f)) (q (w 0x19437e88230e4d 0x6f40df89bb800a 0xf0c2078392937b 0x26fe19486b08787) (w 0x14dc27549c18be6 0x1624e2c4131387 0x160a4e3c60b0c12 0x20d43bb49c98fbe))) (q (q (w 0xa844e6c8131397 0x1be44108718939f 0x4a4e8c0050096 0x17824e9c56d0ade) (w 0x124eac56d082a 0x1bec05786f98df2 0x276630e858493af 0x1c6e02586ff0e35)) (q (w 0x1ba437249db8e4e 0x8ac218805893bb 0x4a4efc5dd0bc6 0x271a4f0c2870512) (w 0x144c02c49e38662 0x272638989c893cb 0x1a6a4f3c5670d35 0x6e415049e98b9e)))) (q (q (q (w 0x27b606582a293d7 0x15dc3edc70f0fb5 0x45c27649ef9036 0xc340b284ec93e3) (w 0x27d609f830c93e7 0x1df44fbc8030fc9 0x27ee414881493f3 0x1bac37049fd8fae)) (q (w 0xe542bd49ff8c92 0x280e17f84ec9403 0x1d3a502c4310d85 0x281e0ec87df106a) (w 0x162504c43109e1 0x1712505c4310446 0x15ac0094a0d8ab2 0x284637686e0941f))) (q (q (w 0x1fa2509c25700f1 0x285641287e9906a 0x15642f689bf0b7e 0x15642f685be942f) (w 0x286e31d85e29433 0x28762ac85e70b81 0x1e250fc2030bc5 0x284a510c65908be)) (q (w 0x20843cc4a1388be 0x8c40f64a238f4e 0xdc407182a2944b 0x1dac3c6877b0526) (w 0x20cc41c87130e1a 0x156c00240e384e2 0x281237fc6ff0dfa 0x10ec2f04a05885e))))) (q (q (q (q (w 0x289e09f851d085e 0x1f7a514c5570af1 0x161c3b58a2b906a 0x9c416081b9052a) (w 0x9cc18f8290945b 0x1d7e3fc875e945f 0x11ec42f4a318e8a 0x27ee4fd876c9467)) (q (w 0x20e23d1c8110f45 0x6414a4a359032 0x1c4c3c04a378036 0x1d2251cc2ed0f03) (w 0xa0c00947499022 0x155c2bd4a3b850a 0x205438587d7147b 0x290627d86b2947f))) (q (q (w 0x1dc2521c8351065 0x291e2bd8a458fb6 0x2054414876d0529 0x1dd638887749493) (w 0x10542794a4b852a 0x293e30d8598949b 0x1f82528c5250da5 0x272c3b54a538e16)) (q (w 0x9c414a82a114ab 0x209a52bc01b0032 0x296e40a8a599052 0x1b3a52ec6430dc5) (w 0x201252fc7131066 0x298634b876b106a 0x1aca531c70f0ea9 0x20cc3694a658632)))) (q (q (q (w 0x18ac3674a678e26 0x29ae20a84f094d3 0x28a2536ca670ed5 0x16844394a6f8be6) (w 0x6e40f0886b04ca 0x1d02538c01b002e 0x41c39387419046 0x113c368472780ca)) (q (w 0x205c34f4a738da6 0x204c34f4a758e1a 0x29e6419871314ef 0x205a39fc8210e7d) (w 0x20d43c64a7b8e1a 0xeac24e4a7d8eee 0x2a0651a86d094ff 0x1f5a541c60f00b1))) (q (q (w 0x29e43674a859052 0x2a26414876c950f 0x1b3a524ca490d3d 0x2a243c74447888e) (w 0x2a361da85829517 0x1e2547c5a10d45 0x290c3e54a9184a6 0x195c37047cb8d9e)) (q (w 0x2a5654287509527 0xc3254bc5290da5 0x161254cc28106b6 0x161a54dc5570c4a) (w 0x155c2c14a9d8aae 0x1dba550c625153f 0x18345414aa3936a 0x7400d8a3c9507)))))) (q (q (q (q (q (w 0x2a9e29586d4954b 0x1f52554caa30d65 0x20643a94aab9486 0x2abe31b86ce955b) (w 0x2a723abc7110ead 0x29de53b87130fbe 0x218a558c1170625 0x17cc3574ab3897e)) (q (w 0x2ade552886a956b 0x177255cc11709e5 0xc7c1774abb8d32 0x194384872e957b) (w 0x111e22284468e13 0x1ac2397c32910f5 0xee42c14abf8be6 0x1e22561c55f1583))) (q (q (w 0x1f523c4c72b0ff2 0x9940f04ac59456 0x772563c01b002e 0x20d43dc4a7194e2) (w 0x2b2640c87ba8f73 0x2902565c3470da5 0x291414c4acd8652 0x2b462948aca959f)) (q (w 0xa7c374872f06dd 0x1bb4439826503ae 0x21aa0ebc01b002e 0x6e430d85550b32) (w 0x295c3688697035e 0x21fc5658347095a 0x20cc3a8878f03ae 0x1db4389870b100a)))) (q (q (q (w 0x213c13882950ed6 0x6417086a110a6 0x75e559884b0036 0x2b1a14fc8290ea1) (w 0x21cc4358aa5152a 0x1aa42d385a5109e 0x75e0eb84bb10b6 0x2a5a397c82b1381)) (q (w 0x1aba52bc7131066 0x75c4314ac79056 0x5c53841d790ee 0x1c2c3a886a30036) (w 0x213c13882950eda 0x6c00c82e110a6 0x2b4e31e8a1094e3 0x2acc4258a710d4d))) (q (q (w 0x2ada0ebc87703ae 0x290c412484b8b4a 0x2ace15e86a894e3 0x213a55bca710d5d) (w 0x1a9a0ebc1d705a2 0x205434f4ad5857a 0x1b4256cc70b15af 0x17b44374adb868e)) (q (w 0x2b6656c876c95bb 0xfca56fc61b150d 0x186c3674ae18936 0x2b9640d869e95c7) (w 0x1662387c7550e1e 0xa7c3b647558b46 0x1db61e38596853f 0xec24f2c51513c9))))) (q (q (q (q (w 0x281420b4ae7886e 0x2bae0e4859895d3 0x18ec4ce4aed8c8e 0x2bbe2ab8559132a) (w 0x1b1c36285191505 0xcdc029833495e3 0xe2421683b0866b 0x1e9e41087a6866f)) (q (w 0x2742579ca450af1 0x3fc08183ff07f6 0x7940f584dd09b6 0x2bde4db87d895eb) (w 0x2bee1cf8af98aee 0x1aba57ec3290d65 0x1bec37c4aff8bda 0x1bee1cf85768df3))) (q (q (w 0x12a4dbc9b7102d 0x179c37d47198e32 0x9cc18b82908df7 0x2c0e18b83709603) (w 0xdd2582c0b10525 0x26fa583c16b068a 0x9c41514b098bda 0x19ac4e487fa9617)) (q (w 0x1924e4c3b908d6 0x5bc1bb49db93b6 0x1bf641186fc961b 0x15da587c0050e8e) (w 0x2c4e2ac8b118bce 0x2c561508a810ef5 0x15da58bc5ed0d61 0x2c662ac85ef0742)))) (q (q (q (w 0x1b2258dc1b90b0d 0xcf41514b1d8bca 0x120c37c4b1f8196 0x2c8e31785849643) (w 0x19aa592c46b0ce5 0x26d43ec4b2788d6 0x2ca613c82a2936b 0x1b3a595c9b5162d)) (q (w 0x1f642bc4b2d8a52 0x2cb2597c82b0e1a 0x18bc2c14b318c3e 0x15e259ac3b91667) (w 0x1c443ca4b378faa 0x1e5641f83710e23 0x1b0a59cc5710d35 0x1bac3624b3b8dd6))) (q (q (w 0x29461a18a50967b 0x15e259fc41909e5 0x1f5c2bc4b418ab2 0x167a3ebc8150e16) (w 0xc543644b438396 0x2d1e41a876a968b 0x13aa5a4c61b0dc1 0x187c3674b4b8a1e)) (q (w 0x2d3e0c5869a969b 0x1b3c30b861b0d19 0x224028804f0dde 0x9943364b518116) (w 0x2d5625988d696a7 0x69c51e4b5791b6 0x2d6e0d3829896b3 0x283a5aec3150d65))))))) (q (q (q (q (q (q (w 0x283e44388490ad2 0x15c25afc1b9118d 0x1a5a5b0c00d001e 0xbba402c713100a) (w 0x6f42c24b63862e 0x13428f4b658aae 0x159c2ed4b6780a2 0x2dae40c87e296d3)) (q (w 0x20643bd4b6d9072 0xa845b7c8390ef7 0x201a5b8c3471596 0x6e434b858514a6) (w 0x2dce0dc858494a7 0xa525bac8c70aae 0x13144694b778166 0x2dee2f2857696f3))) (q (q (w 0x1c345bec8390d9d 0x18943674b7f8fc6 0x2e0e2d086909703 0x2e1604580890dde) (w 0x233c46582810619 0x2e262ea8312970f 0x1a6a5c5c1a71451 0xe542514b8d96c2)) (q (w 0x2e460b788c2971f 0xcec5c9c61b0dc5 0x1f7c1508585172b 0x2e4c33647778eee) (w 0x13344694b938676 0x2e660558b8e972f 0xa425cdc0f909b9 0x15bc50f4b9d84e2)))) (q (q (q (w 0x18742af8582943f 0x2e8624d83ea973f 0x1f325d1c1a70521 0x279c4714ba594b2) (w 0x2e9e5a6862511ce 0x20aa5cbc5a7172d 0x26dc34f4a7594ea 0x2eae53886ce9753)) (q (w 0x29c43594bad8d5e 0x1c4c4128afc975f 0x23dc5658bb19066 0x209455a4bb39196) (w 0x1fea5dac8330e26 0x2ee64198bb7906a 0x1dd41484bbb8cd6 0x1acc0d38bbd9062))) (q (q (w 0x2f062ab8b1a977f 0x26de34f85f3136d 0x2f0e03580670a81 0x1ac033850f0a79) (w 0x209c3574bc596ae 0x157c4734bc78e16 0x2f26321863d11c6 0x2f2e473863d0d1d)) (q (w 0x1f7c38988250d5d 0x1c2c4138afc979b 0x2f4616a869e979f 0x236a5e9c4bd11b5) (w 0x2aa41484bd5897e 0x2f5e0d388c69553 0x20ac386876f0522 0xca413882bf0d66))))) (q (q (q (q (w 0x2f665e288f309ea 0x2ac46382d10525 0x12fc46182e101ee 0x1c343b78087010a) (w 0x13d453282731056 0x232c5e988ef11b6 0x2f14479832917b2 0x2a64272851c97b7)) (q (w 0x13419c8bdb119e 0x2f0c5e28051009e 0x81a5e1cbd91196 0x274c32f4bc58baa) (w 0x1a44438849141e 0x17cc2bb4bd980d6 0x13c026833897b7 0x13d44db4bdd8d7e))) (q (q (w 0xa0446582c511d6 0xc242794bdf91e6 0x235a5f0c41513aa 0x16125f1c50f098e) (w 0x2dd44714b5f96be 0x1a7c40987130fbe 0x46c18782070c9a 0x13c0268bdf17c6)) (q (w 0x186c5ee806900ce 0xa241438bc30dce 0x23bc14088cb058a 0x29d653a8afc97bf) (w 0x2f6608b8bd90d35 0x46c0068bc50d35 0x2f7c185830d17b2 0x19c027804d0dce)))) (q (q (q (w 0x2f165ee8bc300d2 0x26c25efca150b81 0x64c34d4be38a1e 0x1a40278207032a) (w 0x232c1658a7497cb 0x13d45f2830b0502 0x2f9631e86e694eb 0x2f1437588f314ea)) (q (w 0x29d65ee8bc311de 0x172c34d8be113c1 0x2f1644388490baa 0xc2c4f0861917c1) (w 0x1440278849178a 0x15da5e2cbc3110e 0x15645f3c4a3072a 0x1dbc3ec82930156))) (q (q (w 0xca435c882b0e1a 0x9bc14088cb057e 0x239c2f484f50d36 0x1a645ec830c97d3) (w 0x147428f8bc517d2 0x1bb447988eb0dce 0x1345ee8a750dd2 0x234a53acbc300a2)) (q (w 0x11ac1ca8bc587d6 0x160c3358577076a 0x1c343ef87fd0fb2 0x209c41587130e16) (w 0x22c04286af104a 0x238c473861d0bd2 0x2cfa389c555141e 0x1c4c5ecc00f022e)))))) (q (q (q (q (q (w 0x2f0c27a806b00a2 0x176419c83108e27 0x1c4c4e9811709e6 0x221c027884911d6) (w 0x1a6402688f31786 0x17645ae83108e27 0x21244e9811709e6 0x23cc5e184f5110e)) (q (w 0x205438588270d32 0x2fa657f88e697bb 0x2054385882717ba 0xb2c34f88f309ea) (w 0x2f0c3898a1111de 0x29d41ad88cb0db6 0xa4c05584a28e17 0x1acc415870d0ede))) (q (q (w 0x13cc19482bf0712 0x1a6c13789e1060a 0x134424851f0e16 0x2f0c27a888700a2) (w 0x23cc53a835b1196 0x1c362f486ae8e17 0x144026870b0a39 0x1c4e3e987d08e17)) (q (w 0x1f4640187e5153d 0x2d02394c72900c9 0xee454f47e58bce 0x2f761a186d094eb) (w 0x20024f0c9e10409 0x20ec3388beb9006 0xd1c1a18b8697db 0x18944754b878676)))) (q (q (q (w 0x1a3431d88e697df 0x22c04485e50bda 0x134028851c97e3 0x2fd616888c697e7) (w 0x2e9a5fbc4bb11a5 0xd0c46588cf0502 0x149454b8ad10d9e 0x3dc5c84ba791be)) (q (w 0x231c13283750d42 0x2141f583f10936 0x2b825c8c08b010e 0x230c07a80ef0d42) (w 0xed425880c5097e 0x2e1c25d88d31722 0x1efc3c684dd01f2 0x206441488350f76))) (q (q (w 0x2e9c41c88371066 0x21c04284f50902 0x1bbc47586bf0116 0x237c37488f70a4a) (w 0x1eee46d8bf517e6 0x20d44198a9711b5 0x231c1328b250ff6 0x2b8635185a511a6)) (q (w 0x19b45c8c265118d 0x2e9e41d88031002 0x2b8447186250da6 0xa044f4830a95c3) (w 0xd1c1a188cb119e 0x179430a8ae10676 0x149402780510d8a 0xa624f4c66511be))))) (q (q (q (q (w 0x1d4c3b781e101ca 0x69c1bb87911032 0x230c463816f04ca 0x39635382bd05c2) (w 0x1d4e15e8b9106dd 0x20cc41a878d0d4e 0x39446583471596 0x237c29289e9062a)) (q (w 0x1b3c51a880881cb 0x18bc47348338d2e 0x1a3c5c2860311c6 0x27a604580890c36) (w 0x1a8c51acb971185 0x2d7c46586a705c2 0x1b3c41c88190fc6 0x27a454788e30aae))) (q (q (w 0x14943dd80e511d6 0x1e4a072cbf311be 0xc543a9866b17d6 0x185423585e70d8a) (w 0x169432688d311ce 0x186c19d804f00a2 0x1f645c549e991d6 0x2d4a5c8c8c715c3)) (q (w 0x231c5c888190ffe 0x2dd25c8c8e311d6 0x1e4446588190fc6 0xc54199875306b6) (w 0x1345c885e50d8a 0x23ac30d833b009e 0x1a9c35189e911c6 0x1dda4f4c6e10dca)))) (q (q (q (w 0x9c40dc8291168e 0xccc1ad81a71196 0x238c46386c5062a 0x27a43218bc90cea) (w 0x1a9c35186e1057a 0x1eec07288f70dca 0x2fcc5e1804f009a 0x1a3c30188e681cb)) (q (w 0x22c044861b0c5e 0x1eee145869a8eef 0xfc41f983a7079d 0x22c042888700d6) (w 0x1bac32186e093d3 0x2dd65e988ee968f 0x134028851b01ca 0x2e46051830c81cb))) (q (q (w 0x28ee42488871475 0x1345cbc0a70231 0x159c4734bc980ce 0x2f4e312861f11c6) (w 0x19aa5f9c5d90625 0x28c59f4bf58be6 0x18f45f44bf9801e 0x10540c989e097d3)) (q (w 0x278634d85db0bba 0xa8a3bfc7970efd 0x2a825fdc82b0ef6 0x2fea5e6c5f3179a) (w 0x2fee1388afd057e 0x1f625fec3650dcd 0x2cbc3574bff9032 0x3942878b54965f)))))))) (q (q (q (q (q (q (q (w 0x2adc5a64b5591b6 0x23ac2f488f70a52 0x9945864ab791e6 0x232c17088c71186) (w 0x20a43c78753067a 0x233c18c86b5104e 0x1aa415e8ab70e16 0x23ac2f488db09ea)) (q (w 0x2ade4738b5511e6 0x2d42586c2810d35 0x2ec437688f70a52 0x2d5447986a3156e) (w 0x236a55bc8db09ea 0x2d462d288d30976 0x2f1c3fe4ab7956e 0x1b82601c66b1803))) (q (q (w 0x20643db4c058c9a 0x1c2c15483648f6f 0x19c32686e10dce 0x159c34d8bc300d2) (w 0x286c30c4c07956e 0x13cc5e4830917c2 0x159c0278051082a 0x23dc2948bb29437)) (q (w 0x286c51d86a9180e 0x2f0c27a88f30d36 0x2adc2b380e511b6 0x143c5ab4a1b96a2) (w 0x286e0728a1b1477 0x186c31286e111ed 0x13d455a88f2956f 0x2d5e2ab8bda96a3)))) (q (q (q (w 0xee45e24bb3872a 0x2f160458085076a 0x1f84414882716a1 0x286c47185570b06) (w 0x2f141ca8af896a3 0x23cc2ab85f316a2 0x13d446d8a1b11c6 0x233c27a8a6496a3)) (q (w 0x2adc31288f70e16 0x2f0c50d88e316a2 0x9943394bc991e6 0x2f140d7858697b7) (w 0x274c251809d056e 0x155c4f08bb30d32 0x1f8c3c787530c32 0x209c40c88290fb2))) (q (q (w 0xd9418c8bc91056 0x1c2c37388cf0676 0x189455b88e711ee 0x19945a8861b0c3a) (w 0x13c424888700a2 0x238c5e1806900ce 0x2d9c47988db1436 0x2e451a470b81ca)) (q (w 0x274c2b683ad0946 0x169c424888700a2 0x1f6640c8ae08ea7 0x179435789d39056) (w 0x221c463875313c2 0x239c034804f1092 0x186c50888f70c5e 0x1d4c4f48bf68ea7))))) (q (q (q (q (w 0x2fa4508475391c6 0x209c41c8b2d11ee 0x1f843f188291032 0x27a62d389e893c3) (w 0xee43a989e10b05 0x238c2ab89e911a6 0x236c5e184f511e6 0x23ac0728b671436)) (q (w 0x3960728a3b0e16 0xaea385c6e90dc1 0x9cc148475386b6 0x1cac3fc873c93c3) (w 0x2dd2068c06501a2 0x1bdc370473d81ca 0x28d609d84a09437 0x28ee01080250949))) (q (q (w 0x2ade010813b1505 0x2b862c18ac50aed 0xa425a8c3890831 0x20843924b67948a) (w 0x155c2ac89908e4b 0x2f2645b80789767 0x2d9e0d38b671715 0x2fa613982711255)) (q (w 0x2fde01080250945 0x301e325835d0dc5 0x2a3a548c0351521 0x201c34b4c098dda) (w 0x302e37686a2900f 0x303613c833d0541 0xc644a54c0f858e 0x18742f4866a9823)))) (q (q (q (w 0x15c1994c1388d6 0x145c02c4c1580aa 0x27ec1484c178a32 0x306e12882069833) (w 0x1b4a540ca810fc5 0x281402c4c1d8a6a 0x13b4275822b0266 0x308628786c7183f)) (q (w 0x308e02a80530c29 0x1612612c1cb0575 0x184a3f1c8190fc6 0x277a308c61100ae) (w 0x184e189830b0266 0x1ac44efca590ff9 0x1612614c66d184f 0x12044b44c2b8aae))) (q (q (w 0x30be25d8954985b 0xc4a3efcbb70fbd 0x11941f54bb783c6 0xa245c84c31876a) (w 0x30ce101830a9723 0x1b3a61ac1fb061d 0x30e62928c378c5e 0x1aba61dca710d61)) (q (w 0x6341854c3d89f6 0x4c40614c3f831e 0x179c4b64c41813e 0x1e6e411879a9887) (w 0xe8c38e88110f39 0x2aec185479d8096 0x311627d870c9577 0x19237ec6fd0009)))))) (q (q (q (q (q (w 0x29c438647898f12 0x309c3354c47969a 0x200440187ce984f 0x11ac5dd8b2c8f9f) (w 0x2eee27d89689003 0x2afa624c5e90d61 0x1c82413c829104e 0x1b4a390c04b0f92)) (q (w 0xa82625c3530a5a 0x1aca626c2430482 0x81a627c507065a 0x1c940324c518446) (w 0x314e0fd830a8e4b 0x3156302860700b1 0x1faa62bc15f0619 0x20643b747eb9052))) (q (q (w 0x1fbe40187ee8edf 0x118a4f6c2c313d9 0x193c2ed4c598826 0x19aa62dc4130ace) (w 0x2a5c4b343d387a6 0x317e5dc86d098bb 0x2a5a630c4130bc1 0x205e40b88191072)) (q (w 0x147c631c0570671 0xb4c1b84c65827e 0x9419b4c6782de 0x2d462168b50866f) (w 0x6aa620c0211881 0x941d941ab8046 0xeb601283ac8767 0x7421d8c0250761)))) (q (q (q (w 0x21c0b941d1806a 0x8e01181ac82e7 0x73a06fc03301bd 0xd40e941ad806a) (w 0x36e01980da839f 0x36206ec03301b9 0xdc50940d98066 0x284e1068a2483a7)) (q (w 0xfa0bbc08702ed 0x21c0ba403f8062 0x9b6044826c82eb 0x30a135c08904d5) (w 0x8406040c38042 0x8601080be8183 0x11ca05fc08b08e9 0x22c23b44738116))) (q (q (w 0x106018804088eb 0xf321d7c025075d 0xdc1e543cd806e 0xf3e01b83ce8797) (w 0x11b2012c02515cd 0x5c01e446d8106 0xf600e83a2802f 0xefa1d1c02f0781)) (q (w 0xb40e243bf805e 0x70601681c0838b 0x2da0e1c02d0385 0x20413340b78032) (w 0x34e01580d284cf 0x2bb21e0c0371441 0xa0c61244778ad6 0x289630e8ac29443))))) (q (q (q (q (w 0x26f2053c0a71719 0x155c57049bd805a 0x2b9e2f98b2e95c3 0x12071c2c301c5) (w 0x1c0c00247018e02 0x1c1638280048e07 0x12a002c7070009 0x1c7402547078e3e)) (q (w 0x12e391804a8e3b 0x19238fc72b00c9 0x1cc404d40658e5a 0x8763b1821c8137) (w 0x1a5a214c7af0851 0x202434b47239016 0x1cb640686968e57 0x87234bc80f0d2d))) (q (q (w 0x1f4c3e1421d9006 0x26e3e9809a8e63 0x1ef23b1c7970f0d 0x20a43c14787906a) (w 0x1e5e41487be8f07 0x201a214c8290851 0x206439547af9052 0x1d6641087588e57)) (q (w 0x1d6a39ac8230e69 0x208c3d4475b9046 0x1ef641187f28f53 0x1cda38bc8110e2d) (w 0x204439d47379022 0x1c0640887008e77 0x1d9a3a5c7f90e95 0x1fe438147678ff2)))) (q (q (q (w 0x1c1e3fc87068e07 0x1c1238fc7f90e3d 0x1f2403247058f92 0x163c5800480cb) (w 0x4a025c78b0095 0x1c400940338066 0x1e2e420801280e3 0x4a013c0270025)) (q (w 0xd400940318062 0xde01b8012806b 0x4a036c06d0025 0x2214009406f80de) (w 0x1f0e44380128f7f 0x4a3e4c8a70025 0x223c00947d3912e 0x1fe645580128fe7))) (q (q (w 0x4a401c88b0025 0x22bc00948079136 0x202e45f80129013 0x4a406c8b70025) (w 0x224c009480f9176 0x206644f80129023 0x4a410c8a30025 0x1c03c40139166)) (q (w 0x260048078800f 0x5a005c00b00f1 0xfa00bc07d0052 0x7c020403f803e) (w 0x5600a878a8083 0xc2013c843004d 0x211c3df401f803e 0x1e642487c28063))))))) (q (q (q (q (q (q (w 0x1f4a3c5c8690f91 0x21443f947bf90b2 0x1f2643687f88f87 0x201a3e9c84d1005) (w 0x21c440447f390ba 0x200e440880a8ff3 0x203a403c8791019 0x2154408480990fa)) (q (w 0x203643088189017 0x4a407c8651041 0x1f3c339401390ea 0x69451447cf8aa6) (w 0x206653e836e9023 0xcf416381b90542 0xb741bb482184f2 0x88c2f1482382de))) (q (q (w 0x10541c948298bb6 0xcf4163836e906b 0x9cc1688ba29083 0x211e2d286a89087) (w 0x103427183ad0939 0x20a402c4849882a 0x28ba426c4e30a22 0x20a430c4855834e)) (q (w 0x12bc15248598bb6 0x155c0dc87af0b0e 0xdc01a859e895f 0x21a602a811890bb) (w 0x2154438caa30d61 0x243243ac31f0be6 0x216243cc97f097e 0x1e2a43ec3890752)))) (q (q (q (w 0x12f4407488589f6 0x12f42678902910f 0x223e10f85dc9117 0x21365e1850d1099) (w 0x224e251813d0939 0x225e449851d0939 0x226e2b6856f0025 0x23ea44fc4fb12ed)) (q (w 0x23e2451c2dd058e 0x228e45189130592 0x165a020c0850081 0x58c06f48a78ad2) (w 0x21e644588789157 0xfaa445c3a707d5 0x15b434d48af8756 0x19e433f85da9167))) (q (q (w 0x1c40368540916f 0x14fc03a853a9177 0x198c03985408a77 0x2f0449f453f88c2) (w 0x259245fc9291332 0xd343694aed899a 0x17cc2f6899a965f 0x2f062ac8576971b)) (q (w 0xc6458b4bc38ff2 0x15da634c9a1184b 0x31b65d98c6b8bda 0x462637cbc11341) (w 0x18742df4c7182be 0x31d62f689a098e7 0xd0c3694c6f98de 0x2c8e2af8b2298ef))))) (q (q (q (q (w 0x154a63cc45d079d 0x1c429e4c7b82de 0x11641c94c7d80da 0x168c2cb4c7f88ba) (w 0x178c41482049903 0x321603b84591907 0x1772643cc550bb5 0x167a644c20318aa)) (q (w 0x9540cb4c8b8392 0x13ec4c74c8d84a2 0x32462f68936991f 0x324e4a5833d05dd) (w 0x3256234846713b5 0x184a64bc4bd1235 0x13ec4c546138406 0x326e0fa85de9933))) (q (q (w 0x263a64ec2790541 0x25da64fc9830a46 0x327e64f85250a52 0x244a421c3171085) (w 0x1a7c650c2d9058a 0x32963a089b89947 0x329e1a18a6d1085 0x1eba654c55712f1)) (q (w 0x1c043d54cab8aae 0x32b625989768f57 0x260a657c7af106d 0x32c664f84b3194e) (w 0x32c4659c4b31235 0x1cee39d87289963 0xe8a068c34f01a1 0x329c48c43a38ac6)))) (q (q (q (w 0x32c664f8cb112ea 0x251265acca50209 0x32e64a18cb78966 0x25cc65dc4b31301) (w 0x32fe13987ae997b 0x25b2658ccb11971 0x155c2ac896b0c9a 0x208613288209983)) (q (w 0x24c44bc897d062e 0x240c17085a50b4e 0x132435386a312ae 0x330e259891b098a) (w 0x3316402876b1085 0x1204139870b1982 0x24644b4896712e6 0x1e2a660c9b11986))) (q (q (w 0x237c00580070012 0x32c46608cb891bf 0x33062d286a29963 0xa4a661c7370e39) (w 0x1ccc35380b7057a 0x319c07f81030df2 0x1dbc3c1871105de 0x2a5c41c8837107e)) (q (w 0x156c2ae8343062e 0x223442782730916 0x332608189d0998f 0x2662665c2e10d4d) (w 0x1dac40285571982 0x9cc65389651086 0x333e41b8c76999b 0x33344948cc70f5e)))))) (q (q (q (q (q (w 0x331e24082730976 0x1ce2666c5a10d49 0x2472668c0b70e06 0x331e663898f194e) (w 0x334e4c18ca71235 0x205a663cc9f198e 0x249416a869f0686 0x12f44d54cd5994e)) (q (w 0x1a7a66acc9f19aa 0x33546694cd785b2 0x12f44c04cd3993e 0x32c46638cd299ab) (w 0x2da658c53b05d2 0x18bc4194cc78e66 0xd3415148338abe 0x2dc39b874299a7))) (q (q (w 0x23c0a28cd9820e 0xbbc63383710242 0xb441b74cdb8526 0x1c4441f4cdd84ca) (w 0x338654b8c6719bf 0x146a617c4b3185d 0x2bd41764ce3827e 0x339e3c287c119cb)) (q (w 0x25723d3c7a70e31 0x2c8a674c99b08d6 0x9944114ceb8372 0x33be0d1829099db) (w 0x9941b7431b8636 0x33ce3178a8699e3 0x33d60db81b31375 0x159467bc4870f5d)))) (q (q (q (w 0x15ec5cc829499f3 0x24fa67dca851512 0x208c420891105c2 0x1a7c67d881499fb) (w 0x34060d38cfa99ff 0x340e47088a913b5 0x3416235861f0cd5 0x341e4b184cd121d)) (q (w 0x1fde300804b0fed 0x210a684c4890e01 0x9cc18d4d0b94aa 0x9942d089a68637) (w 0x131c4d54d0d9332 0x344631d85969a1f 0x31c2689c50f0941 0x16450284f1013e))) (q (q (w 0x28ec6108d130276 0x143c36386c30456 0xba402683329843 0x143c36386c30456) (w 0x345e22c8b509a2b 0x34561748d151841 0x336268cc9c70d89 0x307c3614d1b811e)) (q (w 0x14a44b34c1f8d8e 0x8f43934d1d994e 0x345468e89188e4f 0x23dc61089749a2b) (w 0x249a68ac2e91a2a 0xc5c66d4d1d994e 0x20e43b782730686 0x20fc38888370f06))))) (q (q (q (q (w 0x347e294898099b7 0x345468ec9ad1a3a 0x2ac2504d159962 0x348e3b78d218526) (w 0x2a14692c1a70afd 0x28d41994d27902a 0x143c36386c30456 0x69c56c89e09a53)) (q (w 0x34ae2f785c095b3 0x34b62fa84690cd5 0x7bc179808f020d 0xbba697c7410eb6) (w 0xd2698c2930246 0x3292699c00b000e 0xdbc04781070462 0xc5c17782ed0526))) (q (q (w 0x20e43b782730686 0x20fc38888370f06 0xc7405a8292994b 0x11a42144d3584e6) (w 0x99c28083f70bea 0x1c043b387070736 0x5f408387430e8a 0x27841498063011e)) (q (w 0x32941b782ef05da 0x1e0c1398343062e 0x34d441f8711106e 0xdc2031c8390ede) (w 0x18a1fbc31702d6 0x13444f083f70352 0xd0c446884f118a 0x1c4441c876f062e)))) (q (q (q (w 0xd0c3698ad5107e 0x15bc0fc85dc80c7 0xa4a280c9c70853 0x2cc63387679516) (w 0x3296294891a95ab 0x1594395406380c6 0x12542bf456588fa 0x34de0d38062892b)) (q (w 0x2ffc13984950529 0x278418a86c50bca 0x25ea24ac8390ede 0x12545ee4d398ab2) (w 0x28c40f744959a6e 0xccc3634a31820e 0x34de026804f01ca 0x15fa580c76f1601))) (q (q (w 0x20e463b4d3b873e 0x34f603181a71602 0x169c239845109e5 0x25f269fc68b0d1e) (w 0x34fc6a0c36f04ca 0x1e043c782ef01f2 0xccc3b58a89044a 0xc5460a851513c2)) (q (w 0x186c13986c50d86 0x2a3c4364d3f85d2 0xc5c5b38d411506 0x21b62f282730a2a) (w 0xc542a4c54906e1 0x2c043c8886d0d8e 0x148429486cd1a7e 0x69c1748d371a7a))))))))) (q (q (q (q (q (q (q (q (w 0x18c1688063092a 0x1d7c2b281ee80c7 0x12563a187450e02 0xa8c626873b01a5) (w 0x8dc12081d881a7 0xbbc07c84ec8acb 0x1cee24589b08d9b 0x782436c5591339)) (q (w 0x1cea580c07d0102 0xa14401406380c6 0x201459b473b8506 0x313619e893e966f) (w 0x13244888d379996 0x260a69ec4c71356 0x6e46864d3f88f2 0x272c3c782a119fa))) (q (q (w 0x24fc421876b1512 0x9cc66586a30d4e 0x24a426389ab062e 0xc5c56a4cfd9a7a) (w 0x34f467e891115ab 0x18c49482d104e6 0x762031cd151962 0x2a5c4c04cb18ea2)) (q (w 0x210c3b58a4319fb 0xd440684d0d8686 0x34560c6820481a3 0x1bf25c0c5291701) (w 0x347223ec47d08fe 0x348c41c406380c6 0x1bfe2ae86fe9a3b 0x20ac691c76f10a9)))) (q (q (q (w 0x140c6a0ca651a7b 0x35164fb87229a87 0x34d414980af020d 0x2d414b4d3584e6) (w 0x1d7c2de81ee9a8f 0x66c24787450e56 0x278418d82931a6a 0xb4411e876f04e6)) (q (w 0x246c41584d1063e 0x1b443698a970a5a 0x1e0452182ef05da 0xc7c2818a65104a) (w 0xb6456c448f84e6 0x84451c876a8ebf 0x2bc14b4a398636 0x7bc02481a3020e))) (q (q (w 0xbbc17681850b7a 0x20943b7872b0f02 0x1e120d1c2731056 0xc7c11e82ed1a46) (w 0x348c41c45bd84e6 0x18c1a1848e9a47 0x24a41688d42891f 0x41a247c063091e)) (q (w 0xa4c383808f0e8a 0x22d26a1c2730636 0x16dc0f74d49897a 0x352e294897e8b6f) (w 0x1ac26a6c62f1329 0x330c05b4d4f936a 0x28e61398a389987 0x1dbc3c18d4305dd))))) (q (q (q (q (w 0x16f43688839106e 0x141451c871b1372 0x9cc18f8a650d62 0x31722dec52b0a5a) (w 0x1e046984a399a46 0x313c41588250ede 0x28e61688a3898bb 0x31722a1c54314c9)) (q (w 0x1b4a62ec273063e 0x299427a85431a3a 0x34f468ec273063e 0x1a9c6a54d239472) (w 0x350e00488069a63 0x69c14b808f016d 0x21dc476871d0e6e 0x1ac428282110d4e))) (q (q (w 0x9cc18f8a65189e 0x1e0c17782ed14b2 0x1b4c41c88370ede 0xaf416c82d71a62) (w 0x1cde139831f1a46 0xbb4368808f0e4d 0x1e04521829305de 0x150c41588250ede)) (q (w 0x9cc18f852d0a56 0x150e62e888d118a 0x41c58b806103dd 0x1c8438387610e8a) (w 0x83c0be808f0a0a 0xa4c53282ef05da 0x1dbc52c878313c2 0x150c3698839106e)))) (q (q (q (w 0x2314139831f18ba 0x1a9c4924543909e 0x348e00487c28e4f 0xaf4393cc970e4d) (w 0x18c1a187370a86 0x2b622a1c48f09a2 0x9cc6904737863e 0x2d644cc4ad989ea)) (q (w 0x2d6624e83951982 0x2bb2690c4bb1305 0x2bb648884f516b2 0x1dc43ed89751a6e) (w 0x26ac18f8a6515b2 0x34f44ba89290e6e 0x123c2a1892900c6 0x52c04a810695b3))) (q (q (w 0x24fc6658aec96b3 0x1c1c3a28b590546 0x299435882110a0a 0x1e0441882ef05da) (w 0x1dac3ba87db1396 0x1cdc4d588550ee2 0x18c18f8ad918ba 0x23d443f84d104e6)) (q (w 0x123c2a189751252 0x123e2a1892905a2 0x29942a1ca710da5 0x1b4a39bc4fb0a4a) (w 0x1dd452188310b7a 0x229446e88550ed6 0xd0c62e873710ce 0x1cda2dec48f00c6)))))) (q (q (q (q (q (w 0x18c2de891d0686 0x140c5dd45bd891e 0x1e8c1d184b095b3 0x26e439480d10dfa) (w 0x137422583850206 0x120425d872b09b6 0x1e1c52186cf12fe 0x299441588251592)) (q (w 0x326443b88b511da 0xd3c1a882731316 0xb5c031848f1a62 0x16f415e82c105b2) (w 0xd3e665890481a3 0x16f415e86a701a1 0xd465388a6481a3 0x1cdc499834f1315))) (q (q (w 0xb0416c82d701a2 0x1c9c2de848f00c6 0x260a068c5bd057a 0x323c6a0434f897a) (w 0x34449482d11252 0xdc2031c063091e 0x11ca068c31902de 0x273c34f43a38856)) (q (w 0x17fc358448f8372 0x1c9e13c8cd28b7b 0xbb23d1c5ff1021 0xc8619086b10422) (w 0x2c124e7c27315a9 0x1c6a18ec273063a 0x271c3644ac9884e 0x1d403383150832)))) (q (q (q (w 0x4641c4842d0526 0x13ac0558131013e 0x28ec24e84a109da 0x20545448c9f0a1e) (w 0x1a7c290827305d2 0x327256acca505b2 0x27360dc869f139a 0x14a44d88ad51301)) (q (w 0xbbc3c1878e95ab 0x2bb6139831718ce 0x25fa582c1310949 0x228256ac52915aa) (w 0x12f446c4b599a92 0x4c404f80209777 0x34c60e382b299a7 0x167a69bc1a703b9))) (q (q (w 0x57c2784d3d839a 0x352656a8c769a83 0x2c726a8c0ff09b9 0x128258ecd25062a) (w 0x15bc34d4d5399a6 0x335a6abc2831aab 0x336a6acc83914f6 0x35646a44d5b85a2)) (q (w 0xc5c6334d49992e 0x35426aec3431ab3 0x329c4924d5189fa 0x3586240897e9abf) (w 0x2b5656a8d491abd 0x1bc26a4c2850d35 0x2b5656a80630d5a 0xeb26a0cd4109d5))))) (q (q (q (q (w 0x258a6afc38707ba 0x35964c08d638976 0x2d426b3cc7109e1 0x13c03a806d0a02) (w 0x2f405c89af0232 0x1274216838919a6 0x148427584ed0942 0x356c2878a3b0da6)) (q (w 0x134424582e90c36 0x69c58e82968a03 0x128424e80ab072a 0x1b4441c8bff0ede) (w 0xd0c139850f0a02 0x14046ad8cfc8a03 0x140624584d10686 0xc7414980ad020d))) (q (q (w 0x1e4438f876f0e8a 0xc5c6ae8aed0c5a 0x14b445288dd1312 0x1b4c3688a730a4a) (w 0xb5c377834304e6 0x20fc3888d5c863b 0xc760318ad5063a 0x26be1a18c9f0da5)) (q (w 0x1d6437c8cf903dd 0x66c399c0b70e66 0xc6c0b6825d011e 0xa4c4f082ef05da) (w 0xc5c168837106de 0x262445888730686 0x1caa51dc78304e6 0xc5c66e4aed8aae)))) (q (q (q (w 0x28ec66ec343163b 0x20dc41f876f0e22 0x1bbc18e89af1072 0xc762458ad500c6) (w 0x3fc081825d0e65 0xbbc6ae836f0336 0x2784149831b05da 0x20fc3b787830e22)) (q (w 0xb443698839106e 0x26342928343062e 0x140418e88b910f6 0x25f218ec2730916) (w 0x28c2280c343152e 0xbb404781230336 0xc6c14989e105de 0x1e443c7876f0f06))) (q (q (w 0x1b441b7862d0c3e 0xd0c18b82d104ca 0x9cc2808c770a5a 0x125469a450189a2) (w 0xc6c12e808f0336 0xa4c4f082ef05da 0xc5c16883f706de 0x25bc45888730686)) (q (w 0x1c4466e876f04e6 0x20e441b883f0f06 0x329a24ac4d10a02 0x26e2280c9890a4a) (w 0x187c45288dd1a5e 0x66c0a785250c5a 0x1b4c3688a730246 0xa4c4f0831b05de))))))) (q (q (q (q (q (q (w 0x1e343b787831486 0x9941b787910f1e 0x14041a1831705a2 0x343413986ef092a) (w 0xc6e56a8063063a 0x2d444898d570f85 0xafc1c484590172 0x13c427684a1093a)) (q (w 0x122c268850f19b6 0x20dc3c182ef01f2 0x23e413983170686 0xc7641f87111aba) (w 0x246c2ab84810f5d 0x12561708847123e 0x8e40c0820f0e65 0xafc5b889e10526))) (q (q (w 0xbbc08180ff05da 0x9cc18b83430f06 0x245c25d891a8a03 0x140448984950e67) (w 0x357447c831d123a 0x20dc41f876f0e22 0x213c13986d31072 0x2b544938343111a)) (q (w 0xc6c652848b0636 0x3d409b8172863b 0xb4c4e7449581e6 0x26be65989188a03) (w 0x257a18dc31b063a 0x12ec4af431d899a 0x28ee18f8abe939f 0x325255fc4bb1141)))) (q (q (q (w 0x13ec5324c958106 0x256425d897699bb 0x33f6294897c99f3 0x343600c801b052d) (w 0xd0c39b8d5b0da5 0x1c440684d2f8916 0xb5c68e82d71062 0xa4c68d82ee9a6b)) (q (w 0x20ac412876f0f02 0x34d41688c5d1a3a 0x34bc292852d0686 0xc6c18f82730916) (w 0x346e551829298bb 0x1aa268ec50312cd 0x2a8c5324d2f8b4e 0x41c0cd8d469a6b))) (q (q (w 0x1d140d1847f08fa 0x19438f89b90ec2 0xbbc415876f1a1a 0x20943c082ed047a) (w 0x53c45088d904e6 0x1b4c54b8a730da2 0x20943c08a4305de 0x1cdc51c850314ca)) (q (w 0xc7c1398c5d0686 0x209c41b414f8636 0x8f623589168347 0x246a0d1c31f0345) (w 0x68e0d1871f952e 0x8b402c842d09e1 0x2f434382970332 0x128424e86a90156))))) (q (q (q (q (w 0x13d42f280f903c6 0x1ac417782ed11f2 0x1e0c15e82d314ca 0x20dc66d876f14b2) (w 0x231c18f82731072 0x1c7c48e848b10a2 0x1cdc0d18923066a 0x2b5403182e90686)) (q (w 0x26bc0a7831b0d5a 0x1dbc149414f829e 0x6160c285b68347 0xc6e415876f1085) (w 0xd3c4d545b794ca 0x19aa38fc14f069f 0x1c7239bc469084a 0x5c2fa85f70e2e))) (q (q (w 0x260c2a884bb0ce6 0x784411837702da 0x2a245f58a630f1e 0x21fc0d388430ee2) (w 0x994168831711ea 0x1c7c49486ef134e 0x18e0a78063135a 0x12822a8c31f0ebd)) (q (w 0x64c42e471f89ea 0x159c34d89b30bba 0xe5451e89990c76 0x220438f849d0172) (w 0x1c7e281897509ea 0x28f439d89e71331 0x12744b28395074e 0x34419e84cd127e)))) (q (q (q (w 0x17944ba871f1222 0x1ac463484f50a06 0x1f6c418878f14ca 0x269c3b887751512) (w 0xc7c43a81a710aa 0x2e942a9471f9252 0x209e69089648e77 0x24a403182d10e3d)) (q (w 0x10b41d64063829e 0x1612428c3890e3f 0x327243fc5630366 0x5bc1ba48818372) (w 0x13d45a24a3985ba 0x2d1635686f295ab 0x1aca5d2c2831a61 0x1aa2191c5070646))) (q (q (w 0xc5c6784c5d8b42 0x31a466f86d298d3 0x17d46924cdb8686 0x275c38c4d0d8742) (w 0x34c62af87ae93af 0x2c026a3c5591009 0xe7c5894b01834e 0x20c04086709ab7)) (q (w 0x35ae5f5866a9ad3 0x1caa6b6c7db0e45 0x2d326b7c8390ab2 0x26426b8cb131556) (w 0x35ce3678b4d0c4a 0x336a3f2c1a70fc9 0x115c1e54cdb85a2 0x2ffc3f24d75871a)))))) (q (q (q (q (q (w 0x1dc43ed87e49aef 0x35ee11583329af3 0xdba6bec4791231 0x1d8c4184d7f84be) (w 0x20943c384da8ec7 0x360e2f989229b03 0x7ba6b5cd6b1059 0xa4a107c17d041e)) (q (w 0xe5424e49fb93f6 0x361e31d85989b0b 0x3626004800b0065 0x2762641c6991905) (w 0xe5c4e849d98abe 0x15e42bd85fd0bfe 0x2c4056869304ea 0x1dbc5ff82990522))) (q (q (w 0xa4a058c32905a6 0x26e21cbc0ad04ee 0x1fe26c5c44d02a2 0x19b26c6c5690ad6) (w 0x8fc11a8a9b0fbe 0x362a6c7c6250be6 0xe740978d8f0e36 0x1abc35886d1042e)) (q (w 0x290c5148577154a 0x1ff43fd8bff14b2 0x18942ab85f30ffe 0xf5c335439d805e) (w 0x236431285f3073a 0xf4c2bb439d8772 0x20e441d8bff17d6 0x155c2f9839d0d9e)))) (q (q (q (w 0x29644df439d8c4a 0xf5e2f983d3906e 0x11341bd8529077d 0x20b42a286ae9b23) (w 0x1e946c885770fb6 0x17cc6b4866b0e12 0x1b446c781510aae 0x1b3c226839d005e)) (q (w 0xf26c7c62507ae 0x124e211879b0926 0x124c3d084ab077d 0x29642bb86af06f6) (w 0x363c3ff87fd17fe 0x155c2f9839d089a 0xe7631283d70d9e 0x2dac3ff85450cd5))) (q (q (w 0x1b3c1ce8583179a 0x17cc2ab862507ae 0x157413a87ae873b 0xcae19585bc87af) (w 0x1caa249c5671a21 0x15da255c55d04ea 0x108401e45459ada 0x1e6e1ad830a8b7b)) (q (w 0x15e45e6c6930521 0x363e5ff876f1a23 0x35b62ac8d6d0fc9 0x2d4c6c8ca850ff9) (w 0x36166c285769b27 0x69c6c74d958aaa 0x7b26cbc32905a2 0x20826ccc2390302))))) (q (q (q (q (w 0xca45b34d9b8632 0x8841894d9d84e2 0x12cc4ba4d9f861a 0x368e3d787789b43) (w 0x36964158bff0aed 0x13c26d3c387079d 0x10e402c4da9821e 0x1b1c361832f0662)) (q (w 0x1b0a610cc210a1e 0xcc460b80590872 0xef44dd4dab865e 0x169c1f94dad8776) (w 0x15402986169b5f 0x2d060d48b408c2f 0x13c26d8c15902e5 0x36c42764db388b2))) (q (q (w 0x20926dac17302a6 0x17cc0094db7900a 0x218625988609b73 0x21826ddc5a50795) (w 0x5ca430c86517ee 0x55607b80f302aa 0x9946c7879106dd 0x9944204865834e)) (q (w 0x2fde41586b09083 0x762438c8710525 0x9940ec4dbd8372 0x156c2ae86f89b7f) (w 0x166c32381ac9b83 0x57c1874dc38b2e 0x1f5c34f4dc582ca 0xd1c15047d7834e)))) (q (q (q (w 0x372644388069b8f 0x1efa6e5c2010bb9 0x373640583430502 0xdba6e7ca431595) (w 0x2a9a093c375024e 0xd041fb4aa78c56 0x18742af8a5287ef 0x374e25f87d29ba3)) (q (w 0xc326eac77f0549 0xdf42004b5d96ba 0x133e26787d29baf 0x137419d80f90619) (w 0xa8a6ecc5250da6 0x1aba1a9c3530192 0x18cc3924ddb8846 0x377e0d6859e9bbb))) (q (q (w 0x1dbc6f0c82b15f9 0x2cc2818de38526 0xcf45814de58652 0x33c1514b03857e) (w 0xd1613882bf068a 0xdba6f3c2070621 0x32ac3bc4de98652 0x7560ea8de89957)) (q (w 0x1dec38882910542 0xafc41c883f0ede 0x37ae194834704e2 0x37b6100835d0625) (w 0x1e3a6f7c25706d1 0x8041894df1979e 0xa44109836e9be7 0xc946774213864a)))))))) (q (q (q (q (q (q (q (w 0x994235867099df 0x2a3e3778a8e9beb 0x1eba6fbc4ff0d65 0xdba23fc27d08fe) (w 0x1fca6fcc23f0466 0x74415d4dfb87d6 0x37fe13b87ae9bfb 0x1ac4700ca590f1d)) (q (w 0x9941948c289c07 0x381e12a81d09c0b 0x1b92704c25303a1 0x1b4a705c6e70cf2) (w 0x1b9a0a4c1470292 0x176a706c6530a6e 0x38462758e0f88c2 0x1b4a709c6eb0dc9))) (q (q (w 0x11941f64e158a5e 0x386631786d09c2f 0x2aba70dc39d0025 0x9cc5b34e1d8a66) (w 0x6940ec4e1f862e 0x1e241aa4e2184c2 0xc940d4829886ab 0x388e0ad80d88f13)) (q (w 0x1b8a712c6eb0dc5 0x19446e54e278c9a 0x34d45174e298ace 0x68413a8294945f) (w 0x202c3a987be9a6b 0xcc137827104e6 0x2742715c861006a 0x6960d2819d833a)))) (q (q (q (w 0x15960db85650b09 0x26e40ec82150e35 0x20440ce4e2d99ea 0x1594716419d9452) (w 0x6762ab81a5033a 0x1b520d2c3290d71 0x167a29ac5350696 0x12cc40648118ace)) (q (w 0x21743e44e2d901e 0x1f4a717c61b0c4a 0x37ea718c2651472 0x119401b801f07b2) (w 0x1a7a6fdc861072a 0x306616282711832 0x146a717c8611c5d 0x37225d0c13d1742))) (q (q (w 0x1e45788e338dde 0x157c3954e3590c2 0x2d1c19d87c919ce 0x31f424085231c26) (w 0x9c0188015101e 0x13d4430878b04de 0x1fe419787bf062a 0x1e460b82210bc2)) (q (w 0x145c28784170d32 0x339263ec86100e2 0x2a5c41b87830f2e 0x14941a1880f0902) (w 0x17843fc8c7d1006 0xc5419782210f7e 0x1a640138031002a 0x1e460b84f504de))))) (q (q (q (q (w 0x145c28784170f16 0x31f671a886100e2 0x462672c3471b99 0x38cc3614dcd8266) (w 0x218445d4c7d98fa 0x2ac16a82929177 0x2b5a709c31504de 0x384c5448ad785aa)) (q (w 0x10b420b4e138942 0x1b2470988069c67 0xcbc0a787be9c27 0x127409d83ab00b2) (w 0x218440180790942 0x53c25d87f2829f 0x1b2470986e9101e 0x3bc6e9414f8d86))) (q (q (w 0x7c25d87f31742 0x2fc2878033006e 0x145c0b9807118fa 0x21840a7851900da) (w 0x35b43e1414f901e 0x146468c87f904de 0x143c3c5880f0902 0x1e43608af10026)) (q (w 0x1b06430814f0d76 0x1e2e1158a7f0c29 0x2fa5d0c52f0d9d 0x21840a780710d06) (w 0x374e69287c298fb 0x1f0c1328ce51471 0x130c40386e91006 0x4c6e987dd0e22)))) (q (q (q (w 0x1b1c63e83f10cfe 0x7c05e813b0fa6 0x203c25085e5006e 0x127421c83ad072a) (w 0x130e430814f0d82 0x1a840b980f50041 0x21840368033003e 0x1b1c63e83f11b92)) (q (w 0x130c54189c70f16 0x128424e8439075a 0x53c01b801f00f2 0xeb20a7c8610d82) (w 0x140c3ce44c38872 0x1abc627837f0a0a 0x3672360ca590f5e 0x4d4187478b8582))) (q (q (w 0x21844f1479d827e 0x271e43089c693c7 0x282a02cc86100b1 0x21844f24a0b90c2) (w 0x2a0e4308a8293cb 0x3152578c86115e1 0x218460b4c5590c2 0x2176430885c982f)) (q (w 0xd201bc861006d 0x2184038403590c2 0xce430803280e3 0x2132036c86100d9) (w 0x2184643484d90c2 0x1be430806e98fb 0x3222309c8610c25 0x21846994c8790c2)))))) (q (q (q (q (q (w 0x307e4308c1e9913 0x3622672c8611a31 0x21846d54d1990c2 0x21864308c209a67) (w 0x2512610c26313b5 0x82440c9791102 0xafc1504d898276 0x1c3e94dab84e2)) (q (w 0x374e46180090016 0x2c4a6d9cdb309d9 0x15fa709c69f13fa 0x26e271ac01d0036) (w 0x1b445398149046e 0x1c005880a846f 0x166a71bc8cb0012 0x2f342bd4e39878a))) (q (q (w 0x2a0a71dcbff0ede 0x38f636386c30662 0x136c0a681251969 0x121c684412589c2) (w 0x10ec09f8058996b 0x38fe398883c9a13 0x39061ae86550dcd 0x390e14382891015)) (q (w 0xad2722c2030bc1 0x1c7a704c2b71c12 0x179c2df471f9366 0x69c57988429c8f) (w 0xfc46d383f295e7 0x15ec34982949c93 0x3d404e80de9c97 0x290c5344e4d81ee)))) (q (q (q (w 0x393e052869a94d3 0x3852728cc3f0359 0x231a70ac481195e 0x1bbc47782d50fae) (w 0x1b1c36485e50c2a 0xc54028832911e6 0x13c2b3873d0aaa 0x39561c584c29ca7)) (q (w 0x231a72bc2c116cd 0x179418a82bd10ca 0x18542e386e30676 0x1b0c027866500a2) (w 0x171e07286c70d4e 0x39663ed882d137d 0x17cc2aa81a70af2 0x39761c583ac9cb7))) (q (q (w 0x171c4798e5b118d 0x17942f68bca8b8f 0x2bea5e5c08b0112 0x131446b4afb8a06) (w 0x169c4698e5d093a 0x1442e388eb1cb7 0x2d7a2e3c6a301ca 0x14472d4b5f9502)) (q (w 0x1bea72dc6a301ca 0x11ac46b866b1b22 0x239c1d688d3093a 0x238c2b385691982) (w 0x155402885f3073a 0x396c4758bd301ca 0x15da37dc5c711ee 0x11ac1cf866b1b22))))) (q (q (q (q (w 0x2e2c5628aa09cbf 0x234c1f588c7076a 0x21424583b11cbe 0x238c2b685550116) (w 0x13c02886150ace 0x17942e388f717a6 0x39437d88f30d86 0x231a2e3ce5b11d6)) (q (w 0x2ac3ee877516b6 0x171c46b84a11b2a 0x1b1c36183150bca 0xaf407286fb11e6) (w 0x45c27845c78d4e 0x2b165e288da8df7 0x148429289f111bd 0x20ec5ee88cf0d9e))) (q (q (w 0x2f4c5628aa113ee 0x23dc47180790762 0x1ba42b3856f0ada 0x17cc2f388f311ce) (w 0x1a4033806b00a2 0x19e24585c701ca 0x1b3a034c52911b5 0x2a84471406b97a6)) (q (w 0xfcc1f5858b076a 0xec2562c08b010a 0x20ec0354bc58716 0x2b160348ac513ee) (w 0x140c57b8b8b118d 0x2b1447b86e911e6 0xfcc1f5858b11c6 0x2f142e3808b010a)))) (q (q (q (w 0x162e03380510916 0x23cc31286e911ed 0x2b162aa8afb1cbe 0x1ba447985030e19) (w 0x239c72f8bd311ee 0x20b456288e30ace 0x234c1cf85770fb6 0x171c2aa80670b16)) (q (w 0x23ac6d78b7880cf 0x1442458bc500ce 0xdc2033c08b010a 0x26fc5c3858b9c02) (w 0x230c19c816f0652 0x13c026809f0172 0x27a41d64ac591e6 0x19c46b849d0716))) (q (q (w 0x2b1257dc05101ca 0xaf457d8a0f17e2 0x1441d685a70d52 0x235c24e838b0942) (w 0x1bbc47980e500ce 0x283e2e386ed11ee 0x179c0348ba71699 0x2b1650788eb0c3a)) (q (w 0x2bee3ed882d1381 0x23dc37488f318da 0xe542e388e7158a 0x39403388d7093a) (w 0x2b1650788eb11c6 0x23cc2f98afb0aed 0x2f5c7254b798dd2 0x20e45ff876f05a6))))))) (q (q (q (q (q (q (w 0x2de447b806900d6 0x15bc03c80b91186 0xe542e38555158a 0x283c47584a10156) (w 0x19c46b849d0716 0x69c567406b81ca 0xaf472988c70fca 0x1ac2b3884711ce)) (q (w 0x2ac50788eb075a 0x235c24e84a10716 0x19e072805100ce 0x2dfa035c3150531) (w 0x19c5ba40798a52 0x17b457b8c6c80cf 0x283e2f98af88b8f 0x1b3a562c3290525))) (q (q (w 0x1aba5bcc4db0b66 0x17b42bc4b878bfa 0x2f4e08b8310974f 0x2f5e30e85e715c1) (w 0x19a4364831506dd 0x8541b74daf8bca 0x394e1c783ce9c97 0xdba72dc26506ed)) (q (w 0x10542754b939726 0x1114227866a9cc3 0x113e18c86b0888b 0x26fc731cd971055) (w 0x2243218b829ccb 0x98c3364b838116 0x97c61045fb8bf6 0x399e17086a89843)))) (q (q (q (w 0x1aca734cdeb1595 0x198c2ee45098a12 0x39b613882929cd7 0x232a737cad111b5) (w 0x180c3614adb95b6 0x29e653c8ada9ce3 0x1a6a56dc5251595 0x6e43f14e738612)) (q (w 0x1b4447188390aae 0x26fa73ac61b0c76 0x9c41948bbd977a 0x179473bc2c7034e) (w 0x39e647988cb118e 0x187c62fcc5f16a5 0x231c73b88ca9cf7 0x2d7c4714e7791e6))) (q (q (w 0x3243944b5f8b42 0xedc07a87011186 0x161c13d827d018a 0x1dec5b58dc7054e) (w 0x21c042807b108a 0x39ba03dc3471106 0x18dc31c807b1072 0x234c2ab81b916be)) (q (w 0x168435085a711c6 0x39d4346868f0de2 0x17cc2f688eb11ce 0x2244798e791cee) (w 0xb1c1a386cb0116 0x232a03dc8cb118e 0xc9464a40879cde 0xdd41b78bdb02d6))))) (q (q (q (q (w 0x9943168daf024e 0x220c4228b8511d6 0x2fac30d8b55068e 0x23bc41f87111076) (w 0x21c41c8a7b0d3e 0x1ec46588c7058e 0x23ac37787768113 0x22447140c98c4a)) (q (w 0x29ec34f88ef0192 0x231c16380871072 0x317a043c07b1196 0xdbc18a86c90bca) (w 0x2d5446582c7068e 0x231c132808700f6 0x290c03486d48113 0x232c1a380890f1a))) (q (q (w 0x1ec54788eb010e 0x6e4540858480d3 0x2261a3807b8aae 0x23ba064c5f70e31) (w 0x224471806914f2 0x232c46382c7010e 0x21e365806280d3 0x1bbc2f28b5311d5)) (q (w 0x23aa153c6c70d92 0xc5454782d119e2 0x20ec5f5873d054e 0x335c477883f0e22) (w 0xa9e368883914f6 0x17cc47585a117e1 0x23bc15388f3137e 0x20dc53d8a5919ae)))) (q (q (q (w 0xa9e46386d11072 0xe5446381a70af5 0x155c045808507d6 0x160c1da88d311c6) (w 0x20e45ff8b6b0976 0x155c46d85290daa 0x1a6a042c2a711c6 0x1a4140806780ce)) (q (w 0xa9e29286ce8117 0x2141a1808b119d 0x22e1a586d2810b 0x27a45f743b78a5a) (w 0x235c170884711c6 0x12fc25988d31186 0x71239ec8db0976 0x1cf45ba41c58e8e))) (q (q (w 0x1b42034c069010a 0x2db436a4085975e 0x1dde00780208e7b 0x1d52422c27113d9) (w 0x2c3c0e047558c86 0xa0442188ce9107 0x15740bd8578919f 0x234e3768b8282f7)) (q (w 0xe7e1cf8503141d 0x127246bc2710549 0x8d413348db874e 0x1e2a11ac37106ee) (w 0x2f2c47548e78be6 0x23be03488f70be6 0x2b924f4c33d1651 0x80c2ee49ed8fb6)))))) (q (q (q (q (q (w 0x23cc4e088ea94f3 0x1a447b86e90dda 0x1dbc4158ccb16ea 0x2f5446188c7119e) (w 0x69c5de48c396ea 0x9bc15f8329118e 0x23bc467c8c31196 0x17cc46748ef91e6)) (q (w 0x23cc47786ed11d6 0x233e5ba806911ee 0x238c4698e270c29 0xccc17b88c716ce) (w 0x13c0268051057e 0x179446188cb04de 0x1ba436383150d86 0x2dd4072806911ee))) (q (q (w 0xe34641404d919e 0x1465f58bda809f 0x21c2026c04d00cd 0x37543f340678652) (w 0x3960d78a4e80d3 0x36aa461c18f0359 0x14ac55748c7868e 0x233e18c88409197)) (q (w 0x82469c31f10e1 0xd6c15948e3801a 0xb740f048eb8502 0xafc5ce48ef8076) (w 0x208a47bc32911e7 0x2a061328a890f1e 0x2a42557c0091911 0x2e40544a91809a)))) (q (q (q (w 0x2c004885c95cb 0x362587c04d000e 0xc3415d815b1722 0x2d560518e229653) (w 0x21d23b6c76d161d 0x2c3e44b5f85a2 0x2dd60268009000e 0x34525c1c5671b19)) (q (w 0x8440c24b85849a 0x846140879a830b 0x20422dec37d0b79 0x15bc722479b8c9a) (w 0x2e462b58c8a9023 0x2cca5cec02f1b15 0x11846424b338abe 0x2f2e1688cee977b))) (q (q (w 0x387a5eac2d31bc9 0x15647234bef85a2 0x317e4358d0297e3 0x1f5a43ec38b10f9) (w 0xb467a47d785b2 0x32260178dac990b 0x1972432c2d110c9 0x16232dc65b00ee)) (q (w 0x2d0232ec04d0262 0x16c46364b418be2 0x2abe0268aae98db 0x2aba645cbd51205) (w 0xb445b34cef84aa 0x25f448d83290be6 0x17942ed8b8c99eb 0xfc421983b09a07))))) (q (q (q (q (w 0x1c4044d1587de 0x362e02680090016 0x1b8a6c6c2570cbd 0x31a26d6c3610caa) (w 0x742634c8431516 0xce26d7c313031a 0x35145cf4dd58276 0x4d421b851e9a8b)) (q (w 0x379619b84f309d6 0x387e228842b017d 0x13ac09a84350a3d 0xc2a711ce1f09e6) (w 0x155c5074e4583fa 0x39be4b5896f1c8f 0x15da73ac4c91215 0x69c4794e778aae))) (q (q (w 0x1c68c4e798652 0xcf40684e7d809a 0x28c08c4e7f8592 0x3a0e2f9894c9d03) (w 0xf3a742c0530a3d 0x462743c3e9071a 0x3a2627984eb026a 0x244a745c16106c9)) (q (w 0x2452746c2bf05a2 0x239c4954e8f834e 0x3a464a689151292 0x11e4749cdb70d5d) (w 0x3a5e21784189d2b 0x2cca74cc3b915c1 0x10541e54e9b8772 0x31ae2ac8c6a9d3b)))) (q (q (q (w 0x31da74fc62f0111 0x3a8e2278ea194e2 0x283a752c62f15c1 0xfd450c4ea7872a) (w 0x2eae5d58afe9d53 0x3aae3d788370dad 0x3252756c61b1755 0x87c1354eaf82d6)) (q (w 0x1abc5388aca9d63 0x44c510806c9d67 0x3ade22883a29d6b 0x1b8275cc1610151) (w 0x7ac3d54ebb8c92 0x3a060ad8e809d7b 0x36275fc6590dcd 0x10441034ec1801e))) (q (q (w 0xe3420b4ec38022 0x20ec5c04ec588ae 0x93c1024b8193ee 0x177c3718ec78ade) (w 0x3b26026863d18fa 0x3b1e2ed8ec70bbd 0x24003800b0f7d 0x9441024ecb809a)) (q (w 0x13c2766c5e10bb6 0x2db46154ecf8a1a 0x9540d64ed18daa 0x1a642cd88a71da7) (w 0x7641b682909dab 0x272c3ab87750542 0x69c2bd87d50fba 0xdb616081b90aae)))))))))) (q (q (q (q (q (w 0x3a0262bc16518ad 0x2c6914ed7826a 0x271c2ee4d23809a 0x16941f44ed9809a) (w 0x2c6c34982a49db7 0x269a76eca2b1396 0x10ec2524edf868e 0x33bc15d4ee18872)) (q (w 0x14843724ee38dc6 0x14dc29c8bc89dcb 0x2c6a14bc9809a 0x15645d34d43809a) (w 0x14442868058974f 0x180c2ef4ee7809a 0x2401b859c9dd3 0x13455780070016))) (q (q (w 0x3bb61e3859c9dd7 0x6a4514821b0521 0x278e02689e29ddf 0x1624e3c04d138d) (w 0x1340e94059809a 0xfe026803e83a7 0xf02505c04d1415 0x1344f243c1809a)) (q (w 0x2a0e0268a8293cb 0x2ada578c04d15e1 0x13462a4ab7809a 0x305e0268c1698ab) (w 0x1a005c04d0015 0x1340044007809a 0x31f60268c7c8013 0x321a309c04d0c25)))) (q (q (q (w 0x13460f4c87809a 0x33960268ce4983f 0x34ca68cc04d1a31 0x1344304d33809a) (w 0x38f60268e3c90c3 0x1282026c04d1a11 0x18fc6914d098172 0x3bc62ed85e104a2)) (q (w 0x3bc42b6856f0f85 0x18fc32080069de3 0x3bd60fb830a9de7 0x46c02c815d065e) (w 0x86e10d8e4a9def 0x156458b85ed17bd 0x392e3758e3c97bf 0x305a77cc0ab094d))) (q (q (w 0x392c5788efb865e 0xd1c4984efd8dd6 0x3c061fd89da9dff 0xcc4781c32f00b1) (w 0x3c1e32c86e29e0b 0x22784ca7b17a1 0x17cc61e41ff83fe 0x210c2ab8a609e17)) (q (w 0x28e61328a3894c3 0x2dfe3178b7f1645 0x113a786c3611d7d 0x302a787cb2513be) (w 0xcbc6294f118b4e 0x3c4e170803e98a7 0x3c561b78a8b0521 0x85411b81291591))))) (q (w 0x37a41b889bf15fa 0xca43c8882b1072 0x43c2068058842b 0x8b211bc4ed09d6) (w 0x8b2564c6870cfe 0x104c564826d0c22 0x1dc03a80590236 0x1e2f))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089733908562725355524),(3,113261375897747),(4,113261375938718),(5,113262785314974),(9,1080970574069645424),(10,106663500726277),(11,145140366901257),(15,106663500726409),(16,85772108734610),(17,1409189),(18,121510263562434),(19,106663500726279),(24,106663500726289),(25,106663500767378),(26,106663836401810),(27,109414427410578),(30,11953868503918762827842),(31,1245321),(32,1638537),(37,15089778950057228369924),(38,130306960498860),(39,589330490434425815846331203746),(40,1914091971287842857),(44,13691617436),(49,2080827),(50,14942214005766452543494),(51,563009330807717908),(52,13245014476742516326422),(53,1387212592837328916),(54,106663500832914),(55,106664373272722),(56,113812473921682),(60,197370860912727),(61,4685968447310246895657),(66,4686036005154961473596),(67,1040443),(68,572017632728244265),(69,210015244501023),(77,129660319644891343849947155),(83,128658296758419),(88,1042383294703539926719921176580),(91,10182981046451145187346),(95,131955422773452),(96,116558434312338),(97,116558702747794),(100,117269973957713831009583108),(104,11806479191216354689049),(105,28317832031714857941190544562782150670487830790150),(108,86871620378770),(109,100065759912082),(110,100066162573463),(111,100066162565266),(113,1724912746170343449),(114,1044962122310475815),(146,3858156880637391879129872562009310750438457350),(147,1441185969377509405),(164,210015244001311),(167,9335011874682304741522),(170,828748103612006536),(185,10805821596),(186,10805821592),(187,10805805208),(189,195720317820963),(194,1342132618984276011),(206,2194800032385321308686015562851482927395126465505192361988),(209,1896048432230318100),(210,208915598770268),(213,1351842),(214,100067236438178),(224,10846928735012546469922),(225,10847144907794660253730),(226,14462706750640181534754),(231,126456052433063),(232,126455515504802),(233,131404995747998),(234,96718677534442727338729509),(235,8053252101),(255,1058459173606678686),(263,1342130966160039973),(264,1148521271623344298),(265,11807303349947962114093),(266,1039908021006457467783245512708),(269,1441211808303480877),(270,128452353101016640017219620),(282,792373507637275007030577659936),(283,8670969634721742938284),(286,109958746742824),(307,11216124826914795126824),(309,11879694508),(310,16107577518),(335,2531625),(339,210015244632155),(397,25568960553),(398,131954818023449),(400,114859537981652103437107245),(401,208915598368797),(405,25502392365),(410,16912982202),(411,14228742341),(418,170430141227039),(423,17047683198),(424,210564866080827),(425,93696436745360302324047897),(426,2555776747748960717202868393869318),(438,463908148705902633),(459,1387141674337247251),(462,69827377897575),(463,563012082405646409),(465,114912791191752),(470,112163609419970),(471,116561655931074),(472,116561924366530),(473,116561924391109),(475,25636626463),(479,12027664488512367419458),(480,1148549312122773662),(481,8338914723448055431363),(485,113263121064130),(486,126457260597442),(487,126457663250626),(489,25703719020),(491,27985068067),(507,175925820325919),(532,1071986469458256035),(546,1657386792527847503),(547,210015244394575),(551,208915598770235),(566,12396716465226540220488),(569,114912791199944),(570,131955422757064),(571,1085495069048692899),(574,14499523693536048365572),(575,1878054926387961875),(583,36573806351875683616440361),(585,1085496718383702214),(586,828749203123650696),(597,28253503523),(599,8458651263486426340319734364782633),(609,130305551278274),(613,1638521),(615,873787398353469561),(640,46733405413401),(644,1711436583582269469),(666,1720444884026581023),(669,17047478490),(671,1144046262788341983),(673,209465488687166),(674,486442641329258546),(676,1441204111722119224),(680,68727597391913),(690,886454532439454422123831173156),(709,1715905546915610656),(731,68725651234857),(734,1459212463790161989),(739,8634112123137023508548),(765,1657393389933281325),(776,138554573168874),(777,71939757254703061325463715),(779,138554371817629),(813,1144046262788374758),(814,112161730027669),(843,237501088940082),(864,69288544848913866158778556695722459140),(870,777493448171761139395330531378),(892,14351864145614343290884),(893,990912328102273171),(894,14499438098204019703812),(895,1769969080590188548),(896,14647012050793696116740),(897,14794586003383372529668),(898,14942159955973048942596),(899,14794631044877875544068),(900,15089787958356128956422),(901,1148557009912447198),(902,1711436585461702748),(903,19932323896),(904,3547457),(905,3514721),(907,3252489),(908,14315015698961427202052),(909,14499483139698522718212),(910,14610163604140780027908),(911,8781713157804047007941),(912,14942204997467551956996),(913,233103042428978),(914,14351918195407746891782),(915,11437553315291949621270),(916,14610172612439680614406),(917,231453774987314),(918,235302065684530),(919,28186746993),(920,3514715),(921,1638440),(922,3219733),(923,1657386792661917765),(925,1715923141249335328),(926,1616862092597116990),(927,3186971),(928,3219739),(932,3252519),(933,3285287),(937,9408681751339450286230),(938,9408924972110828871846),(939,3547433),(940,3186987),(941,3219755),(943,66524480495657),(945,3121467),(947,1445688469493268500),(950,71939646596776409353797790),(951,3449141),(954,3547445),(955,107212853936277),(957,3449143),(959,3547447),(960,3383611),(961,3416379),(963,3383643),(964,169328549142548),(965,563009333961875497),(970,1724912746170351648),(971,3416411),(973,1148547113099509926),(974,995399983804268701),(977,1603350193733214249),(979,12212086874558538317828),(980,3219787),(981,12212041833064035303428),(983,229254751731762),(987,3449173),(988,3383639),(989,1017915782582255762),(990,3219821),(991,873800593164091450),(993,106663500726312),(996,1035934577795940454),(997,194072326029406),(999,34156139324222143325405216),(1000,233653603721286),(1001,873787398353469464),(1003,66527702040617),(1004,231454446247977),(1005,3481957),(1007,3023207),(1009,1896075923175522342),(1010,195720653922345),(1012,3383659),(1013,3416427),(1015,3481963),(1017,900826588974825544),(1019,2515296122368746694291070814126084),(1020,1053948976305422442),(1024,4685981961960506974281),(1025,1144020968852832382),(1026,227055728476210),(1027,1116999371088609400),(1028,1135013769598091388),(1029,873798394140835894),(1030,954869784503271508),(1031,106663500726358),(1032,1062978718233223331),(1035,207266465374270),(1036,1400653572999675952),(1040,4169428064409286533161),(1041,1441184869328953369),(1043,17047289982),(1044,1071985919098699949),(1049,4685954936513512489010),(1050,8670987648569087393987),(1056,11806425146921314607145),(1057,20670013481),(1058,1396163717401862169),(1059,136904701452472),(1060,8670974137771211972808),(1061,1603418372179566597),(1062,71939757254721205549359317),(1064,13624737989),(1066,1387177408666730537),(1068,76171182144862937689981130),(1070,8781690634857503539346),(1072,1153060607526346949),(1074,508966135682007081),(1076,923340188796805266),(1078,136355146301539),(1080,4612172440176251256852),(1082,563012079788163113),(1084,2031768),(1086,76171182144862936817508547),(1087,1612349146650714147),(1088,767592344454139750691528695849),(1089,1338772745269375909803418336673796),(1090,8043654203535315148893),(1091,106663500726393),(1093,7859249834636969795720),(1095,8781713157805590323373),(1097,14295793821),(1099,1135026967160651972),(1101,1080993118420090992),(1103,119855156797526),(1105,12215058489),(1107,1071984270166769859),(1109,122607761547410),(1111,7859249836836194402440),(1113,15772180658),(1115,9482711950605160300746),(1117,1144036913919049874),(1119,13209012797537443102790),(1121,100067572039847),(1123,170432825581606),(1125,210015244574799),(1127,11806479219253901189161),(1129,4612172439626495442964),(1131,1396146674501730326),(1133,120960574890179),(1135,981897980142665818),(1137,89620667891861),(1139,563012082740944937),(1141,1148520721666203814),(1143,10920801280799883427865),(1145,169328817659940),(1147,169333179736100),(1239,1736744),(1240,2031828),(1241,1071986469458452675),(1242,3121509),(1243,563016481458847800),(1244,14462598659850004201478),(1245,1582191371073917402547305542893572),(1246,2089281327771555914135819929124868),(1247,25502392428),(1248,25502392433),(1249,1148538865957069002),(1250,1148547112361484495),(1251,139104127639708),(1252,34156213174254881469030473),(1253,3383607),(1254,36573806351877332951031849),(1255,131954818023511),(1256,1541626551262151142884897198227460),(1257,209464213692457),(1258,1062978719374139562),(1259,14124589081765993300745836561944330244),(1260,1612350796187099174),(1261,1582216129875072045039775274549252),(1262,1148557009912316094),(1263,3121521),(1264,1387141674538827812),(1265,1139541013624758459),(1266,139103053766828),(1267,15772475570),(1268,1396148323836420118),(1269,93695551328666912121307177),(1270,23958855736),(1271,207265190395972),(1272,999920078253678739),(1273,66499000599488435621978266),(1274,8154316667325106069658),(1275,3481959),(1276,2941239),(1277,1697890048626016276),(1278,3088741),(1279,1148557009375445199),(1280,195726290993188),(1281,8191345281054270775475),(1282,140754468577483),(1283,13245014472893621649444),(1284,1067474072664383642),(1285,130305752391836),(1286,1630363545428901930),(1287,563012082405703748),(1288,1148554810352320734),(1289,1342104578082299938),(1290,3121515),(1291,68726859587658),(1292,1630371791967707210),(1293,9408974521053518610654),(1294,1630365194897940522),(1295,1071985917487964323),(1296,1040435979809480854),(1297,2711877),(1298,13208377722364716834889),(1299,76170997623371307947630762),(1300,195720318345252),(1301,3383655),(1302,31133455732197361558257684),(1303,563000534916071460),(1304,17614096474918247351157474233877225490),(1305,116554340130821),(1306,120960574791837),(1307,169328549183493),(1308,1441214007326613529),(1309,208915598811195),(1310,195719982514212),(1311,207264854605860),(1312,208915598630972),(1313,3383679),(1314,2924853),(1315,169881123717156),(1316,544966344593145876),(1317,1950089428332740628),(1318,1058467972921188506),(1319,1044962122310926447),(1320,210015244476475),(1321,33249260510079333622497321),(1322,2548021),(1323,227057674674238),(1324,3416445),(1325,3121529),(1326,1153061708514517182),(1327,227057674862686),(1328,463915845555732521),(1329,3481897),(1330,208915598639163),(1331,227057674731582),(1332,1860056472676450383),(1333,1058466873409560730),(1334,169883070087230),(1335,1603350194404778020),(1336,3137917),(1337,210015244378174),(1338,1612349146651091017),(1339,544992184458739750),(1340,8781713157805590405283),(1341,3449209),(1342,2629943),(1343,120960574922953),(1344,1391674411291320345),(1345,139104396091548),(1346,3416421),(1347,572023680512278584),(1348,3416373),(1349,2629941),(1350,1612398075388420194),(1351,139104932995303),(1352,113262516822174),(1353,1153061707843354831),(1354,2924841),(1355,210015244443710),(1356,1148521271623344282),(1357,1612358493171146790),(1358,196819494158374),(1359,196819964190790),(1360,1612358493171146822),(1361,3121461),(1362,23891599365),(1363,1720444884227842110),(1364,4612100382582213328932),(1365,3137893),(1366,3449129),(1367,113261375971486),(1368,8080529691030267969683),(1369,16712007737),(1370,208915598811228),(1371,1139543212782231701),(1372,999919527357014163),(1373,71939794188723605458084010),(1374,11585118262331840020506),(1375,598023),(1376,13208364209366475923529),(1377,13208364211565834723401),(1378,1387177408465354772),(1379,230905831325788),(1380,77682376290325531360313508),(1381,210015244501047),(1382,25502392411),(1383,1607818056078491668),(1384,210015244443703),(1385,1148554810352296158),(1386,139104059367485),(1387,3407993),(1388,119860995530845),(1389,210015244476471),(1390,128651249950725),(1391,1076430138050854968),(1392,495455339551440964),(1393,210022760964190),(1394,7859114700806605160595),(1395,563012082405703716),(1396,9445872496305608679618),(1397,8781695141208057569443),(1398,231454110531634),(1399,1117025214779031651),(1400,1153060609002741948),(1401,59380205051945),(1402,470968576149796767899684002923542193684484),(1403,196271215050844),(1404,563009333626634308),(1405,23958888561),(1406,25502392412),(1407,208915598762076),(1408,162731479343121),(1409,175925820317728),(1410,990909029164490907),(1411,1441182670775517215),(1412,25502392427),(1413,1396149973103861782),(1414,15168135351),(1415,8781690634858308944030),(1416,1603343596932317252),(1417,195720653922372),(1418,38387453335714659312222246),(1419,208915598762044),(1420,195720251088973),(1421,13208332681418425950249),(1422,1441214007326761001),(1423,93694961019345754533543961),(1424,117571246064808974679588868),(1425,1612358492768493606),(1426,1657386792527667248),(1427,1657386792662171721),(1428,57430913249740348168913048),(1429,196271215042620),(1430,210015244632151),(1431,1720444882952609847),(1432,1720444884228071511),(1433,1612358492768493638),(1434,108203546810445824917168201),(1435,486442641329111076),(1436,1053968769662468258),(1437,1148557009375559900),(1438,1148557009375559868),(1439,70730351788226115544826010),(1440,23891632173),(1441,8781690634857772146851),(1442,141304291786877),(1443,1148557009375518942),(1444,140754602934383),(1445,1139532766214004938),(1446,1720444884228071518),(1447,11946729635),(1448,128656686538949),(1449,1657386792662171689),(1450,10403119255),(1451,1603350194404778052),(1452,2031623),(1453,1387141674337378324),(1454,114854963468408778415644764),(1455,68727060521001),(1456,128658297348243),(1457,1414164371814629402),(1458,1612349146650828835),(1459,3984960623671989649449),(1460,1071986469458731210),(1461,3449191),(1462,3137895),(1463,3137847),(1464,4685896363877215911974),(1465,13208364209366475661353),(1466,1035941175671111782),(1467,11363577186163091603481),(1468,7748737161489540230007468514304082),(1469,195728975347780),(1470,230905965559902),(1471,572015983461122086),(1472,1616862092798517335),(1473,127008827916394),(1474,102266125508775),(1475,208915598639181),(1476,72241988714110318246510746),(1477,195720318345257),(1478,131957099831405),(1479,14295400517),(1480,1071983718196175011),(1481,7464719093149618163168518513033264),(1482,140754602025023),(1483,837767947586076827),(1484,14294753301),(1485,12765845008632473411666),(1486,14462675234789779685392),(1487,1612350796187099206),(1488,1720444884026613847),(1489,1387141674337452073),(1490,855785096552505507),(1491,195721459228708),(1492,563016481123303480),(1493,4686036005155968368732),(1494,4686036005156035477596),(1495,210564866080828),(1496,25703719004),(1497,15705358435),(1498,210564866252892),(1499,855786745484230699),(1500,3137905),(1501,991249),(1502,8670987650768714547362),(1503,4612100382582213328937),(1504,195720318378052),(1505,107603031895715890569510980),(1506,124808798503109),(1507,229256563884124),(1508,9408956492909703970936),(1509,169328146489385),(1510,1387163115082678308),(1511,27985420380),(1512,3080313),(1513,8080520683831013228691),(1514,68725181399065),(1515,508965588677738564),(1516,70730351788226115544768659),(1517,1657386792527724585),(1518,210015244632123),(1519,563010433741979690),(1520,71335294326897291684176051),(1521,139104865722587),(1522,1148550411903025342),(1523,1603398575265251426),(1524,12483739699),(1525,3481969),(1526,1724940787072499760),(1527,59380540596265),(1528,1630365194897940554),(1529,71032767638504118662086810),(1530,1657393389933281360),(1531,230905831325756),(1532,70730351788226115544473747),(1533,563000535117389846),(1534,77077802650513079706960030),(1535,3449189),(1536,202868284817500),(1537,4612194985665668808784),(1538,1153061708111864030),(1539,1153061708514156719),(1540,140204444623079),(1541,140204444623080),(1542,1396148323836420134),(1543,1396148323769196582),(1544,1053944575775555645),(1545,13577366650333239763017),(1546,13758865594),(1547,139103053717676),(1548,66524480462884),(1549,1076488965346123938),(1550,1720444882482872351),(1551,1153060607727730907),(1552,2292105426830165765949484571869188),(1553,131957302050973),(1554,208915598762043),(1555,4612194985665668710460),(1556,4612194985665668546608),(1557,196819964190758),(1558,981901272838471763),(1559,14228717655),(1560,905331286368460871),(1561,8670825501939333480611),(1562,8670825501939333439642),(1563,1720444883825385566),(1564,1720444883825385563),(1565,210564866211900),(1566,208915598770267),(1567,855787295844130979),(1568,14228349077),(1569,1053958868621434964),(1570,1711436585461702747),(1571,4686036006805235810396),(1572,1711436585461702716),(1573,210015244181535),(1574,1144014369366466619),(1575,25502392349),(1576,1067481766225600674),(1577,9335110951675620638893),(1578,132507057873052),(1579,1004406083547447455),(1580,71939757236704607144108230),(1581,1062978720179642575),(1582,136905372786872),(1583,569483248557709473859642834972),(1584,8707921672962852905130),(1585,138552223965340),(1586,138553297895613),(1587,175926021685273),(1588,508940846713208873),(1589,195721459228740),(1590,1603407919570575428),(1591,13135225823437870047300),(1592,1004404981955256466),(1593,109411956125732189210689610),(1594,1144042956669296749),(1595,210015244501051),(1596,126458804101314),(1597,1585318752055590937),(1598,8892402629447102578844),(1599,1017936125225369795),(1600,8892402627248079315142),(1601,71939757146614470708412578),(1602,2089281327771039405301756061679620),(1603,72846562340430663319314588),(1604,2089303612203088261587729672962052),(1605,684615868609110066),(1606,8818561578617231671459),(1607,1144034160576274525),(1608,1053942376752324662),(1609,777497073694332478412865028122),(1610,279798931323641768027426439172),(1611,991272),(1612,1117012562744901725),(1613,8781713157803979694253),(1614,11437260581316170539046),(1615,17047437407),(1616,12214804537),(1617,25234423929),(1618,8523604008),(1619,69825297080361),(1620,15435849814),(1621,170980971003954),(1622,14630469717),(1623,210563054059570),(1624,15347943297296510533668),(1625,696360),(1626,14647124667723489001476),(1627,12482945082),(1628,14228602938),(1629,16912449621),(1630,16913170556),(1631,229254751731771),(1632,140754200355017),(1633,1703910586891928834940339568640004),(1634,441397847418880041),(1635,14315051718962084749330),(1636,123875410563966681466545386598760192196612),(1637,140754199961753),(1638,1153058409979633848),(1639,228706942173243),(1640,1703885825068828578298268649308164),(1641,10403119253),(1642,16912449657),(1643,25233924137),(1644,222854595620511116751668420626),(1645,572019281391738921),(1646,208915598630971),(1647,3137857),(1648,572004985593102361),(1649,995415378645057725),(1650,1153060608599883932),(1651,38365611197765780921311502653806152128594427559940),(1652,1080992566852010065),(1653,13208440772759499759657),(1654,1441214007192395801),(1655,131405465313438),(1656,11806425148020893351977),(1657,4686017989107923009592),(1658,1080932636958572594),(1659,1878054926790713394),(1660,14631370842),(1661,15385543878074224230436),(1662,131949919076447),(1663,7858857964835009085476),(1664,15385543878074224230441),(1665,8855509136350269907053),(1666,13577375657532561645641),(1667,138551888117884),(1668,120960574496915),(1669,20871340073),(1670,1603343595455750185),(1671,139654620758101),(1672,13135468948544085753892),(1673,139102919499924),(1674,8560244123836442230920),(1675,128657827389637),(1676,927837191354376338),(1677,1715904447135498260),(1678,116556621914198),(1679,138546988941407),(1680,17046683721),(1681,927837191354335272),(1682,195720318058537),(1683,207265190150185),(1684,1153060607526346938),(1685,13355938164155175510058),(1686,202317723713613),(1687,136905372541112),(1688,1878059875398467634),(1689,9445872493556225515707),(1690,169328549060628),(1691,1333096278779019272),(1692,15704285270),(1693,1603340846676647972),(1694,8781690634857772146863),(1695,139646433140819),(1696,120960977551519),(1697,9150512897751291936888),(1698,34156102471269691221917746),(1699,227056332455986),(1700,15168102547),(1701,136347965653087),(1702,9150620958301275152491),(1703,196271215050812),(1704,12765570287405265018909),(1705,120960574513304),(1706,15772041379),(1707,15772082339),(1708,175926021677081),(1709,1603343596932210761),(1710,175930383753241),(1711,128106796474565),(1712,136347495653459),(1713,138551887888471),(1714,16913072252),(1715,67405731997307390244651154),(1716,202317723713553),(1717,1715933587817988176),(1718,508965587268288553),(1719,210563658039346),(1720,572019282264440900),(1721,14094366441079263076446),(1722,13624737991),(1723,231454781825065),(1724,169882130669609),(1725,130304812990620),(1726,116554071695400),(1727,11806425148020893351983),(1728,14056842373115293614154),(1729,131949784834088),(1730,1603402427918024802),(1731,8892389116999288766630),(1732,103914050592914),(1733,1135020367473262716),(1734,8855513644349823500479),(1735,1896074820777869348),(1736,3023205),(1737,1607847196761096233),(1738,1603406276679344236),(1739,231455587139625),(1740,1342104577746755623),(1741,4612194981814089474089),(1742,4612172463815751295017),(1743,855786745484386458),(1744,139652204838999),(1745,170980635459634),(1746,209464213651524),(1747,126457663250629),(1748,990912328102273181),(1749,170428463505446),(1750,1153061708111470767),(1751,69520245232860185706684570),(1752,14966595740),(1753,120960977592474),(1754,120960977215644),(1755,209463542431794),(1756,8855310942778535420013),(1757,9187528014427953094850),(1758,89464310932993562019962916),(1759,10920981429183024775204),(1760,1751954682080706564),(1761,72846340961487381033566370),(1762,1004406083547381919),(1763,11437553313642615029798),(1764,136352462291090),(1765,8781713157805590405295),(1766,851282594758877330),(1767,227057674731575),(1768,34156102471260893316792361),(1769,927837191354384408),(1770,138551150084245),(1771,12175256455500821782597),(1772,7748737179928536990979777603788882),(1773,1711436585125912645),(1774,963155738054457713162245505030),(1775,71939609680754869359984802),(1776,28186746972),(1777,4612100382582213328916),(1778,1135029166586626245),(1779,579412764798963876194101248154),(1780,1441220604396503088),(1781,1724948484660322345),(1782,9408897926320587399322),(1783,1144045709810909342),(1784,21542969436),(1785,8670825501388973662362),(1786,1657386792661884969),(1787,1711436583985127484),(1788,1441184869865873447),(1789,873787397950283845),(1790,69520245214845787197161622),(1791,229254751731731),(1792,3121473),(1793,176480005750844),(1794,563012083211141161),(1795,131407075926178),(1796,8486331036855090561174),(1797,1148550411768807614),(1798,1148547112294277310),(1799,8707921672963121340618),(1800,71335294344912241560248522),(1801,544997684500004920),(1802,4685914397519326462002),(1803,8560194582591139020881),(1804,1720444883825385534),(1805,72542707243241762295095399),(1806,1720444883556819023),(1807,16107839691),(1808,1333096279047479334),(1809,9298239999120672194769),(1810,1148557009375576254),(1811,1153061708111863998),(1812,1062978720179380399),(1813,1148524568480202803),(1814,116561252991122),(1815,68311466874590560183525487),(1816,792340264022324392747600429097),(1817,981897982089142466),(1818,23891640325),(1819,927841590474686518),(1820,8560329705973458952358),(1821,1896052830545313828),(1822,1153060609002799291),(1823,3137883),(1824,1148547112495440047),(1825,873801144262352950),(1826,7010609527555859275939),(1827,563012082741248068),(1828,8560325192478562525320),(1829,1148557009375428795),(1830,6789221562228831101064),(1831,15167840403),(1832,7010609527556127703207),(1833,126459072594119),(1834,130307363242181),(1835,3984960623671922540585),(1836,23958888556),(1837,11806425146921113165856),(1838,124808261599429),(1839,4169459615997574684745),(1840,1058467972988494019),(1841,209465354584105),(1842,8389492777),(1843,136904768413849),(1844,572025878461472809),(1845,5152326321881675633144491138203818),(1846,1387141674337493012),(1847,72544035633983503530098756),(1848,1153060609002922204),(1849,124257364697243),(1850,131951596798037),(1851,195720318345284),(1852,169333179736105),(1853,4685981960860928032809),(1854,113261375897751),(1855,1441220604195168281),(1856,102265051635863),(1857,1080966173539803194),(1858,1135028616360984749),(1859,70126183976784384342171844),(1860,8191340768108593004690),(1861,860289795624386711),(1862,1491001),(1863,12482723877),(1864,8855473085561676210234),(1865,4612172461069388365874),(1866,37782916801080429829070898),(1867,1053963822665654466),(1868,4058770141606545268804),(1869,13208440772759500021833),(1870,8670956116225205797063),(1871,572015983460802601),(1872,209465488687163),(1873,572025879401316411),(1874,4685959442312766996548),(1875,887277853652828252),(1876,1630414673927848043),(1877,38387453497865138430525490),(1878,8818115693112499880028),(1879,279798931323641769676693880836),(1880,11879694507),(1881,4686036004055584309303),(1882,571994493996662073095202496662),(1883,14027415752),(1884,7047457964312231051411),(1885,1153061708514443471),(1886,819548647207832387062027304964),(1887,1148544913472209071),(1888,107212988154007),(1889,7637866384454172639403),(1890,119860459299015),(1891,71939794188730202729169068),(1892,5192928280801351725911869157114012),(1893,927843789497942074),(1894,71335294344902343740719266),(1895,986405430141468826),(1896,4685968447312394436646),(1897,131403854700706),(1898,70126220825230486764150946),(1899,121508518387863),(1900,9335124487216131555484),(1901,9187518994583979081924),(1902,1022569604872375585905716805654),(1903,1144046254264148023),(1904,130306423758996),(1905,633902376736029476273035395222),(1906,140754602672223),(1907,121510733455532),(1908,9335137999664885350570),(1909,8781695141206715383966),(1910,8781695141206782714022),(1911,13135468945795038199853),(1912,72846488553441172395278376),(1913,1085498917607686291),(1914,7010609527555859259555),(1915,5131989433243117727418520215707794),(1916,120960574849045),(1917,1139532216055341243),(1918,1148557009375371451),(1919,100064081657919),(1920,145655974592827369775372087065332959723524),(1921,1139522868595875996),(1922,139101912670395),(1923,1153061707843092655),(1924,3448953),(1925,208915598811227),(1926,1148544913472151727),(1927,4612194984563808100400),(1928,140204444623049),(1929,136901614297225),(1930,2287666511907308044324),(1931,2865988801355005720823037524262811798884016274)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2266840,get4 s2266840 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2266840 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x301c37186491cf9 0x377631a8ddc9e33 0x1b9a3e5c7cb0aa5 0x196473e4f1b86b6) (w 0xd841594f1d8cae 0x296461e4f1f839a 0x15ac2b480329e43 0x3c9637b86e49e47)) (q (w 0x2c0038009101d 0x30a61328c289e4f 0x1a44344822704d5 0x59412b8008844f) (w 0x2c401468988c2 0x118412b8691800e 0x9243474f2982ca 0x3cb6677859a9e57))) (q (q (w 0xdc2794c6891e51 0x10542ed4f2f8652 0xd8c06b82b89e63 0x3cd622e86e69e67) (w 0x1272776c6571dd9 0x224c0104f3789ea 0xd8c0054f398946 0xc7c6244f3b86c2)) (q (w 0x3cfe1c5849c9e7b 0xdda7a0c64b1c49 0xa0c0364f43864e 0x3d1e3b182ee9e8b) (w 0x81a7a4c31f089e 0xa041898c570442 0x179c6c94f4b82be 0xa0c0a74f4d8fca)))) (q (q (q (w 0x1af40a04f4f850a 0x3541734f51817a 0x15ac2b4880a9ea7 0x3d5e19b83ec9eab) (w 0x33c27acc2530359 0x3fc6644f5b85be 0x3abe75783749993 0x1b9a7aec3951e6d)) (q (w 0x190473e4f5f8c9a 0x2d442784f618c7e 0x157c6a24f639b66 0x1a4600486909a8b) (w 0x7760d382d103b9 0x3d960ad80a301bd 0x3d9e0b0815b0625 0x3da602c840d18f9))) (q (q (w 0xa827b5ce1b1b15 0xadc71b42a1937a 0x1f224dec2bd058a 0x38bc312861f1706) (w 0x3db619880589c5f 0x123a7b7c2cb1c25 0x304c49a4f7184e2 0x3dce4968939126e)) (q (w 0x3dd627782fb0d91 0x10147bbcf050d91 0x1c443ee4f759eea 0x240a7bdca391ef3) (w 0x24027bec9670992 0x3df67be84b3097e 0x1b827bfc33709d5 0x101422d818b1e2e))))) (q (q (q (q (w 0xbec08784eb0d36 0xa1c0068db3060e 0x25ea78bc5371eea 0x267a7bac97d1626) (w 0x3e064d289ad1ae2 0x20027c1c4b312f9 0x2aac2bb48018c3e 0x3e1e2b5869a9f0b)) (q (w 0x15fa7c4c26d0459 0xd3c369883917fe 0x148419d8f890332 0xeac02c8f81171a) (w 0x204427585210b5e 0xc1c78b8077072a 0x36cc17d86c9021e 0x15643eb4f8b9362))) (q (q (w 0x266c49189a31f1b 0x3e4603b8f889f1f 0x15ac7c881870b3d 0x43c02c845b0b52) (w 0xbec7c58457080a 0x1a6a0c3cdb3060e 0x3e0c4b74f8b850e 0x36866d089829f27)) (q (w 0x1bcc6654f959ae6 0x3df403b807506d2 0x3e5e27882fb0d92 0x179c2bb8aab1661) (w 0x26944d68981133e 0x3c5c19b8f969663 0x73c0cb4187830e 0x264c1dc895e839f)))) (q (q (q (w 0x264c5bf899a9f2f 0x2e045124f99934e 0x26b44c0899f132e 0x33f667e89a69f37) (w 0x24a44cc88e7127d 0x3e7e29489789f3b 0x3e8e7ce8fa1873a 0x3e8c68fcd1f1359)) (q (w 0x9c41b64fa399fa 0x265c493893d06db 0x1645a78f909f4b 0xc1c2758405169f) (w 0xa1c6d982fb021e 0x25f47cb8ea49f23 0x2e344d389931336 0x31bc6c88c129d4b))) (q (q (w 0x3e9e4b289a11332 0x3a947d38f851ae5 0x26926b9cbb3171a 0x35cc7c2c9631f36) (w 0x3ea60dc8b7e9f37 0x20447cd83ab169d 0xe547c8852108b2 0x1b2408783071e2e)) (q (w 0x61c7c38db305f6 0x31d43eb4187850e 0x1a3a5a7c9ab1252 0x26b278bc26b0de2) (w 0x169c1d74b4f969e 0x3e460c380111362 0x12841728e4d19a5 0x3eae07788789f37)))))) (q (q (q (q (q (w 0xf9c1ad81731f35 0x444e18405075a 0x3e6e6d9810f00ea 0x31ba6a6cd4d1339) (w 0x2aac63649fd93fa 0x26744ca89a91c32 0x231410a89269f5b 0x15ec00d81a7111a)) (q (w 0x1a7c40a8a7b150a 0xd3c5d98fad05aa 0xe547d7c6c90676 0x3ece2f687d69f63) (w 0x104c1d685a31f61 0x3e6c00884eb080a 0x61c7c88db305f6 0x3ed62b58f8a9f63))) (q (q (w 0x3ebe40883951f5e 0x3ede4ce8c6b1351 0x3ec422c8f9b1f5d 0x3e467c88db305f6) (w 0x15ec63681a71241 0x265a7d7cbb31f37 0x258c4c0899f166a 0x20e45ff8b6b1f5e)) (q (w 0x169c19d88270da6 0x3eba59ac5a11766 0x20e43694fb197fe 0x1b2459a4fb99f62) (w 0x14844088db305f6 0x3b743ea4b3589d6 0x31b40dc80cb059a 0x266449f89110772)))) (q (q (q (w 0x24a44d089ad1306 0x270c59a4edd92ca 0x3e442d383ad085a 0x61e0c38011072a) (w 0xd9c59ac53709dd 0xec419b80550232 0x1dc03a8011001a 0x11e44a14f91830e)) (q (w 0x11e44be4fbb928a 0x157c2c24fbd92de 0x247c58e89489f7f 0x167c0c7869a9f83) (w 0x2c4e589899e9f87 0x3eba55ec2731579 0x2e342bb4fc5950a 0x3f1c58989a49f8f))) (q (q (w 0x12827e3ca851627 0x36cc7e4c1190262 0x3e440c38075001a 0x3e46031894e830f) (w 0x132c4b084bb12fd 0x3f3603189509f97 0x25327e7c1310231 0x254c4a48fd1873a)) (q (w 0x3f567e68fd380c6 0x254448a8fb31295 0xd840044fb3810e 0x4642784fd786c6) (w 0x5742774fd9801a 0x3f667ec8fdb82ca 0x206c369869f1355 0x3f763ea87db1486))))) (q (q (q (q (w 0x3f627d6cfad1355 0x441d8833700aa 0x26ac247893e9fb3 0x26ac16c89291332) (w 0x93c2ee4fdf9252 0x18947cf4fe184ae 0x3f8e36986d119fa 0x3f960318ca3129d)) (q (w 0x246a7f3ccd71251 0x28ac4ec4fe999ae 0x24fc63781b90faa 0x26b44cc89a1134e) (w 0x27f47f34feb9252 0x29ec65149fd935a 0x14844fe86d31072 0x27f619d88111f5a))) (q (q (w 0x3f9e36482fb09e1 0x241ab835d13fa 0x179c4d249fd82ca 0x2c4a7f6cb8d133e) (w 0x3fac369883917fe 0x3fbe2908b139766 0x2e444fe85a71fce 0x1a24004835d06ae)) (q (w 0x20441ee84eb02ca 0xcec1ca8337075e 0x1a267ec81870022 0x27f61ae835f0011) (w 0x3d8a7ecc1fd032d 0x1cc344800d1f92 0x3f262b78fe08d13 0x1bcc35346898d12)))) (q (q (q (w 0x5742764ff1855e 0x227fac1651fe7 0x1a260c38ff50d12 0x24a44cc8c750f15) (w 0x3e947dc878b927e 0x269c57d8c6e9f73 0xe547c38fb895f7 0x148414383570676)) (q (w 0xbec3648b5109d6 0x3fd4004835d1ec6 0x247e48689030e 0xeba0c3c1871fea) (w 0xeca344c3dd070e 0x21a27dcc3e30866 0x3f261d783b3001e 0x3fde4a88843124d))) (q (q (w 0x1ac27fccc6f1359 0x2c444d24ffb971a 0x1b742a04b11933e 0x95c03b8fb90d1e) (w 0x113a7dcc0730492 0x15143ed8fbb105a 0x1a6c1378fbb8aee 0x3ff41c5806e9ffb)) (q (w 0x2ecc1ca8b8d014e 0x9e423c8dd09ffb 0x269449e89271302 0x25444cf8973132e) (w 0xd844d885a51ffa 0x1a6a6e8c0731f92 0x15042754ffd8716 0x37440398077066e))))))) (q (q (q (q (q (q (w 0x3f3a6e8c33709e2 0x1dc2a04fcf813e 0x2c4a800c0731fff 0x3ee46e850038b4a) (w 0x374619b818709d6 0x3ffc7dcc6dd0d85 0x1cc19b8dd109d6 0x269c2ac839e9ba3)) (q (w 0x25d44d08965135a 0x267c2ac8b30873f 0x401e0318942a00b 0x2c00388690761) (w 0x2c0038e2c90d3 0xcdc4e18869166a 0x38b619b84f0966b 0x169c2d28fd32009))) (q (q (w 0x2cd47168fc91362 0x2cd619b8fdb072a 0x270c4348fb909dd 0x2cd41b383371fb6) (w 0xcdc7ed81871ba2 0x29ec34f8fb6966b 0x3f747fc86d31072 0x343e68789749ba3)) (q (w 0x38b616a82bf1275 0xc147dbcffd00dd 0xcdc0c384f1022e 0x6e44ec4fb9966a) (w 0x16940098d2316ea 0x28ac25b8d430b4e 0x17b47938bc30faa 0x362c1d7880d0ff2)))) (q (q (q (w 0x270c71b800b000e 0xcdc7ed839506b6 0x3f26182869a896f 0x169c1d7838b09e2) (w 0x3f7659a89b1066e 0xebc2d285711619 0x402e41b86d2a013 0x26c41408ffd2011)) (q (w 0x402600380129ffb 0x14841ca9003075d 0x11846ef8b12a007 0x3ff4801800b0716) (w 0x26c47ee8f7f0a42 0x61c19d8395096e 0x2cd419b8fdb0d12 0x45c45d44b79f72))) (q (q (w 0x3f9c25b468989e2 0x8b225bc337166a 0x2cd60d58b13866a 0x3dc43c4f7f8d0e) (w 0x3f767e784a09f73 0x12de25b8f6302ba 0x3f9e1f1843308e5 0x267c7fec62f132d)) (q (w 0x403605180d8a007 0x2422807c3870795 0x3d8a808c95d099a 0x403a809c4a11f9e) (w 0x168c7e5501587ba 0x26a479e89a2a02f 0x35c279ec94f133a 0x25144a690198a52))))) (q (q (q (q (w 0x3e9c4d3501b9296 0xe240384fa7935a 0xe9c7e5501d96a2 0x1a6c1c588baa03f) (w 0x39642bb502186b6 0x362c3fc85590bda 0x408e1ae89c30016 0x40848118fb706d1)) (q (w 0x1b241828ff5072a 0x45c80e84eb05f6 0x12de25b81871ec6 0x3da7dbc07706c9) (w 0x2d8a157c0ef055e 0x17a44a64b6384e6 0x2db459950219296 0x40960438944a047))) (q (q (w 0x2ec19a822d00b1 0x253c13982eea04f 0x24c4440891aa053 0x2524312894c9103) (w 0x9cc2f48f48a057 0x40b64a7899d1346 0x118a817c661161d 0x9e47ef503188ea)) (q (w 0x3d227efc953127e 0x33ac4934f4984e6 0x33ae4cf893d132e 0x40ce00384590df5) (w 0x40d64f8901d09d5 0x40de12b8c9b1d8d 0x21a619b886909e1 0x2f1481cc0571d8d)))) (q (q (q (w 0x21a42758bbd08c2 0x40ee19b8fdb206e 0x1b7436181ab204d 0x13b42a08249049e) (w 0x103403784a11f9e 0x1dc12b90371366 0x61c25b903b1fea 0x40fe7ee84eca07b)) (q (w 0x1c7e38f90390759 0x2c81cc007110d 0x1f0c15e8874a083 0x201c2d386a70026) (w 0x1b7c36e871f2082 0x2c0038ecb207e 0x40ec7fa903d138a 0x350a38fc187096e))) (q (q (w 0x1c7c6c55043910e 0x40f425b8ff5138a 0x14c72e8ecc8e3f 0x2144278811900aa) (w 0x41141d388baa08b 0x12dc81d8ff50e3e 0x3f746d9471f830e 0x3fd481f871f000e)) (q (w 0x40f40c384b72076 0x40fc36e83668e3f 0x3fd481e871f0d86 0x1c7e25b81872076) (w 0x40ee12b89b300dd 0x40f62ef830709e1 0x41162d385a50cc5 0x1c482284c71a85)))))) (q (q (q (q (q (w 0x118400583af101a 0x13ac81d903d0dbe 0x61c19b8fdb0df6 0x4a7edc71f096e) (w 0x15ec2f981991592 0xb2c34f4d959b2a 0x5cc7268e30a077 0x2b4c350889b0f86)) (q (w 0x1c4440d903b100e 0x1b846ca87dd0fb6 0x2dd42ab869b0ba6 0xe541ad879b1c6e) (w 0xd400f84eb0676 0xc1411b81fb00a6 0xbec3648d8b006e 0x1bc0388ff509da))) (q (q (w 0x12dc38f89f11cc2 0x41148214d95830e 0x350a718c06f00e2 0xe7400985a72082) (w 0x38c42ee856716ea 0x1b246c58d951006 0x1c40fd82fb10a2 0x8dc27684eb00de)) (q (w 0x12dc0c38e6113e2 0x36567ed8ff50e3e 0x1502718cf9d134d 0x3fd438f807706ba) (w 0x239c3e14f9d9b2a 0x201c2d380132077 0x2dd43618d8b110e 0x405454888510f36)))) (q (q (q (w 0x14dc71b89b3207a 0x61c1ad86dd0dbe 0x36547ce9033096e 0x3c9a820cff50e3e) (w 0x1b5c41c8b6b1582 0x1fcc2aa856716ea 0x3ca4183800b0bc2 0x40f4278861b08c2)) (q (w 0x40cc290833b10a2 0x1c42a046d79fea 0x12dc0c386d7074e 0x1c7c6ca8f9d2066) (w 0x61e8208fdb1fea 0x12de09a815d0231 0x2a1452c86af1621 0x1c7e0778f7c8daf))) (q (q (w 0x3c6cac4b709e5 0x2be27cec0251e53 0x2ecc57c4fdb9fda 0x14dc79d87ba95f3) (w 0x3ffa81ec011001e 0x41060b2836702ca 0x3c25b84f3207a 0x10dc19b8025178a)) (q (w 0x283c4d1503d830e 0x168c37b50479352 0x46437080a70b4a 0x1cc12b8b5109e6) (w 0x40f4287851100ee 0xabc43c5049830e 0x41361b1904b82e6 0x1d40ae8b5109e5))))) (q (q (q (q (w 0x2d440038d94a09f 0x41341b25051a09e 0x1b5e7f686d6a0a7 0x1f6c41686af19a9) (w 0x41567f690470aee 0x415e141828500e1 0x15c40ca818b1625 0xd9413690570d36)) (q (w 0x414482985a70b4a 0x10dc1d683e72092 0x3b9c287849b0a22 0x2c4e81e904f030e) (w 0x2c4c00783891b29 0x167c5d94b13830e 0x1a3c82a50498aaa 0x2481c50518492))) (q (q (w 0x2f24829c00b2073 0x1b740b2905120b3 0xb8a828c5370dbe 0x417606f905b81de) (w 0x1a6c82e80a520b5 0x26944108926a0bb 0x417e4a8893d132e 0x62c11683151fb6)) (q (w 0xf9c2d2905d0ae2 0x1eea82ec395075a 0x417400780110716 0x9241b0868f02e6) (w 0x41763539049049e 0x169c830ca0f0025 0x1c6c58009075a 0x4124828905d0016)))) (q (q (q (w 0x14dc80a8a911fce 0x2c4c0b286dd0dbe 0x144421b84f5072a 0x40f42878ee70936) (w 0x393443c4b13830e 0x412657c8f849fcf 0x55c7d550519fda 0x3eb2831c16120bb)) (q (w 0xcec2d18bb31f66 0x61c1ca850f069e 0x3eb681e8fcb1626 0xd3c7d680632035) (w 0x25427d6cb13072a 0x171e031894b0b8e 0x10dc4288f290759 0x171a80dc1871e53))) (q (q (w 0xe547d6901b0b4a 0x61c81e850f09ea 0x95c7954fad9626 0x406e1b386f11e57) (w 0x2ffc52186d31ff1 0x3e04357882b104a 0x41047d6503d9fda 0xabc2674b139626)) (q (w 0x3f5c0b980071a86 0x249a267c36306c2 0x24f44cb89a9139a 0x15bc7bf49cd92a2) (w 0x93c1248fe10d1e 0x3a2c82e4fad8c7a 0x133c7d6904186ca 0x3b9c62c863d1422)))))))) (q (q (q (q (q (q (q (w 0xec4288849b0a1e 0x10dc6af863d1366 0x2c4c79483e307ce 0xcdc7ce4fad830e) (w 0x2dd472380129f3b 0x10a482ecd8b000e 0x3f5c82e506598b2 0x41342d290650ca6)) (q (w 0x413627a836306c2 0x410282ec0a900d9 0x143c37b86e104ae 0x1a6427380a8a083) (w 0x40dc03780dd20cb 0x5cc1b280f71fc2 0x29943b182eca0cf 0x417a3b1ce91063e))) (q (q (w 0x1d8c834c951062e 0x1a6413785dd03c6 0x5840ae806d0152 0x10a437086a120ce) (w 0x143c28884f50676 0x55c82d47639dce 0x1b6c1b28e8b0d4e 0x41042d2876304ae)) (q (w 0x3b9c2878511209a 0x10dc6af83951f5a 0xe9c24d83e307ce 0x61c5898f291f3a) (w 0x3eb614280a88ec7 0x355c0b0815d00da 0x251280dd01b2083 0x18c7ef8fe5102e)))) (q (q (q (w 0xcec2d385a32036 0x15bc63048178a1e 0xd9a630c1f90012 0x3fc48324fdf84ae) (w 0x3f967f0903700de 0x10a47f28fd31b15 0x412c2d28fdf18b2 0xd447f14fdfa082)) (q (w 0x283c4a64351869e 0x159c8238cd506a2 0xcec1b58fe10aaa 0xd46831850f09ea) (w 0xd447f2c5a51fa9 0xe9c3b188171fbe 0x144424d850f1dce 0x3ca41f383e31f3a))) (q (q (w 0x61c21b8d5f072a 0x2ef400543519626 0x10dc0128bc50022 0x14dc26783648ec7) (w 0x35443c44cf82ca 0xdac45d90570152 0x31842d384cf0a82 0x1554830436b82ca)) (q (w 0x14dc42680071b16 0x143c0b284f50dbe 0x150462d8fd4899f 0xeb41f3836b099e) (w 0x14442728437072a 0x3b9c630850f0936 0x138c81b81650ec6 0xdae589818706a2))))) (q (q (q (q (w 0x26cc267c4610015 0x594271903706d6 0xd460c38b1306a2 0x1b821b5c19700dd) (w 0x28944d2476384ae 0x267c4b18981132e 0x299481086ae902f 0x2c4e2648910944b)) (q (w 0x3652794c06312a5 0x25127cec00f082a 0x11843314fdf965a 0x25127f8c4e30bb6) (w 0x40864a0901b8976 0x410618182f70459 0x198a826c30709e5 0x7ec2ee85e10826))) (q (q (w 0x940c350619fc2 0x3f167e28814a0c7 0x1a7a7dcc2e51f71 0xd6c7dc506593de) (w 0x14dc3298c589f73 0x3e2e7c581aa98b3 0x10dc1d683e71f71 0x14441af81730936)) (q (w 0x3ee60c3906306a2 0x4102825c3592095 0x7ec34d85dd0cf6 0x1a642b7905ca0cf) (w 0x41ae14381aaa0bb 0x413c82e869b20ce 0xda40b0811502ca 0xd443788f2b2096)))) (q (q (q (w 0x3b9c287849b0a22 0xf8c1f38fb920c6 0x412e0c38437075a 0x1a6c2aa856720a9) (w 0x419e14083950b52 0x40f482a85291a71 0xa1c036503d869e 0x38a41b4869b0512)) (q (w 0xe542d4903d0ace 0x143c82590670676 0xd448318fb909ea 0x5948274fb9830e) (w 0x14a45428f74a07b 0x25ea825cca3102a 0x1924231504f8a52 0xd741af800b0a6e))) (q (q (w 0x419e0fd85e0a0c7 0x3ee64d8901f1f71 0x2a7e4cfc909e5 0x266a836c35d0a6e) (w 0x1ff433689a515fe 0x15dc3ed8a85105a 0x26742ac9046a0df 0x13cc0b284cea08f)) (q (w 0x17847f089b3060e 0x26c2267c38b0712 0xa046f35071a03e 0x9241164de786ae) (w 0x169c1d65073849e 0x41de57c8fa4a0eb 0x20dc7f18af91359 0x2ecc7f6833b0dae)))))) (q (q (q (q (q (w 0x41ee5d98da4a0f3 0x3fb483c835b20ed 0xec41d6850f0b4a 0x41d41a884f5072a) (w 0x41de0c384371f72 0x374a83cc30509e5 0x17cc2ab85771ef6 0x362c691801301de)) (q (w 0x31845ba80071cfa 0xd741af8c5902e6 0x2ae40384c618676 0x177c12b904508c2) (w 0x38c45d78fe29573 0x1c7b54e319f4a 0xd641ab869116ea 0x139c18883151c62))) (q (q (w 0x1a642b78ab90826 0x16940fd8c6120c2 0x143c77383e707c6 0xec41d685110936) (w 0x13d419d83951abe 0x10dc7dc907506a2 0x3f2255cd077030e 0x379c7f74c61a0da)) (q (w 0x164087813f09e6 0x41ca718c33b13ca 0x2c3419783691f16 0x1b5c3f08cea9ed7) (w 0x3fac7f68bb315f2 0x38c427a8b0d1ed6 0x169c2d2801118c2 0x61c21b83950766)))) (q (q (q (w 0x40f41c583891f72 0x2be61a88ab9099e 0x41b450884550015 0x4102675c35d20c6) (w 0xda4124869b20d6 0x40f41c4838719d6 0x2ae41c58b0d099e 0x2be477383511f72)) (q (w 0x167c2d54ceb830e 0x41e2718c25704a6 0x2c346ef869b08c2 0x3184718800b2092) (w 0x143c1d38ceb1fda 0x61c27a839515f2 0xe2c1c383890022 0xd4455c84cf207a))) (q (q (w 0x264c317899a830f 0x189430f899086a3 0x2bfc608435186a2 0x1b482944cf8d66) (w 0xa0c142880700de 0x96255cc69b20ae 0x64432586e30d0e 0x1a1e2b881950012)) (q (w 0x2ae257cd0391791 0x382c29c85370d0e 0x2d42343c187202e 0x2ae6275903f00ea) (w 0x24f4167833d1399 0x27364a889a9124e 0x133c608cfb11055 0xe544d8901309ea))))) (q (q (q (q (w 0x405c7058539139a 0x33ae003811898c3 0x38c629b853920b1 0x1a1e343818718c1) (w 0x2cec630c50f0049 0xd0c4a546878d0e 0x3dee1a189509ed7 0x21441d6843709d5)) (q (w 0x18c7d9894e9f17 0x24dc6488bc09f67 0x31ae635894a9f73 0x2bfa7d9cfb3069d) (w 0x26844d68ff9136a 0x3ee41a68c6a9f93 0x25441a6893c98d7 0x168c5d98fb2869b))) (q (q (w 0xaea343c6871f96 0x3ece0038d19155e 0x31aa7f5c1cd0575 0x1a7c1a68815150a) (w 0x2aac5e0434d9ba2 0x24ec2f68b2f1557 0x31ae4a7899d1352 0x37462758ab9066d)) (q (w 0x3fbe34d858d0575 0x344c7fcc15f1f9d 0x37444d890139ec6 0x1a1e3438dd198c2) (w 0xacc01981c71cf9 0x214445b5041856a 0x41262d185671c4e 0x2f405d82e72081)))) (q (q (q (w 0xb9e02a83b10942 0x13c41268e810575 0x410619b88690bbe 0x3f3c27885d91efd) (w 0x41041d584a100b2 0x271434d856f05ce 0x14e431e86e31f96 0xb9e0c386871c16)) (q (w 0x1efc18c875f100d 0xa0c14288090f86 0x1c68c82ba9eff 0xb9e7bf82e69a33) (w 0x202c247c33d091d 0x1f243e187bf100e 0x2f405d88a317d2 0x410602a83b10942))) (q (q (w 0x41046d882e51fcd 0xb9c1f3869b0ade 0x382c29c8fcb2092 0x123a7f3c1870d0e) (w 0x1efc403880b0596 0x128405087c90f86 0x22dc2ee83370326 0x1b8c7f3869904de)) (q (w 0x61c34390490c7a 0x10a403642cb85ce 0x40fc32e809f05cf 0x326c7d9448f89da) (w 0x3dfc705853909c6 0x15446a148b78c7a 0x3dfe0038d231d96 0x3dfa7d9c1871c15))))))) (q (q (q (q (q (q (w 0x3ecc29c84e31936 0x9477388b7139a 0x31640c390490c7a 0x10dc6af83ad07c6) (w 0x2da2165c6870596 0x22de42885ad0c76 0x3ece2758ff909e1 0x1a7a7bfcf7f1b15)) (q (w 0xb545434fe7947e 0xacc7a98032a083 0x22471b4f538576 0x44c1738058a093) (w 0xb9c78b50618216 0x418427681630152 0xb9e6a0840d00e6 0x1782831cfb30941))) (q (q (w 0x812836c56f03f2 0x176c2ef856f1ffe 0xcdc02b84eb040b 0x7fc2ee4fff8762) (w 0x104c2a050778ade 0x3ffc81f84a11f66 0x38da7ffc6870596 0x2a1c15e82cf0572)) (q (w 0x201c434903f0a42 0x3d8400486910f86 0x1904779863f19de 0x1a1c0c38fff0c36) (w 0xc7c17948698596 0x252416c8fe69de7 0x18c4a789151d1e 0x168c16583951ec3)))) (q (q (q (w 0x21a64348d4110a2 0x10dc1d685a31ec1 0xb2e1ca82cb10d2 0x812434c63d1c49) (w 0xcdc02b84eb1a82 0x24aa102cc610762 0x2e443c4e25868e 0x4ec19984291176)) (q (w 0x8141d58d13091e 0x21a473886c90cf2 0x22dc0c382cb18c2 0x14e47e742058d0e) (w 0xb2e55c8f630942 0x3eaa343c6f70dc5 0x13cc7408b9702a6 0x196432b8e3116a2))) (q (q (w 0x41542aa869b0d0e 0xb2c27a85110936 0x16a40c383951362 0x21a610285af07ce) (w 0x343c6358ca10699 0x14847408b971fde 0x15427584f11a82 0xe5401283b1066e)) (q (w 0x116c5a8434d8b52 0x3d8c7fc84a098d7 0x283a55ccab91ec3 0x3f344a5894d0ab2) (w 0xd3455c84f500c6 0x8140c3839510d2 0x1b9c63584ea869b 0x15dc4da844e90d3))))) (q (q (q (q (w 0x35040ff8ecc9f57 0xec419b80570bc2 0x3b362b38c5b004a 0x3a0c2bf82d913d9) (w 0x18c7c889151d1e 0x93458749ed9f9a 0x14e436c879b0bba 0x3d7c2b38c5b1c4e)) (q (w 0x16a41ee89ed1f23 0x8140c383950b5e 0x28ec4c9434d869a 0xa147a249ed9292) (w 0x3d16089806c9477 0x3f9e32a81f50bb9 0x198a7f7ca651299 0x40fc2478fff80e6))) (q (q (w 0x123e27584130942 0x4a82ac4bd1261 0x362c5ba800916ae 0x41e683b806e96af) (w 0x326a5abc00716ad 0x17cc7d5507d8caa 0x26544d18fab8aae 0x221a83fc94f1352)) (q (w 0x386c34850818012 0x1c6c58b750012 0x176c12885e09c37 0x37466e8834ca107) (w 0x40fc1ee8f910a81 0x61c62d8ecd0b5e 0x37441a68c61040a 0x374604e80328b5f)))) (q (q (q (w 0x16be10285af0b51 0x16a24fdc9fb0d3d 0x357c10281871f22 0x350403a8b51081a) (w 0x1bd41a68c610b5e 0xd3463082050d86 0x2c3c5c8885c840b 0x16be19e892e869b)) (q (w 0x2514498833d1101 0x251468e8a649103 0xbbc11d81ee9d9b 0x33b448c41ef85e6) (w 0x208449d423b9202 0x24060a6810685df 0x13b4278853716a1 0x33bc1b5866299db))) (q (q (w 0xbbc4d1436b8bba 0xbbe4a78925132a 0xdaa707c4131c1d 0x104c70841ff83fe) (w 0x384605e84a086d7 0x25d25eecbdd1fbd 0x352c4d54d3f9a7e 0x40fe1a189489fbf)) (q (w 0x42164a885031285 0xca626cc4d12a5 0x21c4a550878146 0x422e043894ca113) (w 0xae281fc62f207d 0x3daa846caaf1cfa 0x25aa7b5c6d3207e 0x3ac15d44c7898e)))))) (q (q (q (q (q (w 0x3d3c34d40eb8566 0x205e51288169e9f 0x2992607c1b9181d 0x35045cb4ea19d42) (w 0xb8415a4b9789e2 0x423e2818996a07f 0x2602848c5031349 0x423c4b54d1d9a3a)) (q (w 0x255c2628966a127 0x1ff43364c2f985e 0x2c44132861d150a 0x42442818927133e) (w 0x42565d98fed211e 0x155c0d38a471085 0x140c84bc927148f 0x17cc5f7508fa11e))) (q (q (w 0x25bc84dc9192133 0x4214847897312d6 0x25e4723897ca11f 0x25ca84eccbb0966) (w 0x423c737d09d1cde 0x8141ca83af0b4e 0x427619e8934a11f 0x251484fc4c111f9)) (q (w 0x428e32a8008a143 0x33aa850d0a11281 0x1b8c29c85370c96 0x382c42880551d9e) (w 0x3b3e2d390750dda 0x291e7d58a471245 0x264c7d5cb5f123d 0xb445674a47948e)))) (q (q (q (w 0x25244a68a6f0652 0x2ac52389151d1e 0x291e76783950942 0x248a567c843123d) (w 0x2b3c72390a59086 0x391e57e882b0ede 0x25347418af714dd 0x13d47238e8f1292)) (q (w 0x423c7678395148e 0x265a523c205030e 0xe545238951212e 0x2bde21b9062948f) (w 0x1a6a723c851075a 0x12fc4874ecf8ba6 0x1b0a84bc981211f 0x8143748d29004a))) (q (q (w 0xeb457b83aea14f 0x429c52385a510a2 0x1d47e74a47840a 0x3ecc7b18b5115ef) (w 0x3e5e7cb897ca14f 0x42a649c8b1d1225 0x8141d785a71fc9 0x7341594fe5948e)) (q (w 0x1c40368e1aa157 0x291c7ea50ad80de 0x3a947d08d72a15f 0x418a6b9cfa71f0a) (w 0x169c83a843710a2 0x3a961028fe5215e 0x3d32723c5a51c8d 0x422484589150c3e))))) (q (q (q (q (w 0x391c7524f8580c6 0x25e2723c2051fca 0x58c7044ea58966 0x14fc2a084291476) (w 0x25241b6892a8a7f 0x16429f8063122a 0x3ecc09d848f08b2 0xeb46898ab90b4a)) (q (w 0x1a843778c150762 0x391c63086c30d92 0x8161ca8205148e 0x123e2ed90830cc5) (w 0x2a1a29fc63d1ed1 0x3f640044a3b85be 0x25b474f892e9c8f 0x24c27d0c96b1232))) (q (q (w 0x25e448d897b1d3e 0x265c3178a3a9f4f 0x31b27ecc9a9124e 0x140c4b64b2b9656) (w 0x42be30e8b529fcb 0x249c4cb89a5133e 0x2a1441687fd1ff6 0x2ecc7f685770fb6)) (q (w 0x42ce1018312a163 0x42d64cd8e5b1241 0x264c624c3291891 0x4246848896ea16f) (w 0x24e285cc3471269 0x1b481750bb9dbe 0x267a817c06f00e2 0x35b27c6c9271f1a)))) (q (q (q (w 0x17cc69350bd84e2 0x42fe0d389269a4f 0x4c3fc89bd1c25 0xcc037807100da) (w 0x2df24dec807006a 0x69c168862f1c76 0x384e143902e96fb 0x4c3fc8d711005)) (q (w 0x391c0e48008a183 0x431614390c38ad6 0xd32863c06f1c61 0x431c2b580090cb2) (w 0x43264348537202a 0xe5481a85212181 0x1174230859ea183 0x43247da90c0a197))) (q (q (w 0x61c7b18115022e 0x69c60c50c1840a 0x43264ce8921126e 0x348a860d0172181) (w 0x1a4471b8d8b1cd2 0xf2a734c5212066 0x316c0c38f9107ba 0xb64693869ea19b)) (q (w 0x201c00987c31012 0x38bc51d4d2793e2 0x201c00988030f86 0x433e144869a9c5f) (w 0x349c717c5211c5e 0x43341028567072a 0xcbc3644d27a182 0x434e102823721a3))))))))) (q (q (q (q (q (q (q (q (w 0x159c1028d271c5e 0x22da693d0c1219a 0x45418948b78b46 0xa1c10180091c5f) (w 0x316c71488b71a4e 0x22de10281872182 0xaf416282b91015 0x24da693c033006a)) (q (w 0x43c02c50c1868e 0x435627584ed085a 0x40d468b86fb218d 0x33cc40150c7840a) (w 0x1f243fc8d27218e 0x148468b86fb100e 0x22dc1028187206a 0x267459589a899e7))) (q (q (w 0x1641d589b0a18f 0x436645b85a8a1af 0x4322434c18710d1 0x9640e38fa51656) (w 0xc2c18a833904d2 0xe54718864b03fa 0x436e676810f050e 0x14dc86d8f410011)) (q (w 0x33cc45b818710d2 0x43641028ced022a 0x43661a886ce90d3 0x20945ff8a4318de) (w 0x7dc86b4c6f9056 0x3ebc4cb50db8616 0x26543178a169f5f 0x15ea50bc99d1352)))) (q (q (q (w 0x2a145d98f9b217e 0x285c86ecbd1102a 0x7dc185832f169e 0xe5427590d507ea) (w 0x33cc1438bb3030e 0x285e45b8869040a 0x2d3e18a90dd218d 0x61c2d690db072a)) (q (w 0x43c45b8cf3050e 0x81450b8d1709e2 0x268459589ac99e7 0x247c3178920a18f) (w 0x2ecc820857b034e 0x436e5e88815150a 0x26744928b7d1329 0x1641d58d0f21b6))) (q (q (w 0x14841ca8315065e 0x22dc43485ad0d92 0x285c68b84f1021e 0x28fa434ccf3040a) (w 0x1f243e18bd1034e 0x32340044a17900e 0x8a450b856f0c26 0x8b251fc9f11406)) (q (w 0xc2c55d906b0cf6 0x61c1ca85a9147e 0x4542758413116e 0x81411b81fb09da) (w 0x37b4819467b90d2 0x28fe29c8289022e 0x42ca5bec1630151 0xc042f04c8d850e))))) (q (q (q (q (w 0x2b7c2ee4cf389e2 0xbf440388031942 0x28ea56fc2890502 0x3bc440388030c36) (w 0x28ee37d8d410bb6 0xa2417e806f1cd5 0x349c3128a869a1f 0x201c3e480131006)) (q (w 0x39ac5be90329cd7 0x7ec10080590276 0xdac2908d0f0626 0x2df667984e9191a) (w 0xc34735c2891175 0x28ee2908a3b09d2 0x28ec778ca3f142d 0x21a41028187072a))) (q (q (w 0x435a51dc8b70cf6 0xc2c18681fb021e 0x8140c38a3b0d32 0x28ee45b85ad10d2) (w 0x1a42619c2871865 0x14fe29f8f6915c6 0x2b8e3928c4f0e31 0x8140c38c331475)) (q (w 0xb9c8194a3b90d2 0x175c02c813b142e 0x2b7c18981fb0402 0x3bc467984e90a42) (w 0xe54679842d1e0a 0x1a642748bf285cf 0x69c60c880a97e7 0xd401987c30576)))) (q (q (q (w 0x1a645f986fb100e 0x3232173c31505ce 0xb9a778c81109d2 0x3bc445b85ad07c6) (w 0x61c10288690cf6 0xa246e442e79476 0x19ec77884e9061a 0x28ee4348187040a)) (q (w 0x3bc451d86fb1b91 0x61c10288690cf6 0x2df451f8dc89477 0x2df6679842d1de2) (w 0x2a1436c86c316ad 0x1a7c2ef88150cc6 0x1bc03883011a4e 0x1bec2788d41100e))) (q (q (w 0xb9c51d8b7d17e6 0x61c1ca867b1de2 0xb9e43488b7040a 0x14fc34c82bb1cd1) (w 0x41d402b8055030e 0xd47c585211a82 0x290c038806f0066 0xe540d38a3d0faa)) (q (w 0x1bec3e185a10f92 0xb9c10285a710a2 0x19ee31e86e28a7f 0x1b2429f88698dda) (w 0x61c1028c3305ce 0x169414490ac916f 0x28ee2748851061a 0x159c5abce730bc1)))))) (q (q (q (q (q (w 0x28ec37d84f1215a 0x61c1028c3305ce 0x40ec7214a3b916e 0x2df6274830d1532) (w 0x1a6415d903b1015 0x20245be84f116ae 0x1f2400980350066 0x30cc51d90cd147e)) (q (w 0x22de45b8187040a 0x203251dd04510a1 0x843e984a117aa 0x1b946da86a11c9a) (w 0x2aec13782811476 0x202408781fb0616 0x1bc036801f00e2 0x27c427584ed046e))) (q (q (w 0x61c61986c9116e 0x14fa010c2e7040a 0x177c31e867910c2 0x21441d784f10602) (w 0x8417382050b4e 0x1694687869a8a7f 0xb9c22c8bf310a2 0x22de0c382051de2)) (q (w 0x33cc5bec5672159 0x81477888b70df6 0x353c2bb48b7830e 0x4c40485570be6) (w 0x22dc8668a3f0f92 0x14fc0108315072a 0x14fe0c382051de2 0x164374842d0d11)))) (q (q (q (w 0x14fc198832f0d86 0xb9c10281871de2 0x2df42ee453f8042 0x41d4209806f1476) (w 0x430c0ff4689885a 0x104c10286890ade 0x1b9a0ffc42d20ea 0xc0411481ff1d9e)) (q (w 0x8dc8698a03022a 0x14fc4f884eb09da 0xb9c10281870042 0x2c347d4880a8043) (w 0x1fe440187c90f86 0x7fe2d086fb0ae2 0x24dc4bd83b91459 0x1b3c31781a712ba))) (q (q (w 0x14fe5d98fb11072 0x14fc41c8c371241 0x292a29fc8271f62 0x69c3ee82710582) (w 0x14fc48f8faf126a 0x2c347d284a10156 0x7fc143830b032a 0xe542d385a1075e)) (q (w 0x341229fcd170a42 0x169454287f30ffa 0x200c2f490ad1786 0xe543fc88090026) (w 0x3e52344cd170df6 0x42447cd87d51486 0xeac5988c6f0d5e 0x167c7f68d731766))))) (q (q (q (q (w 0x164004845d08c2 0xc2c0fb81fd032a 0x14fc3448287187e 0x43c6a08521072a) (w 0x2b8229fcd1709e2 0x1b8c2f683b90c36 0x168437687f30f92 0x39645e148b78b4e)) (q (w 0x203c45b80130bd2 0x22516c7f91012 0x14dc51682871c8a 0x345c37d8d410a7e) (w 0xa1c77a453f872a 0x1b2429f903521aa 0x841738205030e 0x14840ff86888a7f))) (q (q (w 0x26d45e141ff9a2e 0x22dc0098ffb0bd2 0x1fe440481ff101e 0x7fe68b86fb072a) (w 0x41d20e7cb0d039d 0x345c278810f18c6 0x8410282e70a7e 0x29647fd8b108d13)) (q (w 0x1b3c41c883717fe 0x1a245d990c706a2 0x7fc7c38521072a 0x13c417f8187062a) (w 0xb9c29f80211a2e 0x1bb46034689840a 0x3e946d28ffa916f 0xe542508d8901d6)))) (q (q (q (w 0x28b65d98fed062a 0x22dc5168c630761 0x14dc004869b0322 0x61c0ff8f870d12) (w 0x350437d831505ce 0x345c27882ff021e 0x7fe102853f0042 0x266c1a88b811581)) (q (w 0x26444d0895d12f6 0x2f042f38f968d13 0x20e45ff8b6b1666 0x2f5a516c3510d9e) (w 0x25944c189a70772 0x12ec4ad4a2d945a 0xeac3448a2d12f2 0x3cc7be4689872a))) (q (q (w 0xebc06183e7145b 0xcbc02c80df0d12 0x22ec7c381910566 0x1a84377869b0aaa) (w 0xbfc0ff86c30dd2 0x1bec2788d41021e 0x8140c385211a2e 0x7fe29f802105ce)) (q (w 0x3ac7d2907b1ff5 0x12840e78d890322 0x41d403b83371fda 0xc047c3832f0452) (w 0x4354501842d16a2 0x27c427584ed206a 0x8429f831503fe 0xb9c1028187072a))))))) (q (q (q (q (q (q (w 0x3ae259896e8043 0x35041b590830015 0x7fe5658936839f 0xb9e22984610d1d) (w 0x167a1b5c1ad2195 0x2cac7fe43af848e 0x18bc19489968a7f 0x28ee1a3893a8d13)) (q (w 0x1b4c0ff8b4d2175 0x2c4683880209497 0x3c0a598c2470459 0x24625bec6c90752) (w 0x9442cf4bc3834e 0x3dac3674bd5849a 0x26b418c90c697af 0x15644cf4c6f92a6))) (q (q (w 0x1b3c31781fe9a0b 0x12d425c88fe9a4f 0x18bc39e8ac28973 0x258c4cb89811ef6) (w 0x1a2429f473d933e 0x3ec441c86cf03fe 0x168429081ff9f4a 0x1a263c589ac8a7f)) (q (w 0x1e2e29b88b70015 0x16841ca853f0d11 0x2c346a0878b039e 0x841c4838b1622) (w 0x14fc37786c28a7f 0x1546b3453f9622 0x20e45eb46898766 0x1cf6637873d1f62)))) (q (q (q (w 0xe2c0e7853f1571 0x2a3c5c0210712 0x14dc29c86e30c96 0x3c3c586889587) (w 0xe2429f8b110b4e 0x12e44b6453f8042 0x349449044b992f6 0x92c1d746899782)) (q (w 0x1a6c17f906b045a 0x42ea125c1f30b56 0x2ffc34443af873a 0x2f5e7f688390f17) (w 0x2f5c5258afb1359 0x35ca57dc521161a 0x1e2c4154bd79bbe 0x31be281892e8f17))) (q (q (w 0xe541d38b0d17ad 0x2f5e1c583870022 0x73c1c5839515f5 0x841c4853f0716) (w 0xea4125805895f7 0x353e1c58387074e 0x8447b280c30e3d 0x16485881f3062a)) (q (w 0x30bc1f383a50b4a 0x2c6a7800f072a 0x2c446d88afb0a6e 0x350429f838b039e) (w 0x841c484f1021e 0x1c7e2308660874b 0x422484588011281 0x3fb47948063204a))))) (q (q (q (q (w 0x30bc2d28fd29003 0x2ae457dc395200a 0xe241c581cf1622 0x353e1d2853f0042) (w 0x31c402a82cb0765 0x2fbc48c42cb99da 0x39bc8429095159e 0x3fb42bb87dd0eea)) (q (w 0xb2c1d385a51766 0x3c1ca83a51a9e 0xe241c581cf1622 0x3732165c53f0042) (w 0x13c46a0869b05fe 0xb2c27543a58d92 0x3c1c4838b074a 0x38c445d40218042))) (q (q (w 0x7dc18942cb80de 0xa2416543a5850e 0x139477383a51b3e 0x61c10284370762) (w 0xb2e4d8901f0042 0x428229fc24d1661 0x303c4964b1180c6 0x2cc64a0891712b6)) (q (w 0x31c63bd88810976 0x58c0ac80ef1621 0x275470781fb0a82 0x126c0208e5d20ea) (w 0x10dc2d383b31dce 0x3f22588c0210596 0x148427a8b0d03fe 0x14841ca8b110e7a)))) (q (q (q (w 0xecc2878e5d0b42 0x8416584370b4e 0x1cf43768ac28e7b 0x8421b818720ea) (w 0x39ac6cf473d8596 0x13940c38205074a 0x3a847414ac38042 0x20dc52c8d650d5e)) (q (w 0x7ec588c82717ba 0x13d44d989d50c36 0x2b0c1d3873d0a42 0x2002676c0211dce) (w 0xe9c676871f17ae 0x8439e8ee71586 0x1e7457d4bd7a002 0x16940298ff1040e))) (q (q (w 0x2f141d9851f0022 0x61c8008bd70762 0x1cf41658021086e 0x22ac3508a2c95f7) (w 0x367c14086c50186 0x3e147944a2d865e 0x16947f88a2d17af 0x3c1c583b307ce)) (q (w 0x14542878ac32002 0x10dc0c38afb13ca 0x1cf4165802109ca 0x202447387c8945b) (w 0xe9c40587c30026 0xa041d282890b56 0x369440b4ac39b3e 0x3fb45d986d70fc2)))))) (q (q (q (q (q (w 0x291c1d3800b20fa 0x138c27a83951586 0x14e429b818709ca 0x1cf451680211dce) (w 0x20b435c8d64902f 0xc3c18a86890fb6 0x1abc6b246899fda 0x233a561c7db105a)) (q (w 0x24844cd894b0e22 0x28945e08fb91062 0x9343448d651586 0x2c32c859f1a7a) (w 0x3e441d68e5d1fda 0x13d41ca88170b4a 0x1cf401084e5086e 0x405429c81870596))) (q (q (w 0x39ba344ca2d0a6e 0xe5434483b30b4a 0x1cf4010843709ea 0x3d344b646898596) (w 0x332c7be473d9232 0x441c587bb102f 0x1b141978a47001e 0x1a244f2850f0dd2)) (q (w 0xb2e1658021145a 0x242c0d382d7145d 0x1a2649189a5129a 0xeca516c5a70765) (w 0x14a44014ac38b4a 0xc3c1448adf101e 0x178427383a51b3e 0x45c50b4adf9dce)))) (q (q (q (w 0x2b7c34c856f1b3e 0x407257dcee703f6 0x13cc1d28d9f0512 0x7dc5a7830a99db) (w 0x33b408b8a17050e 0x61c1ca820515f6 0x842878ee70596 0x2bee18c8952942f)) (q (w 0xc3a50bd01f142d 0x104c1d28d9f1a1e 0x2d3e83381fb09ce 0x15bc6cf81172159) (w 0x143c7738b4f0d32 0x343e2878f24969f 0x285c0c382cb1c15 0xb2c0c38a171a1e))) (q (q (w 0x29c45ee4a178042 0x343e7e68f2915fa 0x1e045ee82f312a5 0x353e35988251486) (w 0x343a57dcbdd15f5 0x13d44d990670c36 0x397483a850f1dce 0x169c4288021086e)) (q (w 0x14a40ff4bdd942e 0x5cc0778edd1f4e 0x10458681151eca 0xe542798bdd0b8e) (w 0x143c24d851109ea 0x10dc2d38e5d10a2 0x7fe50b82cb0042 0x3b9c5a781fb13a9))))) (q (q (q (q (w 0x71c11282588b8f 0x7dc70d8fa30616 0x42b423190d9050e 0x45c2738115106e) (w 0x3f2436b83e3074e 0x196c5d98d7319da 0x13d40c383950b8e 0x357c0ff850f1dce)) (q (w 0x171e1658021086e 0x46403a848f20a1 0xe241c583a709e6 0xe542e38205001e) (w 0x7fc287851109ea 0x41ba0ffc2cb0042 0x23da2e3cfed1766 0x1ff44158f730ede))) (q (q (w 0x3fb45d986d70d5e 0x258c74c89968daf 0x8b40cc86d71302 0xc247f685c704b6) (w 0x2d5c34d8b0d05fe 0xe544288e5d09e6 0x4c81d87c88b8f 0xa041448e431f4a)) (q (w 0x202a36bc3a51b3e 0x362c5ba889b11ce 0x2d5c836908d1a46 0x45408b8e4118b2) (w 0xc240378f88969f 0x2f76835828705fe 0xad47d28c110d71 0x15c40fb830b062a)))) (q (q (q (w 0x40347f68bdd0d36 0x4540b980f7169e 0xe9c36b811709ce 0xe542e383e707c6) (w 0x3b9c24d851109ea 0x1b943508e0b0a1e 0x7fc0c386e70c36 0xb2c01084371abe)) (q (w 0x2f3c3f043e3942e 0xe9c2d545c79856 0x7fc70583e3148e 0x24ba0ffc2cb030e) (w 0x3efa1f1c9190372 0x25e44bd89310372 0xd0c62646d79236 0x14fe29f81d0942f))) (q (q (w 0x7fc523c2cb1bc9 0x2f3e0ff89b0969f 0x3d9435080f51ef9 0x45458686c502e6) (w 0x27941f38bc5065e 0x2d3c19b84f30a2a 0x8421b83b3179e 0x2f5a1d9c2cb03fe)) (q (w 0xecc08c8075091e 0x13cc28a800f178a 0x10dc1d88a2d066e 0x2f3c16581ff0042) (w 0x2d3c5e789dd169e 0x2b7a0ffc2cb030e 0x37ac568433783f6 0xece80b81fe8763)))))))) (q (q (q (q (q (q (w 0x412c40a8bc71f01 0x3f247f690471946 0x26f2247cb0d20ce 0x1a641c585670ad6) (w 0x13cc08b83b3091e 0x8477384f5072a 0xece52381ff0596 0x367c6768699066d)) (q (w 0x3b9c1d9838909ce 0x841658187148e 0x81480f8de4866f 0x845f182cb066e) (w 0x2c08a84f2840b 0x1b9470586f6866f 0x2f8c0c382cb040a 0x156483742058042))) (q (q (w 0x1e2c357899f0767 0x377c116861b04b6 0x41ac17f83091fda 0xe545ab8b0d0496) (w 0x3b9c6af85a109ea 0x13cc1d680110a1e 0x397434d88510596 0x8421b8ac30b4a)) (q (w 0x2002125c1ff040a 0x2bea17fc5a10b4a 0x33f468f8d4f176a 0x275430d81e31622) (w 0x168427a82ff1366 0x1a6c13780f90a1e 0x13cc12583ad1cba 0x10dc56188510596)))) (q (q (q (w 0x7fc10285a50042 0xc542ac8c9285ff 0x3ee42bf8199045a 0x20ac4128bff0f02) (w 0x123e7f68a251fb6 0x249c4d282650765 0x9b47f6848f133e 0x1a8430d85910572)) (q (w 0x3d7c37286e70412 0x3a0408c807305fe 0x1a6c07c826f0496 0x13d40c3839509e6) (w 0x144472e88510b42 0xb2c561850f1dce 0x16941d68011001e 0x8421b81ff040a))) (q (q (w 0x2654599899c8043 0x8161678f70830f 0x202c3e488070f86 0xb2e61f853e8497) (w 0x22b44378215133d 0x8544cb42cf91ca 0x386447088a910d6 0x204c53d8a43059e)) (q (w 0x3a12167c2d517a2 0x103c00542ff80ae 0x123e20780708767 0x176a2bfcd9f1dcd) (w 0x372a3e4c4130c7e 0xa0472148018c82 0x26f60038d429017 0x12721e1c3c300e1))))) (q (q (q (q (w 0x10bc28f49dd9dce 0xc342798ee7027e 0x28b608b89f11b3e 0x13ac087840900b1) (w 0xa245e94a4789da 0x2bee08a800895bf 0x2c46143831304b2 0x299c7cf8e19209d)) (q (w 0xd5c0044a679486 0xcbc4f24b4f86b2 0xc1420784f296af 0x2f1629b8eba976b) (w 0x2dd46a182051a45 0x123c4e142059c6e 0xd741af8204891f 0x40cc4f842058676))) (q (q (w 0x2f1e08783389387 0x8125e7c4190df5 0xd7c1ad835d000e 0x2f4e77384ec840b) (w 0x42e251dca3b1355 0x1b4c36790bb0c4a 0x2f8e162893c97bb 0x304618f827305d9)) (q (w 0x11343ff8b6b1665 0x15842c14445888a 0x324e06a803298b3 0x20ea614c3191851) (w 0x33a43354ced8fde 0x3aa42754ce99336 0xa62687caff09ea 0x3e6c19481a7092e)))) (q (q (q (w 0x2ecc490896d15fa 0x2a1452c8a891612 0x125e16a8bd1102a 0x343e3f58a591a1d) (w 0x2f4440a8a591611 0x350e77c82989613 0xca40d384f5072a 0x2c244908afd1f36)) (q (w 0x2a1416a8bb3092e 0x2f4440a8a8914b2 0x36642008a0c892f 0x17bc3ad87a906f6) (w 0x11343adcb9d0af6 0xba41a48b410fae 0x400c5918b33217e 0x267c7bd89271fb2))) (q (q (w 0x27dc24b88f1132e 0x205440d8a850fd6 0x2ecc26882cf17a2 0x125e0d38ba6859f) (w 0x2e9c58b828f0d81 0x2a1452c8b411f36 0x1e7c01e46c18bda 0x353e25e897a941b)) (q (w 0x18c3eb81a70eb5 0x2d0411f844d1602 0x2d469a81c08eb7 0xd1c58c87190e9a) (w 0x231448c872500ca 0x11340168b410eb6 0x1344552823f02a2 0x2a2454282d51766)))))) (q (q (q (q (q (w 0x2ccc53188150fd6 0x290c70c862f2082 0x206c4fb8b231026 0x8424e423f97a2) (w 0x307c58cc67f0eb7 0x4104290823f0a1e 0xa6211fc62f059e 0x1aa05ac0b5064e)) (q (w 0x143c25286c90156 0x205454484c700d7 0xb642f2869f0042 0x8fc48f87d7034e) (w 0x37fa11fc2cf1766 0x5445ce8c8508fa 0x205454386d1089a 0x160c2c288131486))) (q (q (w 0x1a7c40d89f710fe 0x27dc531856505b2 0x2a142bd839b1036 0x69c16c869f102a) (w 0x524193837082a3 0x1fc43fa87250e42 0x6720a4c21b0c02 0x18040248eef04ee)) (q (w 0x67616c87250fe2 0x18dc0ce834b0291 0x204c5218a8902a2 0x298c2b2881f0e22) (w 0x1f5c212881b13ee 0x2054542857b0736 0x25b40d382d90d3e 0x8440a8a8900d6)))) (q (q (q (w 0x69c16c85e50d3e 0x21bc4c889210fae 0x1ab411f88e5115a 0x5265d98665059e) (w 0x4bc22487a71bad 0x2c5c50c8423042e 0x2ffc5d58ba718da 0x20dc3f58a591072)) (q (w 0x17f42bb41518d9e 0x5b42a9419d8742 0x85e38d846d0a0e 0x7fe1ca8b7b03fd) (w 0x142210dc505170d 0x103421e423f865a 0xcb64f28236859f 0x161a1d0c2d91601))) (q (q (w 0x39da211c02f005a 0x296454285fd1bb6 0x131e0fd805888fb 0x6de0db86391855) (w 0x1426295852d15c5 0x131a295c56d1069 0x131e186830b021e 0x3db2296c7b108d9)) (q (w 0x10f23d3c4c718a6 0x110c2c147f188e2 0xc9c21287f68887 0x2a241488bcb147a) (w 0xb7c66b8815150a 0x348a3fac5570fae 0x11f428447f7800e 0x2a9452c8d1f0f46))))) (q (q (q (q (w 0x155c2118815150a 0xe8440d89f7036e 0x329466b881b14c6 0xeac286843c8a13) (w 0x1816302840d08e2 0x2aea284c5091f3d 0x3b9c35981fb062a 0x1e8c10b483589ea)) (q (w 0x2da10bca8508fa 0x12413087891046 0x9dc2638601062a 0x28f43fa8281084a) (w 0x254485f893d0fae 0x1cd43de87b1042e 0x2b2c1a589b90e4a 0x2a2454285570b62))) (q (q (w 0xe8421186d30676 0x290c3898711154a 0x18e45428a6313ee 0x204c40e881f0c6e) (w 0xb5482088151036 0x122c1e8806317a2 0xcac57140498aae 0x85452c847d0696)) (q (w 0x205453d86370c72 0x249c5e882d52082 0x124427888d118a 0x85e00b81e08093) (w 0x26c430285090091 0x98633285ad0292 0xcec41a83291a85 0x29645448a430da6)))) (q (q (w 0x2a1c40a88130c36 0x25240d382d90d3e 0x98448f899700c6 0x14240a489b10042) (w 0xe863eb891484c3 0x265a024c0490b59 0x1794024891f1cca 0x1814332850904c2)) (q (w 0x1262d681491362 0x12428786030eb5 0x8da024c1491362 0x26d419541499dce) (w 0x45c40342618f46 0x47d9022 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,15089733908562725355524),(3,113261375897747),(4,113261375938718),(5,113262785314974),(9,1080970574069645424),(10,106663500726277),(11,145140366901257),(15,106663500726409),(16,129758010237125),(17,1409189),(18,121510263562434),(19,106663500726279),(24,106663500726289),(25,106663500767378),(26,106663836401810),(27,109414427410578),(30,11953868503918762827842),(31,1245321),(32,1638537),(36,628948502250169395357303169145),(37,15089778950057228369924),(38,130306960498860),(39,589330490434425815846331203746),(40,1914091971287842857),(44,13691617436),(49,2080827),(50,14942214005766452543494),(51,563009330807717908),(52,13245014476742516326422),(53,762647537465734482853605343268),(54,106663500832914),(55,106664373272722),(56,113812473921682),(60,197370860912727),(61,4685968447310246895657),(66,4686036005154961473596),(67,1040443),(68,572017632728244265),(69,210015244501023),(77,129660319644891343849947155),(83,128658296758419),(88,1042383294703539926719921176580),(90,1387155418232684573),(91,10182981046451145187346),(95,131955422773452),(96,116558434312338),(97,116558702747794),(100,117269973957713831009583108),(104,11806479191216354689049),(105,28317832031714857941190544562782150670487830790150),(108,86871620378770),(109,100065759912082),(110,100066162573463),(111,100066162565266),(113,1724912746170343449),(114,1044962122310475815),(117,131955623329879),(146,3858156880637391879129872562009310750438457350),(147,1441185969377509405),(164,8670969634171584471212),(167,9335011874682304741522),(168,38217881054354254337539384932663689220),(170,828748103612006536),(185,10805821596),(186,10805821592),(187,10805805208),(189,195720317820963),(194,1342132618984276011),(195,108208011494538636239503430),(206,1603350193397997645),(209,1896048432230318100),(210,208915598770268),(213,1351842),(214,100067236438178),(219,1612358492499599401),(224,10846928735012546469922),(225,10847144907794660253730),(226,14462706750640181534754),(231,71335294344912241560207555),(232,126455515504802),(233,131404995747998),(234,96718677534442727338729509),(235,8053252101),(238,162730472685576),(247,6369414459848786694579663816376346),(255,13135131245652913725538),(258,9408956496757122392251),(263,1342130966160039973),(264,1148521271623344298),(265,11807303349947962114093),(266,1039908021006457467783245512708),(267,732940295017623062850151153688),(269,25502392397),(270,128452353101016640017219620),(275,9445818464106941382830),(282,792373507637275007030577659936),(283,8670969634721742938284),(285,11806871053865583280188),(286,109958746742824),(287,208915598581789),(293,74961887192179309366362174),(304,68726389317673),(307,11216124826914795126824),(309,11879694508),(310,16107577518),(335,2531625),(336,3456755715068729765043245875887660757487321092),(339,210015244632155),(343,7047480482860056608904),(357,584377218787936858485455904932),(359,71335294317890093301997764),(371,9445818463006825767088),(375,74962256289192570507952188),(383,138553297895597),(397,25568960553),(398,131954818023449),(400,114859537981652103437107245),(401,208915598368797),(405,25502392365),(406,9335110969269954240684),(410,16912982202),(411,67103463590368790980288686),(418,170430141227039),(422,589329282504779927391449628818),(423,17047683198),(424,1080992568865448047),(425,93696436745360302324047897),(426,2555776747748960717202868393869318),(437,69823805015482680128946338),(438,56629412683817),(459,1387141674337247251),(462,69827377897575),(463,76776087785534669865943166),(464,837736058392952890),(465,114912791191752),(466,855786745148760218),(470,112163609419970),(471,76775644802409292737863743),(472,572025877991710761),(473,986399931912011934),(475,25636626463),(479,12027664488512367419458),(480,1148549312122773662),(481,68312389414486470093455506),(485,113263121064130),(486,126457260597442),(487,126457663250626),(489,25703719020),(491,27985068067),(497,954863183473573927),(507,175925820325919),(529,196819494387719),(532,1071986469458256035),(545,13208364209366475874383),(546,38387564223372725196677199),(547,210015244394575),(551,208915598770235),(566,12396716465226540220488),(569,114912791199944),(570,131955422757064),(571,1085495069048692899),(574,5030621960436629450726209410523256),(575,1878054926387961875),(583,9408830389920308936850),(585,1085496718383702214),(586,828749203123650696),(587,195721459228713),(597,28253503523),(599,8458651263486426340319734364782633),(603,995400533492850834),(604,1053958874460258410),(609,130305551278274),(613,1638521),(615,1711496513744511068),(640,46733405413401),(661,1058466322244468931),(662,14315177848892333588552),(666,1720444884026581023),(669,17047478490),(671,71335109706308876611387554),(673,209465488687166),(674,486442641329258546),(676,1441204111722119224),(680,68727597391913),(690,886454532439454422123831173156),(703,66801232166983733471494298),(709,1715905546915610656),(727,954863182198333499),(731,68725651234857),(734,1459212463790161989),(739,563010433473806374),(765,1657393389933281325),(770,8892389109851255054537),(776,138554573168874),(777,71939757254703061325463715),(779,138554371817629),(813,1144046262788374758),(814,112161730027669),(829,1153061708514549950),(835,9408974521053518610622),(836,9298239979324965781596),(840,1144027566728003710),(843,237501088940082),(864,8458344230178978920553302540288004),(870,777493448171761139395330531378),(875,13208922725544895561814),(892,14351864145614343290884),(893,990912328102273171),(894,14499438098204019703812),(895,1769969080590188548),(896,14647012050793696116740),(897,14794586003383372529668),(898,14942159955973048942596),(899,14794631044877875544068),(900,15089787958356128956422),(901,1148557009912447198),(902,1711436585461702748),(903,19932323896),(904,3547457),(905,3514721),(907,3252489),(908,14315015698961427202052),(909,14499483139698522718212),(910,14610163604140780027908),(911,9372026984762365960366),(912,14942204997467551956996),(913,233103042428978),(914,14351918195407746891782),(915,11437553315291949621270),(916,14610172612439680614406),(917,231453774987314),(918,235302065684530),(919,28186746993),(920,3514715),(921,1638440),(922,3219733),(923,1657386792661917765),(925,1715923141249335328),(926,1053958868621443156),(927,3186971),(928,3219739),(932,3252519),(933,3285287),(937,9408681751339450286230),(938,9408924972110828871846),(939,3547433),(940,3186987),(941,1062977619929817301),(943,66524480495657),(945,1153061707239121071),(947,1445688469493268500),(950,71939646596776409353797790),(951,3449141),(954,3547445),(955,107212853936277),(957,3449143),(959,3547447),(960,3383611),(961,3416379),(963,3383643),(965,209472669450308),(970,1724912746170351648),(971,3416411),(973,1148547113099509926),(974,995399983804268701),(977,1603350193733214249),(979,76473229046740420121813170),(980,3219787),(981,12212041833064035303428),(983,229254751731762),(987,3449173),(988,3383639),(989,1017915782582255762),(991,873800593164091450),(993,106663500726312),(996,8892393622247847977167),(997,4685968442364458041376),(999,34156139324222143325405216),(1000,233653603721286),(1001,873787398353469464),(1003,66527702040617),(1004,231454446247977),(1005,3481957),(1007,3023207),(1009,1896075923175522342),(1010,195720653922345),(1012,3383659),(1013,3416427),(1015,3481963),(1016,72846488485888830205403332),(1017,900826588974825544),(1019,113261375897640),(1020,1053948976305422442),(1024,8892393622247847714991),(1025,1144020968852832382),(1026,227055728476210),(1027,1116999371088609400),(1028,1135013769598091388),(1029,106665178718262),(1030,954869784503271508),(1031,106663500726358),(1032,1062978718233223331),(1035,140754200199351),(1036,1400653572999675952),(1040,4169428064409286533161),(1041,1441184869328953369),(1043,17047289982),(1044,1071985919098699949),(1049,4685954936513512489010),(1056,11806425146921314607145),(1057,20670013481),(1058,1396163717401862169),(1059,136904701452472),(1060,8670974137771211972808),(1061,1603418372179566597),(1062,71939757254721205549359317),(1064,13624737989),(1066,1387177408666730537),(1068,76171182144862937689981130),(1070,8781690634857503539346),(1072,1153060607526346949),(1074,508966135682007081),(1076,1148554810352296126),(1078,136355146301539),(1080,4612172440176251256852),(1082,563012079788163113),(1084,2031768),(1086,76171182144862936817508547),(1087,1612349146650714147),(1088,11438017255881013116984),(1089,1338772745269375909803418336673796),(1090,8043654203535315148893),(1091,106663500726393),(1093,7859249834636969795720),(1095,8781713157805590323373),(1097,14295793821),(1099,1135026967160651972),(1101,1080993118420090992),(1103,119855156797526),(1105,12215058489),(1107,1071984270166769859),(1109,122607761547410),(1111,7859249836836194402440),(1113,15772180658),(1115,1148554810351902895),(1117,1144036913919049874),(1119,13209012797537443102790),(1121,100067572039847),(1123,170432825581606),(1125,210015244574799),(1127,11806479219253901189161),(1129,4612172439626495442964),(1131,1396146674501730326),(1133,120960574890179),(1135,981897980142665818),(1137,89620667891861),(1139,563012082740944937),(1141,1148520721666203814),(1143,10920801280799883427865),(1145,169328817659940),(1147,169333179736100),(1152,10404369016175146000402),(1239,1736744),(1240,2031828),(1241,1071986469458452675),(1243,563016481458847800),(1244,14462598659850004201478),(1245,1582191371073917402547305542893572),(1246,1117005968963780728),(1247,25502392428),(1248,25502392433),(1249,8117553783566612283539),(1250,1148547112361484495),(1251,139104127639708),(1252,34156213174254881469030473),(1253,3383607),(1254,9298276032313522831484),(1255,131954818023511),(1256,1541626551262151142884897198227460),(1257,209464213692457),(1258,1062978719374139562),(1259,14124589081765993300745836561944330244),(1260,1612350796187099174),(1261,1582216129875072045039775274549252),(1262,120410819035308),(1263,3121521),(1264,1387141674538827812),(1265,1139541013624758459),(1266,139103053766828),(1267,15772475570),(1268,1396148323836420118),(1269,93695551328666912121307177),(1270,14020606486386148614246),(1271,207265190395972),(1272,999920078253678739),(1273,66499000599488435621978266),(1274,8154316667325106069658),(1275,3481959),(1276,2941239),(1277,544968544019169300),(1278,1148531167496462499),(1279,1148557009375445199),(1280,195726290993188),(1281,8191345281054270775475),(1282,140754468577483),(1283,13245014472893621649444),(1284,1067474072664383642),(1285,130305752391836),(1286,15052921508301967499330),(1287,563012082405703748),(1288,1148554810352320734),(1289,1342104578082299938),(1290,3121515),(1291,1144016572147818555),(1292,1630371791967707210),(1293,9408974521053518610654),(1294,1630365194897940522),(1295,1071985917487964323),(1296,1040435979809480854),(1297,2711877),(1298,14020606488585171869788),(1299,76170997623371307947630762),(1300,195720318345252),(1301,3383655),(1302,76170517976483149596999827),(1303,563000534916071460),(1304,17614096474918247351157474233877225490),(1305,116554340130821),(1306,120960574791837),(1307,169328549183493),(1308,1441214007326613529),(1309,1144050657008746559),(1310,195719982514212),(1311,77077691974570931257827475),(1312,208915598630972),(1313,3383679),(1314,2924853),(1315,8191345281054673428652),(1316,544966344593145876),(1317,115461787800179096280883294),(1318,1058467972921188506),(1319,1044962122310926447),(1320,210015244476475),(1321,33249260510079333622497321),(1322,2548021),(1323,227057674674238),(1324,3416445),(1325,3121529),(1326,1153061708514517182),(1327,227057674862686),(1328,463915845555732521),(1329,3481897),(1330,208915598639163),(1331,1860115304400543806),(1332,1860056472676450383),(1333,1058466873409560730),(1334,169883070087230),(1335,1603350194404778020),(1336,3137917),(1337,210015244378174),(1338,1612349146651091017),(1339,544992184458739750),(1340,8781713157805590405283),(1341,3449209),(1342,2629943),(1343,120960574922953),(1344,1391674411291320345),(1345,139104396091548),(1346,3416421),(1348,3416373),(1349,2629941),(1350,1612398075388420194),(1351,139104932995303),(1352,113262516822174),(1353,1153061707843354831),(1354,2924841),(1355,210015244443710),(1356,1148521271623344282),(1357,1612358493171146790),(1358,196819494158374),(1359,196819964190790),(1360,1612358493171146822),(1361,3121461),(1363,1720444884227842110),(1364,4612100382582213328932),(1365,210563725353028),(1366,3449129),(1367,113261375971486),(1368,8080529691030267969683),(1369,16712007737),(1370,208915598811228),(1371,1139543212782231701),(1372,8634067138824910708922),(1373,71939794188723605458084010),(1374,1414199006632304666),(1375,598023),(1376,13208364209366475923529),(1377,9187528014428355788997),(1378,1387177408465354772),(1379,230905831325788),(1380,77682376290325531360313508),(1381,210015244501047),(1382,25502392411),(1383,169340226551867),(1384,210015244443703),(1385,1148554810352296158),(1386,139104059367485),(1387,3407993),(1388,119860995530845),(1389,210015244476471),(1390,128651249950725),(1391,986391685037899923),(1392,495455339551440964),(1394,7859114700806605160595),(1395,563012082405703716),(1396,9445872496305608679618),(1397,8781695141208057569443),(1398,231454110531634),(1399,1117025214779031651),(1400,1153060609002741948),(1401,59380205051945),(1402,470968576149796767899684002923542193684484),(1403,113811936993429),(1404,631424381664594305662957502622),(1405,8080601748624037404827),(1406,25502392412),(1407,208915598762076),(1408,162731479343121),(1409,175925820317728),(1410,990909029164490907),(1411,1441182670775517215),(1412,8389599339),(1413,1396149973103861782),(1414,15168135351),(1415,8781690634858308944030),(1416,4827755765672994872631162500858019),(1417,139648178307157),(1418,38387453335714659312222246),(1419,208915598762044),(1420,9482711949504776200405),(1421,13208332681418425950249),(1422,1441214007326761001),(1423,93694961019345754533543961),(1424,117571246064808974679588868),(1426,1657386792527667248),(1427,1657386792662171721),(1428,57430913249740348168913048),(1429,1035896640953155644),(1430,210015244632151),(1431,1720444882952609847),(1432,11438017263577863733320),(1434,76171034336690728240234658),(1435,486442641329111076),(1436,1053968769662468258),(1437,1148557009375559900),(1438,1148557009375559868),(1439,70730351788226115544826010),(1441,8781690634857772146851),(1442,141304291786877),(1443,1148557009375518942),(1444,140754602934383),(1445,1139532766214004938),(1446,1720444884228071518),(1447,927846539149631651),(1448,128656686538949),(1449,1657386792662171689),(1450,10403119255),(1451,1139532216457994427),(1452,2031623),(1453,1387141674337378324),(1454,114854963468408778415644764),(1455,68727060521001),(1456,128658297348243),(1457,172627486793754),(1458,1612349146650828835),(1459,3984960623671989649449),(1460,1071986469458731210),(1461,3449191),(1462,3137895),(1463,3137847),(1464,4685896363877215911974),(1465,13208364209366475661353),(1466,1035941175671111782),(1467,11363577186163091603481),(1468,7748737161489540230007468514304082),(1470,626468994619286449688080244892),(1471,572015983461122086),(1472,1616862092798517335),(1473,127008827916394),(1474,102266125508775),(1476,72241988714110318246510746),(1477,195720318345257),(1478,131957099831405),(1479,14295400517),(1480,1071983718196175011),(1481,7464719093149618163168518513033264),(1482,140754602025023),(1483,8117553791813754970268),(1484,14294753301),(1485,12765845008632473411666),(1487,1612350796187099206),(1488,1720444884026613847),(1489,1387141674337452073),(1490,855785096552505507),(1491,195721459228708),(1492,563016481123303480),(1494,4686036005156035477596),(1495,210564866080828),(1496,25703719004),(1497,15705358435),(1498,67103463594868542048526515),(1499,855786745484230699),(1500,3137905),(1501,991249),(1502,8670987650768714547362),(1503,4612100382582213328937),(1504,195720318378052),(1505,14227767333),(1506,1153061708514418895),(1507,9298145405384407744667),(1508,9408956492909703970936),(1509,169328146489385),(1510,1387163115082678308),(1511,579422437386238531228627591315),(1512,3080313),(1513,999919528095088794),(1514,1040455772025512107),(1515,139654084772026),(1516,70730351788226115544768659),(1517,1657386792527724585),(1518,115461787800176897257627742),(1519,563010433741979690),(1520,71335294326897291684176051),(1521,1135007169977983033),(1522,1148550411903025342),(1523,1603398575265251426),(1524,12483739699),(1525,3481969),(1526,1724940787072499760),(1527,59380540596265),(1528,1630365194897940554),(1529,71032767728592055201939643),(1530,1657393389933281360),(1531,230905831325756),(1532,70730351788226115544473747),(1533,563000535117389846),(1534,77077802650513079706960030),(1535,3449189),(1536,202868284817500),(1537,4612194985665668808784),(1538,1153061708111864030),(1539,1153061708514156719),(1540,140204444623079),(1541,140204444623080),(1542,1396148323836420134),(1543,1396172513293557801),(1544,1414199006632304682),(1545,13577366650333239763017),(1546,13758865594),(1547,139103053717676),(1548,66524480462884),(1549,1076488965346123938),(1550,1720444882482872351),(1551,1153060607727730907),(1552,2292105426830165765949484571869188),(1553,131957302050973),(1554,208915598762043),(1555,4612194985665668710460),(1556,4612194985665668538409),(1557,196819964190758),(1558,981901272838471763),(1559,1736904),(1560,905331286368460871),(1561,1058450378654703779),(1562,8670825501939333439642),(1563,1720444883825385566),(1564,1720444883825385563),(1565,210564866211900),(1566,208915598770267),(1567,855787295844130979),(1568,14228349077),(1569,1053958868621434964),(1570,1711436585461702747),(1571,4686036006805235810396),(1572,208915598811243),(1573,210015244181535),(1574,1144016572148334655),(1575,25502392349),(1576,1067481766225600674),(1577,9335110951675620638893),(1578,132507057873052),(1579,1004406083547447455),(1580,1612349146650951747),(1581,1062978720179642575),(1582,136905372786872),(1583,569483248557709473859642834972),(1584,1139532216458059970),(1585,138552223965340),(1586,138553297895613),(1587,175926021685273),(1588,508940846713208873),(1589,131407344656581),(1591,954863184950042678),(1592,15533194447941384192056),(1593,109411956125732189210689610),(1594,1144042956669296749),(1595,210015244501051),(1596,126458804101314),(1597,1585318752055590937),(1598,8892402629447102578844),(1599,1017936125225369795),(1600,8892402627248079315142),(1601,71939757146614470708412578),(1603,72846562340430663319314588),(1604,2089303612203088261587729672962052),(1605,684615868609110066),(1606,1058450378587398298),(1607,1144034160576274525),(1608,1053942376752324662),(1609,873798943896707223),(1610,279798931323641768027426439172),(1611,991272),(1612,1117012562744901725),(1613,8781713157803979694253),(1614,11437260581316170539046),(1615,17047437407),(1616,12214804537),(1617,25234423929),(1619,69825297080361),(1620,15435849814),(1621,170980971003954),(1622,14630469717),(1623,210563054059570),(1624,15347943297296510533668),(1625,696360),(1626,14647124667723489001476),(1627,12482945082),(1628,14228602938),(1629,16912449621),(1630,16913170556),(1631,229254751731771),(1632,140754200355017),(1633,1703910586891928834940339568640004),(1634,441397847418880041),(1635,14315051718962084749330),(1636,15121510078609214046209153087049875460),(1637,140754199961753),(1638,1153058409979633848),(1639,228706942173243),(1640,1703885825068828578298268649308164),(1641,10403119253),(1642,16912449657),(1643,25233924137),(1644,222854595620511116751668420626),(1645,572019281391738921),(1646,208915598630971),(1647,3137857),(1648,572004985593102361),(1649,995415378645057725),(1650,1153060608599883932),(1651,38365611197765780921311502653806152128594427559940),(1652,111230030895653536008077418),(1653,7600896323567142273179),(1654,3137899),(1655,131405465313438),(1656,11806425148020893351977),(1657,584378731273521082861220241595),(1658,1080932636958572594),(1659,1878054926790713394),(1660,14631370842),(1661,15385543878074224230436),(1662,139654083772511),(1663,7858857964835009085476),(1664,15385543878074224230441),(1665,8855509136350269907053),(1666,138554169589859),(1667,138551888117884),(1668,120960574496915),(1669,20871340073),(1670,1603343595455750185),(1671,15385584476995955048555),(1672,13135468948544085753892),(1673,139102919499924),(1674,8560244123836442230920),(1675,128657827389637),(1676,62266690297158012148957342),(1677,1715904447135498260),(1678,138552692940886),(1679,139654889177183),(1680,17046683721),(1681,927837191354335272),(1682,195720318058537),(1683,14094366414690983927902),(1684,1153060607526346938),(1685,13355938164155175510058),(1686,202317723713613),(1687,136905372541112),(1688,1878059875398467634),(1689,9445872493556225515707),(1690,169328549060628),(1691,1333096278779019272),(1692,15704285270),(1693,1603340846676647972),(1694,8781690634857772146863),(1695,139652204838995),(1696,120960977551519),(1698,4169446102448839639090),(1699,227056332455986),(1700,15168102547),(1701,136347965653087),(1702,9150639029325103300719),(1703,15704465514),(1704,12765570287405265018909),(1705,120960574513304),(1706,15772041379),(1707,15772082339),(1708,175926021677081),(1709,1603343596932210761),(1710,175930383753241),(1711,128106796474565),(1712,136347495653459),(1713,138551887888471),(1714,16913072252),(1716,202317723713553),(1717,1715933587817988176),(1718,508965587268288553),(1719,210563658039346),(1720,572019282264440900),(1722,13624737991),(1723,231454781825065),(1724,169882130669609),(1725,130304812990620),(1726,116554071695400),(1727,11806425148020893351983),(1728,14056842373115293614154),(1729,131949784834088),(1730,1603402427918024802),(1731,8892389116999288766630),(1732,103914050592914),(1733,1135020367473262716),(1734,8855513644349823500479),(1735,1896074820777869348),(1736,3023205),(1737,1607847196761096233),(1738,67103537435891880705867922),(1739,231455587139625),(1741,4612194981814089474089),(1742,4612172463815751295017),(1743,855786745484386458),(1744,17047388286),(1745,170980635459634),(1746,209464213651524),(1747,126457663250629),(1748,990912328102273181),(1749,170428463505446),(1750,1153061708111470767),(1751,69520245232860185706684570),(1752,14966595740),(1753,120960977592474),(1754,120960977215644),(1755,209463542431794),(1756,8855310942778535420013),(1757,9187528014427953094850),(1758,89464310932993562019962916),(1759,10920981429183024775204),(1760,1751954682080706564),(1761,72846340961487381033566370),(1762,1004406083547381919),(1763,11437553313642615029798),(1767,227057674731575),(1768,106663500767381),(1769,927837191354384408),(1770,138551150084245),(1771,12175256455500821782597),(1772,7748737179928536990979777603788882),(1774,117572721930475793989894150),(1775,71939609680754869359984802),(1776,28186746972),(1777,4612100382582213328916),(1778,1135029166586626245),(1779,579413671530262612657850040474),(1780,1441220604396503088),(1781,1724948484660322345),(1782,9408897926320587399322),(1783,1144045709810909342),(1784,21542969436),(1785,8670825501388973662362),(1786,1657386792661884969),(1787,1711436583985127484),(1788,1441184869865873447),(1789,873787397950283845),(1790,69520245214845787197161622),(1792,3121473),(1793,176480005750844),(1794,563012083211141161),(1795,131407075926178),(1796,8486331036855090561174),(1797,1148550411768807614),(1798,1148547112294277310),(1800,120960574529689),(1801,5152326321277065131352594903883922),(1802,4685914397519326462002),(1803,8560194582591139020881),(1806,1720444883556819023),(1807,16107839691),(1808,1333096279047479334),(1809,9298239999120672194769),(1810,837769594772381754),(1811,1153061708111863998),(1812,1062978720179380399),(1813,1148524568480202803),(1814,16644489273),(1815,8080529691030267969695),(1817,981897982089142466),(1818,23891640325),(1819,927841590474686518),(1820,8560329705973458952358),(1821,1896052830545313828),(1822,1153060609002799291),(1823,3137883),(1827,559611164336586053228418064542),(1828,8560325192478562525320),(1829,1148557009375428795),(1830,6789221562228831101064),(1831,15167840403),(1832,7010609527556127703207),(1833,126459072594119),(1834,130307363242181),(1835,3984960623671922540585),(1836,23958888556),(1837,11806425146921113165856),(1838,124808261599429),(1839,4169459615997574684745),(1840,1058467972988494019),(1841,209465354584105),(1842,8389492777),(1843,136904768413849),(1846,1387141674337493012),(1848,1153060609002922204),(1850,131951596798037),(1851,195720318345284),(1852,169333179736105),(1853,4685981960860928032809),(1854,113261375897751),(1855,1441220604195168281),(1856,102265051635863),(1857,1080966173539803194),(1859,70126183976784384342171844),(1860,8191340768108593004690),(1861,860289795624386711),(1862,1491001),(1863,12482723877),(1864,8855473085561676210234),(1865,4612172461069388365874),(1866,37782916801080429829070898),(1867,1053963822665654466),(1869,13208440772759500021833),(1870,8670956116225205797063),(1871,572015983460802601),(1872,572025878461775931),(1873,572025879401316411),(1874,15435874389),(1875,887277853652828252),(1877,38387453497865138430525490),(1878,8818115693112499880028),(1879,435580206647270394557213524506863172894724),(1880,11879694507),(1881,4686036004055584309303),(1882,571994493996662073095202496662),(1883,14027415752),(1884,7047457964312231051411),(1886,819548647207832387062027304964),(1887,1148544913472209071),(1888,107212988154007),(1889,7637866384454172639403),(1890,119860459299015),(1891,71939794188730202729169068),(1892,5192928280801351725911869157114012),(1893,927843789497942074),(1894,1711484419116605526),(1895,131407411765426),(1896,4685968447312394436646),(1897,131403854700706),(1898,70126220825230486764150946),(1899,121508518387863),(1900,9335124487216131555484),(1901,9187518994583979081924),(1903,1144046254264148023),(1904,130306423758996),(1905,633902376736029476273035395222),(1906,140754602672223),(1907,121510733455532),(1908,9335137999664885350570),(1909,8781695141206715383966),(1910,9408884439712907468966),(1912,71335294331400890976002211),(1913,11585118260681968533530),(1915,5131989433243117727418520215707794),(1916,120960574849045),(1917,1139532216055341243),(1918,1148557009375371451),(1919,100064081657919),(1920,145655974592827369775372087065332959723524),(1922,139101912670395),(1923,1153061707843092655),(1924,3448953),(1925,208915598811227),(1926,1148544913472151727),(1927,4612194984563808100400),(1928,140204444623049),(1929,136901614297225),(1930,2287666511907308044324),(1931,5152356036069617338078155467243692),(1932,77380661380285835404099735),(1933,1148548761762881719),(1934,1148549312122437783),(1935,9408879910273146044591),(1936,229256563884123),(1937,127008827957394),(1938,9408974521053518479550),(1939,113261375897686),(1940,17047175294),(1941,9445818463005819003055),(1942,72241878051680066983215262),(1943,1441220604396503072),(1944,8781713157805590667459),(1945,9408668240539762811033),(1946,1148548760756347070),(1947,14295793757),(1948,117111142940818),(1949,1148531167764930743),(1950,114857251139427585899315320),(1951,124809335447747),(1952,1148557009375183023),(1953,1441182670305624093),(1954,986394981894971547),(1955,14056698240332883968026),(1956,563009331210444826),(1957,579423343010606505986220114079),(1958,62129789820969),(1959,1139534964834451639),(1960,5213205737435330040287445438906521),(1961,74960559008592154598883490),(1962,1040456320707346486),(1963,70125519893996081396629640),(1964,105015575634082),(1965,11806461204855593074729),(1966,14294949957),(1967,1148547113099706558),(1968,70730388686225010020884666),(1969,1053963273782206618),(1970,12215083159),(1971,842270998262964375),(1972,72846562340430665466871964),(1975,544997684500004919),(1978,1603413424443408452),(1979,1139540462862434491),(1980,2924865),(1982,1736856),(1983,9298276019119383232670),(1985,16107044949),(1987,15503605923),(1989,999919527222878402),(1990,1135035757280305260),(1991,1117024664687607916),(1993,16107864176),(1996,76775645036653097337471014),(1997,13135135749246232051780),(1998,71032583252144118314819770),(1999,126452360855647),(2000,8634112170970812768340),(2002,1135033562149388356),(2003,1053968768856744022),(2005,1035896641356087355),(2006,824243404271681683),(2009,990912328102264981),(2010,15503679651),(2011,932350138709885086),(2013,64079931191380099839066162),(2014,131955623329875),(2016,11806952137350573768766),(2017,1071983720075411619),(2018,1697985717815189572),(2019,15385719596536963022916),(2021,2031816),(2023,102265185853589),(2024,8855274894738653503546),(2026,1144052859925217466),(2027,1148531167496429731),(2030,990909028493410459),(2031,139654620708959),(2032,1062978719843868847),(2033,14094456518576280952894),(2034,1053958869426716765),(2035,9408902456311715061933),(2036,25233924182),(2037,8523251546600273993878),(2038,138554573144173),(2039,14020606462192799055964),(2041,999920078253711519),(2042,120960977461407),(2043,169341703635068),(2044,122608030015637),(2047,9372026984762097385631),(2048,17047478447),(2051,139652205330516),(2052,72543150109230114912059504),(2053,228706942173246),(2055,113263121064133),(2056,128656283467882),(2057,626468390267088644108977742010),(2060,572019282264383556),(2061,12482846778),(2064,13423296570),(2065,1724948483452756038),(2067,41875469043315430606043839568937132179),(2068,94909827262544455701856282),(2069,8855473085557985108026),(2070,614090803668639458854739361818),(2071,628946084140266739667064602770),(2072,594283158134536328401124917446),(2074,70730351792736861527957666),(2075,8707921659766834151599),(2076,927848187544453241),(2078,1053962722549948575),(2079,9187334333253817671830),(2081,74961001748459373261471890),(2084,510086308730547715104307994665),(2086,8191340768108928786603),(2089,113261375897721),(2090,12214804534),(2091,113812474093747),(2092,77078171589916297077833886),(2093,6826115050375713292424),(2094,71032767597954677370699924),(2095,76171182108807199682691132),(2096,589330793994154389098380648603),(2097,990912328840593594),(2098,544994935116955704),(2099,8707921672961711890605),(2100,9298240003516503867516),(2102,1062978718233108643),(2105,8707723493685574607012),(2106,9187564044324349452482),(2107,8781713157804248031390),(2108,589330793994095836804391616658),(2110,9408902456310104449197),(2111,76171477301772564833435716),(2112,7600932352364161155193),(2113,1062978719843958959),(2114,1135023666812919866),(2115,106663500800151),(2116,128655343738986),(2117,131953878622320),(2118,7600914343464887763102),(2119,138548666662999),(2120,1135039061720694877),(2121,1135033564162474077),(2123,16912679036),(2124,563012082740977705),(2125,7821982499335591067707),(2126,1035927976698961979),(2127,837753099413692474),(2128,109963646271546),(2129,9408915967109254897822),(2130,169340897722427),(2131,8634067138823836876949),(2132,11806997171144401313846),(2133,8523251547150365376687),(2134,76776087785532469634416786),(2135,13577312604388932247593),(2138,96722921060226305509228576),(2139,14020606486382054826086),(2140,1035927978377003071),(2141,1144046258962169919),(2142,508965587268329513),(2143,16912449573),(2144,1053942376886517823),(2146,8523323606392395554974),(2148,1117021362663014460),(2149,1040455773703495846),(2151,15168135315),(2152,1139540462862295213),(2156,14094393464882962882654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2266840 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11b4263c16b0aa5 0x1247ef45099372 0x18dc1de85828c03 0x23cc3b782148c6f) (w 0x22d443b893b1476 0xa24516478991da 0x15bc14386128f63 0x18fc82685de8c27)) (q (w 0xd641ab89bd0826 0x201c2b68f308f7b 0x367c5e947f58c26 0x18fc32089bd022a) (w 0xa043de87b10fea 0x177c10f8f168f7b 0x104c31f846f05ce 0x3bc46fe48358de2))) (q (q (w 0x20d42a0816502c6 0x253c14087bd2002 0xca41688ca70f12 0x69c4d88fdf1352) (w 0x1e262d68049124a 0x5443678b6d030d 0x267431788ed10ee 0x1e242688d4b132a)) (q (w 0x14220c3c0491352 0x143c24e45098f66 0x840c389b10f13 0x265472c8b8a830f) (w 0x26a40c385e5124a 0x1f6441c47b38092 0x267431786010d9e 0x61c2f287b30c06)))) (q (q (q (w 0x1260248995124a 0x10543e48801066d 0x3ae400341878ada 0x2032300c289145a) (w 0x103440847b38a06 0x15b420a88288f7b 0x2432090768fb3 0x1c623e4c56f0f92)) (q (w 0x1c420c48118656 0x11f623e84f2906b 0x315420a8ee71b51 0x184c3fa88070c0e) (w 0x1b3c0a890228feb 0x216c468895d0c5e 0x26d6294895682a3 0x7ec83386990621))) (q (q (w 0x2d848674a2d865e 0x2a96809849c950f 0x2b8e62a86411935 0x4cc591cf630949) (w 0x39c43618a83156e 0xc2a55bc50f15e2 0x9cc4024b3383e6 0x2dee127830c9683)) (q (w 0x29162bd8a4511e5 0xc425c3c2450d1d 0x31543e44b9d850e 0x126024834e9757) (w 0xe8e34783a30bbd 0x31b64be839d1301 0x25f20cbc203032d 0x12f44bc4c85897a))))) (q (q (q (q (w 0x329641481489937 0x3c12653c0bf07d5 0x10540374d43881a 0x12602485a89a97) (w 0x3d8a6b3c11700e1 0x35ce250849d19a6 0x14546ccc9e30d8d 0x3ecc2524dc9938e)) (q (w 0x30ac119866c9b97 0x8ce4fb8beb0c52 0x3b22615c50f0eb5 0x36c47264dcd881a) (w 0x37fe003880c9bb7 0x3fca707ca650f7d 0x373402c4e198a72 0x1b8c5e28fd69b9b))) (q (q (w 0x383e70788089c37 0x92a718cbf31c15 0xd741ad835f000e 0x177c2098e310676) (w 0x10a40fd89d50bba 0x2e8a125c0490c7a 0x2bf44e64e419c56 0x15b420a81ce9c87)) (q (w 0x391631e86e0839f 0x1f0c40483291c81 0x28fc0e785390f92 0x205477382371512) (w 0x1245e882d50496 0x12437582379362 0x390604f84a28497 0x3966010841309e6)))) (q (q (q (w 0x396400383631c85 0x205452c8f9d1c1e 0x2b240fa84f517a2 0xcd431e84290356) (w 0x3b9c02486eb0496 0x383e0248e0b1362 0x4184721cfcf0949 0x383c7308e6989da)) (q (w 0x92c01080490c7a 0x3dfa707c9b10c0a 0x14dc77384e320fa 0x7d45644e6b8a72) (w 0x39be05d849e9593 0x18140378ac900b2 0x39ac0e78f7f1593 0x14dc29c87c90356))) (q (q (w 0xcd44d880211c1e 0x3f2c02486eb0496 0x383e0248e450497 0x1b8a739c50f1cd5) (w 0x3a1619a863d20e6 0x1bc7428e6f1b99 0x3dfc3e481ab039e 0x39cc29c85370042)) (q (w 0x1244d8824b1c1e 0x26c41258ab7046e 0x3b2c2a88d22846f 0x14444d8424b800e) (w 0xe822a8c23718aa 0x362a1d0c9490aae 0xe8422789cd1b5a 0x14e45e8881514b2)))))) (q (q (q (q (q (w 0x180c2f289c50dc2 0x8dc024863d0cfe 0x184c03743a18aa2 0x3994691455186ba) (w 0x28fc20a85511b16 0x5244e284f10a72 0x181c30185e50a22 0xe8408780490c7a)) (q (w 0x8de4d8823718aa 0x133c8428c251fc9 0x2334360894a8743 0x765428f9b003a) (w 0x113c18c857513c1 0x2a245428f9b003a 0xf445e882d5102a 0x133a00ecbb31f96))) (q (q (w 0x8dc33f80211e6e 0x2f4440a8a5919aa 0x15d64d880490dd6 0x8dc40a8a590039) (w 0x1b8a00eccd517a2 0x19d459d46c186c2 0x2c59f49cd8dc2 0x29d44aa4b3f99d6)) (q (w 0x2d02612c96b12ce 0x2adc4d84ceb88f2 0x762ba801d1a47 0x43222bacfe5133d) (w 0x383e4cf8dcd8652 0x24f44938271095d 0xb5458489971302 0x206c4fb8815095f)))) (q (q (q (w 0x383c5e888131396 0x1bac33c8e0f9e36 0x19e60248237003a 0x16416581f31a31) (w 0x844274810f087a 0xc540cc84f5061a 0x14dc58b8ba715fe 0xb2e66a82810a72)) (q (w 0x353c16584af1a9d 0x2a1452c89f71396 0x2f4440a881b1026 0x84342801d046e) (w 0x19e436e86eb0cfe 0x13942bf42cb8092 0x19241028e0a887b 0x2adc00e82371c1e))) (q (q (w 0x353a257c0490596 0x362a11bc2371612 0x2adc00e8237180e 0x12bc29c85370596) (w 0xd6c705401d8092 0x7600e89b0846f 0xa041ad8f191dc5 0x299427a8b188597)) (q (w 0x12be4a789a914b2 0xb3e0e782cf1cd1 0x24ec1b183611379 0x201c4928e59181e) (w 0xb3c7738f9d0852 0x1a1431e894f132a 0x12425787790042 0x2f9400e899d0cfe))))) (q (q (q (q (w 0xb3e024801d133a 0x6ac73581cf1591 0x14e43e48021066a 0xb3c5e485ad0cfe) (w 0xb3e024801d133a 0x29640ff8f3714c9 0x26a44ca8557150a 0x303c49244af803a)) (q (w 0xd8449d84af0ef2 0x740248bc9132a 0x18f41678e450dc6 0x744a78049133a) (w 0x12be4218924859f 0xc6458b882b0ede 0xb3c00e89a9129e 0x15fe5e289bc859f))) (q (q (w 0x1b8a2d6cc0f1275 0xb3c4d846798c96 0x9e418f8e56859f 0x2b263758e448d0b) (w 0xb3c02486eb1a45 0x104c0c3847c859f 0x24947168b66830f 0x26742f682370652)) (q (w 0xd7c4de867f030e 0x26a44ca827106ba 0x7416782371276 0x104c65241878092) (w 0x26f40c38bc4846f 0x124167835d06be 0x61e0248e0b003a 0x28fc23ec2890879)))) (q (q (q (w 0x2f24325835d0fea 0x200471885de8feb 0x2006100864b06ba 0x19fe400867f180d) (w 0x26fc4158d971249 0x19fc4d4899d0bda 0x12416781871792 0xd7c2bf4187803a)) (q (w 0x15fe37586e506ba 0x15fc5e4835d1e81 0x12400e82cf030e 0x12940ae8fce803b) (w 0x10bc279404989da 0xd7c3d8806c830f 0x303c4fc8b1a859f 0x16b44ca457f8772))) (q (q (w 0x19fe55a8fee8b5b 0x1b9a400c43b09d5 0x246dc49f982ba 0x58407a4a3f800e) (w 0x742d44b0982ae 0x2e9e20988589633 0x24aa5f2c55f18e5 0x13b2639c9151b7a)) (q (w 0x28c5fc84f3085e 0x13cc8368f4497f3 0x1d4039865e994b 0x8c40a28a309a33) (w 0x31ca518c36f06e2 0x25244a6891504ca 0x103c08c84f298e7 0x1b9a207c075001e))))))) (q (q (q (q (q (q (w 0x1d47db4d2386c2 0x25e430e897c9b73 0x382e0b789089b7b 0x264449b8c0f1241) (w 0x24e460789229c1f 0x391622d84189c63 0x157c48c8ceb1235 0x2452675c91f1242)) (q (w 0x187472bc94d16a6 0x39664a4894d1296 0xc64227833d1e8d 0x140c74a4e6984f2) (w 0x13ac76b84f29cd7 0x39ce2878c1e9cdf 0x2554497857f1231 0x3a565608b309d0b))) (q (q (w 0x2c6474cc5a7185d 0x1dfc50c8e0e9d53 0x1dfe3f087e70fd6 0x258c493857f1279) (w 0x2dac74a457f92a2 0x20ac2674e0f8ef6 0x3a565d9857f1c1e 0x17b450c8a15089d)) (q (w 0x3ae64a48991132e 0x25144c0877f0dad 0x13cc1fa8eb91d2a 0x144459f836302ba) (w 0x3aa402484f50a1a 0x186c32586750042 0x1bb43728bc50dc2 0x25d233acb190b4e)))) (q (q (q (w 0x25023bfc96d0c5e 0x1e45604e9580c6 0x19d45d98063128a 0x26d40a840798c5e) (w 0x2c642d3807902a3 0x12ec4bd407989a2 0x13440a880790c5f 0x19d47948b190b4e)) (q (w 0x1e658c85a71aca 0x26444cb85ed15e5 0x2ecc03c8949123e 0x5466be891a80f3) (w 0x240a33ac4c111f1 0x2b4c03149b5899a 0x3a5480d8b1900f2 0x2c642d3807915a6))) (q (q (w 0x2b0625f88f880f3 0x254a6bec6531d95 0x1f7c5b94e959fa2 0x2480447df96a6) (w 0xd4430e89a09d53 0xdc0388ca69d73 0x1b846dc8d8c994f 0x1bc59f4ebb8dca)) (q (w 0x1b5a764c06d00e2 0xaea36bcb6b1c1e 0x1862707c53f206e 0x1d47ff4ed78876) (w 0x269431289ac9dbb 0x3bc616088749ddf 0x3bd64b7909b1285 0x253449190910b6d))))) (q (q (q (q (w 0x33d61398cf49e07 0x365c5634f178966 0x3c5c8428f19922a 0x32f477a8f030be6) (w 0x248c1398cc49e2f 0x33162ab894d1f7a 0x24ba78bc0791e2d 0x1a164a189190d0a)) (q (w 0x2a824e7c9cf12f9 0x16aa798c3b91702 0x17943ad4f3780f2 0xb445f78a2f09ea) (w 0x1d6e4a68923034e 0x1d340e084a90b0d 0x1cac24184850e0a 0x108c1398b8b0342))) (q (q (w 0x2dac119884b14de 0x33d4415882d17fe 0xa6c2f98557089e 0x365c39744a99632) (w 0x1d6c2f984a9122a 0x12a603c8f171e6e 0x128c0558e8d10e1 0xc644158bff03fe)) (q (w 0x12a45f48e91089e 0x3c5c2ab875b0be6 0x3ccc6c541ff80f2 0x1a8432a81af121e) (w 0x1b9437381d91046 0xcec531878f1c1a 0x3c543b88a891fda 0xb445f78265062e)))) (q (q (q (w 0x41a413989a51086 0x7fc4a88927217e 0x76658c80791faa 0x1b846d683631af9) (w 0x20646d541ff8dca 0x1cbe752896a8953 0x1e44c98fab1291 0x39ea03cc1d9132e)) (q (w 0x12cc4bd41d98bce 0x20662f38b528eb7 0x401c6bec063196d 0x259c5c08c249cf7) (w 0x30961b18b3e9703 0x3c5e0078e4509e5 0x3c5c061905b0d4d 0xd94745815702ba))) (q (q (w 0x27342898515184a 0x169c56489ff0082 0x1c2c37486e504ae 0x273603c8b191cf6) (w 0x1c6e985011019 0x7fc3298f3b1fae 0x1b941b182570676 0x29e0538f1683ff)) (q (w 0x140648d8f4d12f5 0x2b2648a8f4d1295 0x13ac28980a71b29 0x332c0ff8d8d08b6) (w 0x1c2c37489cd0dca 0x29e73d80791632 0x25344c98d0b1c61 0x69c78a41ff9246)))))) (q (q (q (q (q (w 0x26bc6cac265184b 0x38c65458ace935f 0x2fa44d74f379f82 0x1454672831503fe) (w 0x29c3728ebb0676 0x1ba435382bd139a 0x26be58c80791cf6 0x1c2c36185c909dd)) (q (w 0xd940ae89af0dd2 0x3aec372870b04ae 0x39ec4e686e9014e 0x429a053c0791632) (w 0x12740988021138e 0x29c28784a109da 0x29e351807980f2 0x250c4b385571d09))) (q (q (w 0x26647cf8ea08263 0x3a82277c949132e 0x25cc4ba89670a52 0x27362598930935f) (w 0x20ac39584791915 0x26bc4a14c8b95fa 0x1e435449af9afa 0x3a1627a89ae9afb)) (q (w 0x140c57e85571b6d 0x254c4ba8d3f04e6 0x20dc3c186cc9d77 0x9cc18c8343152e) (w 0x1b3675d894312ce 0x32fe63b8cbf106d 0x424c2774ebb88f2 0x68e0d1821489df)))) (q (q (q (w 0x1b363668503135d 0x260468f85571d75 0x1b344a88973135a 0x26be39582148d9b) (w 0x13be74286cd09dd 0x13be27780791815 0x132447e82731915 0x33d2366c5570a06)) (q (w 0x2fa474885f31cd6 0x155c36682e1198a 0x21d448f46cd9dea 0x1b3415e89491326) (w 0x39fa366c4ef1afa 0x249a645c8310e22 0xa4c544878f1cb6 0x9cc15e816f0166))) (q (q (w 0xb8482f40b3862e 0x254418b80b3121e 0x1b344b98d7d134a 0xb2458f40b389de) (w 0x23ea164ca7d04f2 0x36e437344ef867a 0x2c7e2428b208d9b 0x1dec38882a32151)) (q (w 0x2c86227882b1062 0xca40dc82650951 0x2c844a6892b122a 0x35f637486a2998b) (w 0x2112059c0b300f2 0x1a8a6accd5914fa 0x179c72f4e5b8dde 0xe41da8e169cd7))))) (q (q (q (q (w 0x2cc73d4e17872a 0x39ee6db8afc8167 0xdca742c08f03dd 0x14a461b4ebb84ce) (w 0xd2431c86d4986f 0x3d1631389b89e83 0x6ee31481bb0b09 0x3d1e03f808106ed)) (q (w 0x29922a5c54b06e9 0x36de13985031b6e 0x1c644dc81bb0df1 0x8ac0264f6b8e36) (w 0x38ce1c48e32809b 0x3b0a6ebc4211bad 0xba450b4ec380ee 0x321e2b78c86942f))) (q (q (w 0x39825a1c56b1685 0x9cc7794f6d9f3a 0x3ae62c08eb89de7 0x2b8a2a8c6550aa1) (w 0x14447084ae380a6 0x234e13988d29ee3 0x391a76ac0111da9 0x126c8534e47850e)) (q (w 0x28fe0058a3e9ee7 0x3d2a0ddc5630375 0x15ac7e14f4b80e6 0x384e34c8e129ef7) (w 0x472299c53314d1 0x7c653411d9dee 0x12a615f84a894d3 0x1802652c9d51949)))) (q (q (q (w 0x1b2c5254601822e 0x329e55c849c9497 0xa826cac2d11b29 0x33e15180cf019a) (w 0x4172150c6651d71 0x182c5164eb98ada 0x3bde0b28f4a945b 0x384a552c50f1549)) (q (w 0x3408e4e138512 0x3d2e3658fe2823b 0x28a26cac3171b29 0x26c27bfc5f70352) (w 0xd045b140b38166 0x1dbc4218cea9f03 0x1ab41d0882b104a 0x386c79d8dfe8743))) (q (q (w 0x1a12675c63d1b5a 0x4c2342c68b0bca 0xd9412486850b4e 0x1bb431e86e319d6) (w 0x1dbc42181508263 0x36dc23c8ecd1056 0xe8429b85390262 0x41c0a185408263)) (q (w 0x1c64278873f08b2 0x121455e832101f2 0x20dc3958a590f06 0x13d421385071072) (w 0x3a8463b8ea30686 0x25d446a896710be 0x546139852109a2 0x1ab468e8ea11305)))))))) (q (q (q (q (q (q (q (w 0xc8423c8db68643 0x32e4290813102a2 0x3eea0a8cef50263 0x36dc7de85f3091a) (w 0x32e4098815104e6 0x18c7888c2e8263 0xc86112868e82a3 0x210a0a8c1511971)) (q (w 0xc5c48c823b1516 0x16bc6ca89188477 0x33421d0c2731996 0xafc47982930342) (w 0x16be004880c891b 0x25cc11d86e90741 0x2c7448c423b8262 0xd0c63b883f0e22))) (q (q (w 0x14844b7823b12ea 0x374c6d689088477 0x2c00487f28743 0x208448d4685800e) (w 0x332c4984cd1862e 0x25f44c086e919a2 0x8ec0988f7d0966 0x2ce03180b302a2)) (q (w 0x4c64218a55181d 0x19e2059c0b31971 0x2c2d741518dda 0x12cc793423b800e) (w 0x2ce059872e8b5f 0x26c405985570e5d 0x19e674c86a88167 0x5422bfc57f1301)))) (q (q (q (w 0x14e47658a5586c2 0x12cc4b94c0f8a6e 0x11e42f68e9299a3 0x3c9c71587f90f66) (w 0x2ecc003823b0016 0x1b9456989fd06be 0x2b42675c6ed116e 0x25cc49789751762)) (q (w 0x80c0364d9592ce 0x441034dff882a 0x4f43008dff0832 0x319417f851f0622) (w 0x45427684f3085e 0x16bc11d460180e6 0x140c1388e928b5f 0x34fc4d6893f18ea))) (q (q (w 0x29c458b4dff92ea 0x1dfc4b68329165a 0x26fa538c4b30eff 0x33ac6c54ea38a86) (w 0x1bb445b86e506be 0x12d4788868499d7 0x33ac29c823b1e4e 0x2cc45b86ed178a)) (q (w 0x1f241438600896b 0x27c473085e50f66 0x36541a384f51d46 0x33ae4b38529125e) (w 0x186c3d886131019 0x3b3654b8b2d0676 0x1f2410183591c5d 0x179427a89f10f66))))) (q (q (q (q (w 0x20dc52c89bf15fa 0x33ac14088b31d9a 0x2cc4b3896b0efe 0x26ba3d9c4b51b42) (w 0x26be1388347057e 0x184a33cc2e10cf1 0x1b4c367833b0c36 0x3b3625987b299d7)) (q (w 0x1b44539809701a5 0xafc4d78c4b0546 0x24c204bc271068e 0x132448180970cf2) (w 0x20ac412877b1486 0x25e4bc8afd0aae 0x218c46c88a11a3a 0x12d46d087b31d9a))) (q (q (w 0x1dbc24640d3997a 0x20e424184850cf3 0xd1c4d780e30a0e 0x24bc6ca827115a2) (w 0xca444e88d510be 0x38c1408dfc81c7 0x25ac2ab8a71191a 0xa0481f47b38966)) (q (w 0x132456589031262 0x259c57e88251486 0x1ece6d087b31a3a 0x26be1408daf0575) (w 0x315c6cf8dd50151 0x1ecc65e4a718512 0x57c0b181650a42 0x12d406990010a82)))) (q (q (q (w 0xcec52b40d38166 0x319457e830d104a 0x1c437d811709ea 0x18fc1408a1f1166) (w 0x155c3bf80e30826 0x368406980b312d6 0x259a069c4b3096a 0x23644508d1d012e)) (q (w 0x12d46d080d310c6 0x2a0c3624097997a 0x38f428985151e0a 0x2cc04b80d38dde) (w 0x38e17f8ed6812f 0x27044158d971231 0x10542f144b58be6 0x8042a8856d0eff))) (q (q (w 0x12d44b745518caa 0x295e20a83368f67 0x17cc5ff8b8b1965 0x14e452b82ce94e7) (w 0x20ac4df42cf80e6 0x3a947c185f314e6 0xb3a3d9c0970f66 0x37b2539c115191a)) (q (w 0x15462a88289022e 0x32f2625c35f14e5 0x187439e47b38f66 0x2d5c3624daf92da) (w 0x36bc4b74b578d86 0x97c3364daf92d6 0x36be2598dae9bdb 0x25f44bd8dbd0a01)))))) (q (q (q (q (q (w 0x2d846a44daf9b5e 0x372404b8dae9d4b 0x1ecc05986e916ae 0x364e6c98b8a9b5f) (w 0xd2c13b83271e29 0x1e7c39286f90096 0x21fc1bd803d0f32 0x15ec2b28aa10c6e)) (q (w 0x155c5ff8aad16d6 0x17dc2fa826505a2 0x3d0a2b2c6251b26 0x14d47a08c9502da) (w 0x1e443ff88390ce2 0x9946c985f70aca 0xf4448c8bc305a2 0x25bc29486251702))) (q (q (w 0x217c46a889d12ea 0x25c6d7896712d6 0x2dda44ec4b30a6b 0x1c5437c801704ee) (w 0xe6c05a871b0e32 0x343443f8a3d03c2 0x246c16881a704ca 0x2ab43b78b6b1efe)) (q (w 0x228446c886317fe 0x25f44bc89830c4a 0x1ef437d880e802f 0x314c3d389e5081a) (w 0xcec2a586d4816b 0x179414088b3016a 0x2246c986711262 0x140448d82d104ca)))) (q (q (q (w 0x5c3c887ff1072 0x189429a87b30166 0x25f44bc8daf1306 0x14d42628097113a) (w 0x11a42828c02802f 0xd7c37240978bf2 0x2f146e980b38a72 0x2d648588b70dda)) (q (w 0xe061dd83810b05 0xaca234c3bb18b1 0x367c10345358502 0x38dc40587528a97) (w 0x17e6557800b1cfa 0x15447068a7316e9 0x1d4e273830e8e2b 0x1e9e30c8ed71411))) (q (q (w 0x154400489fd14e5 0x9f613e87008f67 0x1f7a3dece0b2169 0x267c49e89270c3a) (w 0x21fe2f68eb29017 0x1bb45e280b31e4d 0x1d4c833489d916e 0xcc01a82b68ea7)) (q (w 0x28266e48b568067 0xce23d3c22b0f4d 0x8a40114a738456 0x2c2e15f8b0a96af) (w 0x24dc49c8f4d1225 0x264c40c891e9703 0xfbc1c58d149033 0x1cf639e896e9787))))) (q (q (q (q (w 0x249a40cc8191321 0x31664cf89a51e9a 0x34562798e9709d9 0x24526d7c207061d) (w 0x24aa6e4c9411bea 0x2fa044c9150112 0x37d61f883ef0866 0x1b4a705cafd1279)) (q (w 0x2bf2693cd272172 0xa1c6aa4e978a06 0x1ac42f685749aab 0x37ac48c45758d66) (w 0x2dee5bd83109bd7 0x276a161c2c316ed 0x2dde43788ad11ca 0x295a405c80b1349))) (q (q (w 0x1b2766c07300ea 0x3b3408a87b1191a 0x9c415f8de29deb 0xebe1d790b89e87) (w 0x3e0e483839d1215 0x23ca636cc6d12f1 0xe542be4f858ed6 0x1a142608dd29f13)) (q (w 0x29cc1884f919e4e 0x8941854f958446 0x1a9a7cbc26b043e 0x2d541894f9b85c6) (w 0x30ec3694f9d8576 0x6e43128b149877 0x2ac61448ab09f3f 0x32ba7d1d0b71321)))) (q (q (q (w 0x364c4934caf84e2 0x1ba7d4c997134a 0x3ebe5bd8adf050e 0x24f44938eef00f5) (w 0x267a03dc997135a 0x26b44d2892703b2 0x3ec62af85c09ddf 0x243a7dbca730615)) (q (w 0x8945e34fb99f06 0xa1c588830b0626 0x2f1e22b83e89623 0xca413281b90951) (w 0x2dd46c587f70026 0x27f42fc800b000e 0x12a61af835d0676 0x20ac5a9870d1241))) (q (q (w 0x17cc3ef4fbb8ffe 0x362c3fb80130aae 0x17e4005800716ea 0x3ef61af835d13fa) (w 0x166a7dfcb670fed 0x394222fc59908be 0x39462898f05161a 0x3f0622d84570b2d)) (q (w 0x3f0e2cd8cef0b2d 0x2f827e4c38d022a 0x156472f4fcd938e 0x397e497892d126e) (w 0x20343f9861f1cd5 0x15545c188030026 0x1b227e8c56b0ad2 0xcb45018fd38c16))))))) (q (q (q (q (q (q (w 0x3f24709432d8d36 0x3f2634d84eb09da 0x14544e381fb0ea5 0x1d4e2898f0513ca) (w 0xdc00f8e1f07d9 0x3f564f884eb206a 0x397c23c8d6f15a1 0x12e45898e750a02)) (q (w 0x187c73a4d6f8e7a 0x187c4ba4b139626 0x35bc25c8b1312de 0x1b2407985e50973) (w 0x43c7b286a10186 0x13b47e4826f1406 0x5c586869b183e 0x30e196804113e2))) (q (q (w 0x7240c68e2f1dd5 0x16947e440f38b32 0x30e00b832d0186 0x3b52196c6611bbd) (w 0x384c61785a5078a 0x30c3a98b0d0d36 0x387c76d40c3802e 0x13ac81a8fd1006e)) (q (w 0x159c2b5856913e2 0xdc76d4a03802e 0x2fc5ec8fd11627 0x159c501851318c2) (w 0x5c06185690ad6 0x307e796834c8187 0xdc30986510011 0x398461785a5183e)))) (q (q (q (w 0x35be3d880171dea 0x5c709ce130d35 0x10407784b89c5f 0x9bc6da8f651882) (w 0x2c3434d84ed00a6 0x35bc7f68e2f148e 0x95433044b98186 0x384a12ac59b0b2e)) (q (w 0x1694523c255078a 0x30c00b8d6f0972 0x2401b8c1e8973 0x1ec477a8e290016) (w 0x30bc2d28a47183f 0x30c00b84b901c6 0x37947118b128973 0x12e42b4856b1fa2))) (q (q (w 0x30e00b80c30f62 0x1a8a25ccf4d1251 0x3f042754a478de6 0x30c00b8c2f0b4a) (w 0x1694728845e9627 0x5c0618077185e 0x37941e14c419626 0x440128eda8787)) (q (w 0x2c4c62087b10786 0x16941e3876d08aa 0x1dc03a8017185e 0x367c4f243c38186) (w 0x1c408b87b113e2 0xf0c34c85690ad6 0x249a061c0170186 0xf0e4d2893d217a))))) (q (q (q (q (w 0x30ba22ac5a5185d 0x95612a8b13878a 0xc3a620c3c71db5 0x33bc103811518ca) (w 0x16842cd85970c8e 0x33be06982ff002e 0x315442e810f1499 0x29363d88c1f0c76)) (q (w 0x4547e1838d006d 0x166a60fc4eb09da 0x1a326b7c035006e 0x147c123843b086a) (w 0x13cc323810f0b32 0x307c677838d066e 0x5c2d08a4d1ade 0x13b2123c0d30f62))) (q (q (w 0x367c1868339027e 0xa1c23b8009022a 0x34c00b85a1048e 0x14a4756859c848f) (w 0x203c01b88090a06 0x2e0c401880d006a 0x30ba323c5690ad6 0x1dc322876d8eda)) (q (w 0x1684323824700ea 0x30c06987b1002e 0x3b640368dee8187 0x167a123c3031f9a) (w 0xe34196825704a6 0x13cc28a8247205e 0x1a6c586830509da 0x33b43684247a19e)))) (q (q (q (w 0x95c330432d8b7e 0x5c7da82468a2b 0xfb47e842478186 0x2fc5ec801f006e) (w 0x15a45018513004a 0x5c12385670ad6 0x3f442898bd8901f 0x169412385671406)) (q (w 0x1662123c017101e 0x74e7e18a9103a6 0x382a289c455002d 0x291a407c93d18de) (w 0x91e00b8455048e 0x1c20c3c18717b1 0x91c867869b176a 0x7dc1884a038186))) (q (q (w 0x116c22b8b4283ef 0x72c22a845e949b 0x91c03b807506d2 0x280e0618a03002e) (w 0xcb25dac64f143d 0x2ed2196c5590c3e 0x179c4914bb58826 0x167415686a897b3)) (q (w 0x30c1b48455183f 0x115c22d807700ea 0x15a4038811709e6 0x91c50180170ad6) (w 0x81c09f8ade848f 0x280e17f851f8a3e 0x31be4d085591bfd 0xa24036838d1da9)))))) (q (q (q (q (q (w 0xd6408a860109e6 0x30c00b85a103a6 0x359a300c24701a6 0x3f042cb84f30792) (w 0x91c2d086010c8a 0x14a461d4601802e 0x1522322cd1d19a2 0x1abc61d88310e22)) (q (w 0x365462e82bd1976 0xc4418a8da10c8a 0x17740878b4f0bca 0x18ec1018c87176a) (w 0x34c00b80c30676 0x15263008287048e 0x13b2322c05518c5 0x3a5c6f54bb598ca))) (q (q (w 0x20dc52c880f197a 0x166430d8c6f0da2 0xcec5da8311031a 0x16840e981150a92) (w 0x91c0698287002e 0x152630080c3169e 0x20dc52c85751979 0x117c0e583688aeb)) (q (w 0x180423b854900ea 0x5c12385a10186 0x45c0c389f08187 0x1dc202851e830f) (w 0x27c40c384f305fe 0x15ac2b38647022e 0x91c2d080d30186 0x381400940c3802e)))) (q (q (q (w 0xd1c77741cb947e 0x257c30f895c848f 0x26b4123893c8a3f 0x7ec30385dc848f) (w 0x1806280897c8a93 0x260c49f88451221 0x211616089368c8f 0x432c34d8b0d1185)) (q (w 0x2d3e061801700ee 0x30ee12682510b31 0x269c4d08d5b12c9 0x2ffc5218a4b12ea) (w 0xda4bac82b104a 0x8042f18ab1082a 0x152c1894c638ca2 0x58c0b28a708a97))) (q (q (w 0x25d47f689be94e3 0x28fc7024247848e 0x362c3fb80130c36 0x1e9c7d74975961e) (w 0x8042f184e9082a 0x30a274ce290ca2 0x32ee5a787a78a82 0x148465d8ef7048d)) (q (w 0x5c52385a50186 0x1c0058974848f 0x842c7852a92eb 0x10546a080e30bb6) (w 0x25d408a8a7100da 0x30c523824709d2 0x5c7da8017169e 0x433c12a806c848f))))) (q (q (q (q (w 0x9565a787a7002e 0x952274c75314d5 0x59403684e908aa 0x2d3c06187a7022a) (w 0x3ed400b8247219e 0x11842cb4247802e 0x16842a0825588ba 0x2964463880e89d3)) (q (w 0x1b3c41c88370ef6 0x166c30d81af18de 0x34c2d085210b2e 0x30c12384e91dee) (w 0x81c6e2452b802e 0xe346a082ff18ca 0x4545388d6f0a56 0x34c06184e900e6))) (q (q (w 0x13a600b82470b42 0x14ae0e98c631dd5 0x35ba3a9c3471279 0x43c2958a711626) (w 0x18ec24985491ed2 0x168412a80d309d2 0x13a600b80c3048e 0x26b2295c5750d9d)) (q (w 0x186c29589a117be 0x3234079831503c6 0x4540b28c570626 0x13a414384770012) (w 0x91c2d080d304aa 0x91e0618521002e 0x152a23bcbaf0d9d 0x13a6039806d0512)))) (q (q (q (w 0x1c7c1288ab100dd 0x1bc1268ab08a57 0x14ae2958eeb0b3a 0x14ac54885150b39) (w 0x152c60f83688a2b 0x1dc2308071022e 0x15a434c80c30a2a 0x5c12385670ad6)) (q (w 0x145422e85408a2b 0xda42a545158186 0x15d63bd8b0a8a57 0x14523d3d0010a55) (w 0x140c43f45158a26 0x3d54401880d1012 0x200e2b585691706 0x203e3228c65179d))) (q (q (w 0x148440181170f4d 0x159c2b586990186 0x14540698017048e 0x379c026868c8f4f) (w 0x270c2a582ff04d6 0x22ec2298461022e 0x1a6406185412002 0x91c2b3856b0ad2)) (q (w 0x145406980170b42 0x59427440d38f4e 0x15ac2b380d3022a 0x5c06182470ad2) (w 0x195c1e485968187 0x74c75f800a81a7 0x2fa123cd6f01a6 0x3f5401283ed086a))))))))) (q (q (q (q (q (q (q (q (w 0x167430d8e6b0fe6 0xd400f880d00e2 0x159c5c18013006e 0x5c12385550ad2) (w 0x277c5ed40258186 0x30c32b876c848f 0x9400480170ad6 0xfb61ae8ebe804b)) (q (w 0x104c202870b1405 0x27c400384f30cae 0x30c1f6800d022e 0x15647354405802e) (w 0x101428980248a2b 0x96061801707da 0x196403783c5114d 0xdc00f8bc2880b))) (q (q (w 0x5c202800b1ade 0x30bc06180250a6e 0x27f432c80f28a27 0x3ce2b582870012) (w 0x154478386e9101d 0x45c0038b7b06ba 0x3cc289800f0512 0x30c0128537002e)) (q (w 0xf2c32c8b90804b 0x92079c0110012 0x3baa012c01708aa 0x22dc5e285138c86) (w 0x5c01285a10dda 0xbfc6d740258186 0x14e403984ed176a 0xc323b6c11506be)))) (q (q (q (w 0x1ba43b68287176a 0xd7c08a80b31ebe 0x5c06180250a72 0x13ac09a840e804b) (w 0x1054744476d89e6 0x1fce3278ba68f4f 0x2c6a289c5a10a25 0x6e416680cb00d2)) (q (w 0x130434240698772 0xb3630880208197 0x12fc79348038946 0x3e6a407cdd3101b) (w 0x129243fcb611a92 0x143c36388611b12 0x25d619482909177 0x1a8c30880211e71))) (q (q (w 0x200a43fc87f1176 0x2fa401c6a31a26 0x844ee83eb00ae 0x22ee72986110b56) (w 0xc544e1cd1b0d71 0x31e4008828b061e 0x143427280bf07d6 0x3ea4010849d09ea)) (q (w 0x9bc2d58fed0c22 0x332c35188bb0d36 0x1a9c07680ab057a 0x1e2245dc8030172) (w 0x21fc45d89df90c2 0x186c12b82510dca 0x241c266895a84af 0x13d41948de290ff))))) (q (q (q (q (w 0x2ac7b99069093a 0x1a9c40182bd17d2 0x1b8c1ae83611a52 0x2b3c4a4425784ae) (w 0x2ecc3b786d71007 0x15fe2bf89969177 0x241c4a48e7f1269 0x20ac41886d70e22)) (q (w 0x2bf4638882a8daf 0x1a9c65382bd09ea 0x301c52a8bb30afe 0x95e12b8ab71e22) (w 0x2844371853906c9 0x1fdc13c80689407 0x1a147938e371d96 0x133a034cb751ba6))) (q (q (w 0x40f402484f50dae 0x15fc03485390dca 0x186c55b8f111766 0x2d2024c2571406) (w 0x124059889d0196 0x126788866504ae 0x3e42034c3631f21 0x12403486e50a72)) (q (w 0x3782024cf1104ae 0x15fc30d84f51176 0x2adc12b8a03194e 0x1245d98ccb1e22) (w 0x1fe42f68b668093 0x362c3fb8e2b0652 0x2a1c5ba800b0012 0x1a9c15e80490166)))) (q (q (q (w 0x113a024c257156e 0x17a46e98c671c02 0x3b2c6c58ccb0632 0x1a619d8d2906ca) (w 0x4c03489df0951 0x2c00380090ff2 0x197c37086e30a72 0x29a024c2570092)) (q (w 0x6aa034c0490a6e 0x1844136822d0316 0xbec183869b1ce6 0x13cc7738069060a) (w 0x1b94370845b09d6 0x12403b8537178a 0x214472a85e28093 0x181c773849d00d3))) (q (q (w 0x280c12782490746 0x3c4431e86e3178a 0x2c43c840a78092 0x540138031034e) (w 0x1c3fb82d301a2 0x3cec1d08d8b0d0a 0xd846658e1b181e 0x2f1455b85b1014e)) (q (w 0xcec56985391e22 0x56024863d0dc6 0x36ac3be89f71539 0x2dd43fb83b90372) (w 0x22dc44e85f90d0a 0x14e47888bc5002a 0x18f4371833b15a6 0x366c00940158092)))))) (q (q (q (q (q (w 0x1fdc0058ecb1c6e 0x19546c58b75000e 0x1b943718e0d0a72 0x23c0a58cd8804f) (w 0x3d244698cc50246 0xb8c79b80e10be6 0x1a9c74881ff057a 0x2fa424584d10676)) (q (w 0xc600a8d2920d2 0x14dc37190a3004d 0x1a8c03c85390062 0x9e69480150092) (w 0xc630d86531f79 0x1b82053c5370951 0x282400a80a70062 0x4a018c049004e))) (q (q (w 0x1c3fb800b11ce 0x383438a85f91b16 0x28242a88d550062 0x5402480270166) (w 0xc616e8874804f 0x2c7eb8dd30026 0x3b2c6c580070fee 0x3a22053c3630a6e)) (q (w 0x1a9400382a91d9e 0x29c37080790ca6 0x72a053cdad06c6 0x1c3fb800b0012) (w 0x383429c861b1b16 0x34a405386e50dc6 0x9c6d68ccb002a 0x38342fc40158092)))) (q (q (q (w 0x36b400a80b306b6 0x5602480270536 0x2fa4415876f1589 0x2602024c1a5004f) (w 0x254449e890f1ab2 0x2c63b78974814f 0x113a05acbe91056 0x202c4cb40cb9916)) (q (w 0x39fa068cfed1766 0x25f44a6818b8592 0x2f9a0d2c90b1272 0x20ac0138bff0156) (w 0x12fc47e4027889e 0xcf405341cb928a 0x692124c951127a 0x12fc49842578be6))) (q (q (w 0x9a065c0cb0553 0x241c47d8557057e 0x425c12b81cb0196 0x9e00a86ed0dd2) (w 0x32e49884bb1259 0x39a441581230cf1 0xafc18c844f10e2 0xb2605c84a284af)) (q (w 0x244a171c4bb1281 0x15da1d0c9352132 0x2ffc395825706fe 0x39a4590882b012a) (w 0x17cc4e0884f111a 0xcf479b88210aae 0x7fc74883190742 0x3842458e8d17d2))))) (q (q (q (q (w 0x1bb4374802720d2 0xa2c4594027802a 0x354a12bc00f0022 0x28c21bfcbd31dce) (w 0x2af40b6817d011e 0xe861948f2f1822 0xe8e48f8e631f45 0x17cc6cb87ff17b5)) (q (w 0x12a6496891308d6 0x15fe47f84bf12ad 0x309a33cc1a1163d 0xb3c2fc46d78c3a) (w 0x133425d89028e2b 0x21d65cc88709017 0x1282167c075059d 0x22760b981370272))) (q (q (w 0x22ee003800b003d 0x8dc279856d1acd 0x8de29b86530826 0x246a4bac4bf12f5) (w 0x29ba501c8f9097e 0x12fc4be4a0997fe 0x20b46244a319216 0x24da523ce770fb6)) (q (w 0x29ae49c8b810c3a 0x29be15f8d9d1245 0x291c194827110e9 0x239c4904875857e) (w 0xe8c5358a6f10ea 0xafc7df43a39fda 0x17e45ba8a3f04e2 0x35541678329046e)))) (q (q (q (w 0x1bb437483a30aa2 0x3e2a1d1c027002a 0xca47a14875870e 0x362a523c93911cf) (w 0x15446aa82cf046e 0xb3c37680d0859f 0x5437480270746 0x14dc29c800a804f)) (q (w 0x247c609892081a3 0x365c5f58923122e 0x3fb44df882b105a 0xb3e00a86ed0dd2) (w 0xb841d1c5ab0d51 0x29be16888f894d7 0x15446aa8e0d0e29 0x29aa38ac29b06b6))) (q (q (w 0x29ae00a80270dda 0x1f0c3e980310f7d 0x1bb41d140318026 0xd8413643a3802a) (w 0x17342ec86e7045a 0x334c6a484f30ba6 0xcd437684a31e72 0x5437480270e2a)) (q (w 0x179473b47bf86fe 0x2b3c77981e3194a 0x1dbc3c082911d1e 0x1acc415882517fe) (w 0x9bc27a80f90652 0x22cc73084f30f4e 0xe547c58851001e 0x29ac38a837f0f7e))))))) (q (q (q (q (q (q (w 0x9c6ab81ab057a 0x3c623d3c0150dd2 0x383c2f287c391a6 0x128c00380ab013a) (w 0x1a642b68e5d0062 0x13d4773850d109a 0x14e436c884920c6 0x6ac19a87a70a6e)) (q (w 0x1bb453583a3057a 0x355c00a86e90e2a 0x3592018c027059e 0xc601880150dd2) (w 0x2c3447581911c0d 0x10f2167c0791e36 0x2e2c44143a38502 0xed4242858702f6))) (q (q (w 0x9bc21183931cf6 0x33d41bc82b30d32 0x2b3c037884b0a7e 0xa6c05c81ab066a) (w 0x8bc77384a31766 0x2dac3b78bff174a 0x20b45f58e591056 0x8424e84f5099e)) (q (w 0x8be7f686a90c22 0xde60138ea51e71 0x26944cf861d1f51 0xe8c1bc822f132e) (w 0x14e436e84e3211a 0x8424e82cf0a6e 0x3fb401380310d52 0x5437686e90c22)))) (q (q (q (w 0x6540c88f9c845f 0xd6c58682810ae2 0x1e9e5d98a0e8a7f 0x265c4938bef12a1) (w 0x13d434487a70fa7 0xe9c29f8f730942 0x8bc1708379072a 0x5437686e91fda)) (q (w 0x29a2117c0270062 0x143442680b90ada 0x3da1bcc49d0946 0xe9c1f3806f0172) (w 0x27415a40f786f2 0xf9e2518f39050a 0x13d43448ea70fa5 0x35242aa85cd20c6))) (q (q (w 0xe9c010806f0bca 0x227484680f707ce 0x14dc29c86dd0db2 0x355c38a86a9059e) (w 0x1bb40138031045e 0x31e207bc0150dd2 0x3ce43df83ef001e 0xc41178d570356)) (q (w 0x3c4c00a86a105c2 0x37d2167c02701ee 0x5bc47e43e79b4e 0x1e043888abd06e2) (w 0xca435988251062 0x249c63489508a7f 0x13cc07c853e8b9b 0xcec34485cd0a6e))))) (q (q (q (q (w 0x2714706841309ea 0x1a8478982cf07ce 0x1c5407b82bd05c2 0x1bb43748031045e) (w 0x1b9a00ac027002a 0x2c34140843d0b12 0x2cfa013c01506b6 0x3c3432b85911e66)) (q (w 0xecc52688348063 0xd8c7448b3f01ef 0xc678680310dce 0x8be39982d10f85) (w 0x2544167c55915e5 0x9c1178927133e 0x127425184f50156 0x1ba47f686110042))) (q (q (w 0x546658c5d0d52 0x3c7c5aa854a804f 0x2c34140856b056a 0x163415b422f86b6) (w 0x3ce41428d49013a 0x14fe00a86a90946 0x33a433587e50479 0x3de07b8e88847b)) (q (w 0x14fa2c4c2831f0d 0x344c166453f804e 0x14fc7b98c5d0d52 0x9e00a8027045e) (w 0x127479c843d0f61 0xb841ad82810f12 0x9b43089026845f 0x3c5c03b8a110412)))) (q (q (q (w 0x3faa104c00f1a2a 0x14dc29c800706c2 0x334c142809d0412 0x12742518f390a1a) (w 0x542c481ab0f12 0x17e204ec2e1045e 0x14dc29c86fb00de 0x15a472e8f8b0a1a)) (q (w 0x542c4829b161a 0x1a842cd420990a2 0x3cec34d86e50556 0x21d47c585690eda) (w 0x196469e422f90a2 0x14fe1d68e5d01a2 0x403c29f850d20c5 0x2144104822f0a6e))) (q (q (w 0x9e0138015013a 0x3b9c374887d1b95 0x320c4148dad14aa 0x3524586885d082a) (w 0x9c2b3864d13ce 0x3932013c0150b12 0x300411e409d913a 0x31645238fbb17fe)) (q (w 0x27458486e70c36 0x3fb402084f50156 0x31743c4849d0946 0x270a04ec027002a) (w 0x228c104c2710652 0x3de43f2422f8952 0x249c4cf890f1472 0x291c4d2422f845e)))))) (q (q (q (q (q (w 0x3ce43d8833b045e 0x13d43c48fed004e 0x317425180ab093a 0x376a117c09d002a) (w 0x27444985390082 0x190c508409d804e 0x10f41448f38847b 0x8bc353849d0dba)) (q (w 0x233c4a0422f813a 0x1ccc1328b25125a 0x20b44188beb0e22 0x269229fcd07099e) (w 0x13d429f81a5834a 0x9c3c4849d1fda 0x333204ec09d045e 0x195c366422f8dda))) (q (q (w 0x15a41c68dde8a7f 0x57468a84f30022 0x272366c0730dce 0x229a04ec015045e) (w 0x57468a84f3071a 0x1ba416647158dce 0x5411786a70d52 0x5b41b8409d813a)) (q (w 0x291c10484a8845f 0x9c467d87fc859b 0x42fc2358bdb0ab2 0x24f44b18927133e) (w 0x13d405582cd134a 0x1e2424e84a31fda 0x302404e82bd004e 0x847e142cd802a)))) (q (q (q (w 0x14342878e5d0c22 0x15a401a859c8953 0x1db63518fc30db2 0x1a8401088610c21) (w 0x12a437d876c8f4f 0x214429b8539201e 0xb343d380151f6a 0x34c19b476d813a)) (q (w 0x1db41f68f8b0ad2 0x214404e80150f4e 0x27600a8c09059a 0x14e480784a920c5) (w 0x27442880150a6e 0x15a43dd40d3859a 0x34c7c5800f0022 0x2741668027002a))) (q (q (w 0x295a04ec0151812 0xa2411b885d01a2 0x19342b38d550aa2 0x352a069c01513ce) (w 0x2c3c2528fb30142 0x14dc29c884d01e6 0x544f3864d0ace 0x377a079c09d01a6)) (q (w 0xf2c3cd8f7b04a6 0x159c7af853f1eda 0x1a42ee42cd8c9a 0x3cc587900f17aa) (w 0x34c16685370a72 0x9c04e85670c9a 0x1547404027802a 0x1a673784191a2a))))) (q (q (q (q (w 0x10f404ecf630939 0x3bac2028289022e 0x14dc29c86dd0db2 0x3ed401385a50d46) (w 0xfa2079c0d3002a 0x29a405f8405878a 0x37d2254c49d0a1a 0x12a41d3801f006e)) (q (w 0x6b236ec1870953 0x1b7432b8eed1e36 0x3ed406980f307da 0x9c00a85a51e22) (w 0x3b4024824881a7 0x2ac05f83f31e26 0x127425184f50a1a 0x1e2c51240f3857a))) (q (q (w 0x254419e85cc8edb 0xaf43b689a5127a 0x13d41ca8fed108e 0x35e442145cd8942) (w 0x249c4cf89510edb 0xb842aa8689141e 0x13d41ca85cd1a92 0x3fb40798f730942)) (q (w 0x16622e6c5a5108e 0x1bc2b58f87031e 0x3bac07983a70b9a 0x211c29b85390db2) (w 0x1ba47888fed01a6 0x9c00a85a50d46 0x5bc27788fc8b9b 0x1c446f4832906ee)))) (q (q (q (w 0x96c1248a251062 0xcd41ef822d01de 0x6240c781530b36 0x15ac7c381930b12) (w 0x184415e84a91d12 0xe9c68a806916a2 0x3dcc2508ee709ea 0x16944238fed01e6)) (q (w 0x28940cc80b482a7 0x184419a80a720e6 0x16741ef80ef0676 0x19647868ebf1522) (w 0x54c0898007113a 0x1a425084f51dce 0x3cc1d38f731a2a 0x3fb40698847057a))) (q (q (w 0x169435186e91e22 0x3ce2e68027002a 0x14fc77682ad0dcd 0x16942e680f30cae) (w 0x34c00a8027108e 0x319c1d088fc81e7 0x2d43c087110652 0x12433f88251062)) (q (w 0x3bc0d280a70be6 0x3d7c19d8a9102ae 0x13d4773884d0416 0x29425184a107be) (w 0xaac0c780350142 0x165c2cc83c5078e 0x16c42b3864d13ce 0x3c4426880d301e6)))))))) (q (q (q (q (q (q (w 0x1a8c3748847057a 0x5601380150b4a 0xafc03340279f96 0x26a201ac93b1352) (w 0x123a024c99d0bda 0x3732033cfc10ad6 0x143c37b40a195fe 0x29e143814e814b)) (q (w 0x2d61ae847d00dd 0x34e29b8539161d 0x24ea079d02d1351 0x26a4492894f1de2) (w 0x54e3758ab6829f 0x2a2452c84cf1fed 0x63e32c8a1a82df 0x2920d2c0750e29))) (q (q (w 0x92632686e1002a 0x1b1a1d0c7d7124d 0x308c6bd447d9a66 0x7f44fe830a891f) (w 0x1b22267c2870012 0x17e2180c3011416 0x367c3258649022a 0x13be14d82811e36)) (q (w 0x1a3410f822515bd 0x61c78b84f308a2 0xd6c2774451822e 0x14fe68c89f889df) (w 0x87e2ef821f0d19 0x4342179c90105e5 0x8da2c4c50f0c16 0x8de3298413143e)))) (q (q (q (w 0x41822e6c11309e5 0x13b4206810b18aa 0x1e222fcce6109d6 0xeac3c44689874e) (w 0x1bec267806e8e2b 0x1a2438a84191e0a 0x184429c8537004e 0xcbc1d589dc8d13)) (q (w 0x9c3c5c6c91e0a 0xd7434346898d12 0x1ba344c0150d12 0x40e23d3c5690ad6) (w 0x14dc34487b181a2 0x1a6a344cca70a72 0x342443c47bb8aaa 0x1f0e1e283928f7f))) (q (q (w 0x325a3e9c9ed132d 0x19e45a048498fae 0x29437146798ab2 0x3e32052c01506ba) (w 0x3fb46508f8f136e 0x21d63d387c290c3 0x13d443083610d0d 0x234e3d38aea9107)) (q (w 0x24067c78a0f0741 0x1a2428780151105 0x243e06890809107 0x220e29c85371106) (w 0x2e443080d51f59 0x13d400a888310f2 0x1a26344850f09ca 0x1b1c38a822b0c29))))) (q (q (q (q (w 0x2b5a30ac50f0d86 0x185424e83951f8e 0x19645d980270db2 0x160c4cb47158d12) (w 0xed452c89f70d72 0x1a7c1c988151036 0x1a6416a806f062a 0x2ac421e83a5061e)) (q (w 0x138c2728ee709ea 0x15e451290be8d73 0x2f4440a8a8514b2 0x2ecc30a8fed0d72) (w 0xe9405a46b989ea 0x24021d2c4e51dce 0x1c5427a86b9072a 0x18547f686df0c36))) (q (q (w 0x2ecc12880270db2 0x185600a86890cb2 0x1a262de8a231bad 0x14e429b86150f61) (w 0xf433c87988c2b 0x15e430e87370702 0x22d443b89951656 0x268c2f3855912fe)) (q (w 0x2a344ca4381863e 0x186c32c86990726 0xd74052843d074a 0x29627180151792) (w 0x41ca33cc6590d0d 0xcd449d88f30332 0xc7c1c0867906c2 0x2dac5f580a5129e)))) (q (q (q (w 0x20b44128bff0ede 0x26a43088aff1056 0x127427a8ee70a1e 0x2f2401383d10916) (w 0x5430a899d0ab2 0x26a48628b2a814b 0x133c18a8f050452 0x1bec087880700b2)) (q (w 0x19e20ccc5390a6e 0x2f2455280f30676 0x345c7b1819901f2 0xe5401383a70756) (w 0x5430a899d014a 0x34b475e840081e7 0x1fa43fe8be51f62 0x2a142428483077a))) (q (q (w 0x151430e8ae10faa 0x9cc07989950aee 0x13447b18199129e 0x15644bf88b510ee) (w 0x18544ce89a30bce 0xeac1d38395002a 0x3ce0528d17004e 0x13d42878a0f1351)) (q (w 0x1564052839501e6 0x5430a899d1346 0x3ce1ad83a2814b 0x14dc068800914d1) (w 0x17944f741998a72 0x3c1416a86c90d3e 0xa1c3dd839514fe 0x286c013849d206a)))))) (q (q (q (q (q (w 0x13ac00a849d18d6 0x22ec1f54229814a 0xcd61f683c10012 0x2fc19a86f70165) (w 0x143400a8a1b0cae 0xe82059c0270a1e 0x2b1a19acbb31fda 0x143c7f683351e12)) (q (w 0x8a4059822909ea 0xcdc84040b3814a 0x21e219ac4e7022a 0x2bec36e4337802a) (w 0x286c635865709e6 0xe06013801507da 0x267c4d28f6f1279 0x3fb44f78ca28743))) (q (q (w 0x841c08bb3072a 0x8a428780b30c22 0xd6c79240b3814a 0x143c05280150166) (w 0xeec06740b38452 0x18743ea8ae11396 0xcec4ca82710aee 0x25fc7bd893b1c5a)) (q (w 0x10fc22b8f1b0616 0x31ac1808f05014e 0xe541d3903516a2 0x13ac4f88a7f021e) (w 0x9c28784ed0f12 0x179c2ac88ed10ee 0x29e00a899d1346 0xfd43868a151431)))) (q (q (q (w 0x45427684f309ea 0x286c30d8657137a 0x544d489a307da 0x1fbc3448a18819f) (w 0x15643868a0f105a 0xc065ff8d848453 0x13ac1fa8a190fda 0x19ac233822909ea)) (q (w 0x265430e8d0f0ffa 0x179c05389a9019e 0x2cc4ce89a30ab2 0xf4400a848b09a2) (w 0x29a2053c0a5004e 0xd7459940b38016 0x10240368118819f 0x12dc792438180aa))) (q (q (w 0x294053850f002a 0xc21d1ce41093a 0x222c79c84a901da 0xf1434d828b0946) (w 0x9c41a840f0ad2 0x29c24e850d0a22 0x2941d184f31c3e 0x391422b8f7a8063)) (q (w 0x286a145c0110832 0x143414580311e2e 0x13cc00a849d0a1e 0x2122018c0a50746) (w 0x2ecc24e850f1fda 0xe3468a428b8062 0x110411443a388ae 0x265430e8be50dae))))) (q (q (q (q (w 0xc7c41687ef0062 0x268c4d4894f1e7a 0x143c7f6828b133a 0x122c268849d09ea) (w 0x29c01383d1002a 0x8a67b98d128063 0x286a145c031014e 0x29400a84eb18d6)) (q (w 0x2ff21f5c28b0062 0x63c3088021034a 0xc414580a7014a 0x40f47924401802a) (w 0xeac2008657167e 0xc41f58511014e 0x29400a828b031e 0x28847644401804e))) (q (q (w 0x3454034903d0226 0x100450d8657167e 0x29c0528015031e 0x9c01883ab074e) (w 0x63e1f585110516 0x3fb41d08da51449 0x34646358e888743 0x2ecc1d08a1b1d4a)) (q (w 0xa2c1f584f5031e 0xe5405380a5002a 0x369479e40a58062 0x268c2ac85e70516) (w 0xc41ca80a5133a 0x41e2018c0a7002a 0x14c42c8619082a 0x15bc1bc405580aa)))) (w 0x2e40cc8655109a 0x143401880270946 0x52c49d066e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,15089733908562725355524),(3,113261375897747),(4,113261375938718),(5,113262785314974),(9,1080970574069645424),(10,140204444442837),(11,136904634491092),(14,1117025214377279707),(15,106663500726409),(16,129758010237125),(17,1409189),(18,136903896236219),(19,140202431127752),(24,1148549862080078037),(25,7158165463548002844818),(26,76171477040503308071354388),(27,109414427410578),(30,11953868503918762827842),(31,1245321),(32,1638537),(36,1135043461243666541),(37,15089778950057228369924),(38,15906611389),(39,589330490434425815846331203746),(40,1914091971287842857),(42,343044507523974904447219818100253426688146),(44,13691617436),(49,2080827),(50,14942214005766452543494),(51,631419546256468263072937107602),(52,70730351788226114873671831),(53,762647537465734482853605343268),(54,106663500832914),(55,106664373272722),(56,113812473921682),(60,1049465171914481850),(61,76776087785532468828799038),(66,4686036005154961473596),(67,1040443),(68,6863008520378505814074),(69,210015244501023),(75,68727060938829),(77,129660319644891343849947155),(78,1053963273782337690),(80,14020642517381922398300),(82,9408920464112685326532),(88,1896084166358220836),(89,4868288397835219752685513246752914),(90,5172566636989929404695086582063266),(91,10182981046451145187346),(95,131955422773452),(96,116558434312338),(97,1144051209248342203),(100,117269973957713831009583108),(101,13423263798),(103,9408686257138100986029),(104,1148540515224412334),(105,77077802691067469337682094),(108,86871620378770),(109,100065759912082),(110,100066162573463),(111,100066162565266),(113,1135039063399309524),(114,1044962122310475815),(117,131955623329879),(121,77077249243705412815380663),(123,318542681399613903564864835070977213972626),(142,76472601789873624123146395),(146,3858156880637391879129872562009310750438457350),(147,1441185969377509405),(152,56628808704041),(164,8670969634171584471212),(167,9298276008123998077041),(168,1148554810351927471),(169,1148557009375420629),(170,828748103612006536),(183,1878139598783594588),(185,10805821596),(186,10805821592),(187,10805805208),(189,195720317820963),(194,1342132618984276011),(195,8634076146023695605907),(197,562997786136993817),(203,71032730672951778725888163),(206,1603350193397997645),(209,21104029887808696766092831246501593092),(210,631421359755932199252561453215),(213,1351842),(214,100067236438178),(219,1612358492499599401),(221,1612350795918204963),(224,10846928735012546469922),(225,10847144907794660253730),(226,14462706750640181534754),(229,12483493946),(231,1062978719441445059),(232,126455515504802),(233,8560329705973794463902),(234,96718677534442727338729509),(235,8053252101),(236,572019282264178729),(238,162730472685576),(247,6369414459848786694579663816376346),(251,6936818042713255731354),(255,1080990366889853040),(258,9408956496757122392251),(260,4612172457768437342228),(263,1342130966160039973),(264,1148521271623344298),(265,11807303349947962114093),(266,1039908021006457467783245512708),(267,732940295017623062850151153688),(269,25502392397),(270,128452353101016640017219620),(271,596759038729742039197922443437),(275,9445818464106941382830),(276,9335106464020656857274),(279,1441185969646010397),(281,1914091971288031279),(282,792373507637275007030577659936),(283,9408897943915122516155),(285,954876382378442836),(286,1148554810352263390),(287,208915598581789),(291,1715933587683541033),(292,631421964255730986167071105237),(293,7600896323567142019193),(298,1044962122311393487),(299,129205704016054),(304,68726389317673),(307,11216124826914795126824),(309,11879694508),(310,16107577518),(318,119988322814695694584037380),(335,2531625),(336,1144042955796766823),(339,210015244632155),(340,12214255641),(343,7047480482860056608904),(353,11363577185613335789593),(356,117111142949011),(357,77380661380294631497326750),(358,631420452950841981243602976950),(359,59380809031721),(369,109963645739066),(371,9445818463006825767088),(375,74962256289192570507952188),(377,52177918696914427649436388845980712978),(383,138553297895597),(384,1896136403697107042),(397,25568960553),(398,131954818023449),(400,77380144857966262831521965),(401,208915598368797),(405,25502392365),(406,4685981960860928131134),(410,4503242167704324496925909081800825),(411,140202431127704),(418,170430141227039),(422,589329282504779927391449628818),(423,17047683198),(424,1080992568865448047),(425,93696436745360302324047897),(426,2555776747748960717202868393869318),(437,69823805015482680128946338),(438,56629412683817),(447,999919528095088792),(448,66196252703304158041825426),(459,1387141674337247251),(462,69827377897575),(463,76776087785534669865943166),(465,8634076146023494377626),(466,5172566636989929404695086783488175),(470,112163609419970),(471,76775645018612311555809343),(472,572025877991710761),(473,986399931912011934),(475,25636626463),(479,12027664488512367419458),(480,1148549312122773662),(481,9298239977124063436882),(485,113263121064130),(486,126457260597442),(487,126457663250626),(489,25703719020),(491,27985068067),(497,954863183473573927),(499,72544109502069129197691016),(502,1148544913472184495),(507,175925820325919),(514,8560329696077854310595),(529,196819494387719),(532,1071986469458256035),(542,67405768890801585246396594),(545,13208364209366475874383),(546,38387564223372725196677199),(547,210015244394575),(551,208915598770235),(552,40047780601113116739883625595343839379),(554,136904835915988),(559,1044962122311262374),(564,1612349146651091011),(566,12396716465226540220488),(569,114912791199944),(570,131955422757064),(571,4686036005155095937084),(574,9445872497405590020283),(575,1878054926387961875),(582,419241834279339531873842320166084881203204),(583,1080994218401833146),(585,1085496718383702214),(586,828749203123650696),(587,195721459228713),(597,28253503523),(599,169341434658875),(602,116556622078036),(604,1143983582168858731),(609,130305551278274),(611,1585318752055590943),(613,1638521),(615,9408767322481753350302),(628,70729318639943150436868250),(631,77077913330995664241746093),(640,128650444652630),(644,533621239635708683153523776462564964302854),(649,77078208564475834859372702),(650,508967238213738569),(655,8855491107653075984456),(661,5152311451789907329214400867582106),(662,14315177848892333588552),(665,1860056472676393039),(666,855786745887121574),(669,17047478490),(671,77077876491556762013655195),(673,209465488687166),(674,486442641329258546),(676,8892402629447102455981),(677,70729171052474814881349786),(680,1148547112294113455),(690,4694479746510526752110777851896885764899782660),(698,231451358846998),(703,13423018056),(708,9335110967620284145837),(709,1715905546915610656),(726,93700901641122298884218921),(727,116562058395806),(731,68725651234857),(734,1459212463790161989),(739,563010433473806374),(742,999919527356784787),(764,72846562340428466511110303),(765,1657393389933281325),(768,131957099708502),(770,8892389109851255054537),(776,138554573168874),(777,1071985916682657955),(779,138554371817629),(791,15704342601),(795,13208440770560141221967),(802,16913113277),(803,11438125340071033815102),(813,1144046262788374758),(814,112161730027669),(826,83568722780200),(829,1153061708514549950),(831,1711499812279394396),(834,927851486079336520),(835,9408974521053518610622),(836,3320792278522405650501),(840,1144027566728003710),(843,237501088940082),(864,1153061708312797359),(870,5172603779120559642254789219631263),(892,14351864145614343290884),(893,990912328102273171),(894,14499438098204019703812),(895,1769969080590188548),(896,14647012050793696116740),(897,14794586003383372529668),(898,14942159955973048942596),(899,14794631044877875544068),(900,15089787958356128956422),(901,1148557009912447198),(902,1711436585461702748),(903,19932323896),(904,3547457),(905,3514721),(907,3252489),(908,14315015698961427202052),(909,14499483139698522718212),(910,14610163604140780027908),(911,9372026984762365960366),(912,14942204997467551956996),(913,233103042428978),(914,14351918195407746891782),(915,11437553315291949621270),(916,14610172612439680614406),(917,231453774987314),(918,235302065684530),(919,15436775526),(920,3514715),(921,1638440),(922,3219733),(925,1715923141249335328),(926,1080992567657349204),(927,3186971),(928,3219739),(932,3252519),(933,3285287),(937,1135007170179334207),(938,9408924972110828871846),(939,3547433),(940,3186987),(941,15704342613),(943,66524480495657),(945,1153061707239121071),(947,1445688469493268500),(950,62129588101161),(951,3449141),(954,3547445),(955,107212853936277),(957,3449143),(959,8781708649257691013290),(960,3383611),(961,3416379),(963,3383643),(964,139102919499972),(965,76473265944740415049113787),(970,1724912746170351648),(971,3416411),(973,1148547113099509926),(974,995399983804268701),(977,1603350193733214249),(979,127008828154002),(980,3219787),(981,12212041833064035303428),(983,229254751731762),(985,77078319217912082282799267),(987,3449173),(988,3383639),(990,96722921060251597363707960),(991,136354207539347),(993,8523413686633763471555),(996,8892393622247377756318),(997,4685968442364458041376),(999,34156139324222143325405216),(1000,233653603721286),(1001,14020660535082188488806),(1003,66527702040617),(1004,1071985918628880557),(1005,3481957),(1007,34156213174254881468768297),(1009,1896075923175522342),(1010,195720653922345),(1013,3416427),(1015,3481963),(1016,72846488485888830205403332),(1017,623994324020018706716565299404),(1018,5172628540037113112642078031437944),(1019,113261375897640),(1020,1053948976305422442),(1024,1067475172176011466),(1025,169340227240038),(1026,227055728476210),(1028,1135013769598091388),(1029,1245257),(1030,113261375897625),(1031,113261375897752),(1032,117279824591106785948073988),(1035,140754200199351),(1036,13577884630819095298150),(1040,4169428064409286533161),(1041,1441184869328953369),(1043,17047289982),(1044,1071985919098699949),(1049,4685954936513512489010),(1056,11806425146921314607145),(1057,20670013481),(1058,1053942375476830249),(1059,136904701452472),(1061,1603418372179566597),(1062,71939757254721205549359317),(1064,13624737989),(1066,1387177408666730537),(1070,8781690634857503539346),(1074,508966135682007081),(1076,1148554810352296126),(1078,136355146301539),(1080,4612172440176251256852),(1082,69822919472681903826788498),(1084,2031768),(1086,76171182144862936817508547),(1087,126457260212326),(1088,11438017255881013116984),(1090,8043654203535315148893),(1091,106663500726393),(1095,8781713157805590323373),(1097,14295793821),(1099,1135026967160651972),(1101,1080993118420090992),(1102,14295507102),(1103,119855156797526),(1105,12215058489),(1107,1071984270166769859),(1109,122607761547410),(1111,7859249836836194402440),(1113,15772180658),(1115,1148554810351902895),(1117,927837191622869129),(1119,13209012797537443102790),(1121,100067572039847),(1123,170432825581606),(1125,210015244574799),(1127,11806479219253901189161),(1129,8781695141204634919058),(1131,1396146674501730326),(1133,120960574890179),(1135,981897980142665818),(1137,89620667891861),(1139,68725651202068),(1141,1148520721666203814),(1143,10920801280799883427865),(1145,169328817659940),(1147,169333179736100),(1159,631416825730589197251181166713),(1210,15704342553),(1239,69520245232862934485647510),(1240,2031828),(1241,1071986469458452675),(1242,10201251913),(1244,14462598659850004201478),(1245,1582191371073917402547305542893572),(1246,1117005968963780728),(1247,25502392428),(1248,25502392433),(1250,1148547112361484495),(1251,139104127639708),(1252,34156213174254881469030473),(1253,3383607),(1254,12214509622),(1255,16107765872),(1256,1541626551262151142884897198227460),(1257,209464213692457),(1258,1062978719374139562),(1259,14124589081765993300745836561944330244),(1260,1612350796187099174),(1261,1582216129875072045039775274549252),(1263,140754468692181),(1264,1387141674538827812),(1265,1139541013624758459),(1266,139103053766828),(1267,15772475570),(1268,1396148323836420118),(1269,93695551328666912121307177),(1272,999920078253678739),(1273,66499000599488435621978266),(1274,8154316667325106069658),(1275,3481959),(1277,544968544019169300),(1279,1148557009375445199),(1280,195726290993188),(1281,1245224),(1282,140754468577483),(1283,13245014472893621649444),(1284,1896084170183860260),(1286,15052921508301967499330),(1287,563012082405703748),(1288,1148554810352320734),(1289,1342104578082299938),(1291,139650191056955),(1293,9408974521053518610654),(1294,1630365194897940522),(1295,1071985917487964323),(1296,1040435979809480854),(1299,76170997623371307947630762),(1300,195720318345252),(1301,3383655),(1302,9335110958272690364570),(1303,563000534916071460),(1304,16107372656),(1305,116554340130821),(1306,120960574791837),(1307,169328549183493),(1308,1441214007326613529),(1309,1144050657008746559),(1310,195719982514212),(1311,8855364992571938938989),(1312,208915598630972),(1313,3383679),(1314,441390150904635428),(1316,544966344593145876),(1317,14094393464879741657182),(1319,1044962122310926447),(1320,210015244476475),(1321,33249260510079333622497321),(1322,1148554810351870127),(1324,3416445),(1325,3121529),(1326,1153061708514517182),(1327,227057674862686),(1328,463915845555732521),(1329,3481897),(1330,208915598639163),(1331,1860115304400543806),(1334,169883070087230),(1335,10201014296),(1337,138554371448988),(1338,1612349146651091017),(1339,544992184458739750),(1340,8781713157805590405283),(1341,3449209),(1342,2629943),(1343,120960574922953),(1344,1391674411291320345),(1345,139104396091548),(1346,3416421),(1348,3416373),(1349,2629941),(1351,139104932995303),(1352,113262516822174),(1353,1153061707843354831),(1354,2924841),(1355,210015244443710),(1356,1148521271623344282),(1357,1612358493171146790),(1358,196819494158374),(1359,196819964190790),(1360,1612358493171146822),(1361,3121461),(1363,1720444884227842110),(1364,4612100382582213328932),(1365,210563725353028),(1366,3449129),(1367,113261375971486),(1369,16712007737),(1370,208915598811228),(1371,1153060609002791125),(1372,8634067138824910708922),(1373,71939794188723605458084010),(1374,1414199006632304666),(1375,598023),(1376,10201260072),(1377,9187528014428355788997),(1380,1053944574970282042),(1381,210015244501047),(1382,25502392411),(1383,169340226551867),(1384,210015244443703),(1385,1148554810352296158),(1386,139104059367485),(1388,119860995530845),(1389,210015244476471),(1390,128651249950725),(1392,495455339551440964),(1393,1085496716369977517),(1394,7859114700806605160595),(1395,563012082405703716),(1396,9445872496305608679618),(1398,231454110531634),(1399,1117025214779031651),(1400,1153060609002741948),(1401,59380205051945),(1402,470968576149796767899684002923542193684484),(1403,113811936993429),(1404,631424381664594305662957502622),(1406,25502392412),(1408,162731479343121),(1409,175925820317728),(1410,990909029164490907),(1411,1441182670775517215),(1413,170428463505430),(1414,15168135351),(1415,8781690634858308944030),(1416,5111756545775210326091619905093795),(1417,127007821717699),(1418,38387453335714659312222246),(1419,208915598762044),(1420,136355080093915),(1421,13208332681418425950249),(1422,1441214007326761001),(1425,8634067138824910356628),(1426,1657386792527667248),(1427,1657386792662171721),(1428,57430913249740348168913048),(1430,210015244632151),(1431,1720444882952609847),(1432,11438017263577863733320),(1433,7010609527555859275949),(1434,76171034336690728240234658),(1435,486442641329111076),(1436,1053968769662468258),(1437,1148557009375559900),(1438,1148557009375559868),(1439,4746633558828223189341617905713308),(1441,1071983718196240547),(1442,141304291786877),(1443,1148557009375518942),(1444,140754602934383),(1445,1139532766214004938),(1446,1720444884228071518),(1448,128656686538949),(1449,1657386792662171689),(1450,10403119255),(1451,1548453),(1452,2031623),(1453,1387141674337378324),(1454,114854963468408778415644764),(1455,68727060521001),(1457,172627486793754),(1458,1612349146650828835),(1460,1071986469458731210),(1461,3449191),(1462,3137895),(1463,3137847),(1464,4685896363877215911974),(1465,13208364209366475661353),(1466,1035941175671111782),(1467,579387977797812130688010534940),(1468,7748737161489540230007468514304082),(1469,846779546229661850),(1470,626468994619286449688080244892),(1471,572015983461122086),(1473,127008827916394),(1474,102266125508775),(1475,77380144857966262831407275),(1476,72241988714110318246510746),(1477,195720318345257),(1478,131957099831405),(1479,14295400517),(1481,7464719093149618163168518513033264),(1482,140754602025023),(1483,8117553791813754970268),(1484,14294753301),(1485,12765845008632473411666),(1486,846779545692692634),(1487,1612350796187099206),(1488,1720444884026613847),(1489,1387141674337452073),(1492,563016481123303480),(1493,8892389109847899226268),(1494,4686036005156035477596),(1496,25703719004),(1497,15705358435),(1499,855786745484230699),(1500,3137905),(1501,991249),(1502,8670987650768714547362),(1503,4612100382582213328937),(1504,195720318378052),(1507,8560226112736803233988),(1508,9408956492909703970936),(1509,169328146489385),(1510,1387163115082678308),(1512,3080313),(1513,999919528095088794),(1515,139654084772026),(1516,131948711075880),(1517,1657386792527724585),(1518,115461787800176897257627742),(1520,71335294326897291684176051),(1521,1135007169977983033),(1522,13355951675504417628234),(1524,12483739699),(1525,3481969),(1526,1724940787072499760),(1527,59380540596265),(1528,1630365194897940554),(1529,71032767728592055201939643),(1530,1657393389933281360),(1531,230905831325756),(1532,8634076146023695310995),(1533,563000535117389846),(1534,77077802650513079706960030),(1535,3449189),(1537,4612194985665668808784),(1538,1153061708111864030),(1539,1153061708514156719),(1540,140204444623079),(1541,140204444623080),(1542,1396148323836420134),(1544,1414199006632304682),(1546,13758865594),(1547,139103053717676),(1548,66524480462884),(1549,1076488965346123938),(1550,1720444882482872351),(1552,2292105426830165765949484571869188),(1553,131957302050973),(1554,2287666511907308044329),(1556,4612194985665668538409),(1557,1139540463734972629),(1558,981901272838471763),(1559,1736904),(1560,905331286368460871),(1561,1058450378654703779),(1562,8670825501939333439642),(1563,1720444883825385559),(1564,1720444883825385563),(1565,1044962122311000235),(1566,208915598770267),(1567,855787295844130979),(1568,9187518994584381759684),(1569,1053958868621434964),(1570,1711436585461702747),(1571,4686036006805235810396),(1573,77078319217912082282799263),(1574,1144016572148334655),(1575,25502392349),(1576,1067481766225600674),(1577,9335110951675620638893),(1578,132507057873052),(1580,1135039063197188206),(1581,1062978720179642575),(1582,136905372786872),(1583,569483248557709473859642834972),(1584,1139532216458059970),(1587,175926021685273),(1588,508940846713208873),(1589,131407344656581),(1590,1135039062928777302),(1593,732933047292462043987299467300),(1594,1144042956669296749),(1595,210015244501051),(1597,1585318752055590937),(1598,8892402629447102578844),(1599,1017936125225369795),(1600,8892402627248079315142),(1602,16107118704),(1603,8892402629444485013660),(1604,2089303612203088261587729672962052),(1606,1058450378587398298),(1607,1144034160576274525),(1608,1053942376752324662),(1609,873798943896707223),(1610,279798931323641768027426439172),(1612,1117012562744901725),(1613,15436030054),(1614,11437260581316170539046),(1615,17047437407),(1616,12214804537),(1617,25234423929),(1620,15435849814),(1621,170980971003954),(1622,14630469717),(1623,210563054059575),(1624,15347943297296510533668),(1625,696360),(1626,14647124667723489001476),(1627,12482945082),(1628,14228602938),(1630,16913170556),(1631,572011035054719035),(1632,140754200355017),(1633,1703910586891928834940339568640004),(1635,14315051718962084749330),(1636,15121510078609214046209153087049875460),(1637,140754199961753),(1639,228706942173243),(1641,10403119253),(1642,16912449657),(1643,25233924137),(1645,572019281391738921),(1646,208915598630971),(1647,3137857),(1648,572004985593102361),(1649,995415378645057725),(1650,1153060608599883932),(1651,38365611197765780921311502653806152128594427559940),(1652,111230030895653536008077418),(1653,14094370921041806483550),(1656,11806425148020893351977),(1657,584378731273521082861220241595),(1659,1878054926790713394),(1660,14631370842),(1661,15385543878074224230436),(1662,139654083772511),(1663,7858857964835009085476),(1664,15385543878074224230441),(1665,8855509136350269907053),(1666,138554169589859),(1668,120960574496915),(1669,20871340073),(1670,1603343595455750185),(1672,13135468948544085753892),(1673,139102919499924),(1674,8634076146023695663258),(1675,128657827389637),(1676,1080995317913796767),(1679,139654889177183),(1680,17046683721),(1681,1148548761762848943),(1682,195720318058537),(1683,14094366441082954178654),(1684,1153060607526346938),(1685,13355938164155175510058),(1686,202317723713613),(1687,136905372541112),(1688,1878059875398467634),(1690,169328549060628),(1691,1333096278779019272),(1692,15704285270),(1693,1603340846676647972),(1694,8781690634857772146863),(1695,139652204838995),(1696,120960977551519),(1697,9335110967619613073595),(1698,4169446102448839639090),(1699,227056332455986),(1700,15168102547),(1702,9150639029325103300719),(1703,15704465514),(1704,12765570287405265018909),(1706,15772115107),(1707,15772082339),(1710,175930383753241),(1711,128106796474565),(1712,136347495653459),(1713,138551887888471),(1714,16913072252),(1716,202317723713553),(1717,1715933587817988176),(1718,508965587268288553),(1720,572019282264440900),(1721,1053963273782337688),(1722,13624737991),(1723,231454781825065),(1726,140204713124072),(1727,11806425148020893351983),(1728,14056842373115293614154),(1729,131949784834088),(1731,8892389116999288766630),(1733,1135020367473262716),(1734,8855513644349823500479),(1735,1896074820777869348),(1736,3023205),(1737,508967238280994857),(1739,231455587139625),(1740,9445872506752915439803),(1741,4612194981814089474089),(1743,855786745484386458),(1744,17047388286),(1745,170980635459634),(1748,990912328102273181),(1750,1153061708111470767),(1752,14966595740),(1753,120960977592474),(1755,563003835195998267),(1756,113812272791734),(1757,9187528014427953094850),(1758,1080990361856073814),(1759,10920981429183024775204),(1760,1751954682080706564),(1761,72846340961487381033566370),(1762,1004406083547381919),(1763,11437553313642615029798),(1764,13577704460437869674554),(1765,8117553797862142804154),(1767,227057674731575),(1768,106663500767381),(1769,927837191354384408),(1770,138551150084245),(1771,1486237360290619461),(1772,7748737179928536990979777603788882),(1774,117572721930475793989894150),(1775,71939609680754869359984802),(1777,4612100382582213328916),(1778,1135029166586626245),(1782,1657386792662171695),(1783,1144045709810909342),(1784,21542969436),(1785,8670825501388973662362),(1786,8855482103757322895496),(1787,1711436583985127484),(1788,1441184869865873447),(1789,873787397950283845),(1790,69520245214845787197161622),(1793,176480005750844),(1794,563012083211141161),(1796,8486331036855090561174),(1800,120960574529689),(1802,4685914397519326462002),(1803,8560194518261319639049),(1804,1148538865956937887),(1806,1720444883556819023),(1807,16107839691),(1808,1333096279047479334),(1809,9298239999120672194769),(1810,837769594772381754),(1811,1153061708111863998),(1812,1062978720179380399),(1814,16644489273),(1816,176487052132411),(1817,119860593516741),(1818,23891640325),(1819,927841590474686518),(1820,8560329705973458952358),(1821,1896052830545313828),(1822,1153060609002799291),(1823,3137883),(1825,8117526766917455691931),(1827,68311909709049317496742046),(1828,8560325192478562525320),(1829,1148557009375428795),(1830,6789221562228831101064),(1831,15167840403),(1833,126459072594119),(1835,13577884604422763151418),(1837,139104932995304),(1838,124808261599429),(1840,1058467972988494019),(1841,209465354584105),(1842,8389492777),(1843,136904768413849),(1844,563009331009085466),(1846,1387141674337493012),(1848,1153060609002922204),(1851,195720318345284),(1852,169333179736105),(1853,563003835665760306),(1854,113261375897751),(1857,1080966173539803194),(1858,52178243255081260601996605983754985491),(1859,70126183976784384342171844),(1860,8191340768108593004690),(1861,860289795624386711),(1862,1491001),(1863,12482723877),(1864,8855473085561676210234),(1865,4612172461069388365874),(1866,9372026955617991974970),(1868,136905372803284),(1869,13208440772759500021833),(1870,8670956116225205797063),(1871,572015983460802601),(1872,572025878461775931),(1873,572025879401316414),(1875,887277853652828252),(1876,8855365003568129228912),(1877,38387453497865138430525490),(1879,435580206647270394557213524506863172894724),(1880,11879694507),(1881,4686036004055584309303),(1882,571994493996662073095202496662),(1883,14027415752),(1884,8670992119180412764308),(1885,6491123774564630662586285318012960),(1887,1148544913472209071),(1888,107212988154007),(1889,932356736383549611),(1890,119860459299015),(1891,71939794188730202729169068),(1894,8670969634170376511647),(1896,4685968447312394436646),(1897,131403854700706),(1899,1135039063399309484),(1900,9335124487216131555484),(1901,9187518994583979081924),(1902,1144046262788341919),(1903,1144046254264148023),(1904,130306423758996),(1905,633902376736029476273035395222),(1906,140754602672223),(1907,121510733455532),(1908,9335137999664885350570),(1909,8781695141206715383966),(1910,9408884439712907468966),(1915,8634080632029593223327),(1916,120960574849045),(1917,1139532216055341243),(1918,1148557009375371451),(1919,100064081657919),(1920,145655974592827369775372087065332959723524),(1921,9298239993620898750576),(1922,139101912670395),(1925,208915598811227),(1927,4612194984563808100400),(1928,140204444623049),(1929,136901614297225),(1930,2287666511907308044324),(1933,1148548761762881719),(1934,1148549312122437783),(1935,9408879910273146044591),(1936,229256563884123),(1937,127008827957394),(1939,113261375897686),(1940,17047175294),(1941,9445818463005819003055),(1944,572019281995948105),(1946,1148548760756347070),(1948,117111142940818),(1951,124809335447747),(1952,1720444883556876335),(1954,970579147049783329211019296774),(1955,175925887434769),(1957,1720507014486941758),(1958,62129789820969),(1959,1139534964834451639),(1960,5213205737435330040287445438906521),(1961,74960559008592154598883490),(1963,70125519893996081396629640),(1964,105015575634082),(1965,11806461204855593074729),(1966,14294949957),(1967,1148547113099706558),(1968,70730388686225010020884666),(1969,1053963273782206618),(1970,12215083159),(1971,842270998262964375),(1973,267897727120140612170597113742653769388235147372969988),(1974,8670969634170376544442),(1976,120410818715801),(1977,8634062631925674623125),(1978,1603413424443408452),(1979,1139540462862434491),(1982,1736856),(1983,195720653889581),(1984,172627285237786),(1985,8855473066866287550488),(1986,226503422304292),(1988,1603389776487792676),(1993,16107864176),(1994,76171071234683574798221466),(1995,855786745484419246),(1996,76775645036653097337471014),(1997,140754199953560),(1999,314470925933199236249644580905),(2000,8634112170970812768340),(2002,1135033562149388356),(2003,1053968768856744022),(2005,1035896641356087355),(2007,66195846807381092649484442),(2008,13355938164705535516714),(2010,15503679651),(2011,76171071248199321818316956),(2012,9298240003514221715480),(2017,8560329705973794521246),(2018,1697985717815189572),(2021,2031816),(2023,102265185853589),(2025,1139539913106489517),(2030,990909028493410459),(2031,139654620708959),(2032,1062978719843868847),(2034,1053958869426716765),(2035,9408902456311715061933),(2036,25233924182),(2038,138554573144173),(2042,120960977461407),(2044,122608030015637),(2048,17047478447),(2053,228706942173246),(2056,128656283467882),(2060,572019282264383556),(2061,12482846778),(2064,13423296570),(2068,94909827262544455701856282),(2069,8855473085557985108026),(2072,594283158134536328401124917446),(2074,70730351792736861527957666),(2078,1053962722549948575),(2081,74961001748459373261471890),(2084,510086308730547715104307994665),(2089,113261375897721),(2090,12214804534),(2091,113812474093747),(2092,77078171589916297077833886),(2097,990912328840593594),(2098,544994935116955704),(2099,8707921672961711890605),(2105,8707723493685574607012),(2106,9187564044324349452482),(2107,8781713157804248031390),(2110,9408902456310104449197),(2111,76171477301772564833435716),(2113,1062978719843958959),(2115,106663500800151),(2116,128655343738986),(2117,131953878622320),(2119,138548666662999),(2123,16912679036),(2126,1035927976698961979),(2127,837753099413692474),(2128,109963646271546),(2130,169340897722427),(2132,11806997171144401313846),(2133,8523251547150365376687),(2134,76776087785532469634416786),(2135,13577312604388932247593),(2140,1035927978377003071),(2141,1144046258962169919),(2142,508965587268329513),(2143,16912449573),(2144,1053942376886517823),(2156,14094393464882962882654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2266840 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x143c00a86551435 0x312c05940a78062 0xc401382370f66 0x53e0a789a28167) (w 0x328c40d87d11935 0x20a415c861b029e 0x4420a8f6d03a2 0x3b41da83cf1ca6)) (q (w 0x2fc72483e901d2 0x104c74440bf80f2 0x2cc05f80e980ea 0x3b9c01380150946) (w 0xc4124850f0a1a 0x3ce4052849d014e 0x8dc6258006814b 0x2ce1648878814f))) (q (q (w 0x234a052c015014a 0xd34069885d07ba 0x14e429b85670c9a 0xf9c83b801e817f) (w 0x271c36180210db2 0x2fc29c85371ee2 0x143c0138031074e 0x34e00a80a510f2)) (q (w 0x15443d988871791 0x2fc2d440ed8a6e 0x29400a8031074e 0x39dc3e9418f804e) (w 0x179440a8a8514b2 0x355c0a78fe71946 0xf9c00f856f0012 0x3dc402c818f0333)))) (q (q (q (w 0x3b429c85370756 0x9c1d380bf01a6 0x5401880a5072a 0x357c1a640bf866e) (w 0x19344e28ff503a6 0xc41248f5f0ace 0x34e01383ab074e 0x3b602c85890231)) (q (w 0x3b40298f7106fd 0x29401383ab0062 0x3b605f850f09da 0x2ac71689fb05dd) (w 0x2fa418a850f0942 0x1b44e38d570d92 0x13b407681150216 0x34c1d380310a1e))) (q (q (w 0x5401380a5017e 0x15443d9904281db 0x63c03c8198831f 0x34c1d383950062) (w 0x16400a80ed017e 0x9c05283ab1ee2 0xc7c85f418f866e 0x155c2bd89fb1d1e)) (q (w 0x20545428ca117d2 0x2ad449141999946 0x155c2bd81a7217e 0x2ac25084f50517) (w 0x2a1452c87d30332 0xe540a78ca3102a 0x312c05f80d3002a 0x63c0368d5701da))))) (q (q (q (q (w 0xc401380a5074e 0x34c11b80e881a7 0x1efa05fc031017e 0x34e00a80bf0a1e) (w 0x3a64a68a0f12a1 0x1f6c416844f17c5 0x35407490650aee 0x159c2f28ae520fe)) (q (w 0x213483e85550d32 0x16427a84e509c6 0xeac1ca8f711a12 0x14e400386550aa2) (w 0x34c0188537017e 0x3a600a8027014a 0x21e2076cd83124d 0x167a074c01501d2))) (q (q (w 0x3fd454881d31abe 0x3d7c2b3864d138a 0x9c1d580310492 0x63e2a880a6829f) (w 0x34c00a80e91435 0x92601886550333 0x2a1452c828b0fa5 0x13b427a8ca3102a)) (q (w 0x66432980070226 0xc405f818f20fe 0x3a40a7839501a6 0x2961248015014a) (w 0x194c2e985cd000d 0x9240528a1b1a92 0x3a405f8031002a 0x724037403181a6)))) (q (q (q (w 0x2312052c7c30eaa 0x29dc64d40bf9602 0x26a4024887081a7 0x3d405582bd01a6) (w 0x1a341f08f390946 0x1340d7801d076a 0x9bc43a8393062a 0x22ac18782590d32)) (q (w 0x3cc0f9843d074a 0x54c013801506ba 0x9a427184e50c96 0x34e018849d1dce) (w 0x3c2052c7a70149 0x5bc40a40e985ca 0x3d627a80f397a2 0x1244ca8bef1249))) (q (q (w 0x3d607a8113929e 0x14440a98db101a6 0x127427180a5002a 0x2f22052c0270062) (w 0x14dc00a80a5121e 0xf9472640a58a72 0x9a40e3868d05ca 0xce46d88b110042)) (q (w 0x133c08781fd14e6 0x14dc0a9801506ba 0x9c018864b0a72 0x53e45580e881a7) (w 0x1bc68b80d320c5 0x2947b18027074e 0x71c14182ba81a7 0x34c43c416f86c2)))))) (q (q (q (q (q (w 0x71c12c40d3802a 0x53c43c418f86c2 0x9a40f8818f1b62 0x34c2888ee70936) (w 0x54018864b00de 0x416401380a5074e 0x29629c8537002a 0xd7418686450831)) (q (w 0x54c08b86fb0512 0x2ca069c00f0062 0x3d82059c0a5002a 0x29400380b301a6) (w 0x72059c5370a72 0x16dc4d4401d8b46 0x540798925129e 0x1c00780b509ea))) (q (q (w 0x29400685370a72 0x296059803102a6 0x13b4373835d1c85 0x294018864b00e6) (w 0x24ec71682088167 0x1b9a05ac9a90092 0xc4052864b06ba 0x3ce079811281a7)) (q (w 0xe8c45384f502a6 0x3a2420c85110232 0x143403980a501a6 0x7432580770166) (w 0x44e00a80270062 0x21e408cc17301d1 0x2fe468a8fcf029f 0x34c6918113001e)))) (q (q (q (w 0x1cc32580b30a22 0x5401880a500ee 0x34e2378bc68167 0xdc45d8471115d) (w 0xecc06980090832 0x13ac27689f1022a 0x63e1af86e68227 0x2c4de83351a29)) (q (w 0x1a7c52d80a08333 0x38b405580b519aa 0x13d40a980df0232 0x44c77384ef0a22) (w 0x9c00a801d0166 0x13ca050c0a50062 0x2d60c3811701a6 0x1b941d1867d07d1))) (q (q (w 0x4541af818f09e6 0xc400e80b50142 0x21e40528015004e 0x190c74340a1802a) (w 0x57437286e70cfa 0x13b424f80d31f9e 0x54013801d09d6 0x2d60508031014a)) (q (w 0x3ca069c3a309e5 0x740a98bfd034a 0x2cc05280150062 0x9c05a84f50142) (w 0x69632180f28227 0x5401881530226 0x44e05a84f50142 0x11bc1f483c701e5))))) (q (q (q (q (w 0xd8c0d286e6838f 0x54c08981c7167e 0x29400a8031003a 0x144427a80a10166) (w 0x28601380b50a1a 0x2ce16a8fc50d3d 0x12449d82710069 0x4640558fa50166)) (q (w 0x4540878f6510f2 0x13b44f88b5100ce 0xc40a9801d09d6 0x9c0508395002a) (w 0x114201ac0a51e36 0x3d9406f82891f2a 0x53c78d803102a6 0x1444773849b031e))) (q (q (w 0x29400e8f1b006a 0x2841d580150062 0x4540cc4035804e 0x192427584f3030e) (w 0x5401a8c6b0c96 0xd605080a50062 0x462033c0a11572 0x2b92059cdb900d2)) (q (w 0x139c77680f70562 0xf9482b846301e6 0xd841578b3f07be 0x1b9c81e81730166) (w 0x54018801d02a6 0x9c1d583a7014a 0x144427a80351ee6 0x19e19b80a100ce)))) (q (q (q (w 0x190c63580f509d5 0x54c00a803500ce 0xd605080a50062 0x1ecc05380d1110d) (w 0xd40a987f50aa2 0x19e29b80150062 0x2b8c5e4824b1b15 0x19c24e8ee709c6)) (q (w 0x54018803502a6 0x1ba033c5390a6e 0x21e46848f711756 0xe9c29c8035002a) (w 0x286018802700ce 0x5429c853715f1 0x19e0138067074e 0x28477384e315c5))) (q (q (w 0x19e01a803100ce 0x1dc7af856703a5 0x1cc7ee40a180e6 0x19c27680350aa2) (w 0x9a43e48b34814b 0x14447738c5503ea 0x54c0398551014a 0x26f2052c031006a)) (q (w 0x18f42fc80a7a0a6 0x5405280670062 0x1b9a059c035138a 0x8dc6258eeb040a) (w 0xc431e8153002a 0x11bc209821e816b 0x3b9c2888c55014e 0x7405280b30c7a))))))) (q (q (q (q (q (q (w 0xd400a80270062 0x21e405c80e881a3 0x1b9c0ab83631d16 0x7405a80d100da) (w 0x2940338015004e 0x144462a84290fb2 0x3b9c01880350c7a 0x123c36140158166)) (q (w 0xc54479401d8d8e 0xc600a89b0804f 0x15642f38af31231 0xc4012896d1286) (w 0x1db44894035802a 0x179c19e886480cf 0x12cc48d8931062e 0x1a6478f40a5996e))) (q (q (w 0x2940e682e10b32 0x19646178f7d0b4a 0x2ce6c88b24814b 0xc401280a5002d) (w 0xd43ad8035002a 0x1d7a01ac0151f26 0x302400b40a5862e 0xd600a80350062)) (q (w 0x1e6c2f185a51d39 0x14dc129824f03a6 0x5c2b386550a72 0x2d7c48c40b5802a) (w 0x15444a1896f12e6 0x2d471386e902a2 0xd40188015002e 0x420c76b8b9681a3)))) (q (q (q (w 0x3c7c20a87d900aa 0x169435083cb1a92 0x14dc0e68d3d0b32 0x159c32a85510a72) (w 0x2d471386e902a2 0x246a02ac015002e 0x12cc498897d119e 0x179422788310e22)) (q (w 0x32f42d28c3b0bba 0x34402a8c2f196e 0x2d40a88e270dd2 0x195401880170ace) (w 0x16bc00a80350aa2 0x15600a85370a72 0x3a2205ac265042d 0x3c2b4859f071a))) (q (q (w 0x37e70f8f5681a3 0xd40508dbb0f35 0x3afc12980d100ee 0xc400b8659004a) (w 0xd602a8073002a 0x1a143fc85150025 0x4e11d800b0012 0x28613185eb0cd9)) (q (w 0x177a068c1271d5d 0x3a3c63940e983f6 0x159c1b18b0e81e7 0x6b207acf5f0c9a) (w 0x2c2c49740f7831a 0x4665ec89208227 0x1a8a0a7c1151a29 0x1ba400b870b0b1e))))) (q (q (q (q (w 0x54600a803100aa 0x4c2d280df1d11 0x4e00380091176 0x2a4c5a38025006a) (w 0x1c2c326861b0dd2 0x54018801700aa 0x3b6c61740df82a2 0x2d1c81e84f31c3e)) (q (w 0x5400b870b0c9a 0x1b9406f815d02a2 0x37e02a80310dd2 0x4a0a8c015185d) (w 0x1bb430d86570782 0xd402a86e50dce 0xc400a8025002e 0x1c1c084188027))) (q (q (w 0x54e0038d151d12 0x3bac6f28e231881 0x1bb436d81510b4a 0x5400b803500aa) (w 0x4e00980df0062 0x2a4c005800902a5 0x9400b803500aa 0x4e0098031002a)) (q (w 0x1d400a86cd002d 0x267a0a9c6e706c6 0x3c0c4d241878786 0x4c02a8152831f) (w 0x169420241538062 0x19e03389368333 0x63c62c8ac91cd2 0x345407c861b1fda)))) (q (q (q (w 0x1d401280170332 0x37940a981510026 0x15400a80df1c46 0x34520c7c0310dda) (w 0x1d40cc80691d6a 0x1546f28e23031e 0x4c00a8025002e 0x54406f80310dda)) (q (w 0x542009c1530db6 0x5400b80131982 0x9416640138062 0xc402a80170026) (w 0x20043f94069802a 0x159c07a841318b6 0x38c5c285dc81eb 0x16942cc8e1905fe))) (q (q (w 0x3d41b2856700d2 0x3d7c32680df047a 0xd402a80170026 0x4e00a8031004a) (w 0x1b0200accc1185d 0x196437040318c96 0x1561ad86e4806b 0x3aa2034c6551a45)) (q (w 0x223c34540df8016 0x4c1a740e38c0e 0x290c5a68d4e81eb 0x4154162869f1026) (w 0x3d6642852101ea 0x119c23586891ae1 0x20ec5f585e70cd6 0x2d3441b87eb17e2)))))) (q (q (q (q (q (w 0x1484268848b0c3e 0x267400989ab1346 0x375c0be87aa82a3 0x35c42bc84670736) (w 0x2ffc2f385590cd6 0x2fc441d8beb1072 0x2d3441b87eb143a 0x5444b8847f0c3e)) (q (w 0x24ec45a887709a2 0x14845a688370ab2 0x267400989ab1346 0x187c5f840f581ea) (w 0xa440ea8dc682a3 0x20c43b7877b0e22 0xca41a38afd042a 0x9946f8836e82a7))) (q (q (w 0x281c5b9418f8652 0x260a0ccc2c70372 0x11e44bb41a598da 0x27644ce41c788f6) (w 0x146a0e4c9a3132a 0x15020e9c6c50876 0xe4a0eac53d0026 0x58c0ea41f18d32)) (q (w 0x68e19481a283e7 0x2b644c684f712e5 0x69c2f98d8e83eb 0x3262fa80c883fb) (w 0x7da102c5251309 0x2dec1b441f7850e 0x85e29289328413 0x2b2c1a385751071)))) (q (q (q (w 0x367c6ea830c843f 0x8ee18c86b4846f 0x24ca11ec1c71859 0x17b44c34249868e) (w 0x31d44d6424b931a 0x9a6648893c84b3 0xa2e6268a171c49 0x71e11e81c712cd)) (q (w 0xc44185815d1bdd 0xabe2ac90c0847b 0xac669f8013038d 0x2412164c3871b85) (w 0xb22166c977097e 0x227c4c042c98ad2 0xb9664789ac85ab 0xbbe4d685251319))) (q (q (w 0x23ea17fc0530a39 0x363c5fb42a98552 0x24fc31282a6866b 0x4c49942a7926a) (w 0xcde2948523127e 0xd3646e801311e9 0xd961fe86310b7d 0x275a1bcced30b35)) (q (w 0xc9c68682950ab6 0x2ffc3b7872b064a 0x2dc441c8f150362 0x69c1a38acb04e2) (w 0x3b620d8c2d104ca 0x12521bfc05303f6 0x24003801f1cfa 0x41221c0c80f0016))))) (q (q (q (q (w 0x189425f8dd31996 0x2dd43fb8f270d22 0x6621c9c0a71982 0x332c71b8265034e) (w 0x12fc3858dd30c36 0x155c3fb8f2703aa 0xe4c0538cc116ea 0x20b46fd80508727)) (q (w 0x237c4428c3d141e 0x362c8568a3f0026 0x1fdc5ba85570726 0x2c00480071982) (w 0x37d2028c665014e 0x7c1c080510d42 0x240058007006e 0x3c9a028c665014e))) (q (q (w 0x14602886850976 0xd1c15f82710345 0xdb45478b748703 0x2c00480071012) (w 0xec402880df014e 0x1a142d383ef072a 0xdc00f87f70976 0x3c9c71b805101be)) (q (w 0x1c004800b014e 0x15ec1ed81dc803f 0x1f843f38a850eae 0xee454e81a70aae) (w 0x2dd434287f70372 0x7c34885131e22 0x37c0538f271c6e 0xa041b3401f80a2)))) (q (q (q (w 0xb8401982b90dda 0x20346e9801f1996 0x1c053805101be 0x39f40058009155e) (w 0x261398a60800f 0x2b41cb809b0ee5 0x9cc2408103018e 0x7e4e386c88017)) (q (w 0x1a019c5e712b9 0xde038806f00da 0x127425084390cb9 0x25ec0ec891a80a3) (w 0x1be03b836880db 0x36e437184610dc9 0x26e421891c80e3 0x300a053c363000d))) (q (q (w 0x1b4a063c46b09f6 0x372a06fc6cf0486 0x1e1c41242439dce 0xa440958cc28573) (w 0x4ae0d080031a6a 0x272c59784ad0e4d 0x1e5c5bc43639486 0xdb64098a43102a)) (q (w 0x32021c9c5671b0d 0x42c2784397878e 0xe6e30f89a28217 0xe862cc845f0cc1) (w 0x1a12ac2551f85 0x187c484436b86d6 0xe9c1f443a39222 0x158467b43a5878a)))))))) (q (q (q (q (q (q (q (w 0xece6c08c3c8763 0x80c5ce43b989f6 0x39844f880368783 0xb0e13882c28787) (w 0x5a05dc0bb006d 0xd7400343cb8a22 0x132448243cf86be 0xf762178ec487b7)) (q (w 0xda21efc6251741 0xf86188830b02ba 0x257c4b1839d12b5 0x1bbc28b8e3c87cf) (w 0xd5c6f943e99e0a 0x100621b84a287d7 0x1a202ca951b7d 0x1b843718c0702ca))) (q (q (w 0x10666578aca881f 0x17742f18431082d 0x9e46d18c9c8853 0x1bf41cc871a84f3) (w 0x1be03a806e8733 0x10c631384430cd5 0x10e631f8641000d 0x1aa435385a70de5)) (q (w 0xa2614480368887 0x64e7d78b7b0326 0x3464228c46103a9 0x115e37486e50dc6) (w 0x11c63618ce30d89 0x38ca0e9c1d30d8d 0x11e6833837f08b6 0x24821bcc3790b2d)))) (q (q (q (w 0x2e8c489447f8bda 0x1dbc57688028907 0x2b6c4c3448f97d2 0x5943714495926e) (w 0x12a65f7891a893f 0x1c0ea864b1421 0x1b8c0b286e0895b 0x2a60548036896f)) (q (w 0x248448b8e9b1235 0x138e1a18946899f 0xfa637783e915e1 0x5a272c009120d) (w 0x396c2d086ef156e 0x2464004896a89cf 0x244ad44ef9286 0x25e2286c941122e))) (q (q (w 0x14464a2891b0012 0x25e2289ce991cb5 0x2514498891b0262 0xfa472d85a10976) (w 0x120465541318a26 0x255c4ac895b1662 0x144c1f48be90262 0x139c72d85a70b42)) (q (w 0x7741ea8a3c8263 0x155c0dc8b1b034e 0x27dc5318779150a 0x12044c743d58efa) (w 0x130448245139306 0x255a28ac48112b2 0x169c28a851b936a 0x4c466584e71cb6))))) (q (q (q (q (w 0x2dfc4bd45158dde 0x14944b4453792f2 0x14f62458c2e8a73 0x1a5a2a0c33d04f1) (w 0x19d448d45518eae 0x169c2d0850c8aeb 0x23e22c4c5151cb6 0x4c466584c10012)) (q (w 0x14542c485110dde 0x1cb2260ce5b0b42 0x9740e2458f84e6 0x774477855d0dfe) (w 0x9cc53186970016 0xb5c3b88775062e 0x241c567803b034e 0x130443588a9123e))) (q (q (w 0x145472d85a10a22 0x1bbc0988ccb0536 0x244c2400b8b12 0x396c2d0800b123a) (w 0x427a005c51509ce 0x162400589451996 0x30ba005c1310dde 0x396c2d3800b07d2)) (q (w 0xee03189148017 0x1c45de845d1685 0x1934602816503aa 0x3c02098c5671c4e) (w 0x195400341c587fa 0xb4c537425d8ca6 0xfa67dc891085af 0x270419481fd1055)))) (q (q (q (w 0xd1c78a44c185a2 0xb440a944e784e2 0x1ba45ca415384e2 0x1f844d389eb0b0a) (w 0x6e474f855f0ef2 0x266c15f82711a62 0x46a28ac00b1246 0x84418983310146)) (q (w 0x346432f8ee304a2 0xd6c02a86e308c2 0x2cc3f240a38502 0x1a059c2650bce) (w 0x2a4c01a858586be 0x3ed401b40358dca 0x259415083a71332 0x45c49480b31e9a))) (q (q (w 0x143c009849d1ec6 0x187c80c85008b13 0x143c24e8589072a 0x16be2878d728b13) (w 0x2c342f28aab1495 0xe5401b838b16fa 0x127468980bd0172 0x16244d38cfd0a1e)) (q (w 0x248a2dbc0130016 0x3c1436485e51716 0x2dac53a895f14fe 0x264c1a8883917fe) (w 0x33f42db8fb521b2 0x4c4d3850f12fa 0x16262d785890016 0xe1c800871f1bbd)))))) (q (q (q (q (q (w 0x2e0c01b9035161a 0x162400580131f6a 0x16bc24e8d130172 0x17943c545af8a1e) (w 0x3cc45ff857712ba 0x2ecc86c89911072 0x266c4bd85290b5e 0xe5400989a10016)) (q (w 0x8a42c4850f093a 0x30c5eb42298f12 0x30e00582290026 0x24c2114c259137d) (w 0xebc7514337866e 0x162625f83e8875f 0x35422d7c4bf120d 0x12c50985270912))) (q (q (w 0x1e7c3ac87250df2 0x2c410a45b78f32 0x20ac3b790a48163 0x269427d894d15fa) (w 0x85600989890dd2 0x39f47918f350b2d 0xad406a80d71e3a 0x23ac140835b039a)) (q (w 0xca41388bbe81af 0x20ac3b78e788b9b 0x13ec49185eb95fa 0x17e649c8989134a) (w 0x116457e8d031cc5 0xad4373892303e6 0xd6c06b858d0b22 0x17e417088eb0502)))) (q (q (q (w 0x1ba44d284fb042a 0x332c06bc0131312 0x164606b86a6842b 0x164415e85cd1245) (w 0x24e4009898909f6 0x125c4914591842a 0x75422c8a1e8b9b 0x4c425b835d06d6)) (q (w 0x159c3268e27180a 0x9c40d38b3686d7 0x266c30ac5590bf3 0x2624240893906d6) (w 0x35c491897d0026 0x3e1230cc0d71996 0x18c613881a7100a 0x24e41b5899b0ab2))) (q (q (w 0x17943628315042a 0x4c4c484810c32 0x16444d2892312fa 0x69c05840d781ae) (w 0x85624086148163 0x2d122c8ccc1139d 0x1daa2c8c59101ae 0x18560d388f31b9e)) (q (w 0x143c68980bd003d 0x331c14a46198186 0x1574066876f0df2 0x385410f88390ab6) (w 0xc9c30c898915b6 0x9c476f8615062a 0x25f407088b110e6 0x248c16881a7134e))))) (q (q (q (q (w 0x25bc2c889a519fa 0x211c170893901ae 0x25f425d84b312be 0x1dac1b18cbe81af) (w 0xc547828293129a 0x1e2430c80ab0756 0x33f470a89891a26 0x155c37489a72176)) (q (w 0xafc13880d71326 0x146467243639272 0x305c36145918d8e 0x18562c8832f13c6) (w 0x7fc4c484810a2a 0x264c49c836313be 0x1450641ff81ae 0x28a451e8469084a))) (q (q (w 0x20e413b8bff16d6 0x3e6486c88330366 0x22c4439899b06a2 0x69c4d383d11326) (w 0xa0444d869a800b 0x3406a8e088367 0x14240898881ab 0xa0406a81b30186)) (q (w 0x248c4d38cfd2116 0x7fc1708ccb0dd2 0x269407580d70916 0x2f2c14f8e20800b) (w 0xeac78240d585a2 0x3ae00b87890c32 0x2742002c00512f9 0x137426d812306fa)))) (q (q (q (w 0x6cc291897c8367 0x1e1c3d182990bfa 0x2ffc3b78d971c76 0x209434a827504ee) (w 0x13ec57e8aa91056 0xca447488b110e6 0x110a0d9c1a705a2 0x264c0d989890026)) (q (w 0x1ab4170892301ae 0x9c405840d7800a 0x22c443980b1858e 0x269c491893911d2) (w 0x6ce06b90bb000a 0x1406b85eb1271 0x4c4c484fb1246 0x34da002c0050366))) (q (q (w 0x340206bc1b90582 0x6ce13885570582 0x7fe43e84c30bb5 0x7fa14fc005139d) (w 0x4c4c441ff90a2 0xadc0c88e0886c7 0xd8c67e42b78d32 0xa1c14443638a46)) (q (w 0x10963798cc08513 0x130e6a48d57006d 0x246a28ac52f1dfd 0x26044bc89451b36) (w 0x19064be863f9262 0x23fa32cc0bd01dd 0x393c06d465d897e 0x197e3a989ac81b7))))))) (q (q (q (q (q (q (w 0x198648e8f9f1309 0x40aa335c29f1215 0x28c233ac6cf18ee 0x7540344679853e) (w 0x2c9a034c07700e6 0x2c7447e467d9772 0x362342c90b11f2 0x3408d40d9801a)) (q (w 0x46e007811a801b 0xda007c00f0181 0x27c01b40c1850a 0x45e08b8036813f) (w 0xda05cc0b9006d 0x43401b41118222 0x30614180c0806f 0xfaa086c64d16d1))) (q (q (w 0x2f8414442838502 0xfae08884e8850b 0xaba00ac0151361 0x157c1b242af8536) (w 0x13a60af853e86cb 0x63a164c0110591 0x155c3ef418f85a2 0x115e00584568a7f)) (q (w 0x139a218c5570861 0x3047a944e7857e 0x1a463658bdc8d13 0x3daa051c0130145) (w 0x1ba437144238846 0x1c940648bda8d2f 0x994583812701a2 0x2c1c09389da81a3)))) (q (q (q (w 0x49e2fb85f50cd2 0x15e42bb81a10731 0x1d340e143998dfe 0x1ad61a58c1c8cd3) (w 0x17dc19281a91a21 0x2bf427a84a68d73 0x1b3605580a88d83 0x1b5e37484c112a1)) (q (w 0x3d6c1bb814706a9 0x131a0a3c2df04ca 0x1c9436484f50a4e 0x3244a885e50cce) (w 0xc5419383290fae 0x207c3898711028e 0x1b5c4a78cd7103a 0x233444a86270c52))) (q (q (w 0xa6c4a6855710ae 0x51e00989470d96 0x37240f08e170b05 0x298c4fb857b0ce2) (w 0x205440d8a8517d6 0x1ba44a785a919ae 0x3a3c6c98e8312a2 0x9942ab858105a2)) (q (w 0x142a0a3c147129a 0x24521aac7250f8e 0x131e4a689510982 0x17e2285c5250ce9) (w 0x187456445278aae 0x12fc4a245a99296 0x12c07d87088bf3 0x136c26e84030f5a))))) (q (q (q (q (w 0x119c2a6848108d2 0x17dc2f38671128a 0x245472b8265036e 0x2dac3cb8beb1a5a) (w 0x142c41c88371076 0x189442b88cd112a 0x254c4a48525129a 0x2260448948836f)) (q (w 0x23f418a87911045 0x3a3c05c801f0aca 0x24541d380bb04ca 0x3cc44a087891a26) (w 0x122c42b88cd112a 0x32e40618d570a1e 0x25144a486250112 0x3a544a881b7128e))) (q (q (w 0x2264a98949129a 0x387435a80df13b5 0x14a44158839189e 0x11a65cc8298836f) (w 0x17f40db876f1c76 0x3a3c1948e6505a2 0x98442b88cd112a 0x254c4a2800b12a2)) (q (w 0x245404489491972 0x6de78890a08113 0x1ba40a38e9112a1 0x51e4a489150112) (w 0x1d442c88a89004d 0x24ac74780f3098e 0x1a9c66582bd0b52 0x32e42fc88fd028e)))) (q (q (q (w 0x6dc013c94d1292 0x17ac49540f38112 0x254427d80f31996 0x251c013800b0dda) (w 0x9e48a80890026 0x37243fd85331289 0x2512044c62b07a2 0x2c1c3c8877b068a)) (q (w 0x2b6c0da835481e7 0x1e343bd8a431b8e 0x6d45b841478f22 0x151c192871b1372) (w 0x22540a3837506de 0x9943568857119a 0x2a9a0a3ccb7122a 0x6de233862b17da))) (q (q (w 0xa2c13280f3028e 0xb8448a8be91256 0x9c42382bd0d96 0x169435186f30396) (w 0x1994013901b1282 0x330417140f38d96 0x13ec4a886e9128a 0x51e0138013128e)) (q (w 0xa2c15f876706e1 0x73c13780c11256 0x30c2b389c70d36 0x4bc0968951128e) (w 0x47c28384fd0252 0x2452094c4f5004e 0x30418a828b10ca 0x109c27a81cf0d92)))))) (q (q (q (q (q (w 0x251c06185670d36 0x3cc282895109f2 0x9c0a389530252 0x1af430c81ca825f) (w 0x14144a88d29025e 0x13e44a38cb71286 0x51c4a9812901e6 0x13ac1c3825481e7)) (q (w 0x1272094cd410486 0x51e5cb812f8712 0x51c029812f0251 0x4a62d0869b0182) (w 0x20ac5ff8f890939 0x252c2f68e8f137e 0x9c27a85550ace 0x2c4a88cb71286))) (q (q (w 0x251a0a3c0f3129a 0x2c4a884fb0252 0x32dc4a1814709ea 0x4a601380f3129a) (w 0x225425080ab0701 0x250c27a8857119a 0x251c0098953196e 0x2534005895109f6)) (q (w 0x3ce094892b01e6 0x2fac38881b501a1 0x149441d883f16e2 0xc9430c894715b6) (w 0x225474784e7062a 0xb045f48857119a 0x2454005894d04ca 0x224094c92b068e)))) (q (q (q (w 0x226005894d1282 0x1ba4059836b1295 0x2c4a6808912a6 0x2264a08027122a) (w 0x2240a3c5eb12a1 0x22648a892b01e6 0xa2c13281b70251 0x2c374894d12a6)) (q (w 0x9c0448cc1122a 0x2454079892b028e 0xb8442390208113 0x9e0e580270112) (w 0x32e2044c5670985 0xb844234027804e 0x22e298808a81e7 0x4a6843815b0235))) (q (q (w 0x4a6094815b0019 0x25720a3c5ed1211 0x17b44bd415b8bda 0x72e0318026836f) (w 0x12fc0db4243804a 0x98625e81b684ab 0x103a171c26706e9 0xd56376803508a6)) (q (w 0x1de21bac1170151 0x162c35944678366 0x131e25d81b68987 0x9062c382410b05) (w 0x96e1bb825b0d1d 0x131c0ad8f111719 0x142e35682610092 0x9a62d38e6704d1))))) (q (q (q (q (w 0x2b741a380b108fd 0x9642f688e5115a 0x51c13486ad0a16 0x56c130804904aa) (w 0x51e3568b8d098e 0x24a20adce65122d 0x2dac732891f099e 0x1bb40a389bf1056)) (q (w 0xb846658c5d1a5e 0x51c732891284ab 0x12ec498426184aa 0xee42dd8e9284d3) (w 0x2e8223fc4fb0902 0x159c58644c79772 0x142e5ab8e46899f 0x25ec4c085ed0951))) (q (q (w 0x244c944a992f2 0x18a47a245319246 0x1ee32f807a8a67 0x26b44d384c11251) (w 0x153626089208a8f 0x2a6a2c5c4c90cd5 0x3a121efc3df16da 0x8da2d4c0b70006)) (q (w 0x4544f945bb99a6 0x13c422c80068bef 0x17de2fb8b7b09da 0x2fca2fcc4590bc5) (w 0x13c46d980071fea 0x355c1e181170506 0x42e40584667961a 0x22a4470886b126a)))) (q (q (q (w 0xa0445986668ceb 0x4c061839e8ccf 0x13d40d38ae6873f 0x156449480c3135a) (w 0x1ad600989a71342 0x1844010849d073d 0xa844cc85a50186 0xe7e35a8013134e)) (q (w 0xa844cc85a5104d 0x18744cf46b5934e 0x125a36bc997134a 0x2614785882b17fe) (w 0x18744cc891f0026 0x125e2d286d706a2 0x4c4c389d31e15 0x125c4d089911242))) (q (q (w 0x3fb42d286d706a2 0x248c7f68e64892f 0x125e24b85a50dae 0x266218ec31d0cd5) (w 0x11ac12342a18542 0x2cc4b142479e16 0x1b64059815a8db3 0x3fb424b831d0e66)) (q (w 0x248412389868db3 0x1b644cd899f12ba 0xc72123cfed092e 0x211414a46d98c3e) (w 0x42242aa8693161a 0x128c0d380ab15ce 0x1dbc00989a11242 0x13144b686af1056))))))))) (q (q (q (q (q (q (q (q (w 0x12747f246db9336 0x847f686db09ea 0x267c24b895d0c22 0x125c36c4021848e) (w 0x86123839f0042 0x9cc240876f19cd 0x26244be83171086 0x179c458887311d2)) (q (w 0x91e8088575059e 0x91c4af876d122d 0x30c00e84f52022 0xd6c013833b0a42) (w 0x91e38586e90d2e 0xb3e4c484810a61 0xb3c30e876d123d 0xc5c78a42cf9b7a))) (q (q (w 0x24840d38265073f 0xb5c13982cf1336 0xcec06182470b4a 0x186c34b835b004e) (w 0x843748ccb0042 0x2cc48d42478d6a 0x169425d895712f6 0x227405c80ee8167)) (q (w 0xcc10a892c859f 0x25644ae891712ae 0x2cc33c403392be 0x91c01080c30066) (w 0x49c29340b38b4a 0x10fc3bd87911242 0x239443788ad0c52 0xafc4bd89870902)))) (q (q (q (w 0xcec33c861d126e 0x12dc38581d50186 0x1ad434b82470dd2 0x2482093c0210c36) (w 0x9c415f812713d6 0xcec33c861d126e 0x186c01082470d2e 0x35b448f41278d6a)) (q (w 0x120413889911326 0x49c4c28979126a 0x8406182470166 0x2ce5ff8a008043) (w 0x147c30f84cd0cd5 0xc9406841278b4a 0x20fc2738beb0e22 0x125449b90c11076))) (q (q (w 0x994472886f115a 0x147a068c2d1034e 0x841a885a50c5e 0x860108351024e) (w 0x1aa417080d11241 0x84315862d0c3e 0x25d41d140d18186 0x34630f86cb01a2)) (q (w 0x187c068854d133d 0x130433c40d18cf2 0x15321a8c91f024f 0xd461a886790c3a) (w 0xd4436b80211af9 0xa8606886790542 0x3444b280d11a41 0xab422e859c86a3))))) (q (q (q (q (w 0xd840b286a5000e 0xab638586970dd2 0x15fc0108e671015 0x246a1d1c0211cce) (w 0x1c344168beb17b6 0x260416a846b0bd2 0x256216ac97b12ae 0x4c16a84810976)) (q (w 0x8433c83511afa 0x125e25d865c892b 0x17a4291827108fd 0x2574496895908ff) (w 0xd441d180130976 0xe8c6be81870cf2 0xb5424a802106a2 0x19e41a88d7d0026))) (q (q (w 0x42f449442d58042 0x19e406889a1127e 0x61e01081871afa 0x144c2408d7d1319) (w 0x61e0688021030e 0xd4600980c31359 0x6bc18a833b1651 0xa046df88231472)) (q (w 0x1f7401387570e22 0x26843f281a70eda 0x244416e867904ca 0xa8416a892901e6) (w 0x3441a8818701a2 0xab4079908e85bb 0x186c1a8818705ba 0xb5415080d10042)))) (q (q (q (w 0x1cc0ea83ec830f 0x49c0c342ad80ee 0x244c0798ac085bb 0x24a4009891d08fe) (w 0x19e406882dd1242 0x61e0c382d50542 0x49e0c381271235 0x260c0938d7d1301)) (q (w 0x860688021030e 0x268401084b9134d 0xd641ab8006824f 0x94c2cc41878616) (w 0x94e185823d07c2 0x105a150c4c70ce1 0xb562ee85e108b6 0x177a16ec15d0019))) (q (q (w 0x2e425043518442 0x69c0d98cb08747 0xa220d9c1b90582 0x1e244e38cf30712) (w 0x143c7b886190d36 0x271c5be42c18ace 0xfb6250849d017a 0xa2222dca091055)) (q (w 0x2a04421447f878a 0xaac71c4495862e 0xf141bc42ab9e9e 0x18c0138d550512) (w 0x3684423869b0556 0x169409385670a8e 0xa2434d42ab904e 0xf142b38f290973)))))) (q (q (q (q (q (w 0x209c2d282ab0926 0x1dbc234857c8927 0x8a42ac882b17fe 0x69c24989a104b2) (w 0x26b4194892905a2 0x8a66d082ab0016 0x1282155c45b1e15 0x22cc00f8d570176)) (q (w 0xeac77c445b8502 0x116c18a8f050532 0x28e4167891088b7 0xcec1ac856f210e) (w 0x7ec6298b0d0622 0x22cc22d8c170d7e 0x9c49f86150502 0x78442181b90072))) (q (q (w 0x1d5c3ba87111b7e 0x269c13282d1034e 0x368441381270a8e 0xb3e49482291332) (w 0xc442b7809f0945 0xa040fd88b3161a 0x116e24e8c17065e 0x9c22d81b3127d)) (q (w 0x1f7451e839500c6 0x49c2a38265059e 0x266449481a7134e 0xfba093cda10452) (w 0x35c45f8039076a 0x1dc41ca8a6313ee 0x69c49f88f7148a 0xca44cc85571252)))) (q (q (q (w 0xa0c1ac800681af 0xfcc669846f046e 0xb920d9c2810946 0x20ac35984f50cce) (w 0x69c0d983951c76 0x2c4d6832905a2 0x3992167c5a71cce 0x3ca212cc9ad04b2)) (q (w 0x399c01f8259059e 0x2c2d389ad01ae 0x24a41148da1024e 0x1454124403f904e) (w 0x49e292898881af 0x1494177839d1309 0x35c3684127824e 0xfe44dc40d78d9e))) (q (q (w 0x156c0818cc90dfe 0x13c46a185f68453 0x15bc16a4259822e 0x2e425142cf8022) (w 0xbbe043894685ab 0x4ec08584150151 0x1acc4d6410b827e 0x1c5c05a42e585ca)) (q (w 0x366436140b58e3a 0x112422684da876b 0x345c27843bf877e 0x45c18843efa06a) (w 0xe9c3bb84a287e7 0x1136009803e87f3 0x1e345218a9711b1 0x1fc18f834306e6))))) (q (q (q (q (w 0x33741a643738102 0xea1b9ca5906e6 0x2a2442186cb05d2 0x11a603081068077) (w 0x1132249ccdd1311 0x1ab417244c78076 0x131c01d8a59063e 0x177c22c84ac8077)) (q (w 0xcec0b28c1103c6 0x1bb4569863d0dc6 0xb942f9849285cb 0x51c26387830bca) (w 0xee01d8a59089e 0x26ea249c1eb0b85 0x3042263c8b510ee 0x11a40c2420f841e))) (q (q (w 0x41c0a68c11157a 0x9cc24880af0f5e 0xc7c359844f0f06 0x7bc27f8a59047e) (w 0x1d1439c87610b52 0xcac1eb87070e42 0x641b9878304e6 0x1acc096844f084e)) (q (w 0xc7c14b8a59063e 0x113c0a385b11512 0x2042057c27314b2 0xb6c05688b51b82) (w 0xec1b987af015e 0x113c213801913c2 0xa5c52c86b3025a 0xee5448273063e)))) (q (q (q (w 0xdcc39c832b0e0d 0xc7c359844f084e 0x39c05b40ad94b2 0x124404980ad015f) (w 0x4b400c89e10076 0xc7c14b8a590d66 0x83a01dca8904e6 0x2640838061029a)) (q (w 0x1e0c1398b1703de 0x1c843b087070e8a 0x1acc21383730036 0x29642278219063e) (w 0x5f426a80938076 0xec3c18c11157a 0x26652c831f0d66 0xbca056ca590645))) (q (q (w 0x264049800302fa 0x1c1c2b987450f5e 0x113c3598219084e 0x296418f82731482) (w 0xec00d83730f06 0x1054144403b815a 0x234425d88d88127 0x2665dd88ed0b4a)) (q (w 0x23b416c870f1601 0x38c122826a815b 0xe4a071c5dd0d16 0x298c0ef80e7835e) (w 0x20403e869f1036 0x2c47682df0132 0x35a407281de820f 0x1a7c40d8beb14c6))))))) (q (q (q (q (q (q (w 0x2642b3808100fa 0x39616c810711d2 0x165c2ed89e507b9 0x179430d837f0d92) (w 0x19cc6b488cd062a 0x1e4c3ff88431e8e 0x1d445318aad1512 0x159c0408083017e)) (q (w 0x2acc04c810711d2 0x39604c80e511da 0x69c040807d03b5 0x1e4c1688f4680fb) (w 0x6bc03e832914c6 0x39447880990726 0x17cc6cb87fe80fb 0x394478807d11d2))) (q (q (w 0x1f447485f30ce6 0x39447880810106 0x2665dd88ec80fb 0x19ba072c1471751) (w 0x8404080830bce 0x10c02d8b770cca 0x11402f804700ba 0xb447018f46820f)) (q (w 0x35dc3ff412d8652 0x2ddc2f6812c829b 0x11c02e804300b6 0x4b603e804500be) (w 0x16c5bb814d020d 0x17c023805d0086 0x2c474807d008a 0x1f6056812d11e2)))) (q (q (q (w 0x2fa056c1890355 0xca47a38791155a 0xb4405f410785a2 0x18946b487ff155a) (w 0x41c478800b11d2 0x10c023807d18be 0x16c02e804500be 0x230416980be825b)) (q (w 0x155c5b988c91996 0x35a43ff8aad16d6 0x1f462f800b11d2 0x11402f8043008e) (w 0x23d4374805b00ba 0x10e08388f1025a 0xc5415e82731849 0x18542c886a7119a))) (q (q (w 0x2c01086e90102 0x10c30d86970676 0x41c478812d11ea 0x177c17c8ec6808b) (w 0x1b142388057140a 0x235427b87cf0bca 0x1a5c3858521008a 0x20c021861b0042)) (q (w 0x2c474808100fe 0x23d43748013069a 0x26408388f1025a 0x11602780c08087) (w 0xb52023c03700b1 0x10c462404f8ad6 0x2624005898a8087 0x1d40c383e080b7))))) (q (q (q (q (w 0x102c02c405d80e6 0x80c0fd81110212 0x1f61ed896880bf 0x223203fc27b04f9) (w 0x1d5c016802903ba 0xb40178a9d0fce 0x399c25f88888053 0x2afc44c85a51142)) (q (w 0x22e2040c0291152 0x4c37488a5159a 0x20c56888bc8107 0xa943bd88391982) (w 0x2044488271057e 0xa4454802d0056 0x209455f88991142 0xa9473388908103))) (q (q (w 0x12c425f86951112 0xb4015802f0a52 0x1ee44e585a51142 0x22a442382bd0102) (w 0xa655f88990052 0x229424085230961 0xbc01488bd0026 0x2043dc88a10056)) (q (w 0x6fc48f402996b2 0x3cac135402b836a 0x19d44cb402d8d1e 0x54c496402f923e) (w 0xa44b1885b122e 0x54c49840818086 0xa4431891b1302 0x2c85440838086)))) (q (q (q (w 0x29d204cc027142e 0x69205fc83916d6 0x10c57a40c18b12 0x10c38c41078052) (w 0x4b6021871a8213 0x12a0a6c0430e39 0x10c390404b8086 0x616021870682a7)) (q (w 0x196014804300c9 0x62601480430e11 0x6d602180290e49 0x6fe01480430e51) (w 0x76e01480431371 0x1c020eec0290df1 0xa467341df8052 0xa437e41ef8086))) (q (q (w 0x8660148702841f 0x325211fc0290e09 0x10c64442458052 0xa960148cb484fb) (w 0x49601480430249 0xb4e01480431bb9 0xb6e01480431991 0xbce01480430a11)) (q (w 0xc7e01480431841 0xc8e02180290ac9 0x12321a6c0430845 0xa40d843738052) (w 0x10c0d141b18086 0x10c1c041a38052 0x10c09543818052 0x32602180c88257)))))) (q (q (q (q (q (w 0x2c602180290161 0xe4e02180290731 0x71602180290389 0xe6601480430b6d) (w 0xf5e01480430a65 0x8a601480430451 0x131a05ac0430169 0xa403f40438086)) (q (w 0x20e434987e28053 0x218c1c0898080ff 0x25ac0d8891e8703 0x6c60e3886b040a) (w 0x422102c1b50211 0xc9c11743db83ba 0xe1410c8744845f 0x12cc1a381128433))) (q (q (w 0xfc2ab81b08227 0x20e40e3872b053e 0x6c601f8c9f0d22 0x9f454f43dd9efa) (w 0xa9427e814c87c3 0x262a211c4e109be 0x25fc7ef85230026 0x113e08b84f0884f)) (q (w 0x68402580fd041d 0x12e3d287a11efe 0x11a632a86530b09 0x37142048f051ba9) (w 0x3b9c1038d41094a 0x162246c01100e6 0x367c2068c8d0216 0x2672085c115061a)))) (q (q (q (w 0x45404e439b8736 0x1d40a78165087a 0x42c6a0409d8512 0xa240b28163087a) (w 0x2b441c0410b813a 0x290c369814f866e 0x2e484b86b3104a 0xfc6aa80a90156)) (q (w 0xd640b0833b09ea 0x2740fd805d062a 0x2f4c00982891b3e 0x45408584ed0a1e) (w 0x2c6434580c08703 0x2a42b385d30172 0x5842798d550d36 0x7ec02e8225009a))) (q (q (w 0x4c1c086f1013a 0x143c1448bd31b3e 0x27608a810b09da 0x3a8a060c3ef0939) (w 0x109c4d480491476 0x13d446d410b9356 0x20dc52c8afd1f96 0x1a641e28c808703)) (q (w 0x349c525861b1f96 0x33541c0834f0d9e 0x2ac0d143818216 0x28dc1a784a3068e) (w 0x2d4457e882b0ede 0xcdc27684f309ea 0x9bc1c085211a3e 0x38b404e811500ea))))) (q (q (q (q (w 0x39466a41a38026 0x152c0b284ed09ea 0x1cc716810b0346 0x4c04e8011022a) (w 0x42e1ac854a81cb 0x45403980e50502 0x3712072c09d0022 0x3b9c0fd90670456)) (q (w 0x3b3420a856d1a82 0x39607281a3813a 0x1dbc05590bf0529 0x1b4c15f88390946) (w 0xfc68f865f127a 0x292c2d083788703 0x53c009803f1a4e 0x290c01f84a30156))) (q (q (w 0xe040098afd104a 0xe44586869b04de 0x13cc06984f516a2 0x274008807509da) (w 0x4540d180e50026 0x6b42d08a4e81a7 0xfc6938a4b0d9e 0x104077414f8026)) (q (w 0x425c1c083a70936 0x296406084f515fa 0x1a64137814f106e 0x5640b18ef70a96) (w 0x394069852102ca 0x4408a80730026 0x1b22060c1a3013a 0x3d42468f050c1e)))) (q (q (q (w 0x13b41f784091dee 0x30428780c31a82 0x68c04e8011022a 0xa040858006813b) (w 0x34e010839a8183 0x1fac2c1844917c9 0x1b3c41c883716d6 0x3962af8625088a)) (q (w 0x29a07ac0bd0281 0x2dbc6e340a786c2 0x4b4179410b95b6 0x31ec20f8441099a) (w 0x14945a5898a829f 0xeac3f841598a42 0x1f0a0d1c5170c1a 0x357434243618ad2))) (q (q (w 0x1b921cdc0270686 0xfbe0ea80070ec6 0x117a204d0731665 0x107e03b869b1186) (w 0x305a1b1c36312f9 0x271a21ec6c9045a 0xbfa220c6bb1c22 0x6e408542ff80ae)) (q (w 0x112633e8c38888b 0x7121a0c3410389 0x363425b448d867e 0x115c374800b07de) (w 0xd9e76e836688af 0xfa1a8c3511d8d 0x124630d86250d2e 0x371c19d8869007d)))))))) (q (q (q (q (q (q (w 0x29a24dc1b913d6 0x7121b3c3670ca6 0x7020f4c1e903ca 0x752258c1bf0e92) (w 0xa22263c07700e6 0xd9c37244e783e2 0x26a1b3cdad0dc2 0x26e18b891d1502)) (q (w 0xd9e02a8ad306cd 0xb2c0b1815f135d 0xd6c371846114aa 0x198403f86d08597) (w 0x247449982490372 0x7a03fc9850c4a 0xdbc48283151c22 0x99465689691472))) (q (q (w 0x247401f81d9130e 0x290c568897689e7 0xd1c27984ff8f1a 0x13ce01f891d058e) (w 0x8f413680ad0879 0xbbc1bf81fb1c52 0x182c27f836f062a 0x32b44b484f3182e)) (q (w 0x261c2b382650cca 0xb1c03f834703b2 0x1fe01f829b123a 0x138c0138c691239) (w 0xb4448e40ad807e 0x20e4059845a83b3 0x18947a686cf130e 0x24740d3803f130a)))) (q (q (q (w 0xbbe0108f4c8167 0x199448e843d930e 0x26142ab80b288b7 0x2b464f845b099e) (w 0x25a403f893303b2 0x13044c6407f995a 0xb3203fc91d00fe 0x16c67c844305c2)) (q (w 0x2c2056c69d00fe 0x247443389330492 0x2ce1258e648163 0x16c4c680ad0161) (w 0x16e01f869d00fe 0x1dac2f2878105c9 0x1fe16888551cca 0x1dac4c289cb0935))) (q (q (w 0x89c13888f70b42 0x103c1ad84531266 0x1b8c03f8027180e 0x16c376863d15a6) (w 0xb440d3800b131a 0x2c4c680b3123a 0x13044c4407f923a 0x1242056c91d00fe)) (q (w 0x9c40cc8f150676 0x1f2058c2d104ca 0x69c05889331996 0xc5403f8989123a) (w 0x281408689850aae 0x2b44c686e908e2 0x1ffc5c9407d80b6 0xb44058cd8f0f22))))) (q (q (q (q (w 0xc5403e85e5034e 0x16c056898d0dd2 0x1fc4c4891d04ca 0x18a41b5898480fb) (w 0x2c1c5a98bdb048a 0x47c43387910ffe 0x9c54c8933064a 0x69c16880b1062e)) (q (w 0x247413286c50bca 0x74c09a807f1312 0x16c374807d0d8e 0x2d2059c0ad131a) (w 0x1dbc6868d3b0586 0x24cc0598bff155a 0xc5c19280271532 0x219c0d382d10162))) (q (q (w 0x1fc4c4891d04ca 0x47c36285e512d2 0x1f436381d3026a 0x2b44c6805b0dd2) (w 0xcf4665893280fb 0x26c1398f15120a 0x9c18a81a705a2 0x1ba403e86150b22)) (q (w 0x99402d80ad131a 0x10f403f8989123a 0x16e48e807f1312 0x34b433683990b79) (w 0x1f630e8be51f62 0xc9c05a85f50fad 0x1ae414a82990d26 0x132c1e880ab034e)))) (q (q (q (w 0xb7c34e887901c2 0x298c40a8a89150a 0x11e203fccd71036 0x17946308c170aaa) (w 0x12844c0857b128a 0x13040d388431a4a 0xe541d38f7500fe 0x20545448a8510c6)) (q (w 0x1a7426589b10d3e 0x26e4be891b05be 0x218c04d807f0945 0x25f448d869d1362) (w 0x15ec1ca86c080ff 0xca414c8bcd0156 0x20545428a591512 0x69c16c89810d3e))) (q (q (w 0x25dc64f836c8137 0x1a5424e806b09ea 0x15ec67d85e5072a 0xb644bd8d390fae) (w 0x20545448a85034e 0x37644bb40ad9306 0x127403584f50d7e 0x28f467d83950d2a)) (q (w 0x18544f389791952 0xb644c180ad0c06 0x1e5c5448a85034e 0xa044098a43102a) (w 0x2a2442189451dfa 0x246c04d8fe9102a 0x1ae34e89b100fe 0x292203fc3171289)))))) (q (q (q (q (w 0x2ac04dc91b034e 0x24c413882c50946 0x69c1948c18815b 0x1fa058c9311236) (w 0x155469c89c708f2 0x128467f8c170a32 0x2c44c08d13015a 0x26c0d380ab1832)) (q (w 0x24c413882c51236 0x12f434e89b100d6 0x143c0fc82ce80d7 0xb5203fc517182e) (w 0x7da04dc57b072a 0x305c2878f05023a 0x146454140ad8a2e 0x2ce235895a8163))) (q (q (w 0x43c6d480930bed 0x245a049c50f003e 0xc8205acb53164e 0xa142ef83f31d6e) (w 0x10e430381fb0fb2 0x47604e81491aaa 0x25ec2f4853f1235 0xfbc324865306c6)) (q (w 0x1541af861b1262 0xd44bc86e50dc2 0x4c02d85230a42 0xd9c1238c28806b) (w 0x169448d86410be6 0x74e01386cb0d5a 0x2d242f98d6b0475 0xd8c0e9895708d6)))) (q (q (w 0x16c27d85230a42 0x74e01a80270026 0x74c2d08ad30951 0x16c2918035004e) (w 0xd635685210026 0x246c08e81b71cc9 0x16842d38079002e 0xfc2948c9f0a42)) (q (w 0x3442804017806a 0x3461b1803f0a52 0x6942b38b0d0105 0x3446aa83c309ea) (w 0x14a464f86ad0a42 0xd1807e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,1121528262100721776),(3,13825851550),(4,56630352240681),(5,16980582641),(6,981874339568910491),(7,116561320018069),(9,2089179),(10,17181761748),(11,9445854494553294217311),(14,9445872508402115772602),(15,1139539913106489500),(16,136905305702511),(17,1409189),(18,136903896236219),(19,16711630906),(20,1787965339641208836),(21,126447528566823),(22,77380144857966262831538348),(23,1135033562149412966),(24,1153061708514123951),(25,8855491117553580163144),(26,9445881520549104951391),(27,873801142919995547),(29,27985420347),(30,11953868503918762827842),(31,17047691390),(32,1638537),(33,614054530138126393590352691218),(34,589330490434385281800417427618),(35,7527145383217088184475),(36,1135043461243666541),(37,59157278440174732516448795035282137092),(38,15906611389),(39,8523418196280369234073),(40,1067474072261460123),(42,1153061707239088311),(44,13691617436),(45,16711893082),(46,9371792768990681841823),(47,8670884048183659585691),(49,2080827),(50,222656339492894),(51,1053942375946608694),(52,140203504623791),(53,121),(54,1053912139377066046),(55,139651869827254),(56,1153061706232447158),(60,1049465171914481850),(61,9372081028507381448828),(62,151404599881235030769198111991806663833254538265028754042201063428),(63,9335115480016541622435),(64,9298059833139169820744),(65,1135007170179072086),(66,4686036005154961473596),(67,1040443),(68,129208120000695),(69,210015244476447),(73,9335110967620284154043),(75,68727060938829),(76,96723437654707385834848310),(77,107602257132464795238023204),(78,120410818961567),(79,106663500800149),(80,1657386792662163501),(81,633902378470248627224138178743),(82,8120655913),(83,140201558532279),(84,7158138430403755819156),(86,76472712510875411835805852),(87,10182981062394332225554),(88,1139543212782493909),(89,1035937873042128977),(90,1657434621619322988),(91,10182981046451145187346),(92,959373384130699413),(93,959373384130732181),(95,1724939137335353417),(96,70729761348287922366070938),(97,139104932937947),(99,4612194985665668800585),(100,1747458785141817348),(101,13423263798),(103,9408686257138100986029),(104,9372067517705613189215),(105,1080992561953177711),(106,27490810929190),(107,1720494916637810798),(108,89620802109591),(109,124257028997271),(110,100066162573463),(111,210015244501039),(113,77380144857966264643813602),(114,4685981960860928368719),(115,1085496718383702055),(116,8781713157803979792557),(117,76473745605122326965739673),(118,138554572120104),(121,1121523314298642585),(122,66498779238544706291056793),(123,100067236470951),(131,7017978670445036409790575547867140),(132,1747438439814627332),(133,4685882853078333800486),(134,1148547663124029642),(136,873801142920011931),(137,93699573259345970898329622),(139,986394983572717723),(140,131957099700264),(141,981891931754954907),(146,57491017589530227767376192838092308498),(147,76776087785532471244742751),(148,119857237680279),(149,6247190154822971267680319211503620),(150,1769956437951479812),(151,120960574906563),(152,1153061708111863994),(163,15704498285),(164,8670969634171584471212),(166,1783467236833591300),(167,58488303677172442841576421726959640580),(168,1630372891680661578),(169,1823999633479925764),(170,828748103612006536),(172,76473708635063635065897055),(173,109959552270408),(183,1148518522038804630),(185,10805821596),(186,10805821592),(187,10805805208),(189,195720317820963),(194,1805985234970443780),(195,7600905337914900496554),(196,224855362748446),(197,562997786136993817),(199,563012082002804777),(201,8080547705979137286298),(203,71032730672951778725888163),(204,33249260510064489745686564),(206,1603350193397997645),(209,9335137985918976737481),(210,1144052859925217366),(213,1351842),(214,100067236438178),(216,42208039780443128365977089482789675058),(217,343044673616619717180840165959048925216904),(218,213860246470686),(221,1612350795918204963),(223,217708537167902),(224,10846928735012546469922),(225,10847144907794660253730),(226,264946674236686412472698241028),(227,14631469139),(228,108208011521562439939194918),(229,17047691450),(231,1062978719441445059),(232,126455515504802),(234,14966964382),(235,8053252101),(237,215509513912350),(238,1751936541212688388),(239,1787965338231652356),(244,264946674236744958718098243588),(247,571692156758394553084842900243493201264644),(248,909835989534924979),(249,14966964375),(250,138553096568925),(254,15532721522143297732649),(255,623994324130717185556929380549),(258,23576857594774246886965252),(260,628931273101677823104461815962),(263,1769950939722170372),(264,1148521271623344298),(265,11807303349947962114093),(266,3984978655115009777705),(267,981884782848499766),(268,10441303043316683784196),(269,25502392397),(270,128452353101016640017219620),(271,69825297047574),(275,9445818464106941382830),(276,16451042332821105475138180444626051076),(279,175926021652509),(281,1914091971288031279),(282,792373507637275007030577659936),(283,9298014799895098245269),(286,76775607935975732257636522),(287,1823994135250616324),(288,1612345298024710191),(289,139654688628948),(290,34155142983842989261160452),(297,5152306513329557561975853075021994),(298,9187564044872695619709),(299,129205704016054),(300,626468692387858565978746405026),(301,6491004971315210995288227581460512),(302,140203773485214),(304,9187564044870682124342),(307,11216124826914795126824),(308,12214411318),(309,11879694508),(310,16107577518),(316,29621708125842119395303462),(318,255041944849009797557095907332),(321,1058448729051619482),(322,8707921670763829485747),(324,13020651699),(325,139650460467263),(335,136905305038960),(336,38387564232371127284531248),(338,1787979085415464964),(339,115461787755114508074049590),(340,12215058486),(341,563012082741239844),(342,140203236221103),(343,1053912138437353527),(344,14228111443),(347,1035952721214496918),(348,3121499),(352,626472924181683596333313122457),(356,8892375605648368885942),(357,633902378322679176034596118711),(359,8707921668563799457955),(361,1751970081485447198),(362,959374485789884569),(363,1245241),(365,225328059175747842285173432324),(366,981889733067243675),(369,6491123774564630644571886808530976),(371,9445818463006825767088),(375,9187559541268370251817),(377,7951576108272503065370377547481134),(383,138553297944749),(384,1896136403697107042),(397,25568960553),(398,136905305423984),(399,34155032438489284604035076),(401,69953199424006443502169517455948677124),(405,25502392365),(406,4685981960860928131134),(410,563009331076202532),(411,12214591542),(416,2170443155347562347837641692774404),(418,170430141227039),(422,3991987215282628121533946897725072046939062276),(423,17047683198),(424,71939794188730202729193658),(425,93696436745360302324047897),(426,77078208564479684828078267),(432,1040442578087477443),(433,16107044959),(434,13355929156956256428111),(437,1153061708111863990),(441,51176981723552188949443642598399033348),(442,66195846802872544347209876),(444,8560329705973257519266),(447,9335124487216131694765),(448,628949711471046824479102566450),(457,118790096345330748506652676),(459,8892402627248079364297),(460,3858471301544345691677519588121253200085139460),(461,11807037735435207114879),(462,69827377897575),(463,2287662008307680673828),(464,628946084140271246017618624678),(465,990909029030314137),(466,8560329698827103183043),(470,112163609419970),(471,628946083992472056265190506590),(472,1878057675569782834),(473,37782916783066031587999818),(474,1153060608600146107),(475,25636626463),(476,4612172458870298001482),(479,7018520887577743580537522093613122),(480,1058449279075770522),(481,8670969634721742938274),(485,1121522765885300893),(486,126457260597442),(487,140201558532283),(489,25703719020),(490,1400676113860452393),(491,1765473183786131486),(493,22972025741072761161400324),(494,5152348606011124068112437680201778),(495,4685981958111075426342),(496,7261375016048990591163397048516612),(497,954863183473573927),(499,9298240003517442941000),(500,9372081028507381202968),(501,8633950029289935356063),(502,76473229051248967887052953),(503,140754602803358),(507,175925820325919),(508,959377234636013720),(512,121510330736788),(514,13171484206175590072356),(516,71333560175305834697695396),(524,572011035054719031),(527,1044962122311262390),(529,7017946483096730252800011519868932),(530,9372081033455855263945),(531,16643981407),(532,71939757254718455763452074),(536,13578415989046484197455),(540,132507192090782),(544,9482765994900334485657),(545,1144052860528959672),(546,38387195211902016572244009),(547,210015244394575),(548,314470926191660846905205416009),(550,16711901310),(551,8117553791814291906722),(552,16040845470),(554,136904835915988),(555,9408979025202499076302),(559,1044962122311262374),(563,1400736589013245993),(564,1148549312391143611),(566,12396716465226540220488),(568,9445872506202018709708),(569,114912791199944),(570,131955422757064),(571,4686036005155095937084),(574,9445872497405590020283),(575,1040442028197372083),(577,11364014037526372597810),(582,2170443155347562347836541241622532),(583,1896141899443912786),(585,109411771653782902739001379),(586,62126366728217),(587,13423018071),(591,1153061708313125023),(597,28253503523),(598,1148554810352058526),(599,169341434658875),(600,23576045938032805247467550),(602,116556622078036),(603,140754603065503),(604,15168192699),(608,8389533737),(609,4612100383681993441312),(611,1826991),(615,129208119943351),(626,8486186866133690556440),(627,909835989534859443),(628,9408920470160737034395),(631,1035944475010695250),(640,128650444652630),(645,68311909718068061757792414),(646,1035937877940912200),(648,126456320147538),(653,13423018070),(661,5152311451789907329214400867582106),(662,14315177848892333588552),(666,855786745887121574),(667,8634112124235662671910),(668,981901275522916436),(669,17047478490),(670,1638485),(671,4169459615997909983273),(672,3615931166055868063782),(673,209465488687166),(674,486442641329258546),(676,8892402629447102455981),(677,70729171052474814881349786),(680,163284054065202),(703,13423018056),(709,136905304703061),(711,235302065684539),(712,1153060608600088764),(726,93700901641122298884218921),(727,126454038577239),(733,9298014799895098228885),(734,1459212463790161989),(739,563010433473806374),(742,1603413417128755307),(757,68725651202089),(764,8781708649257959547050),(765,1657393389933281325),(768,131957099708502),(770,8892389109851255054537),(776,138554573168874),(777,1071985916682657955),(778,1153060608600088763),(779,138554371817629),(780,9335174018015067340953),(792,441397847486029865),(795,13208440770560141221967),(799,9298194943330705350742),(802,16913113277),(803,11438125340071033815102),(812,7859033637662579933320),(813,1144046262788374758),(815,1144052856032034879),(819,1058466873409495223),(820,14905428604010761609250),(821,136905304703000),(828,16712073328),(829,1153061708514549950),(831,1711499812279394396),(835,9408974521053518610622),(836,9150458863353534398626),(843,1148557009912447166),(870,7158138430403755819029),(901,1148557009912447198),(904,3547457),(905,3514721),(913,233103042428978),(917,231453774987314),(918,235302065684530),(919,15436775526),(920,3514715),(922,3219733),(925,1715923141249335328),(926,1080992567657349204),(927,3186971),(928,3219739),(933,3285287),(938,9408924972110828871846),(951,3449141),(955,107212853936277),(957,3449143),(959,8781708649257691013290),(960,3383611),(961,3416379),(963,3383643),(970,1724912746170351648),(971,3416411),(973,1148547113099509926),(974,995399983804268701),(980,3219787),(983,229254751731762),(987,3449173),(990,96722921060251597363707960),(996,8892393622247377756318),(997,4685968442364458041376),(1004,1071985918628880557),(1005,3481957),(1010,195720653922345),(1013,3416427),(1015,3481963),(1026,227055728476210),(1035,140754200199351),(1036,13577884630819095298150),(1040,4169428064409286533161),(1056,11806425146921314607145),(1057,20670013481),(1059,136904701452472),(1061,1603418372179566597),(1064,13624737989),(1078,136355146301539),(1084,2031768),(1086,76171182144862936817508547),(1087,126457260212326),(1088,11438017255881013116984),(1097,14295793821),(1099,1135026967160651972),(1102,14295507102),(1105,12215058489),(1113,15772180658),(1115,1148554810351902895),(1123,170432825581606),(1125,210015244574799),(1131,1396146674501730326),(1133,120960574890179),(1137,89620667891861),(1139,68725651202068),(1141,1148520721666203814),(1145,169328817659940),(1239,69520245232862934485647510),(1240,2031828),(1241,1071986469458452675),(1247,25502392428),(1251,139104127639708),(1252,34156213174254881469030473),(1253,3383607),(1254,12214509622),(1258,1062978719374139562),(1265,1139541013624758459),(1267,15772475570),(1268,1396148323836420118),(1269,93695551328666912121307177),(1274,8154316667325106069658),(1279,1148557009375445199),(1281,1245224),(1282,140754468577483),(1287,563012082405703748),(1288,1148554810352320734),(1289,1342104578082299938),(1294,1630365194897940522),(1295,1071985917487964323),(1296,1040435979809480854),(1299,76170997623371307947630762),(1301,3383655),(1302,9335110958272690364570),(1303,563000534916071460),(1305,116554340130821),(1306,120960574791837),(1307,169328549183493),(1309,1144050657008746559),(1310,195719982514212),(1312,208915598630972),(1313,3383679),(1320,210015244476475),(1321,33249260510079333622497321),(1324,3416445),(1326,1153061708514517182),(1327,227057674862686),(1329,3481897),(1330,208915598639163),(1331,1860115304400543806),(1334,169883070087230),(1337,138554371448988),(1338,1612349146651091017),(1340,8781713157805590405283),(1341,3449209),(1342,2629943),(1343,120960574922953),(1345,139104396091548),(1346,3416421),(1348,3416373),(1349,2629941),(1352,113262516822174),(1356,1148521271623344282),(1358,196819494158374),(1359,196819964190790),(1360,1612358493171146822),(1361,3121461),(1364,4612100382582213328932),(1366,3449129),(1373,71939794188723605458084010),(1376,10201260072),(1377,9187528014428355788997),(1381,210015244501047),(1382,25502392411),(1384,210015244443703),(1385,1148554810352296158),(1386,139104059367485),(1389,210015244476471),(1392,495455339551440964),(1396,9445872496305608679618),(1399,1117025214779031651),(1400,1153060609002741948),(1401,59380205051945),(1403,113811936993429),(1406,25502392412),(1409,175925820317728),(1410,990909029164490907),(1411,1441182670775517215),(1413,170428463505430),(1414,15168135351),(1417,127007821717699),(1418,38387453335714659312222246),(1422,1441214007326761001),(1425,8634067138824910356628),(1427,1657386792662171721),(1430,210015244632151),(1436,1053968769662468258),(1437,1148557009375559900),(1438,1148557009375559868),(1443,1148557009375518942),(1448,128656686538949),(1449,1657386792662171689),(1450,10403119255),(1451,1548453),(1453,1387141674337378324),(1454,114854963468408778415644764),(1457,172627486793754),(1458,1612349146650828835),(1461,3449191),(1464,4685896363877215911974),(1465,13208364209366475661353),(1469,846779546229661850),(1474,102266125508775),(1475,77380144857966262831407275),(1476,72241988714110318246510746),(1477,195720318345257),(1479,14295400517),(1485,12765845008632473411666),(1487,1612350796187099206),(1488,1720444884026613847),(1494,4686036005156035477596),(1496,25703719004),(1497,15705358435),(1499,855786745484230699),(1504,195720318378052),(1512,3080313),(1524,12483739699),(1525,3481969),(1527,59380540596265),(1528,1630365194897940554),(1530,1657393389933281360),(1533,563000535117389846),(1535,3449189),(1540,140204444623079),(1541,140204444623080),(1542,1396148323836420134),(1546,13758865594),(1547,139103053717676),(1549,1076488965346123938),(1553,131957302050973),(1557,1139540463734972629),(1559,1736904),(1560,905331286368460871),(1561,1058450378654703779),(1562,8670825501939333439642),(1563,1720444883825385559),(1565,1044962122311000235),(1566,208915598770267),(1567,855787295844130979),(1569,1053958868621434964),(1570,1711436585461702747),(1571,4686036006805235810396),(1575,25502392349),(1576,1067481766225600674),(1577,9335110951675620638893),(1578,132507057873052),(1580,1135039063197188206),(1582,136905372786872),(1587,175926021685273),(1590,1135039062928777302),(1595,210015244501051),(1598,8892402629447102578844),(1599,1017936125225369795),(1600,8892402627248079315142),(1603,8892402629444485013660),(1606,1058450378587398298),(1609,873798943896707223),(1612,1117012562744901725),(1615,17047437407),(1620,15435849814),(1625,696360),(1630,16913170556),(1632,140754200355017),(1637,140754199961753),(1639,228706942173243),(1641,10403119253),(1645,572019281391738921),(1647,3137857),(1648,572004985593102361),(1652,111230030895653536008077418),(1653,14094370921041806483550),(1656,11806425148020893351977),(1664,15385543878074224230441),(1666,138554169589859),(1669,20871340073),(1674,8634076146023695663258),(1675,128657827389637),(1676,1080995317913796767),(1679,139654889177183),(1685,13355938164155175510058),(1686,202317723713613),(1688,1878059875398467634),(1698,4169446102448839639090),(1699,227056332455986),(1702,9150639029325103300719),(1704,12765570287405265018909),(1706,15772115107),(1707,15772082339),(1712,136347495653459),(1713,138551887888471),(1714,16913072252),(1718,508965587268288553),(1720,572019282264440900),(1722,13624737991),(1726,140204713124072),(1727,11806425148020893351983),(1737,508967238280994857),(1743,855786745484386458),(1753,120960977592474),(1755,563003835195998267),(1756,113812272791734),(1759,10920981429183024775204),(1763,11437553313642615029798),(1768,106663500767381),(1770,138551150084245),(1772,7748737179928536990979777603788882),(1775,71939609680754869359984802),(1777,4612100382582213328916),(1782,1657386792662171695),(1783,1144045709810909342),(1787,1711436583985127484),(1788,1441184869865873447),(1790,69520245214845787197161622),(1794,563012083211141161),(1796,8486331036855090561174),(1802,4685914397519326462002),(1812,1062978720179380399),(1814,16644489273),(1816,176487052132411),(1817,119860593516741),(1818,23891640325),(1823,3137883),(1829,1148557009375428795),(1838,124808261599429),(1842,8389492777),(1843,136904768413849),(1844,563009331009085466),(1846,1387141674337493012),(1848,1153060609002922204),(1851,195720318345284),(1853,563003835665760306),(1862,1491001),(1865,4612172461069388365874),(1872,572025878461775931),(1873,572025879401316414),(1875,887277853652828252),(1877,38387453497865138430525490),(1880,11879694507),(1881,4686036004055584309303),(1883,14027415752),(1884,8670992119180412764308),(1885,6491123774564630662586285318012960),(1888,107212988154007),(1889,932356736383549611),(1890,119860459299015),(1896,4685968447312394436646),(1900,9335124487216131555484),(1902,1144046262788341919),(1904,130306423758996),(1906,140754602672223),(1907,121510733455532),(1908,9335137999664885350570),(1909,8781695141206715383966),(1915,8634080632029593223327),(1917,1139532216055341243),(1918,1148557009375371451),(1922,139101912670395),(1925,208915598811227),(1927,4612194984563808100400),(1928,140204444623049),(1929,136901614297225),(1933,1148548761762881719),(1936,229256563884123),(1941,9445818463005819003055),(1951,124809335447747),(1952,1720444883556876335),(1957,1720507014486941758),(1958,62129789820969),(1960,5213205737435330040287445438906521),(1964,105015575634082),(1966,14294949957),(1967,1148547113099706558),(1971,842270998262964375),(1979,1139540462862434491),(1982,1736856),(1983,195720653889581),(1984,172627285237786),(1985,8855473066866287550488),(1995,855786745484419246),(1996,76775645036653097337471014),(1997,140754199953560),(2000,8634112170970812768340),(2002,1135033562149388356),(2003,1053968768856744022),(2005,1035896641356087355),(2010,15503679651),(2011,76171071248199321818316956),(2021,2031816),(2025,1139539913106489517),(2032,1062978719843868847),(2038,138554573144173),(2044,122608030015637),(2048,17047478447),(2053,228706942173246),(2068,94909827262544455701856282),(2072,594283158134536328401124917446),(2099,8707921672961711890605),(2106,9187564044324349452482),(2115,106663500800151),(2119,138548666662999),(2123,16912679036),(2126,1035927976698961979),(2133,8523251547150365376687),(2135,13577312604388932247593),(2143,16912449573),(2156,14094393464882962882654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2266840 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x246c4ab82651e1d 0x34401380790b4a 0xfc2948c9f0a42 0x5c1b185f306c6) (w 0x4c02d4017806a 0xd62948523007e 0x19a200bc0170d45 0xd448d4079847e)) (q (w 0x47601a897881a3 0x1b320dbc1471cc9 0xcdc58588e7018a 0xcec41582830ef6) (w 0x104c6cf8afd000e 0xa142ef811709ea 0x181c0fd87d90786 0x14840a484391aaa))) (q (q (w 0x6dc06841d3813a 0x4c379802503a6 0x9a0dbc0170d5a 0x4c01f81b7010e) (w 0x6de0998128810f 0x5c37684c106c5 0x5e0438c9f01a2 0x21e039835f0a95)) (q (w 0x425a0e9c4c70dcd 0x8462c41d99996 0x23ac6ab81d083ef 0x2401341f980d2) (w 0x764350892703f2 0x2604009805b0902 0x7dc6b285a5132e 0x36fa0eccd650b4e)))) (q (q (q (w 0x120485f82710aa2 0x2694009805b1302 0x16944cb81b90aae 0x76449e82c70b4e) (w 0xd320eccd65124e 0x17d4193837b011a 0xa542c388d7160e 0x272c3c98b8b11e6)) (q (w 0x3e945428a891456 0x189c3a8874f14c6 0x9c40cc8dbf01aa 0x6e42ab887b217e) (w 0xb1c4d28265132e 0x359206ac927127a 0x93407b41999982 0xf1c1e2842901ef))) (q (q (w 0x159c32685990b2e 0x3cc0fb81f98026 0x425c0cc86ed03b2 0x28403e41999aca) (w 0xdec3988b650862 0x1f843fe87ef0466 0x1c8c6a2872d0a8a 0x423a0fbc5570f5e)) (q (w 0x7660ec89811cce 0x8ee5818a7d13d1 0x3560cc81d901a9 0x3520ccc4170bbd) (w 0x1bca06acd651e22 0x34120ecc0d50cca 0x3854085899701ce 0x2e41ba40e7888a))))) (q (q (q (q (w 0x87c16480c50512 0x263468f8fb50702 0x249c32f827101ce 0x7644d2806312a2) (w 0x26b449e86a3057a 0x27aa062c6a901aa 0x3144cb80e788ce 0xaf406a865f124e)) (q (w 0x31649e86a904e2 0x2602073c27101cd 0x16946b240c5818a 0xf544b141d9818a) (w 0x26b403d88c70b4e 0x24f44cb81b901aa 0x1ee0ec80c5124e 0x260473385a71ac5))) (q (q (w 0x1ec66586f300f6 0x14b203dd09701aa 0x1a062c447036a 0x45c2ef82830826) (w 0x76a06acc5503f6 0xc320dcc08b01be 0x1ec65e41d98222 0xfec0f283da80f7)) (q (w 0x122c7be423f87fe 0x140c2598082848f 0x3df2124c03f0d5a 0x48c082424b853e) (w 0x351c2014285811e 0x4141be842104ee 0x164142811f0932 0x76c6cf87410f52)))) (q (q (q (w 0xcec22580f90c8a 0x22c26d84dd1bb2 0x290c3c386d301be 0x20ac41284770f6e) (w 0x140c3568afd0652 0x90a045c52508f6 0x3cc617411f8916 0x9c140808a8487)) (q (w 0x47c02d85251d42 0x22e1248503007e 0x47e37682cb00a9 0x13240fec1fd11f1) (w 0x2bf4415858b0652 0x1432124c2d70a06 0x4c02d847b098a 0xb847be42958116))) (q (q (w 0x122c14a85a70d56 0xa56045811f0dda 0xefa124c2e10491 0x67415583830096) (w 0x32a44bc8863153a 0xacc0d784c50966 0x136c4158b6b17fe 0x37dc412878709ba)) (q (w 0x32a2025c47b0a06 0x924025419d8966 0x2014013826f06b6 0x209433c819d1b6e) (w 0x5c23d82951bee 0xca4045801300b6 0x91c24582428097 0x12cc280404b8096)))))) (q (q (q (q (q (w 0x7e60fc819d8042 0x7e2121c6ed14b9 0x1694604829f0096 0x122c7be808b0a7a) (w 0x32a41388e7a83f3 0x11ec28184b31262 0x7e4045801300b6 0x127c256404b8096)) (q (w 0x216a045c6ed00e2 0xb7418841f99096 0x92601085c6848f 0x246a0fec1fd0cd5) (w 0x3ac434742958982 0x23415142ab8bba 0x30cc32282ce8547 0x35477342c38406))) (q (q (w 0x10e433388b30796 0x356140809d1aaa 0x10dc28e813513e9 0xb1e13b8104858b) (w 0xb1425142cb9bc6 0xb2a162c5bb0942 0x1d0415284dd050a 0x37c19481b9037e)) (q (w 0x20943c386d30696 0x67c0a742cb95fa 0xa4c14884df016e 0xb2c0018275020a) (w 0x1b4c1a580df0652 0x20943c3882b0ede 0x1d0457e882f0e26 0x120a0a7c1b90e6a)))) (q (q (q (w 0xb5c162826f0502 0x9c19486d30676 0x1dbc3568acb00c6 0x67e01f8afd1056) (w 0x10e402c87d90171 0x2f462a86050f92 0x17ac48f42cd813a 0x28cc15242cf84c2)) (q (w 0x2474009892885b3 0x177c17c86c485bb 0x192430189ff08b2 0xb7e1af835d000e) (w 0x2652172cefb1c95 0x11cc2d1892501ce 0xcec3258f2b0d16 0x35844c540e79276))) (q (q (w 0x109c0f743218026 0x4c4c588770e56 0x26542af894f04e6 0x1c0b28b470642) (w 0x13d47168db901ce 0x39e4ce833b0162 0x29c0b2c2e713fd 0x3b641c88ae8814f)) (q (w 0x36e4073863d06a2 0x305418a8013014e 0x894058851905ca 0x16b2053cc170442) (w 0x39e52e89251a16 0x7bc6a8848d09b5 0x21dc2c7872b0e62 0x25fc24082e784e6))))) (q (q (q (q (w 0x39c01880070286 0x19ec4ce855f02ca 0x29c52e8ee5132a 0x2c460b820b044a) (w 0x4c4c5831509ea 0x7ba018c2e5129e 0x2e3c51e40a78e56 0x279c01740b1834e)) (q (w 0x98414c80ab0162 0x24e45ff876f04de 0x69c260882b1552 0x110c15e8afd0652) (w 0x12c4978913127e 0x130449c402f8d5a 0x244c0178f110163 0x39e1ff807c805f))) (q (q (w 0x11dc091844b0595 0x1a5413a84dd09b6 0xca45548a2f0532 0x290c3c381a703df) (w 0x2bf441588250ede 0xaf449f821709f6 0x24cc42986a91816 0x82e005893d1226)) (q (w 0x7be57e8aa303dd 0xc8a165c9cd125d 0xa9c41c81a70966 0x244c49f84bb10a6) (w 0xb9649889351272 0x24b417280eb00b5 0x244c66d84bb004e 0x2c49c8d7d127e)))) (q (q (q (w 0x2a2c24140eb9262 0x2e46aa8be90132 0x18642208315039e 0x128400982bd0186) (w 0xb34031892a8133 0x1bcc00982610196 0x4c2508099127a 0x34c7a642cd8d46)) (q (w 0xa22172c939126e 0x24b434d8027074a 0x12ec2b3806308ca 0x99449880eb0542) (w 0x244c00582e51272 0x24fc10b89330d3a 0x3dc2ee40eb9afa 0x189449a85670b32))) (q (q (w 0x24e422080eb0c36 0x2c6be893f05ca 0x3ae34e89130d46 0x1a8c075850f0131) (w 0x244c10580b08133 0x32a058c099127a 0x2c416684f5005e 0xe7a017c099127a)) (q (w 0x266495828b17d2 0x1b0c3ed807f0135 0x210c12b85e50ee2 0x24e4495806717de) (w 0x244c0d386a30b4e 0x24b466089350aae 0x24da033c2cb04d2 0x19a03fc93905de))))))) (q (q (q (q (q (q (w 0x1fc260893d0c2a 0x9a449685a71272 0x19e16586a31226 0x19c41ca80391861) (w 0x2fac2bd81e11542 0x20ec5ff8aad16d6 0xe62ab86251072 0xe41538c2b00b5)) (q (w 0x24d43128d930bca 0x24fc74682cb108e 0x2c49c82650dd2 0x19c3508913034e) (w 0x305c1f684b88073 0x24c4150861b06fe 0x11ac2b382c11266 0xb2c01c892d0b56))) (q (q (w 0x1ba40d38099127e 0x1fc746893904ca 0xe648980670016 0xbe165802f0d51) (w 0x130449c85a70195 0x244c0178039127a 0x24c35e81ce805f 0xbc15440398a1e)) (q (w 0x19e0388456805f 0x155c54e82410961 0xe4144825880ff 0x1a01cc6150a1e) (w 0x45c1898db30402 0x24e04e81cf0512 0x12841d580bb00b1 0x1b4c3234099893a)))) (q (q (q (w 0x20ac412877b1486 0x2c614381968137 0x16e02d806b1315 0x11a065c1b70615) (w 0x17c00384071d86 0xc4a023c20103f6 0xa040c3805f836e 0x26646d809881d7)) (q (w 0x21a090c121063d 0x4cc006408782be 0x2b628c80ac830f 0x1b8a0cbc27703bd) (w 0x6de31e86eb05be 0x73e55d81fb182d 0x1aec0e741e18d92 0x24415141cf8c2a))) (q (q (w 0x82e2b78a788123 0xaac34585a31d6d 0x38a42a485db04d6 0xc9c14942178ace) (w 0x9663118dec84af 0xf6a134cc170131 0x26aa143c3ff07f6 0x9c4a7428b807e)) (q (w 0x238c3bb8b388543 0x3852153c4a70547 0xa2c33c806d04e2 0xa2c1a38bb30d3a) (w 0xa43ae406d8d3a 0xffc0be8eab1426 0xcb450e857909a6 0x38d4674866d0ab2))))) (q (q (q (q (w 0x1b466083470cf2 0x20ec5ff87eb17d6 0xa6c06b8839106e 0x327c010869d0516) (w 0x2fac05a402989a2 0xaa6010806d9076 0x2e82153ccc1054d 0xa9c18e850100da)) (q (w 0xa401782811996 0x11f401085e51846 0x13d417483b50d86 0xa634e828b0016) (w 0x28a160c00b0639 0xb02051c00b0dd2 0x179461182a70552 0x332c14086c308fa))) (q (q (w 0x2c34e828b21b2 0xa9e06180a3193e 0x88c188805d0235 0xcbc34d86c50ae2) (w 0xa9c60b8519015a 0x88e05180c30502 0x78c4be8a1d12f5 0x46c26e805d0902)) (q (w 0x48202ec05b01f2 0x34b426e81f9028a 0x19c428084810aa6 0xf441fc8e67000a) (w 0x10fc231846508ea 0xe4402e8b7b0182 0x2b434d8571071e 0x13d435f85190a2e)))) (q (q (q (w 0x196c02d80210502 0x1e5c41c8bff0a76 0x20ec5f588370fd6 0x88c86c883d0e26) (w 0x327c005869d0516 0x1a6a02ec0c30146 0x91c18541219e7e 0x266c5a98920828b)) (q (w 0x17940a281e30b82 0x8406182810d92 0xeac16041458016 0xa8c3de84a7143a) (w 0xbe415982bd05c2 0x1c4401081e3031a 0x5147828315107e 0x17414081211672))) (q (q (w 0x20dc3f5883b17d6 0x2c34e828b21b2 0x2ecc06180a3193e 0x6400d82988447) (w 0x5ac1a583708033 0x1ba41da80a28037 0x173c01b83108147 0x324c7be42478ada)) (q (w 0x15b440b86a1056e 0xa6622a8b0d0ade 0xa6614c8e671ef9 0x152125c00b0495) (w 0x1cc06042a38dd2 0x2c0ce407580ea 0x8439e82990496 0x83a060c2990016)))))) (q (q (q (q (q (w 0x6e407e83ff0336 0x53c26e84db03de 0x11dc52187870c66 0x2bf419482d1104a) (w 0x217c02d81f5188e 0x14e40e3896d1232 0x30403d804b007e 0x152a07ec2e9004a)) (q (w 0x25ac07c82ad1f6a 0x2fac3c390af09ba 0x17a4622882d104a 0x71c025896d00b6) (w 0x47a0a7c017004a 0x53c4b7811f8486 0xa0407e835b03ea 0x1ec0258919004a))) (q (q (w 0xd6c08f40fd8182 0x53e29d8462823f 0xa0470488b31925 0x3f617080fd1aae) (w 0x31744b7804b0969 0x1ec02582e101fa 0x2e82060cf7d0182 0x133c06940fd87a6)) (q (w 0x16c34e829501fa 0x133c0a340d38cca 0xfc33c80d301fb 0x7bc0d38a0281a7) (w 0xb5c27d83290032 0x399c00b87871486 0x20ac3b780d30b42 0xfc07e8c3d104a)))) (q (q (q (w 0x173c189401980b6 0x1b4c34d80370676 0x22cc01f801719d6 0x30f44128a430502) (w 0x34e02d85e518aa 0x1a3476280e904d5 0x10e4003846f07e2 0x3c4c162835906ae)) (q (w 0xeb483a84431cce 0x1ab406982811166 0x3c4c0d940d38182 0x30422185a705c2) (w 0x1ab4069889681d3 0x118c00340d38182 0xf340cdc43901fb 0x10bc1ac83570a76))) (q (q (w 0xb5424e82c5086a 0xa04459801901d2 0x3043568b0d0ade 0xd5c0cd40e981a6) (w 0x421c6fe419b86b2 0x66c185830d0402 0x2144219853b079a 0x34c32280e90756)) (q (w 0xa044598b0d0ade 0x34e00c86ad0182 0x67a074cf21106d 0x51c790883709f6) (w 0x34c130852500b6 0xfc02d80c10536 0x3e0c25f8c6c81a7 0xfc06986f31996))))) (q (q (q (q (w 0x206200cc0190d5a 0x14dc41d83df17d6 0xfc01090d91f32 0x1a6a069c07b0016) (w 0x5120cdc2810322 0x2b400586c91846 0x5165d980c10502 0x19aa0cec2230181)) (q (w 0xcec63382d119e2 0xc54198819d0626 0x1fac5f58711028a 0x436441b883b107e) (w 0x1ec005803f0502 0x2d5c058419d8032 0x66c0ce856f0782 0x67e67590d8833b))) (q (q (w 0xcc417d81290575 0x8c05841b38502 0x1b240a2860b0ade 0x1fac0608281015a) (w 0x51641d8beb106e 0x35c2058c56f0161 0x39412c844901ce 0x3dfc49085e717e2)) (q (w 0x674491884f0c4a 0x1e5c0bc80c10916 0x2a1441d8beb0fd6 0x2d5c05881b3106e) (w 0x16c005819f028a 0x66c00c807b007e 0x847a6899081cb 0x39e03d800b1326)))) (q (q (q (w 0x2c45ab8fd30045 0x394073891e8047 0xfc02d80230a4a 0xa0400c807b015a) (w 0x8e7da819b0182 0x7ec116840904d9 0x482058c32f0c16 0x9a4058857100ba)) (q (w 0xa0434d800b0356 0x17424e40e58182 0xa0434d85710716 0x338447c405d8182) (w 0x20e43b78b5b1236 0x37f418a833b1e96 0x2ec6e88283003e 0x305c25080ab19a6))) (q (q (w 0xb5c02e88b30162 0xa040d585ab1cce 0x394060800b007e 0x17600c807b0046) (w 0x23e43358f4d1211 0x2c425f86008163 0x2c02e84cf0042 0x3c2058c01900f6)) (q (w 0x2c41708c930172 0x137407c807502e6 0x12045d088370f2e 0x15a402d803f0c02) (w 0x8414080230d36 0x327c005805d099e 0x1ec060851909ea 0xe8c05840198032)))))))) (q (q (q (q (q (q (q (w 0x1a6c02e85690032 0x6606082810046 0x11440f98a211ded 0xa8c05186150cae) (w 0xd6c06086e90d2e 0x63402f8c3e8047 0x34640b18f1a80bb 0x17447582e101b2)) (q (w 0x6408f835b0502 0x4cc274800c80bb 0xaec0b78c3f135e 0xd6c1408fb500ba) (w 0xb1202ec019023e 0x8c1ad82b505c2 0x17e00c80c10502 0x367c2a58c1b03a5))) (q (q (w 0x3cfc84340758626 0x17434d805f00ea 0x641ad80c10502 0xd6c1d182c480bb) (w 0xa0402e88b30046 0xb0a02fc0c10032 0x30cc646813314e6 0xd6c011805d00be)) (q (w 0x80c51340238032 0xce202ecc330ade 0x4d4006405f827e 0x3ed402f8a9909d2) (w 0xa0405682ff00ba 0x6408f835b0182 0x279c103400d8046 0x4a415d824d03a2)))) (q (q (q (w 0xa041088a99026a 0x6417f805f06b6 0x1a02ec00d0046 0x1184043832f019e) (w 0x1a5c1518c170c2a 0x8c006805d0dd2 0x641ad80c10502 0x15dc7ae8afc801b)) (q (w 0xfc53387d5104a 0xa04060869b0aaa 0x30c03d8013028e 0x9542d54019801a) (w 0x6442b88ec11cce 0xadc00c833b0a6a 0xa04060869b013a 0x6600680c300f6))) (q (q (w 0x8e14090ab0a95 0x13d402ec54315f9 0xd5c0038db300eb 0x15a408b80230676) (w 0xfc04e80190ad6 0xa04060869b0026 0x34061807b002e 0x3406180130886)) (q (w 0x8e00b86d28033 0x36cc27a801700b9 0x30c03d8013007e 0x5c03a84a080bb) (w 0xd5c003805d19a6 0x4c01f809d0676 0x30c03d82e10182 0x128a02ec019001a))))) (q (q (q (q (w 0xaec0c881170716 0xb8402e85bb16aa 0xa04060869b0032 0x2c8a03ac00d0186) (w 0x16ec03a8d9f1dce 0x30c00c82e100ba 0x6600680c10502 0xc541f48ce10349)) (q (w 0x367c1888ccb0676 0x35408b81fb0de6 0x2246ab850f1dce 0xfc00c88b30cce) (w 0xa04060800d0026 0x20945218022801b 0x1f640c983150d66 0xe403d84f51dce))) (q (q (w 0x66009803f1aaa 0x64276809d03a9 0x3403783691bde 0x6604e80130676) (w 0xe8a011c25d1bdd 0x21201cc0dd0802 0x2c03d805b09f6 0xd7c76e8315007e)) (q (w 0x186c2ea80230622 0xa2400c833b001a 0x82202ec4b90ace 0x2a417f816100be) (w 0xa2400680b90746 0x5c04d8acc80bf 0xcec03d805f00b6 0x177a02fc00d0032)))) (q (q (q (w 0x1d61278b7b13c6 0x271c00f82f90bbd 0x1c0b08eb90176 0x17c5168c1700ea) (w 0x12e4144800d00de 0x1ba430a407580ba 0xe8c06e80a8810b 0x177c539804d0176)) (q (w 0x174144800d05f2 0x21e03a808506be 0x239a044c3a31f35 0x1ec017809b8156) (w 0x283c00240a389ea 0xb541ca8e5d005a 0x28c054803901ba 0x7ec2e7808909ea))) (q (q (w 0x1b8422980870622 0x12e42aa8289001a 0xd7c1ae800700ba 0x1603a808500f6) (w 0x19e406e8ea705a9 0x26c03d85550152 0xb627d807b005e 0x21403d80050dda)) (q (w 0x16c006807506be 0x1625c82890032 0x20e4055876f1cd9 0xe8c7a584a51146) (w 0x3c1435f803f085a 0xbc0058615010a 0xc5425c8567001a 0x1164569802c8073)))))) (q (q (q (q (q (w 0x17c322835f082e 0x1764188803900f6 0x3414484b9000a 0x1600c805b0676) (w 0x642058389112d 0x3a406b402d800a 0x8c2f2835f007e 0xb42f185e10c36)) (q (w 0x6402d800d00f6 0x1445983030ada 0xe60ab889c805b 0x186c1348b270afd) (w 0x179407a812f0bc6 0x15b400f86c900a6 0xfc369883b17d6 0x32405a401f810a))) (q (q (w 0x4142cd873f0b4a 0xafc085822f035e 0x137c240848910c6 0xfd41c6814309b6) (w 0x1784003861b0cc6 0x13d435d8fe10bba 0x2fac3888039003e 0x20dc41d883f0f2e)) (q (w 0x19e401f806f0da6 0x2c30a8085193e 0x3401782e9005a 0x15b400c805b0676) (w 0x22cc18182f704de 0x2842002cd55000a 0x129200cc06f08b2 0x7e20b8e33085e)))) (q (q (q (w 0x6662a85df0032 0x1794016c127075d 0xf3c01f801f0bbe 0x6403d869b0ace) (w 0x27c01b815d0046 0xc144598d55022e 0x660068005060e 0x14742038ee10bbd)) (q (w 0x128401b81170032 0x27c006815d0046 0xc1c6aa83051166 0x1bc0cc4019800a) (w 0x6404289c70a2e 0x27c01b80230942 0x5744598d55022e 0x340028305060e))) (q (q (w 0x314c28e84a0800b 0x6600280590d32 0x3b642a4887d0945 0x1e7402c80190972) (w 0x177a00cc0050942 0x6400fc43b085e 0x27c11b40198942 0x177478286990ada)) (q (w 0x1472011c6131576 0x1e7400f8023138e 0x178a00fc019000a 0x7c34c8289025e) (w 0x22cc04f8312803f 0x143098019003e 0x22cc08b83128033 0x1a643bf8288803f))))) (q (q (q (q (w 0x143098019003e 0x113c18488b28033 0x3b9c00384591b66 0x8040fd809d0292) (w 0x8e04f84a0803f 0x100400286131166 0x7ec01b809f00b2 0x6400286131166)) (q (w 0x17629d81668073 0x7ec60b8039046d 0x10dc2518019000a 0x640fd813f00b2) (w 0x17e0028039061a 0x5dc2318167000d 0x7c10086970a76 0x397421980390bb2))) (q (q (w 0x12846e880bb093a 0x640fd8099079a 0x159c02f88b30746 0x191400286130d36) (w 0x17c24e80991cba 0x7ec34d8039061a 0xe600286130032 0x225c21d842f0bb5)) (q (w 0xe1c24e405f893a 0x1bb4341814e80eb 0x4f405e80751f36 0xfa043c69918fa) (w 0x139c37383c9005a 0x1ec043887d18fe 0x14309801f001a 0x179401c82890d32)))) (q (q (q (w 0x11d2016c0190ba2 0x1d40f88463074e 0x1a5c0e786090a76 0x184c00f802d0016) (w 0xe417e8289000a 0x40c2016c0190ba2 0x1ec00586970a76 0x1a0c34086a280eb)) (q (w 0x1b8a043c53b08c6 0x1ab40ff80870dda 0x7c41d383a900ea 0x1a640028613003e) (w 0x642e880390512 0x1ec00b8eb280eb 0x1b9c27a8c17007e 0x1d41c3845d094a))) (q (q (w 0x7ec002800d005e 0x179401c82890032 0x4dc250402d805a 0x14ec1f680db02ce) (w 0x7c0068697039e 0xbf434c80050c26 0x80401680070612 0x7ec0f883a900b2)) (q (w 0xe414480190ba2 0x1bb409b805c80eb 0x17606d8f9b0942 0x17602e817101e9) (w 0x58c3738eb3007d 0x21e01780410cb2 0x3e6c0b386ed0a75 0x4e400b808701b6))))))) (q (q (q (q (q (q (w 0x1ec0ff805d09ea 0xe9c1d4805900ea 0x7c0fd800d03e2 0xa2434c80050c26) (w 0x179401c830905fa 0x80401680070ba2 0x7c02f405d8032 0x6434c80050c26)) (q (w 0xe4144805d070e 0x4dc06d816680bf 0x271c29d84a507da 0xe1c02f8697039e) (w 0x34016800700ba 0x14309801f0402 0xc2417e82890d32 0x162016c0190072))) (q (q (w 0x176c4d9840b1126 0xa2434c81fb005a 0x14200cc0190072 0x419a016c0530f3a) (w 0xe634c82890712 0x1461448b890971 0xfc04084bb0105 0x17cc73b80b280bb)) (q (w 0x3c2c4168beb17ea 0x19e4785882b17fe 0x17402fc10d0c7a 0x16c00c861b001a) (w 0x186c02f405d80f6 0x17202fc07b00b6 0xe541d384f5182e 0x7c02988930942)))) (q (q (q (w 0x64028856d0bc2 0x129202ecd55000a 0x1741c485d70f3a 0x176002801900a2) (w 0x21fc0d280bf07cd 0x10e4003864f0d9e 0x186c01f853b02ce 0xe9c02f807b002e)) (q (w 0x8042eb8893072a 0xc3c04986c901b6 0x4ec09e80bd026e 0x15b46aa800d00ba) (w 0x176002801900a2 0xfb435f8c35182d 0x7c4ea405f8c2a 0x1784513812e803f))) (q (q (w 0x239a03ac56d061e 0x1641d4849d09ea 0x17c03d807503f6 0x3401780ab0eee) (w 0x64028801f00ba 0x16202fcd55000a 0x17c25183a90072 0x6402888b300ba)) (q (w 0x28d402c4039800a 0x8ac026849d0752 0x14401c85cb061e 0xb201cc019000a) (w 0xb601c8309000a 0x1b944128a5f007d 0x16c08d815f187a 0x1c04e801700f6))))) (q (q (q (q (w 0x1a8c2d5864f0ca2 0x1ec00c861b000a 0x16c27d88e6809b 0xbc03d86f30026) (w 0x1284055804d001a 0xe9c01689c718aa 0x12742f280391166 0x14745d6844c805b)) (q (w 0x186c03d84f5002e 0x271c21d85e50032 0x22cc184802d0f3a 0x1b3a016c0050072) (w 0xfc64f84df1c7e 0x186c27a851d010a 0x3e424e805b0032 0x102c1fa8d55003e))) (q (q (w 0x15b401685e10712 0x7e01c88b30612 0xe2400f879d1609 0x15b4184802d0bc2) (w 0x7e01c80051166 0x8e6aa80390046 0x1ea016cf050a39 0x327c016851708ee)) (q (w 0x8c27a8315007e 0x4442ea825d0616 0xa2425c8037022e 0x146aa8039003e) (w 0x502002c0190c36 0x167c0d88175001e 0x66137802f1522 0x5040078ddf0361)))) (q (q (q (w 0xc1400c807302ae 0x9bc012800d005e 0x1e5c41b8aca801f 0x3e40e38c9f09c2) (w 0xe3434d800f061e 0x2c21485e307ea 0x1aec4e389e31aaa 0x1ba401f800d005e)) (q (w 0x3e002802500b6 0x377a00cc3dd005d 0x9c400c401f9626 0x3400fc02f003e) (w 0x12e4374800b004a 0x3554002800f0402 0x8e34c8246801f 0x1bc00f80370619))) (q (q (w 0x94006800f00ee 0x8c374800b000a 0xb66aa89e3138e 0x3401685cb0479) (w 0xde2016c6e913c6 0x6458981f11586 0x278c4e380230c12 0xa242e4826f1aaa)) (q (w 0x9400586e9005a 0x7a01bc00d000a 0xa2401b800f00ee 0x9400686e9005a) (w 0x271c011800b000a 0xc3a007cd5513c6 0x7a016c0f71eb2 0x178c10083030d2e)))))) (q (q (q (q (q (w 0x2c012859f071a 0x271c09a802d0046 0x278c002800f076a 0x7e144800d1aaa) (w 0x1c2c18185f9079d 0x3400f80190dc6 0x278c011800b004a 0x271c00780051aaa)) (q (w 0x3400c401f84de 0x9bc00a80250016 0x278c2e5830f08d2 0x271c00783b5026a) (w 0x8c34d8005003e 0x3e6aa89e3138e 0x32cc00fc5570c61 0x62011c1c7005e))) (q (q (w 0x7c48c40198b02 0x7e01781c70046 0x1c2c37484690dc9 0x140128521193e) (w 0x1b1418a801e8047 0xbc13880190dd2 0x94007800d0016 0x95c0824019800a)) (q (w 0xe140ef8743050a 0x137426d80950296 0x75c0c1876f0f2e 0x10645b88839106e) (w 0x9c415f8acb043e 0xba434e803f003f 0x71c02d800d005e 0xb60118005004a)))) (q (q (q (w 0x1cbc0868a0508e1 0x9400c802d0dd2 0x246200cc00f000a 0xafc1b7826509ee) (w 0x2b2c33c883f0e22 0xc54374803f068e 0x6427a86c9076a 0x16c006802f0046)) (q (w 0x3c0058005004a 0x23c10c8284801f 0xd140bf84dd09b6 0x2aa43bd872b0f0e) (w 0xafc473882b104a 0x259c1388afd0652 0xbc17481c7002e 0x9402d81f5001a))) (q (q (w 0x1ec025800510be 0xfd41d94005801e 0x2ec456d400f8bca 0x34017803f03ea) (w 0x66356802500b6 0x1bb445b8355044d 0x2462011c5a10c86 0x31144168beb16a6)) (q (w 0x8c010896f0bd2 0x25b4012805b0032 0x1ba400a4019800a 0xb600c807b002b) (w 0x53201bc0210e79 0x10641fd818105b2 0x310c2ac832d143a 0x1fac3888213045e))))) (q (q (q (q (w 0x20e441b883f0ede 0xd1c29c8adb0216 0x9c415f802d007e 0x1ec005802112de) (w 0xbc42f896d0032 0x9402d8005001a 0x13dc292801e8033 0x16c23d82e90d3a)) (q (w 0x64012800d005e 0x12c03d8015007e 0x8e40e240198032 0xd1c109822f06a6) (w 0x25f44818a1d02a2 0xb61388a3712f6 0x12fc39585591211 0x1dbc02d802d0902))) (q (q (w 0x20fc38888370fd6 0x20e43bd82711b8e 0x2c01080c301ae 0x228c374803f000a) (w 0x248a016c00d005e 0x31c4cd897d042a 0x2d42e68ce88073 0x20e441d8bff17d6)) (q (w 0x14010803f0d9e 0xca026c07b002e 0x134009805b0072 0x14010800d005e) (w 0x3814490403980f6 0x20ac138872b0ab2 0x19e43008c3d0902 0x14010800d005e)))) (q (q (q (w 0x1092026c05b00f6 0xe601c804d0026 0xa241d1850b04a5 0xe841e280731876) (w 0x2c540d7845f0b36 0xbc42385a5057a 0x140108019001a 0x1554157806d007e)) (q (w 0x120414f82710e56 0x13d40148601005a 0x20e402d8019005e 0x327c010803f0d9e) (w 0x3400280390186 0x327c3008481003e 0xbc174869d007e 0x30c02d8021001a))) (q (q (w 0xca014c0050072 0x3304019c6010976 0xe406180290dd2 0xa6002800d0042) (w 0xa400584fb00f5 0x302456d803e8073 0x2094521800d005e 0x2c03d80390d5e)) (q (w 0x45c29540398052 0x1dc20f86990ad2 0x45c8008d14809b 0x8c7da804d000e) (w 0x6404e80050b42 0x13d47594007801a 0x1c1648017093a 0xfc005807b0b42))))))))) (q (q (q (q (q (q (q (q (w 0x64014802f0046 0x1e01c805b001a 0xdbc13285e71241 0xa7c35482bd068e) (w 0x20fc3888315005a 0x30c02d85250d9e 0x1ba401f800b0042 0x145c361800d005e)) (q (w 0x1ec2f280191e0a 0x8e0028007028e 0x55405582bf0525 0x9c41988315005a) (w 0x149436788390ede 0x2c01080c300b6 0x3401786e9007e 0x3c1428b86c30d42))) (q (q (w 0x51c03d85e50032 0x16940208005000e 0x120400f40198046 0x1ba401f85250c02) (w 0x1b14010805b09ea 0x1ec00580c30d92 0xbc174869d028e 0x1c2f28005001a)) (q (w 0x13ec16740078032 0x14009805b0b5e 0x2c03d800712f2 0xfc1a38ea28033) (w 0x34017811d0032 0x2644005807b0bda 0x247a00cc005000e 0x6401089931e9a)))) (q (q (q (w 0x6600380051322 0x16c240827103ed 0x213c490848b0186 0xbc29f891b1392) (w 0x1c5d98019001a 0x17ec03e401f800a 0x9ec3f782330f0e 0x1ff41fe83ff141e)) (q (w 0x13ec0fb882d104a 0x12047858f210772 0x7c03d839d05ba 0x246c490884f1392) (w 0x34017853f01a2 0x122c00280071766 0x1401086790032 0x9c45298118803f))) (q (q (w 0x30c02d86010902 0x34017801f1fda 0x8400c80071766 0x3c440ad4019800a) (w 0x2c03d8005028e 0x20e427a8300803f 0x7c01f8ad11d66 0x2ecc006802f0976)) (q (w 0x5c0028147000e 0x7e00c800b00f6 0x51c00f8e651235 0x1400c800b00f6) (w 0x7e1e88c2f0033 0x34c3bd829d0225 0x1b4c70a804b1072 0xd1c7d08fa70a5e))))) (q (q (q (q (w 0x2ecc006802f007e 0x9402d8005000e 0x12cc30040238032 0x12c03d800b0042) (w 0x2c01b4029800a 0x3c44124402d800a 0x2554016807b03ea 0x8c014896b07c6)) (q (w 0x1c0068005003e 0x22a002c019004a 0x1e0028ad30c7a 0x3600286e900cd) (w 0x72a00cc4970a35 0x7a42df401f800a 0x13e426f40238b82 0x4c02d40258846))) (q (q (w 0xb666580188053 0x1dec24784811101 0x1c0a386b71056 0xca435382bd005a) (w 0x13ec3768f11000a 0x2c03d801300b6 0x5c01d8cce800f 0xfc016c005004e)) (q (w 0x1e005807b000e 0xfc005802d00f5 0x245a003c0071812 0x1ec14a84bb0982) (w 0x64665829f0dd2 0x12fc0fe400b800e 0x1c33f882b05ae 0x13ec14a80050652)))) (q (q (q (w 0x3304374807b0cf2 0x4c02d800b01e6 0x25f2005c01f000e 0x9c481891b092a) (w 0x139200cc007000a 0x4c02d8481097e 0x640058005004e 0x31dc66f839a805b)) (q (w 0x1c0028027007e 0xdc0168ac0806f 0x53200cc019006a 0x83c1eb80970bf6) (w 0x1cac2b0856303be 0x7e4080810304e6 0x120425d8d5109ba 0x20b45f5882b17fe))) (q (q (w 0x9c53288250f0e 0xa7c14a84fb000a 0x3eac03d8017000e 0x4c02d86e900f6) (w 0x399c665829f003e 0x14013800b0032 0x63c48c400b800e 0x1c02584fb12de)) (q (w 0xbc0028027067a 0x121c1b940178016 0x2340b6876f091e 0x130c473882b03ae) (w 0xca427d8a4117f6 0x9c19e8be90d3a 0x2c01782bf000a 0xec424483728033)))))) (q (q (q (q (q (w 0x1de40b68a890f5e 0xc5c19e8b0b0476 0x12cc277402d8aae 0x1b2c15885810a22) (w 0x7a01ac005003e 0x5c02d4015802a 0x1ea00bc01f0026 0x1cba00ac017002a)) (q (w 0xf8200ac015006a 0x3343f081bd0056 0x155c01687af0a82 0x246c4278481097e) (w 0x12dc30d82bf1042 0x16441f783150286 0x2fa4374800d00e2 0x1c33c80150916))) (q (q (w 0x14013801300b6 0x36005802f0b02 0x1ec31f818b0031 0x122c0178581001a) (w 0x4c33c805b002a 0x1c00280270016 0x247c7188b1c801b 0x9c0058679213a)) (q (w 0x360068007000a 0xdac66080210065 0x1e3c01d807b0dd2 0x9c00980070016) (w 0x29a00ac00d000a 0x7449084f50ab2 0x1c01386e906d6 0x344006800517d2)))) (q (q (q (w 0x246c240800b109e 0x8a2006c01300b6 0x39ec73483b30aba 0x3403d80ed09f6) (w 0x213c131825f0902 0x21041b7891b01a2 0x2fa418b801507ee 0xbc15f833d00b6)) (q (w 0x9c00580130cf2 0x1600f8007000a 0x267408180ff050d 0x1e0028877129e) (w 0x176a005c0050d0d 0x762006c5dd008e 0x9dc14340158512 0xc2c0c38312802f))) (q (q (w 0x4a200ecf670033 0x7e2a5820700a6 0x1a32010c0051361 0x114c00580279f2e) (w 0x164c1f58f1b1dd6 0x6440e8858d0ad2 0xa041ad82bb0d36 0xd6c6288fb68017)) (q (w 0xae00586170502 0x57c78d867700a9 0xac0c680190626 0xaec009800b0c22) (w 0x32a005c28106b6 0x1a6a00cc54b003e 0x2c00c801d032a 0x2e140801306b6))))) (q (q (q (q (w 0x3ac12884c71e35 0x2c009807706b6 0x2ce4099811a8033 0x9340e6830b0626) (w 0x1cc00c82bb02de 0xd6c14080130016 0xc6418d8a408017 0x4c02d86eb1352)) (q (w 0x265200cc005124a 0xba400c81310012 0x4c02d897f0902 0x136a004c005124a) (w 0x120421389a91932 0x14009805b12fe 0x287c007820a8033 0xa246ea80a8801f))) (q (q (w 0x1b9c0888163002a 0xab41e78eeb078a 0x561cb85a31902 0x3b642b68ae91dd1) (w 0xccc112822102ca 0x6dc31e8013027e 0x2cf43758e710c06 0x9c449d401d8c06)) (q (w 0x17940098c991d26 0x7e002801d1352 0x25fc25d801512c1 0x2e2c4924015800a) (w 0xc4c2e78015132a 0x137407c801f06b6 0x181c31e8427001e 0x20943c3882b17fe)))) (q (q (q (w 0x3a4c137805b187a 0x26a42f280131932 0xc8200fc005003a 0x3c00a402b800a) (w 0x744d48c99084e 0x14009805b0c7a 0x7c2aa8557132a 0x1ac00286070056)) (q (w 0x1ac004894e801f 0x1e6a004c005001e 0x4342b387551aea 0xae4532400f8012) (w 0x26a44a78c990032 0x3f2a00ac0050026 0x2e1402b8ec51902 0x159c2ee8013001e))) (q (q (w 0x14004810d0c7a 0xa242158026801f 0x32041e283cf1d8a 0x159c00983970b46) (w 0x3c714863d021a 0xae4359401f8012 0x1ac4d48c990032 0x1e6c0d68a99062a)) (q (w 0x74009801f1aea 0x34714810d07ea 0x18f4007820b0ace 0x249a007c0050012) (w 0x144d48951014a 0x2f44257894e803f 0x2bf4415876f14f6 0x1a2200fc005003e))))))) (q (q (q (q (q (q (w 0x82c034835b03a2 0x32642f5801f1276 0x4c03589a9124a 0x3c004801d0c7a) (w 0x9bc5ae401f800a 0x341e7872b105e 0x155c24087c10e62 0x25fc00c80151932)) (q (w 0x4c02d89a9132a 0x176c20883f50022 0x7c03580050ada 0x3c004801d0c7a) (w 0xedc06f81b48013 0x3e0028994801b 0x25c2009c0051219 0x144bf4015800a))) (q (q (w 0x7600289608033 0x1bc200fc0051351 0x144d14027800a 0xb6002893a8057) (w 0x1bd2017c0051339 0x1443b4033800a 0xde0028924806b 0x21e201cc00515dd)) (q (w 0x147e5403b800a 0x106002834e807f 0x28ea023c0052051 0x14024404b800a) (w 0x13600281c88093 0x10a028c00510d9 0x140ac4043800a 0x156002842680a7)))) (q (q (q (w 0xb9a018c0050061 0x146a64057800a 0x16671a8392800b 0xe62000c0010255) (w 0x103402d405d841a 0x19e20a805a80bf 0x16a036c50f00b5 0x43c02d406f822a)) (q (w 0x1ce08b805a80e3 0x16a03ac4ed00b5 0x13c402d407789d6 0x1ee268853a80b7) (w 0x106a040c4d1082d 0x15a4027408389a2 0x613a8000809f 0x16f40be823100b9))) (q (q (w 0xd94696866d07fe 0x1ffc2bc85bf143a 0x2dac54287970fd6 0x1765cf8ae10fc2) (w 0x21627c84fd063d 0x4430484590101 0x3dc0d685dd0bc6 0xbc2f3802a8023)) (q (w 0xa8413f80068103 0x21e2458020800f 0x5457880311675 0x1242f286eb010e) (w 0x121c16d40318102 0xbb45b1810703d6 0x22613987830f2e 0x224045c83714a1))))) (q (q (q (q (w 0x22c15040898686 0x1354755408d8516 0x1e0c1768b630b6a 0xd41398089011a) (w 0xd0c2f885ef0ab2 0x76a044c28b0542 0x3fc102408d8202 0x18d42d984df0202)) (q (w 0x136417a408f8c66 0x1c75540938d2a 0x1a5417a400789ba 0x4b40ed810109c2) (w 0x16d42d9808f09fa 0x1e0c29286330c6a 0xbac044408f8f2e 0x15642e281eb004a))) (q (q (w 0x23c3f5879705d2 0xd401785ef0be2 0xc414583430a4a 0x1b2418a82f08113) (w 0x24c00384f509ae 0x1e5c04780890b72 0x156401a85e50f06 0x12401785f10bde)) (q (w 0xa2c1a182e90a4a 0xc4145808b0062 0x6c56a84da800f 0x4b40a681db054a) (w 0x2262928001045e 0xbca045c2d1006d 0xc5436484cd09ea 0x8bc044812d18ce)))) (q (q (q (w 0x22629280350116 0x136c047c4810031 0x1c4c38880888127 0x20f441f876f0f2e) (w 0x17943698839106e 0x8d2044c28b0a4a 0x1f143b7871116b6 0x48c04784db0f82)) (q (w 0x42427e816d064e 0xd2c169808b0eca 0x17bc2f380350112 0x18cc02485250be2) (w 0x16cc018828b0c6a 0xf4401f4089805e 0x1f3441b8553018a 0x13f40b684df0f2e))) (q (q (w 0xd41a582d30212 0x16cc14586350a4a 0x14943cb900a812b 0x76c388801a812f) (w 0x4b441f83150116 0x13d427e86d30d92 0x22404a809709be 0x179431986350b66)) (q (w 0x17c42f785e7006a 0xc41458525005e 0x22c3ca40898092 0x76c1a5816b0daa) (w 0x13f4364812d062a 0x256292803509ea 0x15ec04581a705c5 0x1c44179855307b2)))))) (q (q (q (q (q (w 0x20f441f8bff0e26 0xd2c0b586d51072 0x54c096876903b6 0x179404a8525006a) (w 0x3ec04784dc812f 0x3aea04cc28b0a4a 0xf642bd8327034e 0x6243b487b508da)) (q (w 0x1c442a9809900ca 0x20fc5ff87970e26 0x1b5441c8837107a 0x1960b6828b0a4a) (w 0x6425d846d0f95 0xd2c0c487b50516 0x25404b816d00ca 0x17bc2f385590bca))) (q (q (w 0xa2c292802f0be2 0x812032c0490062 0x19204ac16d02d6 0x1e5c04940658112) (w 0xff429286cf106e 0x2bc14b4093805e 0xc13a817d0522 0xc5439c876103da)) (q (w 0x13f4364818502a6 0x1fac2e2809309ea 0x1b3c41c88370ede 0xd42f2806507fa) (w 0xbc2f885ef0ab2 0x1c018828b0a4a 0x1caa001c0890092 0x79c1528025058e)))) (q (q (q (w 0x1caa032c0610b8a 0x38401d4017802e 0xa9400b80648127 0x8bc0c2814d0e8a) (w 0x22c3b785590002 0x1fac41c802f006a 0x20dc3cb883f0e22 0xa2c29283490daa)) (q (w 0x1c04480030126 0xbc01885f10bde 0x10b466984a68003 0x1b4c290805300ea) (w 0xa2c633878d1486 0x2eda001c0e100da 0xfd425285c519a6 0x743f581a30756))) (q (q (w 0x1461b8a75106e 0x1e0178559001e 0x1cc2a584c700e9 0x5e586856b0ad2) (w 0x1b45b58019000e 0x3a003c28101c2 0xbc00c8c37002e 0x20e200bc06d0502)) (q (w 0xcec0258017000e 0x30da001c28b0006 0xbc0078005017e 0xb47468e6c800f) (w 0x15ac2b480b8802f 0x12c536801680a7 0xa2c0558053161a 0x29fc00e80070942))))) (q (q (q (q (w 0xc009801900aa 0x1b2418a828b1e0a 0x2bdc03a400380da 0x16a003cd1716a2) (w 0x127200bc0771ff2 0xc2508017000e 0x2042f2800100da 0x21c02480150062)) (q (w 0xa84005802c8003 0x3c14185400384e2 0x1e20e8d2b03c6 0x3a4a005c0f90621) (w 0x141c39d4015811e 0x15b42ed4017989e 0x321c039401d80ce 0x20a00ec071003a))) (q (q (w 0xe9c1b04031885e 0x16fc11f85c08093 0x1962d88001006a 0x4007861d00b9) (w 0x1765d98035005e 0xca033c091016d 0x1ce36386c91506 0x185453f84411eed)) (q (w 0x14e0298b0c80eb 0xaec0e6859501f9 0x2c342b583eb1926 0x1bc21c40778502) (w 0x7602f805b003a 0x1166ab80450d35 0x180c364801d1e09 0x7603686150066)))) (q (q (q (w 0x1b403980710619 0x16c53f8f0480b7 0x2f4039405b80da 0x17e53f84a11e0a) (w 0xc407783e500ed 0x17c0298c93009e 0xfac03d803b113a 0x2c342b4856b00b6)) (q (w 0x12c30d80050502 0x15436986cf0676 0x13e02f803a8063 0x2e6c054405b80da) (w 0x17c0298c9309ea 0x2c342b4856b0076 0x120441b879700aa 0x14e018801900b6))) (q (q (w 0x15f4147828d06dd 0x1d743cc8a130b7a 0x16fc1ff81df03ba 0x122c02980050b82) (w 0x401a82e907a2 0x1c4441b87eb17fe 0x106401684ab107e 0x1cac13b826f00aa)) (q (w 0xbc00c805b0902 0x16fa002c0311072 0x10a029c1250c66 0xd2c02983ff07fa) (w 0x1cac13b80050692 0x1fac02d84810956 0xc441c88370f2e 0xfc000802f00a2)))))))) (q (q (q (q (w 0x1ac02a801905d2 0xa046298268800b 0x1b4c675833b0096 0xdfc10582688063) (w 0x180c20c85550072 0x13740fd800a8073 0x185427a8c170d7e 0xe40168281009e)) (q (w 0x120401888370f2e 0x1430a801d0066 0x1ac01f801900aa 0x18c15040058082) (w 0xf3a002c06b000a 0x3d7c14480490822 0x443cd400b93ce 0x2c267864d0ace))) (q (q (w 0x279a005c2ad0052 0x1f92005c00b08fe 0xdc0d781a7080a 0xd6c2a590870576) (w 0x1a6c016856b0ad2 0x46017826f04e2 0x1fac5e080070079 0x9640e04007950a)) (q (w 0x1c3f087fd009a 0x83c1ad87990e8e 0x9d413b802d03ba 0x155c01a826f04e2) (w 0x3c30e8f4d0002 0x1f2003c02f0056 0x1f0402680a102f6 0x1ff43ed87ef0466)))) (q (q (q (w 0x1c8c39585450fc2 0xef41dd80071a62 0x4017805d0c3a 0xa4240802b006a) (w 0xda003c00f0aae 0x120477e802b1ada 0x2c0088029005e 0x22c77e802b055a)) (q (w 0x1401f806b0032 0x155c68080368017 0x8440168271001e 0x185435f8c1703f6) (w 0x27ac01b401180ea 0xda00ec2710676 0x740f0861b16e6 0xb400887790fc2))) (q (w 0x1afc60b81fb0422 0x155c30a844100ea 0xec005800f000e 0xf4403580190116) (w 0x1477e848b007e 0xf 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,15704457325),(1,9408974513348882677811),(2,17047724245),(3,16980287675),(4,17114734827),(6,1752110270291624014),(7,15436021862),(9,10201530392),(10,37783359567977494002491442),(11,563001635836788765),(12,983126),(13,1441221703773913119),(15,16912449656),(16,212),(17,60149798141751235799932432834730622980),(18,856682920299884805994901094404),(19,17249059068),(20,2089050),(21,16107110512),(22,12214796342),(23,15704457322),(26,983045),(27,983080),(34,71939757254708009060720814),(35,11585393013795148234778),(40,15704457315),(42,983135),(43,163353316534402987406120780911236562124830),(44,14500744182779632386066),(50,60150000970799032473778193407108415506),(51,6288230345423433221739562450223125),(52,140203504623791),(53,121),(60,252559716987521837669936152580),(63,886396200846194710691126198302),(66,34155585908381434494828548),(69,983097),(70,14462657224239292465179),(74,2878034374362090708996),(100,1747458785141817348),(111,210015244501039),(113,77380144857966264643813602),(132,1747438439814627332),(150,1769956437951479812),(152,1153061708111863994),(163,15704498285),(203,1787965339372634116),(218,213860246470686),(221,1612350795918204963),(223,217708537167902),(225,10847144907794660253730),(226,264946674236686412472698241028),(237,215509513912350),(267,77380144857966264643805371),(269,25502392397),(270,128452353101016640017219620),(279,175926021652509),(288,1612345298024710191),(290,34155142983842989261160452),(301,6491004971315210995288227581460512),(307,11216124826914795126824),(316,29621708125842119395303462),(318,255041944849009797557095907332),(323,264946674236677399775751061508),(325,17046683768),(336,12483231802),(341,633898146676459639961718227118),(365,225328059175747842285173432324),(399,34155032438489284604035076),(405,25502392365),(410,563009331076202532),(416,2170443155347562347837641692774404),(475,25636626463),(491,1765473183786131486),(507,175925820325919),(536,13578415989046484197455),(585,109411771653782902739001379),(608,8389533737),(674,486442641329258546),(795,13208440770560141221967),(904,3547457),(913,233103042428978),(917,231453774987314),(918,235302065684530),(920,3514715),(933,3285287),(960,3383611),(963,3383643),(973,1148547113099509926),(983,229254751731762),(1005,3481957),(1015,3481963),(1056,11806425146921314607145),(1057,20670013481),(1125,210015244574799),(1247,25502392428),(1268,1396148323836420118),(1324,3416445),(1348,3416373),(1359,196819964190790),(1381,210015244501047),(1401,59380205051945),(1409,175925820317728),(1430,210015244632151),(1457,172627486793754),(1461,3449191),(1475,77380144857966262831407275),(1527,59380540596265),(1542,1396148323836420134),(1575,25502392349),(1587,175926021685273),(1595,210015244501051),(1686,202317723713613),(1704,12765570287405265018909),(1727,11806425148020893351983),(1759,10920981429183024775204),(1788,1441184869865873447),(1842,8389492777),(1865,4612172461069388365874),(1883,14027415752),(1896,4685968447312394436646),(1900,9335124487216131555484),(1952,1720444883556876335),(1960,5213205737435330040287445438906521),(1983,195720653889581),(1984,172627285237786)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2266840 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x164310808d09c1 0x401a8065050e 0xd04012400b805e 0xd4005810316c6) (w 0x8a005c02f1aa2 0xbc00580610c46 0x354401580350002 0xa400c848100aa)) (q (w 0x4642180368017 0x1ac00382a11512 0x12042a78056803b 0xbc150801900aa) (w 0x8e13182a1062e 0x19c0e1874b0e71 0xb400c848104f2 0x122c14982910342))) (q (q (w 0x3d42012c58104e6 0x78c2ee8ed90d76 0x1e0402382ed01f2 0x19342b380250ed6) (w 0x4c12f80230262 0x319c1b7822f02d2 0xb419e88411606 0x1de418b82730052)) (q (w 0xa8400e878f07ee 0x4e0358005000e 0xa82011c33f1afd 0x71424940118022) (w 0x1546a880350016 0x401480190902 0x79410e400b805e 0xbc00581a904c6)))) (q (q (q (w 0x1f6c01583170002 0x69c01b400b8fde 0x6bc022879a804b 0x1a401280371b7e) (w 0x2c3268567004b 0x1dc43b587810f0e 0xac00980230022 0x1e3c1fb8751062e)) (q (w 0x1400382a1003a 0x2bcc01b400b80d6 0xa8400580090002 0x2e002806b000e) (w 0x303403c80cd0031 0xd4016884113d2 0x2401580230b02 0xac01282a1062e))) (q (q (w 0x15742ad80090c9a 0x1e3c005855500a2 0x1ac00e87510ef2 0x1ac0458005000e) (w 0xc7c21084da8017 0x15142188673010a 0x1cc43d787fd0fc2 0x2a7a008c5570e5a)) (q (w 0x4b40da83d7077a 0x91400885f50192 0x4e0808f808023 0x12043d787e10021) (w 0x34b416d40118aae 0x18a40dd80470776 0x3dfc008833f0482 0x1e143ed8d510026))))) (q (q (q (q (w 0x1c8c3f087fd0e62 0x12043d7872d0e56 0xd4015801900aa 0xa8418b82730052) (w 0x3c2ab8005000e 0xda008c06b0016 0x44004800117de 0x1ac150800b001e)) (q (w 0x65a002c005000e 0x14010400784ea 0x141398002800b 0x3adc5c382aa8007) (w 0x17742ed80e30b46 0x17940a385670c76 0x46002801e8017 0x4b2002c005004d))) (q (q (w 0x4e195821b189e 0x20c4232871104b5 0x186c0848013002e 0x1b3c006809503b6) (w 0x17941db88cb1e82 0x3a4a00bc5fd0bfe 0x25400384850a0a 0x1fc1bb83bb04fa)) (q (w 0x6841338b6b0e22 0x1d9441588310352 0x6fc73289bf066a 0x2b2c06f8017001a) (w 0x155c33288cb076e 0x18e46fc8ed0800f 0x4c00d81db0692 0x2dac52c87110c6e)))) (q (q (q (w 0x1c41c8837107e 0x85c00040078aae 0x399401b400d8bca 0x31dc30d82a1001a) (w 0x141458011165a 0x36007801900aa 0x20dc52c800b0d61 0x64003800f001a)) (q (w 0xca4145803500aa 0x16002806b0022 0x1e01584c1006d 0x1603580050022) (w 0xa427d80030029 0x14400480010022 0x1c03580050012 0x1ac045806b0022))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h26 h32 h44 h48 h50 h52 h58 h59 h61 h64 h84 h90 h96 h105 h107 h112 h114 h122 h123 h125
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2266840 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3829,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1045,(R Z1874 u5 5),Z2777⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3938,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u121 Z1255 121),(R u57 Z2076 57),Z2897⟩,⟨⟨Z596,Z4021,Z596,Z596⟩,Z1462,(R u48 Z2340 48),Z3321⟩,⟨⟨(R u1 Z804 1),(R Z4130 u107 107),(R u1 Z804 1),(R u1 Z804 1)⟩,(R u1 Z1650 1),Z2594,Z3589⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3866,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1091 70),(R u6 Z1912 6),Z2809⟩,⟨⟨(R u65 Z402 65),(R Z3959 u107 107),(R u65 Z402 65),(R u65 Z402 65)⟩,(R Z1344 u59 59),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3096⟩,⟨⟨(R u6 Z635 6),(R Z4043 u84 84),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1490,Z2382,Z3378⟩,⟨⟨(R u50 (R u26 Z854 26) 50),Z4161,(R u50 (R u26 Z854 26) 50),(R u50 (R u26 Z854 26) 50)⟩,(R u50 Z1710 50),Z2678,Z3644⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3896,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u7 Z1129 7),(R u7 Z1962 7),Z2836⟩,⟨⟨(R Z471 u90 90),Z3979,(R Z471 u90 90),(R Z471 u90 90)⟩,(R u26 Z1377 26),(R u44 Z2232 44),Z3204⟩,⟨⟨Z682,Z4078,Z682,Z682⟩,(R u32 Z1537 32),(R (R Z2433 u107 107) u112 112),Z3443⟩,⟨Z919,Z1769,(R Z2722 u61 61),Z3737⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3918,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u32 Z1174 32),(R u71 Z2004 71),Z2856⟩,⟨⟨Z527,Z4003,Z527,Z527⟩,Z1411,(R Z2302 u61 61),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u71 Z729 71),Z4110,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1578,(R u57 Z2502 57),Z3524⟩,⟨(R Z977 u52 52),Z1832,(R Z2751 u125 125),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3837,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1056 u69 69),Z1883,Z2787⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3943,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u121 Z1261 121),(R u57 Z2083 57),Z2906⟩,⟨⟨Z609,Z4027,Z609,Z609⟩,Z1471,Z2348,Z3328⟩,⟨⟨(R u65 Z826 65),Z4136,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u65 Z1673 65),Z2621,Z3610⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3875,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1100 70),Z1926,Z2813⟩,⟨⟨(R Z417 u105 105),Z3967,(R Z417 u105 105),(R Z417 u105 105)⟩,Z1349,(R u44 Z2172 44),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u6 Z648 6),(R Z4047 u84 84),(R u6 Z648 6),(R u6 Z648 6)⟩,(R u32 (R u26 Z1494 26) 32),(R u48 Z2388 48),Z3385⟩,⟨⟨(R u50 (R u26 Z863 26) 50),Z4165,(R u50 (R u26 Z863 26) 50),(R u50 (R u26 Z863 26) 50)⟩,Z1724,(R (R Z2695 u84 84) u114 114),Z3663⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3902,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1144 71),(R u7 Z1971 7),Z2840⟩,⟨⟨Z480,Z3985,Z480,Z480⟩,(R u32 Z1381 32),(R u48 (R u44 Z2236 44) 48),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u7 Z695 7),Z4084,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1543 32),(R u48 (R u44 Z2442 44) 48),Z3501⟩,⟨Z937,Z1784,Z2729,Z3756⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3922,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1193,(R u48 Z2025 48),Z2863⟩,⟨⟨Z555,Z4007,Z555,Z555⟩,Z1428,Z2317,Z3291⟩,⟨⟨Z739,Z4114,Z739,Z739⟩,(R Z1585 u96 96),(R u121 Z2528 121),Z3550⟩,⟨Z1019,(R Z1846 u108 108),Z2755,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3854,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1067 6),Z1890,(R Z2800 u114 114)⟩,⟨⟨(R u1 Z376 1),Z3949,(R u1 Z376 1),(R u1 Z376 1)⟩,(R (R u26 Z1291 26) u58 58),Z2124,Z2910⟩,⟨⟨Z618,Z4031,Z618,Z618⟩,(R Z1479 u125 125),Z2362,Z3339⟩,⟨⟨(R u65 Z834 65),Z4153,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u65 Z1685 65),Z2627,Z3616⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3879,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1113 7),(R u70 Z1941 70),Z2818⟩,⟨⟨(R u26 Z433 26),Z3971,(R u26 Z433 26),(R u26 Z433 26)⟩,Z1365,(R Z2196 u59 59),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u70 Z664 70),(R Z4067 u107 107),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1517,Z2398,Z3408⟩,⟨Z900,(R Z1744 u114 114),Z2700,Z3689⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3906 u84 84),(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1152 71),(R u71 Z1988 71),Z2845⟩,⟨⟨Z495,Z3991,Z495,Z495⟩,(R u32 (R u26 Z1386 26) 32),Z2276,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z706 7),Z4088,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1550,(R u48 (R u44 Z2453 44) 48),Z3509⟩,⟨(R Z947 u84 84),Z1799,Z2736,Z3762⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3930,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u57 (R u26 Z1220 26) 57),Z2049,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R Z576 u108 108),Z4011,(R Z576 u108 108),(R Z576 u108 108)⟩,(R Z1452 u61 61),(R (R Z2327 u105 105) u125 125),(R (R Z3313 u96 96) u112 112)⟩,⟨⟨Z766,Z4120,Z766,Z766⟩,(R (R u32 Z1610 32) u64 64),(R Z2537 u114 114),Z3568⟩,⟨Z1031,(R Z1850 u108 108),(R u50 Z2760 50),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3861,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1076 6),(R Z1901 u69 69),(R Z2805 u114 114)⟩,⟨⟨(R u1 Z386 1),Z3955,(R u1 Z386 1),(R u1 Z386 1)⟩,(R (R u26 Z1295 26) u58 58),(R Z2142 u58 58),(R u121 Z2943 121)⟩,⟨⟨(R Z627 u69 69),(R Z4037 u84 84),(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1485 32),Z2374,Z3372⟩,⟨⟨Z845,Z4157,Z845,Z845⟩,(R u50 Z1699 50),(R Z2642 u123 123),Z3632⟩⟩,⟨⟨⟨Z141,Z3883,Z141,Z141⟩,(R u7 Z1122 7),(R u70 Z1950 70),Z2824⟩,⟨⟨Z451,Z3975,Z451,Z451⟩,(R Z1373 u123 123),(R u44 Z2227 44),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u70 Z674 70),Z4073,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1533 u90 90) u96 96),Z2424,Z3417⟩,⟨Z907,Z1754,Z2710,Z3716⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3912,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1158,(R u71 Z1999 71),Z2850⟩,⟨⟨(R Z522 u107 107),(R Z3995 u107 107),(R Z522 u107 107),(R Z522 u107 107)⟩,(R u26 Z1390 26),Z2294,Z3245⟩,⟨⟨(R u71 Z721 71),Z4104,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1572,(R u57 (R u50 Z2493 50) 57),Z3517⟩,⟨(R Z973 u52 52),(R u44 Z1810 44),Z2745,Z3778⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3934,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u57 Z1229 57),(R u57 Z2067 57),Z2890⟩,⟨⟨Z580,(R Z4015 u84 84),Z580,Z580⟩,Z1456,(R u48 Z2331 48),Z3317⟩,⟨⟨Z792,(R Z4126 u107 107),Z792,Z792⟩,Z1640,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3574⟩,⟨Z1037,Z1854,Z2767,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3830,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1048,(R Z1875 u5 5),Z2781⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3940,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u121 Z1257 121),(R u57 Z2078 57),Z2899⟩,⟨⟨Z599,(R Z4022 u107 107),Z599,Z599⟩,Z1465,(R u48 Z2341 48),Z3323⟩,⟨⟨(R u1 Z808 1),(R Z4131 u107 107),(R u1 Z808 1),(R u1 Z808 1)⟩,(R u1 Z1653 1),(R (R Z2615 u52 52) u59 59),Z3591⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3868,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1093 70),(R u6 Z1923 6),Z2810⟩,⟨⟨(R u65 Z405 65),(R Z3960 u107 107),(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1345 u59 59),(R (R (R Z2167 u105 105) u108 108) u122 122),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R u6 Z638 6),(R Z4044 u84 84),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1491,(R u48 Z2383 48),Z3380⟩,⟨⟨(R u26 Z856 26),Z4162,(R u26 Z856 26),(R u26 Z856 26)⟩,Z1715,Z2679,Z3645⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3897,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1130 7),(R u7 Z1965 7),Z2837⟩,⟨⟨(R Z472 u90 90),Z3980,(R Z472 u90 90),(R Z472 u90 90)⟩,(R u26 Z1378 26),(R u44 Z2233 44),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z686,Z4079,Z686,Z686⟩,(R u32 Z1538 32),(R u48 (R u44 Z2436 44) 48),Z3445⟩,⟨Z921,Z1773,(R Z2725 u61 61),Z3739⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z3919 u107 107),(R u7 Z297 7),(R u7 Z297 7)⟩,(R u32 Z1178 32),Z2005,Z2857⟩,⟨⟨Z528,Z4004,Z528,Z528⟩,(R (R (R Z1422 u84 84) u90 90) u96 96),Z2304,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u71 Z730 71),Z4111,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1579,(R u57 Z2503 57),Z3531⟩,⟨Z1004,Z1837,(R Z2752 u125 125),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3839,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1057,Z1884,Z2788⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3944,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1263 u90 90),Z2117,Z2907⟩,⟨⟨Z610,Z4028,Z610,Z610⟩,(R Z1476 u125 125),Z2354,Z3331⟩,⟨⟨(R u65 Z828 65),Z4137,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u65 Z1676 65),Z2623,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3876,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1103 70),(R u70 Z1935 70),Z2814⟩,⟨⟨Z421,Z3968,Z421,Z421⟩,Z1350,(R u44 Z2175 44),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u6 Z650 6),Z4063,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u26 Z1499 26),(R u48 Z2390 48),Z3386⟩,⟨⟨(R (R (R Z895 u84 84) u90 90) u114 114),Z4166,(R (R (R Z895 u84 84) u90 90) u114 114),(R (R (R Z895 u84 84) u90 90) u114 114)⟩,Z1730,(R (R Z2696 u84 84) u114 114),Z3665⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3903,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1146 71),(R u7 Z1974 7),Z2841⟩,⟨⟨Z484,Z3986,Z484,Z484⟩,(R u32 Z1382 32),(R u48 (R u44 Z2240 44) 48),Z3211⟩,⟨⟨(R u7 Z697 7),Z4085,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1544 32),(R u48 Z2444 48),Z3503⟩,⟨Z939,(R Z1794 u107 107),Z2730,Z3758⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3927,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R Z1210 u84 84) u96 96),(R u48 Z2028 48),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z556,Z4008,Z556,Z556⟩,Z1436,(R (R Z2323 u105 105) u125 125),Z3292⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4117,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1586,(R u121 Z2529 121),Z3563⟩,⟨Z1022,(R Z1847 u108 108),Z2757,Z3803⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3858,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1069 6),Z1892,(R Z2801 u114 114)⟩,⟨⟨(R u1 Z377 1),Z3950,(R u1 Z377 1),(R u1 Z377 1)⟩,(R (R u26 Z1292 26) u58 58),(R u44 Z2128 44),(R u57 Z2927 57)⟩,⟨⟨Z619,(R Z4033 u84 84),Z619,Z619⟩,(R Z1480 u125 125),Z2363,Z3341⟩,⟨⟨(R u65 Z835 65),Z4154,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1687 u105 105),Z2633,Z3617⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3880,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1116 7),(R u70 Z1944 70),Z2820⟩,⟨⟨(R u26 Z437 26),Z3972,(R u26 Z437 26),(R u26 Z437 26)⟩,(R Z1370 u123 123),(R u48 (R u44 Z2224 44) 48),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u70 Z667 70),Z4068,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1528 u90 90) u96 96),Z2399,Z3412⟩,⟨Z902,(R Z1745 u114 114),Z2703,Z3690⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3909,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1153 71),(R u71 Z1993 71),Z2846⟩,⟨⟨Z496,Z3992,Z496,Z496⟩,(R u32 (R u26 Z1387 26) 32),Z2281,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z714 71),Z4089,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1553,(R (R u48 Z2459 48) u64 64),Z3510⟩,⟨(R Z949 u84 84),Z1800,Z2738,Z3763⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3931,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 (R u26 Z1223 26) 57),(R Z2059 u112 112),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R Z577 u108 108),Z4012,(R Z577 u108 108),(R Z577 u108 108)⟩,(R Z1453 u61 61),(R (R Z2328 u105 105) u125 125),(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4121,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R (R u32 Z1611 32) u64 64),(R u50 Z2548 50),Z3569⟩,⟨Z1032,(R Z1851 u108 108),(R u50 Z2764 50),Z3811⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3862,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1077 6),(R Z1903 u69 69),Z2806⟩,⟨⟨Z391,Z3956,Z391,Z391⟩,Z1322,Z2161,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R Z628 u69 69),(R (R Z4038 u84 84) u107 107),(R Z628 u69 69),(R Z628 u69 69)⟩,(R u26 Z1486 26),(R Z2377 u112 112),Z3373⟩,⟨⟨(R u26 Z847 26),Z4158,(R u26 Z847 26),(R u26 Z847 26)⟩,(R u50 Z1701 50),(R Z2644 u123 123),Z3633⟩⟩,⟨⟨⟨Z161,Z3884,Z161,Z161⟩,(R u7 Z1124 7),(R u70 Z1951 70),Z2833⟩,⟨⟨Z454,Z3976,Z454,Z454⟩,(R Z1374 u123 123),(R u48 (R u44 Z2228 44) 48),Z3198⟩,⟨⟨(R u70 Z676 70),Z4074,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1534,(R (R Z2429 u107 107) u112 112),Z3425⟩,⟨Z911,Z1760,Z2712,Z3719⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3915,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1163,(R u71 Z2000 71),Z2853⟩,⟨⟨(R Z524 u107 107),(R Z3996 u107 107),(R Z524 u107 107),(R Z524 u107 107)⟩,(R u26 Z1391 26),(R Z2297 u61 61),Z3246⟩,⟨⟨(R u71 Z723 71),Z4107,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1573,(R u57 (R u50 Z2496 50) 57),Z3519⟩,⟨(R Z974 u52 52),(R u44 Z1814 44),(R Z2747 u125 125),Z3780⟩⟩,⟨⟨⟨Z315,Z3935,Z315,Z315⟩,(R u57 Z1231 57),(R u57 Z2070 57),Z2892⟩,⟨⟨Z584,Z4017,Z584,Z584⟩,Z1457,(R u48 Z2332 48),Z3318⟩,⟨⟨(R u1 Z795 1),(R Z4127 u107 107),(R u1 Z795 1),(R u1 Z795 1)⟩,(R u1 Z1644 1),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3575⟩,⟨Z1039,Z1860,Z2768,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3833,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1051 u69 69),Z1880,Z2782⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3941,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u121 Z1258 121),(R u57 Z2080 57),Z2902⟩,⟨⟨(R Z601 u5 5),Z4023,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1466,(R u48 Z2343 48),Z3325⟩,⟨⟨(R u1 Z811 1),Z4134,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u1 Z1659 1),(R (R Z2616 u52 52) u59 59),Z3593⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3873,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1097 70),(R u6 Z1924 6),Z2811⟩,⟨⟨(R u65 Z408 65),Z3961,(R u65 Z408 65),(R u65 Z408 65)⟩,(R Z1346 u59 59),(R (R Z2168 u105 105) u122 122),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u6 Z642 6),(R Z4045 u84 84),(R u6 Z642 6),(R u6 Z642 6)⟩,(R u32 (R u26 Z1492 26) 32),(R u48 Z2385 48),Z3382⟩,⟨⟨(R u50 Z858 50),Z4163,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1720,Z2681,Z3651⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3900,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1139 71),(R u7 Z1967 7),Z2838⟩,⟨⟨Z474,(R Z3981 u84 84),Z474,Z474⟩,(R u26 Z1379 26),(R u48 (R u44 Z2234 44) 48),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u7 Z688 7),(R Z4080 u107 107),(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1540 32),(R u48 Z2437 48),Z3446⟩,⟨Z924,Z1775,(R Z2726 u61 61),Z3741⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3920 u107 107),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u32 Z1181 32),Z2011,Z2859⟩,⟨⟨(R u44 Z542 44),Z4005,(R u44 Z542 44),(R u44 Z542 44)⟩,(R (R (R Z1423 u84 84) u90 90) u96 96),Z2306,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u71 Z732 71),Z4112,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1581 u96 96),(R u57 Z2505 57),Z3545⟩,⟨Z1013,Z1838,Z2753,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3840,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1060 6),Z1886,Z2793⟩,⟨⟨(R u1 Z370 1),(R Z3945 u84 84),(R u1 Z370 1),(R u1 Z370 1)⟩,(R u26 Z1271 26),(R u44 Z2119 44),Z2908⟩,⟨⟨Z612,Z4029,Z612,Z612⟩,(R Z1477 u125 125),Z2360,Z3333⟩,⟨⟨(R u65 Z830 65),Z4138,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u65 Z1679 65),Z2624,Z3614⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3877,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1105,(R u70 Z1938 70),Z2815⟩,⟨⟨(R u26 Z424 26),Z3969,(R u26 Z424 26),(R u26 Z424 26)⟩,Z1353,Z2183,Z3158⟩,⟨⟨(R u6 Z651 6),Z4065,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u26 Z1500 26),(R u48 Z2392 48),Z3388⟩,⟨⟨(R (R (R Z897 u84 84) u90 90) u114 114),Z4167,(R (R (R Z897 u84 84) u90 90) u114 114),(R (R (R Z897 u84 84) u90 90) u114 114)⟩,(R Z1742 u114 114),(R (R Z2697 u84 84) u114 114),Z3670⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3904,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1148 71),(R u7 Z1976 7),Z2843⟩,⟨⟨Z490,Z3987,Z490,Z490⟩,Z1383,(R u48 (R u44 Z2241 44) 48),Z3231⟩,⟨⟨(R u7 Z700 7),Z4086,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1547,(R u48 (R u44 Z2446 44) 48),Z3505⟩,⟨Z942,(R Z1796 u107 107),Z2732,Z3759⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3928,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R Z1214 u84 84) u96 96),Z2034,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z567,Z4009,Z567,Z567⟩,(R Z1450 u61 61),(R (R Z2325 u105 105) u125 125),Z3295⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4118,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u32 Z1589 32),(R u121 Z2531 121),Z3564⟩,⟨(R Z1025 u5 5),Z1848,(R u50 Z2758 50),Z3805⟩⟩⟩,⟨⟨⟨⟨Z35,Z3859,Z35,Z35⟩,(R u6 Z1073 6),Z1895,(R Z2802 u114 114)⟩,⟨⟨(R u1 Z379 1),Z3951,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R u26 Z1293 26) u58 58),(R u44 Z2132 44),(R u57 Z2928 57)⟩,⟨⟨Z622,(R Z4034 u84 84),Z622,Z622⟩,Z1481,Z2365,Z3352⟩,⟨⟨(R u65 Z837 65),Z4155,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1693,Z2636,Z3619⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3881,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1118 7),(R u70 Z1946 70),Z2821⟩,⟨⟨(R u26 Z440 26),Z3973,(R u26 Z440 26),(R u26 Z440 26)⟩,(R Z1371 u123 123),(R u44 Z2225 44),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u70 Z668 70),Z4071,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1529 u90 90) u96 96),Z2401,Z3413⟩,⟨Z903,Z1746,Z2704,Z3696⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3910,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1155 71),(R u71 Z1994 71),Z2847⟩,⟨⟨Z503,Z3993,Z503,Z503⟩,(R u32 (R u26 Z1388 26) 32),Z2283,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u71 Z717 71),Z4102,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1560,Z2488,Z3512⟩,⟨Z952,Z1803,Z2739,Z3775⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3932,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 (R u26 Z1225 26) 57),(R Z2061 u112 112),Z2886⟩,⟨⟨(R Z578 u108 108),Z4013,(R Z578 u108 108),(R Z578 u108 108)⟩,(R Z1454 u61 61),Z2329,(R (R Z3315 u96 96) u112 112)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4122,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R (R u32 Z1612 32) u64 64),(R u50 Z2560 50),Z3570⟩,⟨Z1034,Z1852,(R u50 Z2765 50),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3863,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1079,Z1905,Z2807⟩,⟨⟨(R u65 Z396 65),Z3957,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1336,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3052⟩,⟨⟨(R Z631 u69 69),(R Z4039 u84 84),(R Z631 u69 69),(R Z631 u69 69)⟩,(R u26 Z1487 26),(R Z2379 u112 112),Z3375⟩,⟨⟨(R u50 Z849 50),Z4159,(R u50 Z849 50),(R u50 Z849 50)⟩,(R u50 Z1705 50),(R Z2645 u123 123),Z3635⟩⟩,⟨⟨⟨Z163,Z3885,Z163,Z163⟩,(R u7 Z1126 7),Z1952,Z2834⟩,⟨⟨Z460,Z3977,Z460,Z460⟩,Z1375,(R u48 (R u44 Z2229 44) 48),Z3199⟩,⟨⟨(R u70 Z677 70),Z4075,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1535 32),(R (R Z2430 u107 107) u112 112),Z3427⟩,⟨Z913,Z1763,Z2713,Z3733⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3916,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u32 Z1168 32),(R u71 Z2002 71),Z2854⟩,⟨⟨(R Z525 u107 107),Z3997,(R Z525 u107 107),(R Z525 u107 107)⟩,(R u32 Z1392 32),(R Z2299 u61 61),Z3247⟩,⟨⟨(R u71 Z726 71),Z4108,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1575,(R u57 (R u50 Z2497 50) 57),Z3521⟩,⟨(R Z975 u52 52),Z1828,(R Z2748 u125 125),Z3783⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3936,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u57 Z1232 57),(R u57 Z2072 57),Z2893⟩,⟨⟨Z587,Z4018,Z587,Z587⟩,Z1459,(R u48 Z2333 48),Z3319⟩,⟨⟨(R u1 Z798 1),(R Z4128 u107 107),(R u1 Z798 1),(R u1 Z798 1)⟩,(R u1 Z1647 1),(R (R u50 Z2566 50) u58 58),Z3577⟩,⟨Z1041,Z1866,(R u50 Z2770 50),Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3835,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1053 u69 69),Z1881,Z2783⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3942,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u121 Z1260 121),(R u57 Z2081 57),Z2903⟩,⟨⟨(R Z602 u5 5),Z4026,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1468,(R u48 Z2345 48),Z3327⟩,⟨⟨(R u65 Z821 65),Z4135,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u65 Z1670 65),(R (R Z2618 u52 52) u59 59),Z3596⟩⟩,⟨⟨⟨Z88,Z3874,Z88,Z88⟩,(R u70 Z1099 70),(R u6 Z1925 6),Z2812⟩,⟨⟨(R u65 Z411 65),Z3962,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1347 u59 59),(R (R Z2169 u108 108) u122 122),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R u6 Z647 6),(R Z4046 u84 84),(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 (R u26 Z1493 26) 32),(R u48 Z2386 48),Z3384⟩,⟨⟨(R u50 (R u26 Z860 26) 50),Z4164,(R u50 (R u26 Z860 26) 50),(R u50 (R u26 Z860 26) 50)⟩,Z1721,Z2690,Z3661⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3901,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1142 71),(R u7 Z1968 7),Z2839⟩,⟨⟨Z478,(R Z3982 u84 84),Z478,Z478⟩,(R u32 Z1380 32),(R u48 (R u44 Z2235 44) 48),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u7 Z694 7),Z4081,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1541 32),(R u48 Z2439 48),Z3500⟩,⟨Z935,Z1778,Z2727,Z3742⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3921,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1186,(R u48 Z2019 48),Z2862⟩,⟨⟨(R u44 Z543 44),Z4006,(R u44 Z543 44),(R u44 Z543 44)⟩,(R (R (R Z1427 u84 84) u90 90) u96 96),Z2311,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z735,(R Z4113 u107 107),Z735,Z735⟩,(R Z1584 u96 96),(R u121 Z2525 121),Z3548⟩,⟨Z1017,Z1841,(R u50 Z2754 50),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3841,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1063 6),Z1889,Z2794⟩,⟨⟨(R u1 Z373 1),(R Z3946 u84 84),(R u1 Z373 1),(R u1 Z373 1)⟩,(R u26 Z1274 26),(R u44 Z2121 44),Z2909⟩,⟨⟨Z616,Z4030,Z616,Z616⟩,(R Z1478 u125 125),Z2361,Z3335⟩,⟨⟨(R u65 Z832 65),Z4139,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u65 Z1682 65),Z2626,Z3615⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3878,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1110,(R u70 Z1940 70),Z2817⟩,⟨⟨(R u26 Z431 26),Z3970,(R u26 Z431 26),(R u26 Z431 26)⟩,Z1354,Z2185,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u6 Z653 6),Z4066,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1516,Z2394,Z3390⟩,⟨Z898,(R Z1743 u114 114),(R (R Z2699 u84 84) u114 114),Z3672⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z3905 u84 84),(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1150 71),(R u7 Z1978 7),Z2844⟩,⟨⟨Z493,Z3988,Z493,Z493⟩,Z1384,(R u48 (R u44 Z2242 44) 48),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z701 7),Z4087,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1549,(R u48 (R u44 Z2448 44) 48),Z3508⟩,⟨(R Z945 u84 84),(R Z1798 u107 107),Z2733,Z3761⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3929,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1216,Z2043,(R Z2883 u64 64)⟩,⟨⟨(R Z575 u108 108),Z4010,(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1451 u61 61),(R Z2326 u125 125),Z3301⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4119,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R (R u32 Z1609 32) u64 64),(R u121 Z2532 121),Z3566⟩,⟨(R Z1027 u5 5),(R Z1849 u108 108),(R u50 Z2759 50),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3860,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1074 6),(R Z1900 u69 69),(R Z2804 u114 114)⟩,⟨⟨(R u1 Z383 1),Z3952,(R u1 Z383 1),(R u1 Z383 1)⟩,(R (R u26 Z1294 26) u58 58),Z2135,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z625,(R Z4036 u84 84),Z625,Z625⟩,(R u32 (R u26 Z1482 26) 32),Z2372,Z3353⟩,⟨⟨Z840,Z4156,Z840,Z840⟩,(R u50 Z1696 50),(R Z2641 u123 123),Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3882,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1120 7),(R u70 Z1949 70),Z2823⟩,⟨⟨Z443,Z3974,Z443,Z443⟩,(R Z1372 u123 123),(R u44 Z2226 44),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u70 Z670 70),Z4072,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1530 u90 90) u96 96),Z2422,Z3415⟩,⟨Z905,Z1749,Z2707,Z3710⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3911,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1156 71),(R u71 Z1997 71),Z2849⟩,⟨⟨Z506,Z3994,Z506,Z506⟩,(R u26 Z1389 26),Z2285,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u71 Z720 71),(R Z4103 u107 107),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1571,(R u57 (R u50 Z2490 50) 57),Z3515⟩,⟨Z972,(R u44 Z1804 44),Z2742,Z3776⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3933,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 (R u26 Z1226 26) 57),(R Z2063 u112 112),Z2887⟩,⟨⟨(R Z579 u108 108),Z4014,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1455,(R u48 Z2330 48),(R (R Z3316 u96 96) u112 112)⟩,⟨⟨(R (R Z791 u96 96) u112 112),(R Z4123 u107 107),(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R (R u32 Z1613 32) u64 64),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3572⟩,⟨Z1035,Z1853,(R u50 Z2766 50),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3864,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1086 70),(R u6 Z1909 6),Z2808⟩,⟨⟨(R u65 Z399 65),Z3958,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1339,(R (R Z2165 u105 105) u108 108),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z633,(R Z4042 u84 84),Z633,Z633⟩,(R u26 Z1488 26),(R Z2381 u112 112),Z3376⟩,⟨⟨(R u26 Z850 26),Z4160,(R u26 Z850 26),(R u26 Z850 26)⟩,(R u50 Z1707 50),(R Z2646 u123 123),Z3641⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3886,(R Z188 u84 84),(R Z188 u84 84)⟩,(R u7 Z1127 7),Z1958,Z2835⟩,⟨⟨(R Z468 u90 90),Z3978,(R Z468 u90 90),(R Z468 u90 90)⟩,(R u32 (R u26 Z1376 26) 32),(R u48 (R u44 Z2230 44) 48),Z3200⟩,⟨⟨(R u70 Z679 70),Z4076,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1536 32),(R (R Z2431 u107 107) u112 112),Z3441⟩,⟨Z916,Z1768,(R Z2721 u61 61),Z3735⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3917,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u32 Z1172 32),(R u71 Z2003 71),Z2855⟩,⟨⟨(R Z526 u107 107),Z3998,(R Z526 u107 107),(R Z526 u107 107)⟩,(R u32 Z1393 32),(R Z2300 u61 61),Z3257⟩,⟨⟨(R u71 Z727 71),Z4109,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1576,(R u57 Z2499 57),Z3522⟩,⟨(R Z976 u52 52),Z1829,(R Z2750 u125 125),Z3784⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3937,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u57 Z1234 57),(R u57 Z2074 57),Z2896⟩,⟨⟨Z590,Z4020,Z590,Z590⟩,Z1460,Z2335,Z3320⟩,⟨⟨(R u1 Z802 1),(R Z4129 u107 107),(R u1 Z802 1),(R u1 Z802 1)⟩,(R u1 Z1649 1),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3579⟩,⟨Z1043,Z1869,(R u50 Z2771 50),Z3828⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
