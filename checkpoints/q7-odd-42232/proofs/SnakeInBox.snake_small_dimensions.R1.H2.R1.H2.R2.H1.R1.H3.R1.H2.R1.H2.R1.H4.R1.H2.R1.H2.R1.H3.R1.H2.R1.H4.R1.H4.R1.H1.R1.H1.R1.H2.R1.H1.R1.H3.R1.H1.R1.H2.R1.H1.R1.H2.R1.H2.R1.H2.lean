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
private def s2266840 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 126456320278586) (lf 286725) (lf 286725)) (lf 91277957943850287122169894) (lf 1558297154291458074) (lf 3260687)) (node (lf 139273) (lf 11584834534455803985946) (lf 6913024067) (lf 3342673)) (node (lf 1286173) (lf 13624729795) (lf 139104127639757) (lf 1187845)) (node (lf 56628003282983) (lf 14027432133) (lf 17181909224) (lf 12214255633))) (node (node (node (lf 565253) (lf 119860995244116) (lf 565253) (lf 565253)) (lf 97318457409680) (lf 68725718605853) (lf 3375401)) (node (lf 10403111059) (lf 8389107771) (lf 131407143297191) (lf 3375461)) (node (lf 8117414157133615939732) (lf 56629748359235) (lf 69826572574799) (lf 14630469637)) (node (lf 26940786663461) (lf 14966989007) (lf 140754468831420) (lf 16107044881))) (node (node (node (lf 684626317392527492) (lf 131956025983066) (lf 684626317392527492) (lf 684626317392527492)) (lf 34638307581975) (lf 6376087639) (lf 3391797)) (node (lf 47832447000599) (lf 8523341883) (lf 59930565173291) (lf 3441009)) (node (lf 14966579355) (lf 44535120437257) (lf 140203907735727) (lf 10200743943)) (node (lf 102816082649251) (lf 1080978823360086160) (lf 141304359002353) (lf 128653061865496))) (node (node (node (lf 253969) (lf 138555109113976) (lf 253969) (lf 253969)) (lf 3825655849) (lf 139652943691934) (lf 3408193)) (node (lf 50029859676187) (lf 140200551833759) (lf 7584194667) (lf 3539321)) (node (lf 6644129827) (lf 129207314800843) (lf 13577312605488510795824) (lf 15435874311)) (node (lf 15906218155) (lf 712789) (lf 3449251) (lf 17046683688)))) (node (node (node (node (lf 1335429) (lf 138550948364346) (lf 1335429) (lf 1335429)) (lf 12819226795) (lf 122610379350171) (lf 3178773)) (node (lf 1187977) (lf 103916399583387) (lf 6644342821) (lf 3359067)) (node (lf 2214830101) (lf 5167947843) (lf 1135039063399416012) (lf 327685)) (node (lf 56628540203047) (lf 15906611405) (lf 140754200363192) (lf 13422362641))) (node (node (node (lf 1613957) (lf 136353669906516) (lf 1613957) (lf 1613957)) (lf 417811) (lf 8389369885) (lf 3522857)) (node (lf 1677893651) (lf 1024061) (lf 1071984270166769830) (lf 3539301)) (node (lf 4228128799) (lf 98530627489893313900199942) (lf 69826438324303) (lf 15704342533)) (node (lf 10920724715757726105608) (lf 16040714443) (lf 69826438225983) (lf 16912449553))) (node (node (node (lf 630801) (lf 128658296356966) (lf 630801) (lf 630801)) (lf 11437260579666835849238) (lf 8523604047) (lf 3522869)) (node (lf 100615582834835) (lf 8523341871) (lf 13355938164705535475786) (lf 3391859)) (node (lf 1318945) (lf 8560226109437932765320) (lf 140203773485263) (lf 12214255623)) (node (lf 837765199746654370) (lf 1794243) (lf 141304291885296) (lf 139648178307096))) (node (node (lf 647215) (lf 991289) (lf 778273) (lf 3547567)) (node (lf 50031738740763) (lf 4228358193) (lf 7315742797) (lf 3391869)) (node (lf 1351717) (lf 1053962173398212802) (lf 141303419363565) (lf 16107044871)) (node (lf 15906218149) (lf 991319) (lf 3178761) (lf 12214517814)))) (node (node (node (node (lf 1597575) (lf 119860189937736) (lf 1597575) (lf 1597575)) (lf 16040583343) (lf 14698504347) (lf 3195163)) (node (lf 1204243) (lf 855787295844155546) (lf 1603340847549022244) (lf 3539291)) (node (lf 6241361941) (lf 5704884293) (lf 1957999) (lf 12482723845)) (node (lf 100617059360931) (lf 6376005711) (lf 208915598639164) (lf 704529))) (node (node (node (lf 581639) (lf 15435874390) (lf 581639) (lf 581639)) (lf 3959840803) (lf 139103053766861) (lf 3260715)) (node (lf 5704491029) (lf 139100906021037) (lf 136904835915977) (lf 3457383)) (node (lf 6375596059) (lf 127007486173379) (lf 132507192090855) (lf 16643981317)) (node (lf 58827831877675) (lf 1712209) (lf 1720444884026638398) (lf 10200875032))) (node (node (node (lf 1417361) (lf 139653412798566) (lf 1417361) (lf 1417361)) (lf 104465954168982) (lf 69825364451359) (lf 3473719)) (node (lf 1253401) (lf 69823216672799) (lf 131407546245323) (lf 3539315)) (node (lf 88521290514576) (lf 1663051) (lf 8855513644349823500462) (lf 13422362631)) (node (lf 3020251173) (lf 6241820741) (lf 3195139) (lf 14227767336))) (node (node (lf 1302663) (lf 3825541145) (lf 6241787937) (lf 3211591)) (node (lf 102815008792731) (lf 1441185969377509408) (lf 7584194605) (lf 3539325)) (node (lf 3020234789) (lf 6241787981) (lf 8892402629997261095088) (lf 16912449543)) (node (lf 4228259887) (lf 991317) (lf 3195149) (lf 131953610063926)))) (node (node (node (node (lf 873787397950718084) (lf 136352864600136) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288703017) (lf 6241869901) (lf 3211559)) (node (lf 1812127763) (lf 499771) (lf 1612349146651181094) (lf 3408225)) (node (lf 12684861595) (lf 918844288368394372) (lf 62129856929839) (lf 14227767301)) (node (lf 819750800901554310) (lf 6375989319) (lf 141304224653533) (lf 15435874321))) (node (node (node (lf 1630343) (lf 16912449622) (lf 1630343) (lf 1630343)) (lf 1387141673934684180) (lf 995415378645057692) (lf 3178801)) (node (lf 954848892909928580) (lf 1564735) (lf 1925227) (lf 3457387)) (node (lf 12819112095) (lf 44535120453701) (lf 140203907735783) (lf 17046683653)) (node (lf 10994736874783114616866) (lf 101553901283135817486237712) (lf 140754603065534) (lf 116558433779736))) (node (node (node (lf 1417373) (lf 139653681234026) (lf 1417373) (lf 1417373)) (lf 466999) (lf 140202699612319) (lf 3522875)) (node (lf 828746454143238280) (lf 140200551866551) (lf 1071986469458493610) (lf 3424633)) (node (lf 6644080675) (lf 58829979639883) (lf 62129856946257) (lf 704519)) (node (lf 4094009381) (lf 121510330671253) (lf 3293443) (lf 15704342568))) (node (node (lf 1695903) (lf 1531963) (lf 876643) (lf 3342667)) (node (lf 120409073868947) (lf 5033730115) (lf 8389500973) (lf 3441023)) (node (lf 1368103) (lf 100344827939109294114947140) (lf 24831082546) (lf 10200743953)) (node (lf 7449468971) (lf 991257) (lf 3326221) (lf 109963645616186))))) (node (node (node (node (node (lf 286739) (lf 128655343566906) (lf 286739) (lf 286739)) (lf 11879702699) (lf 12765570287955624935450) (lf 3293455)) (node (lf 270353) (lf 11584825526706189451290) (lf 6913024035) (lf 3424597)) (node (lf 2214830107) (lf 1630403) (lf 139104127639725) (lf 1187973)) (node (lf 56628540153895) (lf 14832771277) (lf 140754200363192) (lf 12215001142))) (node (node (node (lf 1122437) (lf 126458065109076) (lf 1122437) (lf 1122437)) (lf 450611) (lf 6241820749) (lf 3408169)) (node (lf 1237139) (lf 68723570860077) (lf 130857454854342) (lf 3391845)) (node (lf 1302559) (lf 56630687899719) (lf 69826572574767) (lf 14630821978)) (node (lf 89462576903014139050622984) (lf 16040730831) (lf 140754468700348) (lf 16107315312))) (node (node (node (lf 900799099506311300) (lf 136354072559706) (lf 900799099506311300) (lf 900799099506311300)) (lf 11437260579666835947558) (lf 8523604059) (lf 3424565)) (node (lf 47832446984211) (lf 4228309039) (lf 59930564976683) (lf 3457393)) (node (lf 12819095703) (lf 4899512329) (lf 140203773485287) (lf 10201653272)) (node (lf 129204361715875) (lf 1794261) (lf 141304358969585) (lf 131951596797976))) (node (node (node (lf 385041) (lf 139654620758136) (lf 385041) (lf 385041)) (lf 3825655833) (lf 778333) (lf 3440961)) (node (lf 50029725442067) (lf 860289795624386718) (lf 68727060930667) (lf 3187075)) (node (lf 11476967587) (lf 129207314768067) (lf 1657386792661942320) (lf 15436144742)) (node (lf 12685025453) (lf 5839167561) (lf 3482023) (lf 102266795671606)))) (node (node (node (node (lf 1597573) (lf 139650460008506) (lf 1597573) (lf 1597573)) (lf 16040452267) (lf 14832853195) (lf 3227925)) (node (lf 1319057) (lf 105015911211163) (lf 195720318304324) (lf 3391835)) (node (lf 4093911069) (lf 5704818755) (lf 1135039063399415980) (lf 1089576)) (node (lf 88858040197222780681601030) (lf 8707854109071898132676) (lf 2072701) (lf 13422960712))) (node (node (node (lf 73735) (lf 138552693194836) (lf 73735) (lf 73735)) (lf 3959873587) (lf 68725718556701) (lf 3162411)) (node (lf 5704425491) (lf 8389107757) (lf 130857387475110) (lf 3359079)) (node (lf 6375612447) (lf 98531217785703672605851654) (lf 69826438324271) (lf 15704563818)) (node (lf 10920724719606218145800) (lf 14966972615) (lf 210015244632158) (lf 16912621692))) (node (node (node (lf 368669) (lf 131956831289446) (lf 368669) (lf 368669)) (lf 105015777091751) (lf 8523603999) (lf 3359031)) (node (lf 100615985504407) (lf 8523341855) (lf 13355938164705535475754) (lf 3424627)) (node (lf 270367) (lf 1044945627757707400) (lf 140203773485231) (lf 12214919222)) (node (lf 1053937981860438178) (lf 1794195) (lf 141304291852528) (lf 12214255656))) (node (node (lf 9961593105864873607174) (lf 3825541145) (lf 6376005665) (lf 3178821)) (node (lf 50031738707987) (lf 1441185969646010416) (lf 7315742765) (lf 3416479)) (node (lf 2751766563) (lf 1679437) (lf 141303419363537) (lf 16107233392)) (node (lf 15906349229) (lf 712729) (lf 3211529) (lf 119858981978166)))) (node (node (node (node (lf 1335443) (lf 126457259802696) (lf 1335443) (lf 1335443)) (lf 1450033) (lf 999920078253801626) (lf 3244315)) (node (lf 1543675923) (lf 103366643761306) (lf 195720318058532) (lf 3178845)) (node (lf 6241624093) (lf 97926090784102505085681668) (lf 62129856929895) (lf 12483338298)) (node (lf 127005338427555) (lf 7449747535) (lf 1711436585126035516) (lf 1187926))) (node (node (node (lf 1122439) (lf 15704342614) (lf 1122439) (lf 1122439)) (lf 1387141674337452068) (lf 139103053766813) (lf 3309867)) (node (lf 83418980732527781374738436) (lf 139100906021021) (lf 136905372803273) (lf 3539303)) (node (lf 6375858207) (lf 927851487757353094) (lf 140203907735787) (lf 16644087928)) (node (lf 58827831894059) (lf 7583965263) (lf 1720444884026638398) (lf 100065759117336))) (node (node (node (lf 1679505) (lf 131957099724906) (lf 1679505) (lf 1679505)) (lf 101167352037526) (lf 69825364418639) (lf 3359035)) (node (lf 1677893641) (lf 96114251522628260181950494) (lf 131407546245291) (lf 3252619)) (node (lf 1335331) (lf 43435877294147) (lf 9372026984762365821102) (lf 13422878792)) (node (lf 7315234859) (lf 5704818709) (lf 3219847) (lf 704552))) (node (node (lf 1433735) (lf 8120639529) (lf 663585) (lf 3227975)) (node (lf 102814874558611) (lf 1441184869865881632) (lf 68727060930637) (lf 3359103)) (node (lf 335909) (lf 6241755205) (lf 9445818464107209818288) (lf 16912539772)) (node (lf 7449485359) (lf 696345) (lf 3244301) (lf 136351656640566)))) (node (node (node (node (lf 73733) (lf 138551887888456) (lf 73733) (lf 73733)) (lf 7583703085) (lf 8389369947) (lf 3227943)) (node (lf 10109040946669330530323) (lf 8389107771) (lf 1612345298024710182) (lf 3473761)) (node (lf 14832345243) (lf 954873085387358340) (lf 69826572574823) (lf 14228168788)) (node (lf 1035923583015338118) (lf 7449862223) (lf 141304224653501) (lf 15436226662))) (node (node (node (lf 1122313) (lf 17046683734) (lf 1122313) (lf 1122313)) (lf 1387141674337337364) (lf 1135028616763637916) (lf 3260721)) (node (lf 1237015) (lf 4228341815) (lf 61030211084387) (lf 3285391)) (node (lf 14966595743) (lf 40136939708425) (lf 132507192058063) (lf 17046741118)) (node (lf 102815948431523) (lf 132505178579145) (lf 140754602934462) (lf 10201251864))) (node (node (node (lf 1679517) (lf 136355548954736) (lf 1679517) (lf 1679517)) (lf 3825655849) (lf 139652943790286) (lf 3277119)) (node (lf 828750302635278472) (lf 140200551866543) (lf 129758144315562) (lf 3449251)) (node (lf 2886000675) (lf 58829979607107) (lf 62129856946225) (lf 1106006)) (node (lf 90673421238059478307651620) (lf 120960574849172) (lf 3326211) (lf 16107044904))) (node (node (lf 1695919) (lf 33539064422427) (lf 811075) (lf 3391821)) (node (lf 837756402579759250) (lf 5033746499) (lf 139104396091627) (lf 3473791)) (node (lf 30239321546787) (lf 14027432139) (lf 2039929) (lf 10201735192)) (node (lf 4228243495) (lf 1794139) (lf 3162383) (lf 116560715481146))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 131953878499386) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12819243183) (lf 1558296054712582170) (lf 3326223)) (node (lf 401425) (lf 105016045559979) (lf 7181459523) (lf 3359063)) (node (lf 1946378261) (lf 1663171) (lf 139104396091597) (lf 10200743941)) (node (lf 56628003266595) (lf 14832738501) (lf 17181909176) (lf 12482723857))) (node (node (node (lf 1220741) (lf 128657088397396) (lf 1220741) (lf 1220741)) (lf 483379) (lf 8389369941) (lf 3424553)) (node (lf 1269907) (lf 499757) (lf 130857454854310) (lf 3424613)) (node (lf 2214846491) (lf 56630687883331) (lf 69826438324327) (lf 15435874309)) (node (lf 10920724719606218145828) (lf 13893198023) (lf 139104060407996) (lf 16643981329))) (node (node (node (lf 237585) (lf 138553095848026) (lf 237585) (lf 237585)) (lf 11437260579666835947542) (lf 6376087583) (lf 3473717)) (node (lf 47832447049751) (lf 4228309023) (lf 61030076801099) (lf 3482023)) (node (lf 14966579351) (lf 1044949476249747652) (lf 131407411994831) (lf 327687)) (node (lf 129205167055019) (lf 1745091) (lf 141304224751857) (lf 136349643374616))) (node (node (node (lf 647185) (lf 139654889193596) (lf 647185) (lf 647185)) (lf 466985) (lf 6376104017) (lf 3473729)) (node (lf 50031738724379) (lf 1144019321196232862) (lf 62129722712109) (lf 3219847)) (node (lf 11476983971) (lf 981897982156300482) (lf 1657386792527724592) (lf 15704342535)) (node (lf 15906250925) (lf 5839167513) (lf 3547567) (lf 109963377180726)))) (node (node (node (node (lf 1204359) (lf 116561655005256) (lf 1204359) (lf 1204359)) (lf 12819226791) (lf 14832853147) (lf 3277077)) (node (lf 1450129) (lf 104466222637226) (lf 195720318304292) (lf 3440987)) (node (lf 6241394717) (lf 5167980613) (lf 1080994218401956012) (lf 12214255621)) (node (lf 88859811084653856798556166) (lf 1695823) (lf 208915598770268) (lf 14227767313))) (node (node (node (lf 188423) (lf 139652204838996) (lf 188423) (lf 188423)) (lf 3691405347) (lf 105181121517887267174711324) (lf 3195179)) (node (lf 1946361877) (lf 8389107757) (lf 136905372803303) (lf 3408231)) (node (lf 2080595991) (lf 127007083520195) (lf 69826438291535) (lf 16107044869)) (node (lf 10920724719606218129416) (lf 16040714439) (lf 210015244632126) (lf 17046683665))) (node (node (node (lf 9887797121271134814212) (lf 136354877866086) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 105015642742935) (lf 69825364451415) (lf 3408183)) (node (lf 711652314142883974) (lf 69823216705583) (lf 13355929156955920744490) (lf 3473779)) (node (lf 270365) (lf 1044949476249747592) (lf 140203773452495) (lf 12482723847)) (node (lf 1417261) (lf 119860996096146) (lf 3162371) (lf 12482723880))) (node (node (lf 1302673) (lf 8120639529) (lf 761937) (lf 3195205)) (node (lf 10404224882845128286226) (lf 1441185969646010400) (lf 8389533805) (lf 3441021)) (node (lf 303139) (lf 5167996997) (lf 9445818464107210014928) (lf 16643981319)) (node (lf 3288719403) (lf 5839069209) (lf 3227913) (lf 126456051843126)))) (node (node (node (node (lf 1597587) (lf 128656283091016) (lf 1597587) (lf 1597587)) (lf 3288719401) (lf 1810525) (lf 3277083)) (node (lf 1812111379) (lf 104466155389082) (lf 1892455) (lf 3318163)) (node (lf 85837127663781805736280084) (lf 117111478853827) (lf 69826572574827) (lf 13422362629)) (node (lf 127005875298467) (lf 5302214727) (lf 1711436585126035516) (lf 14630469649))) (node (node (node (lf 1237127) (lf 16107044950) (lf 1237127) (lf 1237127)) (lf 1387141674337452052) (lf 139103053717709) (lf 3457325)) (node (lf 117108525703317) (lf 103916332482716) (lf 136355549880550) (lf 3359083)) (node (lf 10805829787) (lf 1035941177349128326) (lf 132507192090831) (lf 16912449541)) (node (lf 58827831861283) (lf 7583965261) (lf 141304358887615) (lf 102264782405656))) (node (node (node (lf 1286277) (lf 136355146301546) (lf 1286277) (lf 1286277)) (lf 104465886920854) (lf 69825364418591) (lf 3391803)) (node (lf 3825410069) (lf 105015911309487) (lf 130857723322570) (lf 3375481)) (node (lf 2617548835) (lf 50033081294923) (lf 9372026984762097385646) (lf 14227767303)) (node (lf 3288703013) (lf 51132995510293) (lf 3227907) (lf 14630469672))) (node (node (lf 1695879) (lf 136901614297241) (lf 1585318752055590944) (lf 3342663)) (node (lf 120409073885339) (lf 1597507) (lf 68727060930605) (lf 3383707)) (node (lf 368677) (lf 7315497029) (lf 9445818464106941382832) (lf 17046683655)) (node (lf 3154468903) (lf 991305) (lf 3260685) (lf 138550679928886)))) (node (node (node (node (lf 172037) (lf 139651399532616) (lf 172037) (lf 172037)) (lf 7583703081) (lf 6241869853) (lf 3260711)) (node (lf 10134659219) (lf 4094124077) (lf 131407277777095) (lf 3490145)) (node (lf 10805813397) (lf 954875284410613892) (lf 62129856897103) (lf 704517)) (node (lf 1035927981061849222) (lf 14027448523) (lf 141304224522429) (lf 15704342545))) (node (node (node (lf 40134926082057) (lf 126458467762266) (lf 40134926082057) (lf 40134926082057)) (lf 1499191) (lf 1135028616360984732) (lf 3309873)) (node (lf 47830433718291) (lf 4228341807) (lf 61030211084363) (lf 3375473)) (node (lf 10671579287) (lf 5436416071) (lf 132507192058031) (lf 1187847)) (node (lf 129204227498147) (lf 941365585509941392) (lf 140203706269886) (lf 119856968712216))) (node (node (node (lf 1679533) (lf 138554572243056) (lf 1679533) (lf 1679533)) (lf 3825655833) (lf 122610177917086) (lf 3350935)) (node (lf 828750302635262088) (lf 140200551866527) (lf 130857655943338) (lf 3473785)) (node (lf 3422871587) (lf 12175328513094859710530) (lf 1657386792662171728) (lf 14630469639)) (node (lf 11879686315) (lf 6376054855) (lf 3350935) (lf 16643981352))) (node (node (lf 927837191354318982) (lf 11584834534455804051498) (lf 811043) (lf 3178833)) (node (lf 981871590655615122) (lf 6644392003) (lf 132507057873101) (lf 3506559)) (node (lf 56627600613411) (lf 14832738507) (lf 25233924152) (lf 327697)) (node (lf 7449468967) (lf 51133398212635) (lf 3211535) (lf 12482953274))))) (node (node (node (node (node (lf 1204357) (lf 136351925076026) (lf 1204357) (lf 1204357)) (lf 11745452199) (lf 1558297154224209946) (lf 3490067)) (node (lf 663569) (lf 105016045559963) (lf 7315677221) (lf 3424599)) (node (lf 6241361947) (lf 1613893) (lf 139104396091565) (lf 10201636888)) (node (lf 56628540137507) (lf 15906480325) (lf 16712007864) (lf 12483436602))) (node (node (node (lf 1351813) (lf 131955623329876) (lf 1351813) (lf 1351813)) (lf 417827) (lf 8389369933) (lf 3457321)) (node (lf 1220629) (lf 499741) (lf 127558852591782) (lf 3457381)) (node (lf 2214846487) (lf 56630687948871) (lf 61030076833871) (lf 15436128358)) (node (lf 10920688686960707141640) (lf 14966972619) (lf 2089087) (lf 16644186232))) (node (node (node (lf 368657) (lf 139652607492186) (lf 368657) (lf 368657)) (lf 11437233557518980268054) (lf 8523604055) (lf 3506485)) (node (lf 84022336846697872777953286) (lf 8523341879) (lf 61030076801067) (lf 3359091)) (node (lf 14966841503) (lf 936859236700815496) (lf 131407411994799) (lf 1105960)) (node (lf 129205167022243) (lf 1745043) (lf 141304291885304) (lf 138548666662936))) (node (node (lf 385055) (lf 466969) (lf 6376103969) (lf 3522881)) (node (lf 50029859659795) (lf 1144019320927797406) (lf 8389501035) (lf 3375485)) (node (lf 93469629776035) (lf 1053955576194228418) (lf 132507192107241) (lf 15704580202)) (node (lf 12684992677) (lf 712777) (lf 3383707) (lf 116560447045686)))) (node (node (node (node (lf 1335431) (lf 13422477384) (lf 1335431) (lf 1335431)) (lf 16040452263) (lf 14967070875) (lf 3277079)) (node (lf 1712273) (lf 104466222637210) (lf 195719646969892) (lf 3490139)) (node (lf 4093878293) (lf 5704851525) (lf 1135039063399170220) (lf 12214902838)) (node (lf 88859811120685952352403462) (lf 5436465223) (lf 208915598770236) (lf 14228267092))) (node (node (node (lf 319495) (lf 14630469718) (lf 319495) (lf 319495)) (lf 3691405331) (lf 139103053766869) (lf 3244331)) (node (lf 5704458261) (lf 8389107741) (lf 132506789404873) (lf 3424615)) (node (lf 4228112411) (lf 127007486189767) (lf 69826438291503) (lf 16107217008)) (node (lf 1400875) (lf 16040845519) (lf 210015244501054) (lf 17046839422))) (node (node (node (lf 1286289) (lf 138553901154406) (lf 1286289) (lf 1286289)) (lf 104465954168998) (lf 69825364451407) (lf 3424567)) (node (lf 819742003734659206) (lf 69823216705567) (lf 13355938164155175485482) (lf 3506547)) (node (lf 270361) (lf 1044949476249731208) (lf 140203773452463) (lf 12483354682)) (node (lf 3288703019) (lf 1744981) (lf 3187075) (lf 13422362664))) (node (node (lf 1695889) (lf 8120639513) (lf 761889) (lf 3342661)) (node (lf 10404368998033204142098) (lf 1441185969645944864) (lf 7584194637) (lf 3473789)) (node (lf 3020234789) (lf 7315497035) (lf 9445818464107210014896) (lf 16644104312)) (node (lf 3288719399) (lf 696393) (lf 3178765) (lf 128655075131446)))) (node (node (node (node (lf 1597603) (lf 131954818023496) (lf 1597603) (lf 1597603)) (lf 7583703087) (lf 6241869909) (lf 3440925)) (node (lf 3422724115) (lf 1548349) (lf 1612349146651181126) (lf 3375457)) (node (lf 10537361557) (lf 117111747322053) (lf 62129856929871) (lf 13422862408)) (node (lf 127005875364007) (lf 7449731147) (lf 1711436585126035516) (lf 14630920282))) (node (node (node (lf 1368199) (lf 16643981398) (lf 1368199) (lf 1368199)) (lf 1387139474911428628) (lf 139103053717661) (lf 3522863)) (node (lf 702645114753925252) (lf 138551150084252) (lf 131957033582792) (lf 3391851)) (node (lf 10805829783) (lf 1646665) (lf 132507192090799) (lf 16912523388)) (node (lf 10994520702001000833058) (lf 7583965257) (lf 140754603065566) (lf 109961363914776))) (node (node (node (lf 1679493) (lf 138554169589866) (lf 1679493) (lf 1679493)) (lf 1515577) (lf 140202699612367) (lf 3440955)) (node (lf 720660063086346376) (lf 105015911309471) (lf 130857723322538) (lf 3408249)) (node (lf 2885984291) (lf 58829979623499) (lf 1974385) (lf 14228185172)) (node (lf 7315267629) (lf 1531274456545656852) (lf 3260675) (lf 15435874344))) (node (node (lf 1433759) (lf 12416630936) (lf 843875) (lf 3195211)) (node (lf 120409073901723) (lf 4765294659) (lf 8389501005) (lf 3408255)) (node (lf 11544076420) (lf 7315628109) (lf 811059) (lf 17046757502)) (node (lf 4228243499) (lf 598041) (lf 3293453) (lf 139650191573046)))) (node (node (node (node (lf 303109) (lf 14227783764) (lf 303109) (lf 303109)) (lf 91882494582086001678942224) (lf 68725718605909) (lf 3309863)) (node (lf 1220755) (lf 4094124061) (lf 131407277777063) (lf 3514795)) (node (lf 14832607389) (lf 1630279) (lf 62129856897071) (lf 1089622)) (node (lf 1035927981531652230) (lf 14027448519) (lf 140754468831452) (lf 15704662122))) (node (node (node (lf 79791760533807327459983364) (lf 128657491050586) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 30239992635415) (lf 1826911) (lf 3375413)) (node (lf 30238650343447) (lf 4228341791) (lf 61030211084331) (lf 3408241)) (node (lf 12819095707) (lf 5436416069) (lf 140203907735759) (lf 1187975)) (node (lf 129205167038635) (lf 1080978823360118928) (lf 141304359002361) (lf 126454038577176))) (node (node (node (lf 918828892453732484) (lf 139654083887216) (lf 918828892453732484) (lf 918828892453732484)) (lf 8120639543) (lf 139652943790238) (lf 3375425)) (node (lf 1269787) (lf 140200551833775) (lf 1941613) (lf 3506553)) (node (lf 6644097059) (lf 129207314784459) (lf 1657386792662171696) (lf 14630838362)) (node (lf 12684992683) (lf 1540282755446259734) (lf 3416479) (lf 16912449576))) (node (node (lf 1187857) (lf 11584834534455804051482) (lf 7181492323) (lf 3211601)) (node (lf 981886983818403986) (lf 1614019) (lf 132507057873069) (lf 3539327)) (node (lf 30239724216359) (lf 15906480331) (lf 141303956185273) (lf 1187880)) (node (lf 7449600047) (lf 1558297154291458122) (lf 3244303) (lf 119859250413626))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x219e41483e1106d 0x219c1f883e9103d 0xfa41fa880e90cf 0x21a62f086ec87eb) (w 0x17f4035486b8b1a 0x174437285fc90db 0x163a437c00500d6 0x21ce27688718552)) (q (w 0x21d6281850100bd 0x192a43bc6ab092d 0x1b8c2f748798dea 0x1443dc04d0b9a) (w 0x17362e6800490fb 0x126243fc5cf0156 0x174c2f848818a26 0x220e2fe85f1809a))) (q (q (w 0x13740f5837f00bd 0xacc43a488589ae 0x2226218805e910f 0x21ee002817510f5) (w 0x8d243bc5e710ed 0x90a445c5df0c82 0x304122488d8306 0x1a9e2f186a6911f)) (q (w 0x1944358c6c50d61 0x224e37586d69123 0x225629f85c10b6d 0x188244bc37f0b3d) (w 0x22660d286ab0dea 0x1f244dc5c30b6d 0x1bd435a489d8422 0x138426546b58dce)))) (q (q (q (w 0x71c26e489f88f2 0x153c1d6807c9143 0x22761d6889c9147 0x12452c1ed036d) (w 0x174e2e985d108f6 0x136a44bc37d112d 0x47c21d837d0712 0x22a623b848c914f)) (q (w 0x1aaa455c30f091d 0xa8411948ad8dea 0x1aec31848af844a 0x1902458c6150c63) (w 0x1b4c33948939126 0x22ce36d86f88ce7 0x22d600f801d046d 0x9f4329c5e70ca5))) (q (q (w 0x186e369861a916f 0x164245cc477091d 0x1bd437948bb8836 0x22fe3538644917b) (w 0x1292324c5e50c91 0x110c2d748c18a22 0x23162ef86ac9187 0x90c463c8790c7d)) (q (w 0x7c00e8223046e 0x232e37586e89193 0x16aa466c5390b71 0x1b1a467c5e70de6) (w 0x23462bc863f0dea 0x1642469c5e30c4d 0x1bcc2d748d58536 0x16aa46cc5e711af))))) (q (q (q (q (w 0x236431f48db8a42 0x237627688a891b3 0x1c9410e84ad0e59 0x7c00d8183035a) (w 0x1846372861091bf 0x17f603580ef0bfa 0x23862d7839b0b59 0x1bcc2f386d50af9)) (q (w 0x23962f086d891c7 0x239e32586f50cbd 0x1882474c8b30b59 0x141c02f48eb90f2) (w 0x23b637586a28a0f 0x16aa477c6eb0c81 0x23bc33048f18726 0x23d6256858091e7))) (q (q (w 0x1a5a47bc20d00f9 0x16da34bc5ab117a 0x23b431148f98a9a 0x23f622385ae91f7) (w 0x126247fc2d9051d 0x126a480c4770a36 0x11dc24b490388ee 0x190a483c51b120b)) (q (w 0x1414283490990d2 0x8400f88b88a0f 0x243622485b09217 0x1a82487c9090b21) (w 0x1b6c3124911917a 0x245629685aa9227 0x1c72314c5e50c51 0x13b42c6491787d6)))) (q (q (q (w 0x246e48587249233 0x181248ec2a104fd 0x23c22eec06b0bba 0xaa439a46058722) (w 0x180435d865a91e3 0x247e45686a08cb7 0x7c00d821d0359 0x237e46f81a89243)) (q (w 0x1a1a342c6f50d09 0xb1c2d749238db6 0x249e15488ba924b 0xbaa494c4471249) (w 0x68c12085bf11e2 0x6c2e1872d043a 0x129439241a3803e 0x16b40bc81830a22))) (q (q (w 0x68c39c82c71192 0x177c37986230cc2 0x8dc31f86410bce 0x15fc38687090446) (w 0x1c1400f801d04ea 0x1bac31141a3922e 0x242c47d89208483 0x12c4384872d0e4a)) (q (w 0xf9c38a85870966 0x1bb42c641a38346 0x1cc40d1871c9193 0x7c00d88de8347) (w 0x19042ef86230b02 0x1c343848223046e 0x237e00f801d04ea 0x1612478c5331135)))))) (q (q (q (q (q (w 0x68c48b870511be 0x12c448d41a38e62 0x237e45e86e68e0b 0x163247dc2570b0d) (w 0x994384491791be 0x95c2c241a38346 0x177c36b857c9237 0x24ae16385ac9243)) (q (w 0x1902496c4e70e51 0xf641a749219242 0x178c36e857c925f 0x90432045e38c4e) (w 0x189e19784a28483 0xc72320c4331111 0x225c1b2431d870a 0x14f40c984a4870b))) (q (q (w 0x213429888548a7b 0x141a444c47708f2 0x24c62d185a1086e 0x21f2499c8bf0919) (w 0x394075835b06ae 0x6c40da840107fe 0x122c43586a4926b 0x24de154859090d7)) (q (w 0x173249cc4e70b19 0x17bc02645cd8b9e 0x89414c82328b9f 0x24ee14c82ec8bdf) (w 0xbc2056c0ad0469 0x91249ec14b058a 0x21dc35e493f8446 0x21de19183b70aba)))) (q (q (q (w 0x1742441c88300d5 0x138424545d18dca 0x23a4327494188f2 0x139c2c749438486) (w 0x251e0c1849a928b 0x9124a4c4df0b49 0x1262060c0c10576 0xedc2b2494b8a4a)) (q (w 0x253e1db855c929b 0x912434c8690d49 0x21a44a249518456 0x255622385aa92a7) (w 0x12324abc525092d 0x179433349598d42 0x199e37f82ed0bcb 0x16824adc5c10b3d))) (q (q (w 0xb04461495d8b82 0x258623c848c92bf 0x1b5c2ef86a30919 0x258e0ca84a68d47) (w 0x16924b2c1950955 0x1bd431f4967852e 0x25ae28885b692d3 0x16aa07dc3cb01f5)) (q (w 0x8742af496d8a2a 0x1c0c04f80b892df 0x29407e4971809e 0x25d6036804f12e7) (w 0x1e4c4bbc3e10f1d 0x25ee0b9823a92f3 0x15e24bec1830efd 0x9fa363c5e70d8e))))) (q (q (q (q (w 0x61c24c497f8532 0x22fc455498188ee 0x1aba455c1730466 0x261637c89838db6) (w 0x1be4327c6db0c9d 0xb1c4928243130f 0x126446286c89313 0x1262462c1830af2)) (q (w 0x1dfc23b898b8306 0x263e0578236931b 0x1abc2f086f90b55 0x264e28d85aa9323) (w 0x2342e284ad0ae9 0xa3c3c34995811e 0x179c15c88d6932f 0x26660b988a891af))) (q (q (w 0x16e24cdc14f0ef5 0x267e15c899d8a22 0x192c35582430932 0xae44ce855e8c97) (w 0x26861fb878a933b 0x125a4d1c2230465 0x8ca4d2c51308fe 0x232c34c49a782e6)) (q (w 0x268625989a09353 0x24da4d5c8df0b21 0x26b637985e70dce 0x1af24d7c4ed0f45) (w 0x26ce37989b18dea 0x26d637886490465 0x251a4dbc59102e6 0x1b423049b988ee)))) (q (q (q (w 0x10bc22e49bb80de 0x26f64bc806f00da 0x26fe2ef86e90b19 0x14cc3cd847f0f3d) (w 0x14cc2b949c18a72 0x1b9c2c649c38f3e 0x24da2f3c6ab0bce 0x15f22efc5df0dd2)) (q (w 0xfa43c946e984d2 0x271e1f58792938b 0x1dfa487c90f0465 0x1784321823302e6) (w 0x88c12c85910dda 0x26f43d584150552 0x1dfc13282349393 0x1dec13a80dd014e))) (q (q (w 0x190c045808907d6 0x235411286ed0bc2 0x27143d38793082a 0x1eac15489c90f06) (w 0x102421d45e1937a 0xadc2f0878711fe 0x26f40298051009e 0x10264e487831376)) (q (w 0x132a2f0c97d0931 0xf0c21e46b58d6a 0x16324bec053009e 0x25f421d49bb89c6) (w 0x1a724bec053009e 0x17fc035469d8d3e 0x4c00b83cc8bff 0x25862708960879b))))))) (q (q (q (q (q (q (w 0x16b24dec3231209 0x1b1436149c98582 0x273637d85631397 0x265e15c82c1132d) (w 0x1e7a4e7c51b0f45 0x137c27385710a62 0x10ea4e8c08f011a 0x1dfa4e9c04f00a6)) (q (w 0x25d44cb49d584ca 0x266a4ecc8fd13af 0x874178857f01ba 0xd1c1a683d90efe) (w 0xf66047808b0112 0x36c06b857f125d 0xf7c05d83eb0ef6 0xf9c3c583d9063e))) (q (q (w 0x197c20080df132e 0x1bac37a86870d16 0x1be437b86f30db6 0x22c044841513b2) (w 0x17143d1859d011e 0x1e5c2df87af0886 0xf663c989d513a6 0x1bd437988fd0f25)) (q (w 0x1dfc10e894d0d7a 0x1a1e2c084b10f16 0x157c497c21d0efd 0x16bc37d86c50d86) (w 0x275c343879b0a36 0x1e5c22185a109be 0x6b4069823a8d0f 0x198c36d86250c86)))) (q (q (q (w 0x53c10e817305e6 0x95c13a877b0efe 0x24bc17540d38b0a 0x197c2c2862584ae) (w 0xb1c49286f30dea 0x1a1c14b80d30f06 0x1b2a069c7970886 0x1a1e2bc85ab1166)) (q (w 0x13ec3cd85250f3d 0x2342888573132a 0x26843bd46f3811e 0x1e0c2c282750b02) (w 0x1be436d86af0bc2 0x23d43cd84770b56 0xf6406987a30de6 0x34e4e987970886))) (q (q (w 0x18942ae89cb0cc9 0xedc27085a1052e 0x150c3c5879f0a1a 0xae402880530962) (w 0x2662379c7a30a22 0x24be3bf88b38d4a 0x24bc36d86c112dd 0x24be3cd87a30efe)) (q (w 0x1e0c36d86af1319 0xad431282d90cc6 0x24bc26f85a1052e 0x144415c8051009e) (w 0x1604379879b0f46 0x18962db85bb0b0a 0x60c11989690c95 0xb640b987830446))))) (q (q (q (q (w 0x1dfc2d08297056a 0x14e44e085670f36 0x16042db82570c4a 0x34c3d785bb0b0a) (w 0x1024028804f07b2 0x13ec3cf40d393a6 0x23428885250ae6 0xc5419a43d9811e)) (q (w 0x1cfc037834d069e 0x16da18ac08f0112 0x1e9a204c5c10a72 0x10e40698625938a) (w 0xa3a029c04f00a6 0x179c48340d38142 0x1b6c35245e789da 0x14c21789768c97))) (q (q (w 0x1a964be80538f26 0x1bce2ae89bf0d7d 0x1a0a497c5430b6d 0x8742b246838db6) (w 0x1bb436d88b292d3 0xc5625983149167 0x9524bbc5bf0b6d 0x894119497d85b2)) (q (w 0x180435d860e931b 0x122a063c06b018e 0x8ca307c497123e 0x1b8c2fd491f917e) (w 0x11dc23c88488bf7 0x104c1828366932f 0x5cc48f899886cf 0x89411187e2923f)))) (q (q (q (w 0x150416d85b89337 0x23de01b88f69343 0x15e24dfc5c311e9 0x170c2c046c98d92) (w 0x8ac15d82429383 0x200a4e9c261138b 0x17415a49d58536 0x10d402f49d780b6)) (q (w 0x224c11949d9886e 0xa4c16b89729127 0x23a43574973851a 0x16c02c850c91d3) (w 0x27760ca825493b7 0x1abe36d86af0931 0x1234249847b0625 0x142402e850a93bf))) (q (q (w 0xa3408c88848a13 0x232c35f450b852a 0x278e2af858f13c3 0x20324f2c4770931) (w 0x26c435549e787ce 0xc7c1d883468d57 0x27a60e3828c9363 0x110c4f5c5250b55)) (q (w 0x27be46f858e93db 0xa324f8c41b0b19 0x1b9433649f382ca 0x27d614b828c8cdb) (w 0x124fbc41b1375 0x196c03545d18ba2 0x1b0c362869a8cb7 0x1b0e20d88208d37)))))) (q (q (q (q (q (w 0x17de02686950bed 0x27e60ff81fd0485 0x27ee21482af0b21 0xa322fdc5fb00d5) (w 0x13fc02f49fd837e 0x50414744fd89fa 0x280608d828e93ff 0x190a35bc6eb0d6d)) (q (w 0x1b1435c46438db6 0xd842a284d48d73 0xce619c855c9407 0x16b2502c8fd103d) (w 0x1be447e4a079366 0xada36cc6d90db6 0x47c21e8a0980ba 0x53c13382ec9417))) (q (q (w 0xc660148318941b 0x6720cdc0370335 0x22c0a8419d806e 0x9e013817682a3) (w 0x662067c035019d 0xdc0cf4177806e 0x33601a80cc8333 0x22920cfc0391139)) (q (w 0xcc020489d839e 0x88604682208083 0x2da05cc0250171 0x23c1df40b7804a) (w 0xef604783bc877f 0xc6a021c0330085 0xe4199431b8052 0xcd601c83348667)))) (q (q (q (w 0xc721e0c08f0781 0x21c1dc431d8052 0xfe00d803e8773 0xcaa189c0210625) (w 0xc4194432b8062 0x63e017818e8653 0x6320c5c02f0315 0x74059418d805e)) (q (w 0x87e042821e8167 0x183a451c0391145 0x1754002460f88ee 0x175e2eb80048bab) (w 0x122ecc5d90009 0x17d402640058bb6 0x17ce2f9804c8bb7 0x1aa026c5f90099))) (q (q (w 0x180c03545f58c02 0x26e303809a80d7 0x76a08ac6170229 0x18dc10041db8c6a) (w 0xde633d83788403 0x15e22fcc6cd0af1 0x1b3c2bc46018d96 0x15e636885788c07)) (q (w 0x1a3a0edc6c503b5 0x1a7c04d46078d3e 0x185e33486588137 0x1a22100c6690401) (w 0x1bac32a46358dea 0x1956375868a8c6f 0x1b221bcc6eb06f1 0x1b6c30046598dd6))))) (q (q (q (q (w 0x18ae371862a8c03 0x19da316c6e50c59 0x1b4c2f646698dca 0x182e369860a8bdb) (w 0x18722eac6d30ba9 0x1aec31d461d8d76 0x175e35d85d68c77 0x17d22edc6bb0bb5)) (q (w 0x1a542ec45f58d76 0x1ae34a806a8bb3 0x132002c65d0009 0xd400c404d8cba) (w 0x1d603a8018806b 0x62019c0330031 0xe400c4037806e 0x1c603880188073))) (q (q (w 0x62039c0730031 0x1d7c00c465d8e7e 0x19ee3a780188cef 0x62344c7470031) (w 0x1d0c00c468b8ec6 0x1a563a980188d1f 0x6234fc7670031 0x1dbc00c46bb8eee)) (q (w 0x1b263b980188d8b 0x62365c74b0031 0x1d6c00c46cd8eae 0x663b580188d9f) (w 0x1f2006c00d00f9 0x4403e400f801e 0x204015803e8023 0x1060118040807f)))) (q (q (q (w 0xca021c0230085 0x1c0c32e40338046 0x1976391867680fb 0x1a2233bc7130cf5) (w 0x1c9c345467b8e16 0x1a2e383868e8d13 0x1a7a347c7170d29 0x1cec35d46958e56)) (q (w 0x1aee39986c48d3f 0x1b2a362c7370d91 0x1c6c36646c98e1e 0x1b3638f86ce8d97) (w 0x159200cc72f0031 0x22a234dc4750d36 0x239c17546cf82e2 0x9840c182430da3))) (q (q (w 0xbca369c22b0576 0x137236dc14f04e2 0xbaa371c4d503c2 0x269a372c2bb04c2) (w 0x161a375c22504ca 0x5cc45746f58962 0x1354371850e8e07 0x1c4e23b86588e17)) (q (w 0x1c5e01c80370955 0x1c0c38dc9090b1d 0x1f12391c2a109da 0x1972395c83707d6) (w 0xfa4366472f8836 0xfa41fc87ba8e6f 0x1cfe0ee84d687f3 0x1eca3a1c41b105d)))))))) (q (q (q (q (q (q (q (w 0x1ec23a3c27104c2 0x1d1e3a387cb04c6 0x33a021c0890085 0xfe4395474b828a) (w 0x1d4038846087f3 0x117c03c845a8e57 0x21444dc87f688b7 0x139c429445f8fc2)) (q (w 0x11e4245474f89da 0x1d5e14d89448ea7 0x1d6e4cb84e70915 0x21623afc5130991) (w 0xb042d7476389ce 0x1dae23f894a8ecf 0x7223b7c4af0945 0x1ec1d384dd0dc6))) (q (q (w 0x71c27e84d68ee7 0x1dde0c984aa89fb 0x1ece105820f02cd 0x3f2452c41b108d) (w 0x139c3f7494b8282 0xed41d98882934f 0x283e1f487d29373 0x210a285c1c70a15)) (q (w 0x8ac1214a118836 0x20ec22088469427 0x110c223882e942b 0xa643754a15942a) (w 0x9b412f87ca8dd7 0x18444364a178afa 0xb0446c86ea9433 0x20cc2a1883091b3)))) (q (q (q (w 0x287623b88309437 0x1bda50fc3e1105d 0x236441d4a218cb2 0x1f4a511ca1507c2) (w 0x288e5118a2587c2 0xcaa063c2cd018d 0x23643e8432b8906 0x288e50a8a23105a)) (q (w 0x1ff2513ca1901d9 0x28ae3fd8a2987c2 0x20ac516c3e11071 0x28c61128658945f) (w 0x2092511ca231455 0x11dc23c88230a86 0x1b4e10e86d29467 0x1fa441888350532))) (q (q (w 0x1eec13a84b10966 0xfcc2c28581101e 0x28d61f087d307de 0x28de363863f0dd5) (w 0x20ac11289771466 0x28ce4338a350fa2 0x44006800f0cb9 0x28cc515465d8f2e)) (q (w 0x12c42c047979446 0x28ce30585f29447 0x161405982570469 0x39407585cd0c12) (w 0x18dc2f2827f141a 0x1be437b86ff0c86 0x11f4160829911fa 0x1c2411283cf08f6))))) (q (q (q (q (w 0x3ac43e4a358e8a 0x28ee13a85849473 0x1b1c23b8a2310a1 0x236440e86eb0c7e) (w 0x1bdc3b34a3d844a 0x28d4520c659147f 0x8941f38a3d0fc2 0x211c46c87d4946b)) (q (w 0x23643e94847946a 0x28544238a359076 0x15f416086d8908f 0x1b6646c87dd04d2) (w 0x285436c83e910c5 0x28f6136857c8db3 0x211c50a86d91469 0x116e22d82790f2e))) (q (q (w 0x1a1a36cc6090165 0x184a343c47f0a4a 0x49407780b30c16 0x28341768103012a) (w 0xbaa081c23504fe 0x279a305c21d04ca 0x47c21c479787c2 0x1a3449a827c908f)) (q (w 0xedc40a49358cae 0x87436d49e790a6 0x290e0b78232946b 0x874175429d853a) (w 0x291e2428658948b 0x1b943e482750fed 0x1d844414a498db6 0x231c37547998f32)))) (q (q (q (w 0xa76112829c9497 0x214410e84ad10bd 0x293e43a85a0949b 0x294646c8447103d) (w 0x1f422fec1f90bf9 0x20b2528c3c314a2 0x29465288a538786 0x40a52ac8d90fbd)) (q (w 0x190c11282c10532 0x179437b86370df2 0x111c41c41038dfe 0x29564328a5514af) (w 0x124a528ca5108b5 0x24844c64a5982e6 0x13a4265492182e6 0x13bc1da855c94b7))) (q (q (w 0xa0c04a80ee94bb 0x297e308862d0372 0x298611a810504fd 0x298e008800d006d) (w 0x25407781ed1431 0x9fc13e823505d6 0x190c11282c10532 0x179437b86370df2)) (q (w 0x2c411a4a198dfe 0xde2532c225053e 0x108c1a984ef076a 0x18ec2ed830b043e) (w 0x3bc30986150baa 0x8d4034809502ae 0xbac13f827d131a 0x89416082991432)))))) (q (q (q (q (q (w 0x1bfc2f286f70c6e 0x1a637c864314ca 0xd4e14c814b05d9 0x26341a9817500d1) (w 0x1d14384877d07f6 0x1be432182990582 0x16bc48d86ff0bca 0x23cc11a40698582)) (q (w 0x1f4a1bcc0af141a 0x1a60348423888e 0x124a242c4850c01 0x5cc03443d387a6) (w 0x8941e982368c77 0xa5c2d084df0c96 0x272437c8643131a 0x22c40dc43d38c76))) (q (q (w 0xad42d1463b81de 0x14602780510d4a 0x124a2f7c6430bdd 0x1be43b348b1861e) (w 0x246e03481730bde 0xe7426c89970d8d 0x15cc25684b3077a 0x87441a49c98ade)) (q (w 0x19844e48a1985d6 0x18fc47781e303be 0x275c219898d056a 0x8942d0859f052e) (w 0x1c9a4e4c2790a22 0x247c50c850711ea 0x137c11284330532 0x11a623482ec8e4f)))) (q (q (q (w 0x198c39385a3052e 0x111c2d489c90bde 0x5cc13c80511236 0x1a4132806907a6) (w 0x18c424281b880a3 0x1a630986150baa 0xf4e0f981fd0349 0x2152242c3cf10cd)) (q (w 0x2140d645a988f2 0x14424245ef8102 0x1216363895880a3 0x28ec393c2bb0fed) (w 0xfc443183f30f92 0x29240c18a4c9237 0x23bc43c86610486 0x16143fb86eb0c7e))) (q (q (w 0xa641128a3b0b02 0x246c3f083f110c6 0xde614c837887e3 0x89448d83f10f92) (w 0x116c02887e104ca 0x23f441c405194a2 0xb04375863f117a 0x31e16780c687e3)) (q (w 0x264a0e4c1650391 0xfcc3e3445b888e 0x1460288a549237 0x1c0a2e9c47d0ba5) (w 0x235437689598c86 0x3ba4e4c4251327 0x89453282350156 0x18c426381b89433))))) (q (q (q (q (w 0x28640b586150c02 0x190c112898d053a 0xfec150826503f2 0x23f422587d30dda) (w 0x9fc13e85ad0b5e 0x23543738653117a 0x18c611282a1084a 0x18fa490c26d1241)) (q (w 0x22de14e81d3116e 0x5bc07780ab0471 0x58426381b90096 0x1804329827f04fa) (w 0x89437686e70c86 0x9f44ac86568097 0x5be11282a103f2 0x18c2263c9590df1))) (q (q (w 0x2722318c0510582 0x14431887e104ca 0x25430a80ee8c63 0x89414e82350bb6) (w 0x27261f4876c92b3 0x20da260c4c10371 0x28cc0594a49888e 0x22de11288b69467)) (q (w 0x190c31b895904fd 0x5bc2d686f90dee 0x109c45b85f110da 0x89415088d50b1e) (w 0x28120b7c4490896 0x194c53044c7898e 0x27ec37686e70c86 0x131e13284c6916f)))) (q (q (q (w 0x22da231c46311a9 0x131a45bc2250542 0x161452449598786 0x293600786ba940b) (w 0x9f42d680950bf9 0x194c45e823504fe 0x118c37686e70c86 0x894150844b0892)) (q (w 0x118e45b87450efa 0x3bc4a280670371 0x17dc2ed86330c2a 0x7440ab8095084e) (w 0x8d446a827f04fa 0x190c4658637131a 0x118c2d786f90dee 0x1df411282a1116e))) (q (q (w 0x16143ee44638e12 0x2946007867a8bfb 0x95c2feca0f0bf9 0x144160895908c6) (w 0x20ea231c63107f6 0x118c529495987ce 0x237c2d744638c62 0x106c22188d50c63)) (q (w 0x1bc40b785ae94ab 0x1c0c31f8649117a 0x2954390875d0f2a 0x118c02882c1116e) (w 0x1f541608a5482df 0x5be231805102de 0xf7a361c4250d85 0x31c2e886730656))))))) (q (q (q (q (q (q (w 0xbf4075886d0bfe 0x18041ff8401072e 0x22f42d5883707ce 0x1bb437389230c6a) (w 0x1cc43b687a511aa 0xb3c11288431422 0x1442318a05059a 0x95c12d826d04d6)) (q (w 0x28ec3de40c782de 0x95c2c280c6859b 0xb3442140c782de 0x9ac0638a550fd6) (w 0x118c028825b04da 0x5bc12b85fd02de 0x5be1f4883a818f 0x9943f088a51325))) (q (q (w 0x14423180c70fc2 0xa6c0a782ec80a3 0xb361bd83bc818f 0x1b3a167c4f90b1d) (w 0x6bc26b432b89f2 0xde6112837888c7 0x2b6112829f0159 0x285214fc3770be1)) (q (w 0x19ce43385fd8786 0x283413f86370cc1 0x1d62367c2250532 0xfa43c848b79392) (w 0x264e0c8824e9247 0x101a4e4c1730351 0x19cc3b34a058caa 0x2996072840094c3)))) (q (q (q (w 0x299e37c88e51479 0x2982081c2650205 0x2832507ca0f14ce 0x2992530c2c10532) (w 0x23643ee4a65883a 0x206a339c673141e 0x299e41c8a0f87ce 0x2b411a80a901dd)) (q (w 0x198c2fa86430c2a 0xa6453086cf0a46 0x112c3ae87951082 0x16bc2d688e10886) (w 0x9ac2e282c1044a 0x1bfc2f28a60815b 0x2b60288673015a 0x1b3e1608a150b5d))) (q (q (w 0x18ac2e68a470371 0x5ac304c0b30c12 0xa740a68215012a 0x8d44c6827f04fa) (w 0xa6413282ed05d6 0x8943b4872d0582 0x11dc3004a478c6e 0x182e14c860a94d3)) (q (w 0x17945238a6b8582 0x1be437b86ff0c86 0x1442e280ad0d9e 0x1822056c3cf0ce6) (w 0x5ac07280eb042a 0x9f413f8a6105d6 0x17944c68235053a 0x1bdc37f86430c6e))))) (q (q (q (q (w 0xa6413285af0df2 0x1cd442284430582 0xf3c1e180ad0ee2 0x23f441a40ad844a) (w 0x5ac31d46cf8582 0x9fc13e8095020a 0x18dc14e8235131a 0x145433186610c86)) (q (w 0x8742d682eb0a46 0x112c160829904ca 0xfec11286cf0ece 0x5ac0348a188d9f) (w 0x9f414e8215012a 0xbac11a898d04fe 0xb0414c826506a6 0x89441387690e5a))) (q (q (w 0x18dc2f28a6b0c86 0x1b3c37c86f70dfe 0x110c46c406987f6 0x297c43646cf9082) (w 0x148c28a875d0f2a 0x4140b581310886 0x9fc2d785ad11c2 0x22f411a898d053a)) (q (w 0x198432f86430c6e 0x99410e82eb0cc6 0x1a436782c10532 0x2b41f882250b8a) (w 0x1f5a034c67300a2 0x2b613a86f50e26 0x7d40ad81d10c11 0x9644c4898d046a)))) (q (q (q (w 0x9fc07580e504fa 0x89414c82c10c6e 0x1f3c1f387d282b7 0x56c3e580ad03a3) (w 0x29843d883c30faa 0x1bdc37f86430bca 0x1c2411285af0df2 0x1a433982c10e8a)) (q (w 0x2b60348423079e 0x36406d811d02a1 0x56e1338378823b 0x2b414eca250fa1) (w 0xfdc40b406980d2 0xde61f38816815b 0x26e21f8c3e70eb1 0x106c46a4423810e))) (q (q (w 0x20441f3882e8c13 0x1b3e22388348ce7 0xb0452a81030b5d 0x40e03485fd079e) (w 0x161a46cc425103d 0x242446a49b98966 0x18cc30a804a9433 0x9f40fc806b0bea)) (q (w 0x1e4411286e70ca6 0x23842d681310eb2 0x22f413f85af11fa 0x109446a86e70ca6) (w 0x40c1608a55098e 0x12e03482a1044a 0x1f52081c8cb0c99 0x1a41608a550786)))))) (q (q (q (q (q (w 0x12e025829d0096 0x1baa034c1610981 0x2354098c6ed0c86 0x5be0b7886282c3) (w 0x17b42f941f98096 0x159401f84ef09e2 0x53441d847307ce 0x19840d686db05e6)) (q (w 0x191447789cb11a6 0x1eb439c81730dd6 0x217c10e82650532 0x21940fc87e10b8a) (w 0x294a028c04b00a2 0x1bc446a88a5084a 0x7e63f087030c92 0x2072239c9a908e9))) (q (q (w 0x9940fc44c192b2 0x12e02587e100a2 0x146241817d0931 0x7e6138814f05e1) (w 0x163a263c41512cd 0x161a151c2a309ea 0xa6452245f5895a 0xc442778a588e73)) (q (w 0x21fe43f85ce9353 0x1b1a523c47f0cb1 0x5cc2f74a5388f2 0x21c04285628bdf) (w 0x297e4e5855c94ab 0x25b2530c6a70bf1 0x2582488c9411222 0x2586325894182e6)))) (q (q (q (w 0x29ae32286a71281 0xbaa536c1eb0569 0x185c3784a6f842e 0x1b9c31a83fe8c2f) (w 0x29ce27687da94e3 0xf6a52fca5f0ddd 0x1292014c0250052 0x4401a4a758a62)) (q (w 0x11fc4404a77801e 0x2a411482349103 0x9140fd824694f3 0xe64099886c94f7) (w 0x2404355855e94fb 0x146c27681fb03e2 0x29fc2f88a7c94ff 0x16b40ec830d0226))) (q (q (w 0x122c485858d0b1e 0x192c46588bd1152 0x13b436086bf0d7a 0x766018851b08ee) (w 0x13b40ec833d0ab9 0x76619187910a36 0x192c4e583390915 0x7642d586f90df6)) (q (w 0x76628d847709da 0xc3637b88cb10e1 0x111c194433989da 0x163219ec39905ee) (w 0x122c35386ef08ca 0x15742ee8675067a 0x4cc23b84ed14aa 0x76401885ad14fe))))) (q (q (q (q (w 0x146c19c85ab0732 0x19b41e88312867b 0xf7419443d186e6 0x163417b83d10ce2) (w 0x1afc32588cb0916 0x7641cc833d0d82 0xce42d5847709da 0x11942ae41d98a36)) (q (w 0x125c2f389830d82 0x146c19c85ab03b2 0x19620ecc4ed08ee 0xb3a19cc47d044e) (w 0x5b443d42ad855a 0xcf6530848a859f 0xa321e8c36d0625 0x15dc11943dd85b2))) (q (q (w 0x190c336c48d0bcf 0xb142fd487b8c96 0x2502485c24514f6 0x1afa530c47914c2) (w 0x29f64b78a7b91da 0xaa4132817310f5 0x2a0614d86d294ff 0x2a0e11182a9123d)) (q (w 0x2a1614781df0529 0x20b2445c88b0c99 0x19643264a8787c2 0x17c1c3859e9513) (w 0xe1e15882b313b2 0x21be192832710dd 0xe7e181839f0669 0x16ea09dc13b02a1)))) (q (q (q (w 0x1b1c3734a8b8272 0x2a3e2768018951b 0x2a46188830b10f9 0x542549c4b10665) (w 0x36606e80d9026e 0x87443d866305d5 0x874372413782e6 0x2a56376858e8dcb)) (q (w 0x69238dc71b0469 0x8740d24a978306 0x11ec23e85cc9533 0x4ec54581509537) (w 0x5cc351857c8277 0x2a2e1ea82368d47 0x1aea54ec2c70485 0x71426b46bb8e6e))) (q (q (w 0x85c4fc855e953f 0x2a8645e892493f3 0x42e178810b05d5 0xd4a486c5211219) (w 0x37c1474353857e 0x110c2d784010572 0xb4405f82449547 0xfc057831285a3)) (q (w 0x17ea2f4c66b0bd2 0x5dc2554aa58a52 0x2aa61f0871e954f 0x15c01483c30875) (w 0xfac38f402980aa 0x2aae105829480af 0x8d432186ed126d 0x2abe1478676955b))))))))) (q (q (q (q (q (q (q (q (w 0x24ee12c82bb1275 0x96416280c50489 0x50c2dd40c58446 0xb1606b80cf0e96) (w 0x19323a5c2a905d5 0x6843a547138e26 0x193c2f282330486 0x96437c86ff0c86)) (q (w 0x68615482c70446 0x2ac60e282db0529 0x1982559c21105cd 0xa5c5574ab58bbe) (w 0x2400382ed1276 0x2abe38782590016 0xa42df813b0589 0x1540128023000e))) (q (q (w 0x1b2c35d80570e0e 0x1c00580091552 0x4e409a8aae8053 0xbaa09ac14902a2) (w 0x4ee152823303aa 0x35a0a8c2a51485 0x8c12280bb026a 0x88c12c8055004a)) (q (w 0x15e38780570e0e 0x4d610e83b70ac5 0x75632786f91251 0x1c7c01489290e75) (w 0x75438742c58e1e 0x75638f80290e76 0xb1437f85e500ad 0xa439d82c703aa)))) (q (q (q (w 0x171447a40298e1e 0x75620f859080af 0x8ca162c1ef05d5 0xb120aec15d02aa) (w 0xd1c34742c583f6 0x1c3e46586608d77 0xaa44f1473b8b1e 0x8340cd48f5843a)) (q (w 0x4a409585ae9487 0x2aa622685ae8257 0x154012802301b1 0x961d883488047) (w 0x247a02ac1d90031 0x6921a4c299044a 0xb4a0b8c21902e2 0x5d411d42198cb6))) (q (q (w 0x4f406642d3854a 0x25bc4cf82ea8cb7 0x150c2dc4aaf843a 0x2a7e2a38a9e956f) (w 0xfac38382750045 0x286445740238052 0x1c7c01187328053 0x2c00480070e6e)) (q (w 0x5b41138236800f 0x1b244be86768013 0xdc01a8223044a 0xf4c24c400b800e) (w 0xc2c16740238302 0xaa42cb42cf8622 0x115416585b08b2f 0xcc19f86ba88ab))))) (q (q (q (q (w 0x1c18383b10072 0x88c449857c8d77 0x46c07e425f84be 0x1c7e003872a8e0f) (w 0x2a0a395c44d0b55 0x1c443473384b6 0x21d60038874910f 0x17a442c0071109)) (q (w 0x1c320405f800e 0x141e00385068c83 0x2762449c0071261 0x1c38b48af800e) (w 0xe600380388e2f 0x1d201bc007006d 0x1c01a4075800e 0x1c60038070806b))) (q (q (w 0x142a039c00700e5 0x1c27e450b800e 0x24c60038a6289fb 0x29da4bec007149d) (w 0x1c1c349d9800e 0xe1e10d8882800f 0xe7e1a7839f0695 0x286611182590485)) (q (w 0x3c008800d0d15 0x65401c468b8ef6 0x293e25284a3065a 0x86010801f0925) (w 0x238409581f310d9 0x44364412b8b5a 0x7ce3c1800f001a 0x192c32185e7091d)))) (q (q (q (w 0x167c15985068927 0x41c51345e78b46 0x41e20383ff025e 0x1b261c4811f00bd) (w 0x942470c1c709b5 0x1322513c2531486 0x24cc3754a4389c2 0x22f446d493382e6)) (q (w 0x298e05180ce91b7 0x247a53bca211551 0x139c4e14a8384b6 0x270e047808d09be) (w 0x122a2f0c8e90bc1 0xedc187855d14f6 0x2ae622387929553 0x8d2435c4ed10d5))) (q (q (w 0x13dc2c64abb8552 0x2afe273848c957b 0x156c2d2829705d5 0x8741794ac189be) (w 0x26764ce82ea9587 0xe461c8839b0ab9 0x1bb21cdc29b0b1d 0x2b1e4388ac594fe)) (q (w 0x2b2617381650529 0x13d627a821b0abd 0x161a1c3c217070d 0x27405c4acb84ea) (w 0x22402780dd01b6 0x10ac2c8404f8116 0x3764948792813b 0x167a215c92b0f05)))))) (q (q (q (q (q (w 0x238c215492b89f6 0x238e22189248857 0x1aba48bc41b122e 0x1e6c37c84770306) (w 0x2b3628885310b5a 0x88c15489b510e1 0x137c4dac26102e6 0x2b3e3d587830efe)) (q (w 0x1454503ca0712dd 0x1dfc4da878295a3 0x17843cd49b58f56 0x2fc2ff45e1895a) (w 0xc8406d85d50ef6 0x126c116822f0176 0x193c4c18a9d0492 0x22c044807f0e02))) (q (q (w 0x37203fc2c70e7a 0x14b4297807f0df2 0x1e2c23b81830bc2 0x12b42bf84b30f36) (w 0x2b342b885730b8e 0x13b427387a30f3e 0x2343d58acf136a 0x98416385a7011e)) (q (w 0x1e0a03fc7830efe 0xa94211408d81ba 0xbac4b4814b0177 0x148c560810b05e2) (w 0x1c044ca87a3043a 0x144402982c70e7a 0x1bfc2f286fb1396 0x1be4472857d0f4e)))) (q (q (q (w 0x1e0c3bf8261011a 0x17141ec40dd80fe 0x1e6a124c51b0f46 0x15f43d3824901ba) (w 0x98404686f911ca 0x23603f87830efe 0xa5c2d284df140d 0x1e0c13082c705d6)) (q (w 0x874046807f00a6 0x2ae42d840538efe 0xb1c029865f117a 0x15c3d1808d0f06) (w 0x23a424c405380fe 0xb1c03fc4770306 0x92627885ce81bb 0x1e6c029842b0f4d))) (q (q (w 0x1dfc130808d01ba 0x169c02540538f06 0x137c4b787a2811b 0xc862d185a50b8a) (w 0x15c1328a450f45 0x272c3528321052e 0x1e9c37f85e50df6 0x16b437c88e5147a)) (q (w 0xf6620d89388643 0x13b43d184ad13a1 0x1e9c19087ab10e2 0x1bdc47288cb147a) (w 0xc863bf85ad0df2 0xc1c3bf8173091d 0x11dc0478089068e 0x125c18f878b0f36))))) (q (q (q (q (w 0x1be4325898307ce 0x11dc3c984470b62 0x332047c3210f36 0x594127825504ea) (w 0xf144ba807d052a 0x14c03683c3078e 0xc8622185aa80fb 0x25e2215c02702cd)) (q (w 0xb043c382b900fa 0x16ba03ec625011e 0x112e225808f8596 0x1bd43cd8315139d) (w 0x1e2c3bd878f04ea 0x1e4c1f383eb07c2 0x15c630c818e862b 0x14c03e83150c49))) (q (q (w 0xf6c1e2831880a7 0x16b40fd89e480fb 0x1eaa0fdc5fb0a5e 0x55424643158b3e) (w 0x11742db415588fa 0xc3c212886a8633 0x17861118246861f 0xbb417981f1043d)) (q (w 0x1c06276873283e3 0x1ebc27689c30f45 0xaec4a8473380a6 0x35c1e380ce8e7b) (w 0x1e1e0e384d6819f 0x22c044806d019d 0x1eac43987a2819f 0x1eaa3c5c5bf0b86)))) (q (q (q (w 0x1ebc2df85c3135e 0xc523c9c62500a6 0x1a9426f87930e66 0x1cce4e58968862b) (w 0x2aba3c9c5850c49 0x95c43d86630d82 0xc543bf81730f26 0x1ebc35285a3052e)) (q (w 0xc623c9c7a300a6 0x25c42c083c30ace 0x1a942cf806d00de 0x189402987af0f26) (w 0x28ec53180d680df 0x22c044806d00de 0x1b631289c70ef6 0x165c0b9887b0dd9))) (q (q (w 0x109412b877f0552 0x271c3bd878f009e 0x13e03687ab062a 0x88c05382a90e35) (w 0x16143c180cf04ae 0x271c3bd804f1476 0x1b43d583150c4a 0x1b653f877e809f)) (q (w 0x14c3d7878b009d 0x1b4376406f8c4a 0x13c2df87ab00de 0x14c3d78625062a) (w 0x14e0bc88c0809f 0x2452036c2c71431 0xa6c372406f8892 0x22e00980b68113))))))) (q (q (q (q (q (q (w 0x6b205bc2d9049d 0x268a067c03d04e2 0xc66154831584b2 0x87447786610db5) (w 0x189600789308893 0x1c5a352c04f11ed 0x13c0068011001e 0x4f406980cc8ef7)) (q (w 0x196a069c28f04aa 0x189c3bd465b8142 0x1dfe13287228c4f 0x3c00680110d11) (w 0x81c0e44689809e 0x1a60e980688393 0x12aa0e9c2f907a1 0x11fc4ab43d18a86))) (q (q (w 0x1dce1d787728f07 0xd220a8c26502a1 0x11e4521434984ca 0x1e3e39287988f17) (w 0x21ba351c26d0d45 0x7c16747938062 0x4de1328136803f 0x20d2167c4b90eb5)) (q (w 0x139c27688330a66 0x189602786248eb7 0x99448f4799841e 0x20d43e982a909da) (w 0x137c26a874e8f37 0x4400686c48f3f 0x223a3d1c04f001e 0x8442a847a79116)))) (q (q (q (w 0xb7c2a585b88f57 0x1bac47987388f5f 0xa540b2819a8e73 0xe741bd83be90df) (w 0x222e1f987c286f7 0x223e15481730629 0x2306027800d13b1 0x10f2474c4ed1009)) (q (w 0x50c171443d80b2 0x96413287ca91ef 0x247e38187ca922b 0x1f8a498c1730f99) (w 0x20143e688010e02 0x2546546858c8e03 0xcca4abc3230f05 0x2a4c252497186c6))) (q (q (w 0x25e629280dc92eb 0x16ca4cac8df0ecd 0x108a4d1c6590dee 0x77411049af8296) (w 0xb361ce82cc83bb 0x27e21cec53f0b6d 0x26d62e785fb0446 0xaae155821b05d5)) (q (w 0x16f24e1c21b1369 0x5406649c78a9e 0xe941808364939f 0x1ac437d845a8603) (w 0x34008867688b7 0x16c233bc04f001e 0x26144f249d1858e 0xba411949d98b62))))) (q (q (q (q (w 0x18a43248243034a 0x123c35086a910f2 0x96c0c1847702e6 0xba60a389fe834b) (w 0x27e6027801114a1 0x17c320835f0825 0x13c15982b1050e 0x13c43a84d693ff)) (q (w 0x290e2588344940f 0x952528c2c710bd 0x16ea531c5b90f32 0x445264aaf887e) (w 0x11e455f4a4d809e 0x3c01c84a89573 0x13c312800d0022 0xa3409f8706957f))) (q (q (w 0x13c44347078526 0x21d60278874910f 0x17a442c04f1109 0x13c0cf405f809e) (w 0x1060278040833f 0x1902451c04f1145 0x13c2834641809e 0x224e02788928a0f)) (q (w 0x42457c04f115d 0x13c0064011809e 0x3e027800e801b 0x13f2285c04f0a15) (w 0x13c4be44fd809e 0x1e027800692fb 0x1b222f3c04f0bcd 0x6ec146404f809e)))) (q (q (q (w 0x3f402f813f0562 0x16f41d584aa8d93 0x139c35a4acd8a9a 0x16aa35ac479128a) (w 0x41a567c5a70bfa 0x230c3518229097a 0x14a429587d3142a 0x1d642d386c7159e)) (q (w 0x1b5c32a82790f22 0x20bc37486d5117a 0x71c41984790786 0x41e1e383c50d9a) (w 0x16e42e089411069 0x88c3f44acf8a22 0x71c4198acf05b2 0x1f4c1e383c50d9a))) (q (q (w 0x41c41d86d711da 0x11e437486d50d8e 0xf1436681c71066 0x17042f34acf878e) (w 0x20d4567889e95a7 0x1b5c35b88af15a6 0x20cc0dd81af0dd2 0xf1c1e286cd038e)) (q (w 0x20e2083c1071076 0x71c419810707b2 0xf1436683c3105e 0x1ba436b88cb078e) (w 0x135c26f89f0820f 0xf6641783d91066 0x3c2c782dd13e9 0xf6429f85410eb6)))))) (q (q (q (q (q (w 0xf64439883487b3 0xf1c1e286cd0786 0x41c37486d71196 0x11144e1856487b3) (w 0x1014203841908ca 0x16d408088a106a2 0x168c06f80fd13b6 0x1c7438382930b4a)) (q (w 0xf0c41787910eb2 0xb643f4883504d2 0x1b3416e800f071a 0x101616d83c7078a) (w 0x91408481271369 0x86c1b58223046a 0xac417682eb00be 0xe3420282970566))) (q (q (w 0xb7416d87e9001e 0x1d6438e82b905b2 0xf1c1e286cd0f22 0x1b5c32a88ef04d2) (w 0x1b5443c86dd1396 0x20e437486e10bca 0x49e41a810707b2 0x454202c0a707b5)) (q (w 0x108c18b814d083a 0xedc10d8217101e 0x48c288855d0abe 0x252c07e88af0b7a) (w 0xacc15880df00be 0x49c1468295052e 0x20bc3ac871d078e 0x1b744e588e50786)))) (q (q (q (w 0x41c1ec88390dd2 0x97c3f44115906a 0xa5c09e816904aa 0x5e4146829502ce) (w 0xe1400789e50b6a 0x14442a585491436 0x138441984d711c2 0xf0c41a811509be)) (q (w 0x1ac41e383c50d9a 0x20e408386e90dba 0xac4457411587b2 0x17045698893024f) (w 0xf6441c811502d3 0x4f44ee8830822b 0xacc41980fd0a4a 0x144414682950a16))) (q (q (w 0x230c2d587e90572 0xf143668a15124a 0x20ec1e1882f078e 0x4cc22781fa84bf) (w 0x14c42d685ab1062 0x108426b85cf0a22 0x20cc26f84f909ee 0x1c744a2858f0b22)) (q (w 0x16ba099c7910eb2 0x7ee14682b90bfa 0x97c41c8133052e 0x1b7435886d71196) (w 0x41c37486d5117a 0x45441d83c3105e 0x7ee0fd883a8267 0x221c0f5837f0a1d))))) (q (q (q (q (w 0x227212fc8a109ae 0x157c0f6886d0c5a 0x14542658451089e 0xe1623c84e112da) (w 0x27741ecc2c70fd1 0x1e403b813d0aaa 0xae414a811901fa 0x20cc12f85110b5a)) (q (w 0x4cc41a81fb070a 0x1d6408381151076 0x54c1e1882f0f22 0x9e41e383c50d9a) (w 0x1b744e586d70d6e 0x41e37486d5117a 0x17a08ac3571105 0x1f4a099c2b30562))) (q (q (w 0x41c3fe82991242 0x70e0e1800e820f 0x23420fdc4ed13e1 0x7e212fc6eb08ee) (w 0x26443b541f9843a 0x27841cd43858a4a 0x12cc4e04421929a 0x18b615889fc889f)) (q (w 0x8ca36ac2750081 0x722374c2eb11e6 0xa7a0e4c4dd0dc6 0x24dc0eb812b021a) (w 0x1be43a582ed10e2 0x4ae15486630dda 0x26842dc853f1181 0xa7e2958aa483af)))) (q (q (q (w 0x16f234bc69708e9 0x153c46046e385b2 0xb7c12747078a9a 0x232c4f8474b832e) (w 0x3400786cc8eb7 0x8744f1476b8022 0x15b40f282209187 0x4434f41e58aea)) (q (w 0x8142b9456d801a 0x1a7e3cc84a68aeb 0x16f2468c2a905d9 0xb8400849218756) (w 0xa9c179494b85be 0x185e30b827e92db 0xa5417481df0395 0x138453e49918282))) (q (q (w 0x166c09049b59282 0x8340bb49c3816a 0x27d61398a4493c7 0xbc24fec0e51471) (w 0x150c2de49af935e 0x15b6007856c9437 0x6a60b982650351 0x28e60a1813d0529)) (q (w 0x219a552c2b300bd 0xfcc3dd4acf8786 0xfac3dc4ad5903e 0x20d256acad507c2) (w 0x2b664138ad787c2 0x214a543ca871075 0x2b6e42f884b070a 0x20c2367c6cf10bd)))))))) (q (q (q (q (q (q (q (w 0x295c4324add888e 0x69611181a494af 0x2b7e42787df0fea 0x20da48ec2251239) (w 0xfd61fa881907ce 0x206617082df001d 0x2b860a3813f0825 0x16b4367851b15b9)) (q (w 0x138442e4ae38b5e 0x3a572c74f10ae 0x59a573c2db05ba 0x1bac3ef4ae98382) (w 0x1d3c2c74aeb9012 0xf241e5807295db 0x217c23c830e95df 0x20b442c881d10ca))) (q (q (w 0x2bc602587fa861f 0x2bce1e483cb00e9 0x9a613482590fe5 0x6257ac6f70b5d) (w 0xfdc3e04af7801a 0x1ec1714af9902a 0x25fe112897e95f7 0x2bf640184e31009)) (q (w 0x2bfe403822504fd 0x2c06400851b1009 0x1cda581c5530ef5 0xf2c0384737801a) (w 0x440078736960b 0x9de06b82768e6f 0x213c42e86d30fbd 0x15d2583c8090fea)))) (q (q (q (w 0x8442db45758422 0x235457e858c9613 0x2c2e025880a95fb 0x1fe4586c3e70ff9) (w 0x212c2928852961f 0x146c28a88489623 0x24e44ea4b119622 0x10bc18e49398b22)) (q (w 0x37606e81f293ab 0x135a589c1bd09b5 0xb1c3f141c38386 0x2c5e46a8804962b) (w 0x15b258cc0770aa9 0x1e8c344800f00aa 0x1ddc38b4055801a 0xaec3f347178ef6))) (q (q (w 0x2c763d98aee9637 0x6e20c8c19104a9 0x6e6141827f03ee 0x1f420fbcac30fad) (w 0x104a13fc7b9146a 0x29244314283827a 0xa0e0a28282946b 0x292640484250ff5)) (q (w 0xd2393c7271015 0x2344014b1f8142 0x2c8e04688049643 0x274a592c0cb1181) (w 0x265446a49d38306 0x2c9e212884e932b 0x20e2594c42510b9 0x2c9c41148d991b2))))) (q (q (q (q (w 0x203c1f7881e9657 0x13b41a447978f2e 0xaec3f64b2d8fa2 0x2cc61f687b4965f) (w 0x1f5a599c7f90ffa 0x1bac3eb4b358efe 0x2ce637587da966f 0x20e459dc3eb0f8d)) (q (w 0x1fc430587ca967b 0x1d40388054967f 0xa0c066405580e6 0x1f3428a89b48507) (w 0x2c860258b211646 0x3a5a0c3e11061 0x25e43f34ae995d2 0x2d0e41187d1104a))) (q (q (w 0x1f4c41989790fd1 0x254c1674b459062 0x254e2128824859f 0xa525a3c51312dd) (w 0x2b0c3ec4b49838e 0x2ca44134b4b90a6 0x2d3616387ec9653 0x2c0a5a7ca510fe1)) (q (w 0x2c0e039807500e2 0x1f7a5a8c22314c1 0xebc2554b5382e6 0x3dc14a4b558756) (w 0x2d6616387ee96af 0xb3e42a82cf10c1 0x136a5adcb110b55 0x14cc2dc42898512)))) (q (q (q (w 0x26825afc5c316bb 0xf844134b618b86 0xe841d7857296c7 0x2d9e0bb8b5496cb) (w 0x215a5b4c1730fa1 0xf943db4b6b88f2 0xf96419882507c6 0x1f9a445c88b104d)) (q (w 0x246c4154b6d884a 0xa0e13a82829237 0x1f925b7c1bb0529 0x1fe43e7881313a6) (w 0x2c2e5908b0a96e3 0x2c863e889b51049 0x177e4f285df0d59 0x2dce3e881830fcd))) (q (q (w 0x1c9a5bac40d1509 0xaa41674b778582 0x2de60d08928859f 0x10f25bdc1e7056d) (w 0x14d426a443d80ba 0x345264b7d86c2 0xb5c16a800e949b 0x2e06158864096ff)) (q (w 0x2d321cec4570739 0x16bc2d58b4f0a36 0xa84112827c969b 0x1b044c187829707) (w 0x125a1c8c3910732 0x32401a47838902 0x230e14d88c2970b 0x15725c3c6b90df5)))))) (q (q (q (q (q (w 0x2ae24f3c85313ce 0x19bc1894b8982e6 0x2c4153823a9717 0xc4427b848a8163) (w 0x2af62138abc8623 0x126a04ec2af0139 0x17a157c031005e 0x14bc4f24b8d837e)) (q (w 0x3d45c64b8f8302 0xee25c6c28f051a 0x18b4552467d8cfa 0xeec1c5462d971a) (w 0xe3e1c784968777 0x6b24fcc00d13f1 0x21a41564aa5807e 0x52c23a48698656))) (q (q (w 0x2e4643683b9171b 0x14b62968327092d 0x1b2a33fc67f1721 0xd7c4704b91884a) (w 0x3c29b81c29727 0xab42e741c396fa 0x1964326824296fb 0x3ee07d84128487)) (q (w 0xa3a5cac2250d8d 0x22fc18a4b978412 0x80c2b948bf891e 0x20d40ec88389733) (w 0x209c0ec882a9737 0x2e7e0e38166973b 0x168a4e8c44713a1 0x21d42198ba1910e)))) (q (q (q (w 0x27940f7855e9747 0x7be35889cb0a3e 0x20624f2c00d0d95 0x16da5d2c5b9073a) (w 0x142c0394ba78a66 0x1d5c4a94ba985b6 0x16e23abc9391492 0x159c4ad4bab85be)) (q (w 0x26f44064bad8b6e 0x215a4dec823103e 0x75c531495392a6 0x137c23141d785b2) (w 0x232c31b839b04fa 0x274c3f944638536 0x2ec62a085b8975f 0x2a0e11582a11505))) (q (q (w 0x251a5d3c5c1174d 0x224619189d31122 0x2c5a5d7cbaf1099 0xe2407d49199232) (w 0x4fc2de4b1780b6 0x340078a8e9767 0x1c2e1b0870a951f 0x1f8a3afc47f0ebd)) (q (w 0x154254bc7cd152e 0x18ea5dac07900ee 0xbac17681ed024a 0x1f3410e8a96824b) (w 0x16f231dc801100a 0x1e457d4a9785be 0x20c4289883495f7 0x2ee60a787c0976f))))) (q (q (q (q (w 0x2eee3f889d30fb5 0x1f5c3ec847f1729 0x20144b787cc972b 0xe6c15d8616977b) (w 0x254230bc22b0536 0x140c5894bbf884a 0x1f42205c6410816 0x224640687e71122)) (q (w 0x2b3c589c4b30f2d 0x14944164bc18786 0xf9c4194525904a 0x2f161f687b09787) (w 0x1ec25e3c3f70f75 0x152433b4bc987d6 0x25bc355898a9797 0x2bde0078af68d57))) (q (q (w 0x2f36588851310b1 0x16ec2db8afb0f55 0x2f461c4850e979f 0x219258cc0791631) (w 0x1fea5e9c85d0a36 0x582596c827165a 0x58640287db1652 0x1e6e1f082250f35)) (q (w 0x29243e68a7f1191 0x2cb40b084ed0f36 0x89451b479b945e 0x28de23b88050fb6) (w 0x1f9a3cdcbc10f35 0x2a0e3fd87d11506 0x1e6a1bcc3791069 0xb845e5479b8786)))) (q (q (q (w 0x2ca62dd85b70f5e 0x208a368c6d11431 0x2cd44004bcb9682 0x1e6c4278bc11096) (w 0x2b462708ad08f37 0x25ba5e0c3e11065 0x2b8407d4bd589c2 0x2f5e0258a2881f7)) (q (w 0x116c4de4af195e2 0x276c07d445b903e 0x3ee2df85bb0b3e 0x1a3c33d82571155) (w 0x343658a27044a 0x252c40c88c10cee 0x161233bc99705c2 0x4e41e580b904ee))) (q (q (w 0xa5c33b82e311ee 0x10c5d6895d0866 0x12cc5d38567112a 0x25dc2df85bb0422) (w 0x9de3cd8acf15e2 0x34345815b0d95 0x2ca42a4894b1032 0x16ec17082110572)) (q (w 0x1f4c4da883282b7 0x1f344da88028acf 0xf244ea83468cef 0x1eac1d483a301f6) (w 0x28ec0cf804102b6 0x9dc25b85bb05c2 0x1e6c56789770b7e 0x292c5dd40fb95e2))))))) (q (q (q (q (q (q (w 0x56e3ed88051096 0x87433dc1730dd1 0x2cda14ec29d1033 0x266c14e48ab91e6) (w 0x10cc4be829702b6 0x3ec2dd8bcf0572 0x16fc2c2825704ee 0xa76567879b15e2)) (q (w 0x25dc2cf84d10825 0xb8c09f829d0b7e 0x2f3c2dd89770422 0x2bc413b85bf01f6) (w 0x3ee1e1879b159e 0x1fec40f84771121 0x214456e899484ef 0x265214ec801109e))) (q (q (w 0x20ac416881f088e 0x1e6e1f087e889a3 0x1fea448ca8d126d 0x161a268cbd709a2) (w 0x79c02f49bd81f6 0x24dc23b8a8c95bb 0x202c4168225084a 0x11dc51088fc9653)) (q (w 0x1fec40f82250582 0x28c437b4b299652 0x2cac14e4a318ece 0x2ca421284d0853b) (w 0x295c23b8a3089a3 0x1346268880910ca 0xa72518c6010255 0x3ec4e0429d89a2)))) (q (q (q (w 0x894448429d853a 0x11dc21283f30f6a 0x266c2768bbe89a3 0x11dc2688275146e) (w 0x1c8c3eb44d1965a 0x134412b88011096 0x1f7a268c29d137a 0x8d447786611586)) (q (w 0x89412b814f015e 0x9d4583414f8532 0x202414c814f0f8e 0x134441589bd10ba) (w 0x98c060414f853a 0x2e7441640c18456 0x31c47380c0853b 0x98c40f87e70f72))) (q (q (w 0x30658d87e70f72 0x1e9a063cafb0b79 0x1602057c0af04ba 0x53c07d82638b7e) (w 0x13462e28580829f 0x1432391c4e11551 0xc7c01247a786fe 0x2bc2012c3070076)) (q (w 0x2540dc414f829e 0x1f1e10f82ee8f73 0x239e164852f0b61 0x12624dec51d10d9) (w 0xbca0c2c51f030a 0xbc251bc083010a 0x2a3446a446b88d6 0x173252bc225084a))))) (q (q (q (q (w 0x17c42e7886d030a 0x13e0f5804e951b 0x2f32554c27916ed 0x152c5d44ac3892a) (w 0x2a3e0088a8e95e3 0x26420c2c4830309 0x114c46d499180ee 0x3fe36480fe88a7)) (q (w 0x277a364c2590da1 0x99440c46d18042 0x236e2ab8ac29033 0x2ba4c8c1471321) (w 0x4c07f40af8446 0x277e2d38ae281ff 0x22a240cc2991031 0x219a561c4f102ea))) (q (q (w 0xafc4bf414f829e 0x190c3758b9495c7 0x162c3ab86ed0dce 0x2e944a589e4960f) (w 0x2a0a4a5c5330f5e 0x9da4f2c56f09be 0xb8c10289e50966 0x170c29985b91296)) (q (w 0x2c1c22b845914ae 0x10fc520882c840b 0x28ac1028a57044a 0x8165158a57165a) (w 0x28ac025844f0f2d 0x9fc47986ea84ef 0x1f4213fc2990fa2 0x89451d8b1b1032)))) (q (q (q (w 0x23ce00786ca9033 0x20ac13f85bf1031 0x182c3e8427f840a 0xb043b386ff0bca) (w 0x10fc413827f105a 0x44007868e84ff 0x1b4c3e9468f801a 0x28ec3f448198532)) (q (w 0x20d441c85bf1032 0x9fc1028ad507c2 0x53e025814f04ee 0x81637588c713a5) (w 0x2ec20a7c14f1455 0x4447942778b86 0xf843b5427f801a 0x53e0a78bca9033))) (q (q (w 0x219c0a784771795 0x231e5898586829f 0x20aa479c2df04ed 0x139c4a8494b87c2) (w 0x4400586951722 0x2b9c16e8997001a 0x170c5b085bb11e2 0x20b44d689288017)) (q (w 0x274e40f882b0fce 0x254240cc81904fd 0x1fdc3b184250446 0x25124f2c82d10ca) (w 0x2094154895511be 0x18c443845258a4a 0xb7400587a28c63 0x2e2e18b610b76)))))) (q (q (q (q (q (w 0x1dac1f1844f0d1d 0xe74005845904fe 0x2e0a78b610b86 0x1f9c1118a211251) (w 0x142c365439d903e 0x255415c85110796 0xb5c5ab43e391fa 0xf2c5c881c3038e)) (q (w 0x232c438893709be 0xe741e483e30dee 0x207c41184770a4a 0x70e0058a87029e) (w 0x88c16382591461 0xf8e13a88c6873b 0x16ac15c85110a15 0xf840e145258b5e))) (q (q (w 0xe741f187e88d97 0x20c423b83f30f76 0x1b2c38e87910eb2 0x28bc0058a870386) (w 0x70e43782548017 0x10cc09985070b41 0xe762e285e70862 0x2f42005c14f0016)) (q (w 0x29fc3e843e3887a 0x10ce27688730dda 0x714578836309b9 0x10cc41343638a96) (w 0x192c4cc8a24887b 0xf2458246cb89da 0x1b2c376887090df 0x10f45a08ad709da)))) (q (q (q (w 0x2d2443746cb8016 0x3e4558486f81ee 0x1b2c51740f986c6 0x20942898b2086c7) (w 0x167c5c085a08d97 0x208c3658826918f 0x237e10b855e8d97 0x159a365c3e10d95)) (q (w 0x1b2c41a8833176e 0x16fc4638ba30016 0x2662365c363029e 0xa9c3744a3194fa) (w 0x173402682cb0452 0xc4c335866f0bf6 0x241c296805105ee 0x244c4c1848f0046))) (q (q (w 0x87413284770c96 0x146c51884f109de 0x108c0a6896c8047 0x1be42b1845511ce) (w 0x13c401186630d82 0x2da4132821d1462 0x146c22d83370fa2 0x1d544168827088e)) (q (w 0x207c41187190f1a 0xf8422ac00b0d96 0xfc114898e88b7 0x17c42e785eb0b9a) (w 0x22e40d6830b0162 0x5cc10e89a900a2 0x260c56187d304ca 0x1c7432589130c86))))) (q (q (q (q (w 0x20ec28d87590f22 0x1b3201fc8351062 0x2c63168b930796 0x2c415c846b0b61) (w 0x28c42b184df0792 0x159c3e98265043a 0xfc33186c10df2 0x146c22a8363029e)) (q (w 0x20d441886cb1076 0x11541f7800b08b6 0xed421386f28017 0xb742dd403f89e6) (w 0xc943c140b188b2 0xb0c10b82f0829f 0xd8e54281ca8617 0x1f4214ec29d1045))) (q (q (w 0x209c416882515a2 0x115611785d4876b 0x276222dcbb91695 0xdc129446b8572) (w 0x2e8c46344f3806a 0x1b2e0f582b68bd7 0x9a0f4c1e9004d 0x13843f841e783ce)) (q (w 0x96449f46cd8fde 0x16941c581328eab 0x1fc44da87ca8f07 0x2f543eb482d8fde) (w 0x2c8441348c79096 0x231e4638848927f 0x215c42e89b50fbd 0x1fe409a87cc92db)))) (q (q (q (w 0xd2c1c083be826b 0x24dc3fa434d869a 0x290621289368703 0x254a53ec6af0dd9) (w 0x2a0e2c8858f09ce 0xa4a0d0c1a10fa1 0x9744c74ab1972e 0x1d943ce888284bb)) (q (w 0x164287498f8e52 0x9645564af180b6 0x7643e14b078446 0x2e6c4184b1b8f7e) (w 0x2ca631f83149643 0x1ca057c0af0f91 0x2cae1e581c10792 0x2be41d80af0fed))) (q (q (w 0x16ba596cb2b0529 0x146c4a149ef93de 0x88c5104b418306 0x1f7c5e9807e9443) (w 0x1fe42788650fea 0x129a5a5c47f0995 0x19025bbc4a5075a 0x1e642514b7596ea)) (q (w 0x140c2d24b81894e 0x169414484129723 0xa26316850106be 0x12ac38b816516ad) (w 0x10440f487828c5b 0x18b42a98b2d163a 0xf24199831b1606 0x2c14483cb0782)))))))))) (q (q (q (q (q (w 0x5945ab8abe83d3 0x9a0c9c4a50326 0x2cac58e828d0562 0xf2458181930aa6) (w 0xf2c14481e90962 0x1c5a0f4cb750016 0x151c00742898d3e 0x12c414480390a16)) (q (w 0x2c43783c90f2e 0xe2c56e45478796 0x2c7407a8411051a 0x18b42a98b2d1656) (w 0xf240058b030636 0x7a42a385090796 0xf24199431b8782 0x83c2a9431b8636))) (q (q (w 0xa321c5c4a70946 0x2cb459580f516f6 0x2c0c0c98553163a 0xc6c258838b065a) (w 0x7a41e5800b0a8e 0x3c01c82888637 0xf2c4378a9f0022 0x103455585528513)) (q (w 0xe2c1968b030326 0xf8c3cb84b10512 0x7a41e5800b0636 0xb1c111894283d3) (w 0x26d43f04289905a 0xa0a1e0c8590637 0x25944ee824f0752 0x14541444283832a)))) (q (q (q (w 0xf8e10e86c88513 0x10364298b590fb2 0x196441a86f713a1 0x88c206847909c2) (w 0xf0442f44118d9a 0xcf2284c4110783 0x20b420684790446 0x16021e0c5090782)) (q (w 0xc1c1e045098b92 0xa0c4f982971486 0xcbc1e583c900ea 0x15142888b7702f2) (w 0x1e5c25886270746 0x7a4005807b00f2 0x5c18e8a428507 0x189c1d1828315e6))) (q (q (w 0x2c3cb84b1065e 0x7a60f4807b00f2 0x21743fa8b510fbd 0xc7625887968507) (w 0x129a1d1c32d0f2d 0xf241e0c0370072 0xf2c00584ad0a8f 0x16c08f83668d3f)) (q (w 0x3dc542828f056e 0x14f40c9800f0a62 0xe7400584ad0d3e 0x1b2631387968d3f) (w 0x1a7c03c807b0a76 0x7a60f4800b095a 0x17ac173857f04a5 0xd4581803700e2))))) (q (q (q (w 0xf2c2a383c915de 0xa4c07a8874806b 0x27fc20581c70b4a 0x13245c385ac806f) (w 0x88c25d82428817 0x90e3668411081a 0x2b5a206c40d0fdd 0x103423c840b0a2a)) (q (w 0xed437a82570486 0x1fdc1f187e08487 0x104c1a8824310be 0xa4c14b81330862) (w 0x2dfc15c817902ca 0x5c01b838b0666 0x90e00581e9006a 0x90a1c5c2110aa5))) (q (q (w 0xe2c25286a501ee 0x7a40058035006e 0x1d1c14480ae8487 0x2e406b83e51116) (w 0xa4c1da82970566 0x50c09c817902ca 0xccc38b84ab01ee 0xe2c12184b10086)) (w 0xd400b8b7f006e 0x7a415c800b0796 0x6b 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089733908562725355524),(3,9445872493556225515707),(4,169328549060628),(5,136904634491092),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,1080970574069645424),(15,25692219484141622464217094),(16,23891640325),(17,4694479746510526752110777851896885764899782660),(18,8560194518261319639049),(19,1409189),(20,563000534916071460),(25,106663500726409),(26,5152358512251890398187275521999035),(28,109414427410578),(31,68727060938829),(32,1245321),(33,1638537),(37,2080827),(38,15089778950057228369924),(39,15906611389),(40,1612349146650714147),(41,127558851878951),(42,76776087785532469634416786),(43,139104932995303),(47,13691617436),(52,1342132618984276011),(53,14942214005766452543494),(54,170432825581606),(55,210015244574799),(56,106663500832914),(57,106664373272722),(58,113812473921682),(62,990909029701714068),(63,76776087785532468828799038),(68,11806479219253901189161),(69,89620667891861),(70,1040443),(71,210015244501023),(77,15827531609519291531283),(78,208915598581789),(86,131954818023449),(88,1153061707037761695),(89,10182981046451145187346),(91,1148520721666203814),(93,279798931877053097437967728644),(96,7822239225956304322619),(98,170430141227039),(99,9408911456362869244086),(102,86871620378770),(103,10920801280799883427865),(105,7010609527556194746520),(108,828748103612006536),(110,510086308730547715104307994665),(124,1148547112294113455),(125,1049465171914481850),(127,9335034398176925941915),(129,3121463),(131,14295179350),(133,1441185969377509405),(138,145655974592827369775372087065332959723524),(142,828749203123650696),(146,3568263526443546791099684667418792828747341842),(147,1139532216055341243),(149,1039908021006457467783245512708),(152,25568960553),(153,139101912670395),(154,13577704460437869674554),(155,508966135682007081),(157,11807303349947962114093),(167,1612349146651091011),(168,169328146489385),(170,195720317820963),(173,1080990366889853040),(174,1387141674337361955),(176,9298239993620898750576),(180,1148557009375371451),(183,17047683198),(184,1333096279047479334),(187,100067236438178),(194,1612350795918204963),(197,10846928735012546469922),(198,10847144907794660253730),(199,10847144912193109418018),(200,855784546259722390),(201,589329584920760822978772951203),(204,126456052433063),(205,126455515504802),(206,126456052375714),(207,131404995747998),(208,14131160793409896742967),(209,8053252101),(210,56629412683817),(212,162730472685576),(220,6369414459848786694579663816376346),(225,69520245232862934485647510),(228,1071985917487956135),(232,1638440),(233,1459212463790161989),(234,1711436583985127484),(235,77380661380294631497326750),(236,69827377897575),(237,128452353101016640017219620),(238,11879694507),(242,9445818464106941382830),(243,1548453),(244,76775977023997187978674363),(247,1914091971288031279),(248,792373507637275007030577659936),(249,927841590474686518),(251,96722551580407077383110688),(252,1441214007326613529),(253,208915598811227),(256,130870278536229392593797158),(258,56628808704041),(268,2555776747748960717202868393869318),(271,11216124826914795126824),(272,11879694508),(288,2531625),(292,117269973957713831009583108),(302,11363577185613335789593),(303,56628808663081),(305,140204713124072),(308,16644489273),(315,1148554810351927471),(319,954876382378442836),(321,1135039059707527275),(334,9372081028507381694548),(335,117572721930475793989894150),(337,1711436585461309485),(341,11806479219254102523949),(342,25502392365),(343,196819494387719),(354,1441184869865873447),(358,14027415752),(359,76171477274750962975572036),(360,93696436745360302324047897),(361,169328549142548),(372,122608164495519),(384,119860459299015),(389,11806425144722022850592),(390,25703719020),(391,76776087785534669865943166),(392,1603350193397997645),(393,11953868503918762827842),(394,169328817659940),(396,169333179736100),(397,1143983582168858731),(398,136904835915988),(400,210015244632155),(404,12027664488512367419458),(405,1603350193733214249),(409,113263121064130),(410,126457663250626),(412,3416099),(414,59380205125682),(420,59380540596265),(422,8855482103757322895496),(425,175925820325919),(433,70729171052472615656767642),(435,70730351792736862132076698),(444,16107765872),(445,16107839691),(448,1711506409080455222),(450,572015983461122086),(451,2292105426830165765949484571869188),(455,13208364209366475874383),(456,38387564223372725196677199),(461,208915598770235),(462,1139547611097424059),(463,1044961570877636744),(465,127007821717699),(476,12396716465226540220488),(477,72846488485888830205403332),(478,114912791199944),(479,131955422773452),(480,1044962120163410066),(486,14631469219),(488,1148547113099509926),(489,10920972421984172711972),(492,100064081657919),(494,1148521271623344298),(504,598023),(506,2031816),(508,2031768),(514,120960574849045),(516,1148557009375518942),(517,38387453542908282603651134),(528,4612194984563808100400),(529,279798931323641768027426439172),(533,94569409855651),(537,116556622078036),(542,131955623436372),(548,1391674411291320345),(549,25636626463),(551,140204444623049),(553,1860056472676393039),(554,119988322814695694584037380),(557,96722921060251597363707960),(559,13209012797537443102790),(561,126039298403418813279723570),(564,1441204111722119224),(565,7047228253789777281062),(569,1715923141249335328),(578,59380204978212),(585,1896052830545313828),(608,17047289982),(611,139104059367485),(616,139104932995304),(633,873799495061880978),(634,1657393389933281325),(638,8892402629444485013660),(643,139104396091548),(644,1144052860529279208),(645,1071985916682657955),(658,14094370921041806483550),(662,13208440770560141221967),(670,1085495069048692899),(691,128650444652630),(694,1144027566728003710),(696,14462706750640181534754),(698,9445818463005819003055),(700,28991832114),(715,208915598770268),(724,136355146301539),(742,14351864145614343290884),(743,14315015698961427202052),(744,14499438098204019703812),(745,1769969080590188548),(746,14647012050793696116740),(747,14794586003383372529668),(748,14942159955973048942596),(749,14794631044877875544068),(750,15089787958356128956422),(751,563010433473806374),(752,1396146674501730326),(753,19932323896),(754,3547457),(755,1153060609002799291),(756,117268608732015344549535753),(758,3252489),(759,162731479343121),(760,14499483139698522718212),(761,14610163604140780027908),(762,136905372786872),(763,14942204997467551956996),(764,28454961202),(765,14351918195407746891782),(766,17047396447),(767,14610172612439680614406),(768,28253634610),(769,28723396658),(770,210015244394575),(771,3514715),(772,208915598630971),(773,1441214007326761001),(775,495455339551440964),(776,3219739),(779,563009331009085466),(781,3252519),(782,3285287),(786,113261375971486),(787,8781695141206379839646),(788,3547433),(789,3186987),(790,39549218653499694947247361649548746898),(792,572025879401316414),(794,3383643),(795,3416379),(797,732933047292462043987299467300),(800,139103053766828),(801,3449141),(804,3547445),(805,3449189),(807,3449143),(809,3383611),(810,3416411),(812,27985199154),(813,10403119255),(814,981897980142665818),(819,1724912746170351648),(820,3219787),(822,13135468948544085753892),(825,14631370842),(827,1053944574970282042),(829,2287666511907308044329),(830,14315177848892333588552),(831,533621239635708683153523776462564964302854),(833,3449173),(834,3383639),(835,572015983461122098),(836,1035941175671111782),(837,927837191354384408),(839,927851486079336520),(842,1053948976305422442),(843,4685968442364458041376),(845,34156139324222143325405216),(846,3514721),(849,66527702040617),(850,113262516822174),(851,3481957),(853,34156213174254881468768297),(855,1896075923175522342),(856,3481959),(858,563010433741979690),(859,3416427),(860,3481963),(861,873787397950283845),(865,119860995530845),(866,1135013769598091388),(867,27716763698),(868,8781695141207118037150),(869,138554371448988),(871,139654083772511),(872,107606351922296704683540516),(873,4169428064409286533161),(874,136901614297225),(876,14315051718962084749330),(877,1441184869328953369),(881,1148548761762881719),(882,11806425146921314607145),(884,2287666511907308044324),(885,20670013481),(889,4612194985665668808784),(890,136904701452472),(896,8855473085561676210234),(897,1387177408666730537),(898,1603418372179566597),(899,1148549312122437783),(901,76171182144862937220243660),(903,3121473),(905,20871700530),(909,4612172440176251256852),(911,1144036913919049874),(913,4169459615447818870857),(915,1144016572148334655),(917,1720444884026613847),(919,8043654203535315148893),(921,1914091971287842857),(923,113261375897721),(924,508940846713208873),(925,176480005750844),(926,1396148323836420118),(927,1071986469458288813),(929,119855156797526),(931,12215058489),(933,1148544910922014895),(935,131957099831405),(937,195720318378052),(938,170428463505430),(939,14020660531782445645949),(941,229256563884123),(943,13355951675504417628234),(945,1144042956669296749),(947,210015244501051),(949,113261375897686),(951,1085498367583789254),(953,1058468521871622306),(955,1071983718196175011),(957,1071983718733037726),(959,68727060521001),(963,1071986469458370723),(965,1630365194897940554),(967,569483248557709473859642834972),(969,2089303612203088261587729672962052),(971,1736904),(972,131405465313438),(973,12214509622),(975,1080994766009639021),(977,1135020367473262716),(979,1080994218401947820),(981,8855513644349823500479),(983,1153061708111470767),(985,131403384914083),(988,52178243255081260601996605983754985491),(995,6491123774564630662586285318012960),(1036,116562058395806),(1059,995415378645057725),(1075,2031828),(1076,68726389317673),(1077,563012082405703748),(1078,14462598659850004201478),(1080,25502392428),(1081,25502392433),(1082,139104127639708),(1083,34156213174254881469030473),(1084,3383607),(1085,1896074820777869348),(1086,1541626551262151142884897198227460),(1087,14124589081765993300745836561944330244),(1088,1612350796187099174),(1089,1582216129875072045039775274549252),(1090,1071985916615409820),(1091,1139541013624758459),(1092,1117025214779031651),(1094,93695551328666912121307177),(1095,169333179736105),(1096,68726054158386),(1097,1153060609002741948),(1098,1148557009375445199),(1099,140754468577483),(1100,13245014472893621649444),(1101,1148554810352320734),(1102,1342104578082299938),(1103,1630365194897940522),(1104,1071985917487964323),(1105,1148549312122773662),(1106,1144034160576274525),(1107,9298217480572712231082),(1108,195720318345252),(1109,176487052132411),(1110,3383655),(1111,139103053717676),(1112,1603340846676647972),(1113,209464213692457),(1114,169328549183493),(1115,2031623),(1116,195719982514212),(1117,208915598630972),(1118,3383679),(1119,441390150904635428),(1120,113261375897751),(1121,4612194985665668538409),(1122,4058747620857481674793),(1123,13577884630819095298150),(1124,230905831325788),(1125,3416445),(1126,1153061708514517182),(1127,227057674862686),(1128,1441220604396503072),(1129,3481897),(1130,208915598639163),(1131,227061969969246),(1132,138552692940886),(1133,1144042955796766823),(1134,1603350194404778020),(1135,1657386792662171695),(1136,1062978718233223331),(1137,210015244476471),(1138,3449209),(1139,1720444883556876335),(1140,1080966173539803194),(1141,2548009),(1142,3416421),(1143,3416373),(1144,1148554810352296158),(1145,1148554810351870127),(1146,563012083211141161),(1147,860289795624386711),(1148,1153061707843354831),(1149,16712007737),(1150,210015244443710),(1151,1148521271623344282),(1152,1612358493171146790),(1153,196819494158374),(1154,196819964190790),(1155,1612358493171146822),(1156,3121461),(1157,7890624882220976496232911356428294),(1158,1720444884227842110),(1159,4612100382582213328932),(1160,572019282264440900),(1161,3449129),(1162,1491001),(1163,572025879401291831),(1164,1711499812279394396),(1165,138552693424252),(1166,1414199006632304666),(1167,11364014073260701843510),(1168,1148548760756347070),(1169,991249),(1170,210015244501047),(1171,25502392411),(1172,210015244443703),(1173,1153060609002922204),(1174,128651249950725),(1175,1153061708111864030),(1176,12482723877),(1177,59380205051945),(1178,4683302148164768178864988335905138314336845828),(1179,25502392412),(1180,1711496513744511068),(1181,175925820317728),(1182,1441182670775517215),(1183,1080992567657349204),(1184,195720653922345),(1185,38387453335714659312222246),(1186,208915598762044),(1187,13208332681418425950249),(1188,139102986403949),(1189,138552693194839),(1190,1657386792527667248),(1191,1657386792662171721),(1192,563009333626634290),(1193,1135035763185762397),(1194,210015244632151),(1195,13208440772759500021833),(1196,17046683721),(1197,1148557009375559900),(1198,1148557009375559868),(1199,210015244476475),(1200,231454781825065),(1201,1044962120432017571),(1202,1071983718196240547),(1203,139104060407869),(1204,1657386792527724585),(1205,140754602934383),(1206,1135039063197188206),(1207,1657386792662171689),(1208,8670956116225205797063),(1209,8043627195683929669788),(1210,75264413961634528848527526),(1211,1148557009912447198),(1212,572015983460802601),(1213,1387141674337378324),(1214,1153060608599883932),(1215,172627486793754),(1216,1612349146650828835),(1217,3449191),(1218,3137895),(1219,3137847),(1220,4685896363877215911974),(1221,13208364209366475661353),(1222,1387141674538827812),(1223,579387977797812130688010534940),(1224,1053964920901877919),(1225,855785096552505507),(1226,572025878461775931),(1227,15705358435),(1228,195720318345257),(1229,12483739699),(1230,7464719093149618163168518513033264),(1231,140754602025023),(1232,1153061708514156719),(1233,4685968444563615367218),(1234,1612350796187099206),(1235,1053942376752324662),(1236,1603343595455750185),(1237,210564866080828),(1238,25703719004),(1239,435580206647270394557213524506863172894724),(1240,905331286368460871),(1241,3137905),(1242,62129789820969),(1243,4612100382582213328937),(1244,136905372541112),(1245,1711436585461702748),(1246,970579147049783329211019296774),(1247,140204444623079),(1248,140204444623080),(1249,5213205737435330040287445438906521),(1250,1396148323836420134),(1251,1148544913472209071),(1252,1333096278779019272),(1253,3481969),(1254,1724940787072499760),(1255,107212988154007),(1257,9372081013110996697172),(1258,1139532216458059970),(1259,13758865594),(1260,4685968447312394436646),(1261,131957302050973),(1262,1040435979809480854),(1263,1720507014486941758),(1264,3121521),(1265,105015575634082),(1266,76776087758500975459942498),(1267,111230030895653536008077418),(1268,1058450378654703779),(1269,1720444883825385566),(1270,1720444883825385563),(1271,4686036004055584063548),(1272,208915598770267),(1273,855787295844130979),(1274,11806461204855593074729),(1275,1711436585461702747),(1276,113261375897640),(1277,25502392349),(1278,15121510078609214046209153087049875460),(1280,995399983871516829),(1281,1062978720179642575),(1282,1878052727767515162),(1283,1139541563380416668),(1284,138552223965340),(1285,138553297895613),(1286,175926021685273),(1287,138551887888471),(1288,1117012562744901725),(1289,11437260581316170539046),(1290,17047437407),(1291,25234423929),(1292,170428463505446),(1293,1148547113099706558),(1294,15435849814),(1295,14630469717),(1296,25703497783),(1297,140754200355017),(1298,696360),(1299,1035929081647218838),(1300,12482945082),(1301,14228602938),(1302,16912449621),(1303,16913170556),(1304,508967238280994857),(1305,1703910586891928834940339568640004),(1306,139654620708959),(1307,175925887434769),(1308,102815747006615),(1309,140754199961753),(1310,25233924137),(1311,228706942173243),(1312,25502392405),(1313,9187518994583979081924),(1314,11806425148020893351977),(1315,229255355883570),(1316,1135023666812919866),(1317,20871340073),(1318,1117005968963780728),(1319,8781695141206379913362),(1320,1144046254264148023),(1321,27716837426),(1322,202317723713553),(1323,68726054101051),(1324,195720318058537),(1325,13355938164155175510058),(1326,202317723713613),(1327,1715933587817988176),(1328,62129588027433),(1329,77380661222659848177696918),(1330,1558297154224087069),(1331,16913072252),(1332,28253675570),(1333,169882130669609),(1334,130304812990620),(1335,11806425148020893351983),(1336,1715923141249425482),(1337,131949784834088),(1338,1085496718383702182),(1339,4685914397519326462002),(1340,1387141674337247251),(1341,3023205),(1342,1715931938080702502),(1343,231455587139625),(1344,4612194981814089474089),(1345,14020660531782445146172),(1346,104466155413658),(1347,17047388286),(1348,20871659570),(1349,93090719587568061665132580),(1350,267897727120140612170597113742653769388235147372969988),(1351,8855364992571938938989),(1352,1724175665335251888982071854546948),(1353,9187528014427953094850),(1354,230905831325756),(1355,1148548761762848943),(1356,10920981429183024775204),(1357,1751954682080706564),(1358,11437553313642615029798),(1359,1062978720179380399),(1360,227057674731575),(1361,115465181766875636000587867),(1362,732940295017623062850151153688),(1363,8781690619463535542434),(1364,139650191056955),(1366,4612100382582213328916),(1367,140754602672223),(1368,103366643802266),(1369,1144045709810909342),(1370,21542969436),(1371,1153061708111863998),(1372,195721459228708),(1373,1387177408465354772),(1374,25502392397),(1375,8781695141206715383966),(1376,792358097817810361451045961784),(1377,195720653889581),(1378,209465354584105),(1379,8389492777),(1380,628930063954438724548272832666),(1381,136904768413849),(1382,1148544912465576102),(1383,2031835),(1384,572019282264178729),(1385,1148557009375428795),(1386,1736856),(1388,16107864176),(1389,76775645036653097337471014),(1391,1135033562149388356),(1392,990912328102305951),(1393,172627285237786),(1394,138554573144173),(1395,1148531167496462499),(1396,7600900822769125843102),(1397,169341703635068),(1398,1711499815500619836),(1399,14698274978),(1400,138554573168797),(1401,14698537122),(1402,228706942173246),(1403,8855365003568129228912),(1404,128656283467882),(1405,113812272791734),(1406,14020606488585171869788),(1407,94909827262544455701856282),(1408,8855473085557985108026),(1410,120409543688351),(1411,563000534983172116),(1412,1153061707239121071),(1413,139654084772026),(1414,12482846778),(1415,13423296570),(1416,1080992568865448047),(1417,136905372803284),(1418,837769594772381754),(1419,71637046152936537535758494),(1420,1144046262788341919),(1421,8855473066866287550488),(1423,106663500800151),(1424,1135039062928777302),(1425,131953878622320),(1426,927842140230459543),(1427,1135033556780425301),(1428,226503422304292),(1431,1035927976698961979),(1432,837753099413692474),(1433,109963646271546),(1434,1035896641356087355),(1435,169340226551867),(1436,169340897722427),(1437,138548666662999),(1438,16912679036),(1439,11806997171144401313846),(1440,314470925933199236249644580905),(1441,8634112170970812768340),(1442,1053968768856744022),(1443,13577312604388932247593),(1444,1058450378587398298),(1445,13355938164705535516714),(1446,115461787800176897257627742),(1447,1144046258962169919),(1448,62129588068393),(1449,16912449573),(1450,127008559980710),(1452,1053942376886517823),(1453,14094393464882962882654),(1454,1153061708514549950),(1455,1148554810352296126),(1456,1148554810351902895),(1457,131955623329879),(1458,9445818463006825767088),(1459,8523400178582385180834),(1460,14227767333),(1461,138554169589859),(1462,954863184950042678),(1463,855786745148760218),(1464,11438017263577863733320),(1465,954863183473573927),(1467,127558852665510),(1468,572025877991710761),(1470,117279824591106785948073988),(1471,927846539149631651),(1472,1044962120969011358),(1473,1414199006632304682),(1474,873798943896707223),(1476,195721459228713),(1477,15052921508301967499330),(1478,1585318752055590943),(1479,1612358492499599401),(1480,1139539913106489517),(1484,77380144857966262831407275),(1487,1058448727910678691),(1488,9445872506752915439803),(1493,1153061708312797359),(1495,93700901641122298884218921),(1497,1148548761762652315),(1498,1080995317913796767),(1502,13577884604422763151418),(1503,563009333626576946),(1504,15704342613),(1505,15704342601),(1506,83568722780200),(1507,10201251913),(1508,10201260072),(1509,15436775526)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2266840,get4 s2266840 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2266840 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e04352819f0949 0xf241e583c0806f 0x2e618e800a815f 0x35e3fa8b6d0701) (w 0x2c18e80350a11 0xa4a0a1caf3006b 0xe944b2419f8376 0xc745bb41bb8752)) (q (w 0x1ec03c82e7032a 0x7a40a1800b006a 0x50e2a288a0806b 0x90e23c85150815) (w 0x1f6a0a1c3610285 0x11e44f2428989c2 0x12b4057438190b2 0x27ba1c5c00b006a))) (q (q (w 0xed646c894b088e 0x27bc37885e508d1 0x17d412b8a2d0b1a 0xa5c54383b513a6) (w 0x3d45bf84df0526 0x71c27e814309ae 0x2c0f482b90a62 0x3d61c58035073a)) (q (w 0xd9c0a1c05b1411 0x29040d043679416 0x1bdc46580d7145e 0x129428883810b5a) (w 0xae41b3829302ca 0x12b401b80f701ea 0x2dfc01a839d0016 0x28ba06bc38b03d2)))) (q (q (q (w 0x3d637b88cb1506 0x1e45bb819505cd 0x7a41c5853d01ae 0xd60058035095a) (w 0x35e40b85151029 0x6860df84ff09ad 0x2b220f4c5671069 0x1e4579840f032a)) (q (w 0xd40058b5500f6 0x81c10584a48703 0xd8e1b182948717 0x84425883330eed) (w 0x3c0e08295006e 0xd41e4871e8383 0x2a4c31642118796 0x51c5a485530326))) (q (q (w 0x5c20781c100ee 0x2c1c083cb0422 0xebc25141c1806a 0xb1c3fa43818756) (w 0x3d607a85aa876b 0x3d442c86b510c9 0x64c14b81af0a22 0x51c17482951692)) (q (w 0x84429e800f01ee 0x704256839d0702 0xd601a843f0016 0x1d5207ac9ab0b55) (w 0xcc425141c18c9e 0x271c00842118a9a 0x8461e08211006e 0x2a174c383077d))))) (q (q (q (q (w 0x25a2108c0350422 0x1534364433193c2 0x844007800b006a 0xe0616d89c68423) (w 0x8421c1c4790e45 0x2c1c083cb0172 0xcb425140b9806a 0xf02108c54f00e6)) (q (w 0x115c00582110022 0x8463cb80350172 0x3c573854f0325 0x64c1e582108327) (w 0xd405c84570016 0xccc2a787768173 0x2e20c9c017001e 0x2afa05cc00b063a))) (q (q (w 0xd9c14742118a72 0x3dc0588a1b0b7e 0x2e403c845905ba 0x1c2a058c00b006a) (w 0x12b410840b98a8a 0x8461f5876a81ef 0xaa411943678d16 0xf0659b8800873b)) (q (w 0x266c37686431575 0x190c1ce43cb8b2e 0xf8e4cd86ed073b 0xf963fe83eb0f69) (w 0x102e3f483e70fc9 0x492206c3e70ff1 0x24740a68157012a 0x49615488d11706)))) (q (q (q (w 0x103e3db83eb101d 0x10461fb83e70f75 0x1f4a209c3eb1065 0x2372234c7b107d6) (w 0xfac41a44ab8c96 0xaa458344bb8f86 0x142613287b089fb 0x202229ec65b04a9)) (q (w 0x24ca2a2c7df0e72 0x14e444d454788f2 0x31e2a680c68b2f 0x15122f5c14d05d9) (w 0x1baa2a2c7f504b2 0x4943da462d94d6 0x194c2f282a9141a 0x246437386f107c6))) (q (q (w 0x139c43043cb8796 0x24e457543e390aa 0x168a32dc8ef1196 0x7ac3d34007800e) (w 0x1a7e4ed8a6c83d7 0xaaa352cbb51765 0x1f7a151c2a30e1e 0x17bc3be42ab94e6)) (q (w 0xb3e16788608d6b 0x2932364c2df0321 0x1a7c2cf46cd8e6e 0xa5c18a469f8b46) (w 0x138449987d08e17 0x2c441287fb08f2 0x1f2a387c3c3159e 0xaec09b47178c5a)))))) (q (q (q (q (q (w 0x1f4c3f4829909c2 0x129209bca2907c2 0x1e5c2588137032e 0x29ec4a641378a9e) (w 0x2c409b800a8e3f 0x2f0438783c3159e 0x4de1e18ad90e1e 0x3063fd80c11055)) (q (w 0x4dc56789bf0015 0x12c44b841378786 0x82401b83d109ba 0x152c22c8457041a) (w 0x1f42104c3c30016 0x1fec413882b0efe 0x2adc2df827701f2 0x2b3c1e1800b0412))) (q (q (w 0x15fc3a5470f826e 0x2adc2a58197094a 0x1c8e1e1800b0412 0x1fa441a80890fa5) (w 0xe6c37885e507c2 0x12c41c584d709be 0x1c8c3cb8a29145e 0x9dc55b85bf0e1e)) (q (w 0x152c567800b0412 0x20641e1813701f2 0x2261e1845708b2 0x64a07cc21d1549) (w 0x1ec57784a50962 0xf0c005854f00ee 0x2b3c00589c7041a 0x6209bc0890786)))) (q (q (q (w 0x3c34786950706 0x3400cc27f0022 0x86c272855e8327 0x9de08589ae8413) (w 0x1dea13fc9310c75 0xe0e50d854305c2 0x1f9a0bbc16502ed 0xa243ec44578eaa)) (q (w 0x168c0f58ae08513 0x12742c041eb8b3e 0x2242df800b12ee 0x129a22cc3c3159e) (w 0x3431280190962 0x23e420481370033 0x25dc2a185110b7e 0xf0c567800b0112))) (q (q (w 0xf0c3cb449d88b2 0x27541df8a43094f 0x10241e481eb0862 0x150c2df88f90b76) (w 0x2b3c005808912ee 0x7ae24e84590786 0x14442a688a30031 0x2242dd85bd0b86)) (q (w 0x2b3c1e1800b026e 0x129c25886268033 0xf0c00581370b6a 0xda1dfc019159e) (w 0x3dc28881930962 0x4dc04488f90b6e 0x6456783c30016 0x19345094019877e))))) (q (q (q (q (w 0x11e44a8403784b2 0x20943fd87e70456 0x28643f141939056 0xa0e1418856877f) (w 0x2cfc218c2591425 0x196c3268661077e 0x5860b0885c88b3 0x1c5c3ab81030861)) (q (w 0x11644a98a490506 0xb84252817902c2 0x2c404485bd0572 0x12c42e1801903d6) (w 0x2b3c1e1800b094e 0x116638b87ee8207 0x127649f842512d9 0x2efc15184790249))) (q (q (w 0x190c329891f0576 0x1bb4373871b0052 0x19dc3308afd0536 0x95c0b0865b12da) (w 0x2c1fd899b0dea 0x64c0818511094e 0x2c40f585c315ca 0xf0c24e83c3159e)) (q (w 0x14440f58acf0b86 0x32c56a41258206 0x16d4057812513ba 0x2c25384b10206) (w 0x6656780190786 0x2c00c8a23094d 0x2a00ccacf0786 0x2be1e180b1018e)))) (q (q (q (w 0x73421287470795 0xd7c26f891b0a1e 0x5940e480c109ae 0x15fc553804301b6) (w 0xccc09c83d10946 0xfec05788f705c6 0xae425c8597026e 0x16dc0588a1b0792)) (q (w 0x22400580190a86 0x2be0f583c3159e 0xd845018b170171 0x2e650d838305c2) (w 0x193c1df8431123d 0x1bd412b88c90c86 0x118c01b40c18a8a 0x15140608a4916da))) (q (q (w 0x2c44cd800b02c2 0x2c140b284d709be 0x2bc25884a502f2 0x2e417183c90572) (w 0x286c2a181eb0b2e 0x4dc044800b0032 0x661e18acf0162 0x2eaa01bca230f2d)) (q (w 0x153c2db40898a82 0x2e616c85ba815f 0x2bda060c54b152d 0x1cfc2b740c78022) (w 0x14543c540db89fe 0x87455a82ea8207 0x15a42d241258552 0x22644c541379126))))))) (q (q (q (q (q (q (w 0x21520b0c2610306 0x64e42d884d1102 0x7262d083890871 0x7ae22e801908c1) (w 0x105c41542a3828a 0x21ea171c6c3108a 0xe7a199c17309da 0xd3c1e3856b149e)) (q (w 0x9262778248869f 0x1faa1afc4431079 0x70437c43618886 0x164a0e0c925058e) (w 0xb1c3f543838536 0x2114273883e8713 0xefe3b18864873f 0x2c521e4c9a70fe9))) (q (q (w 0x2aca1e5c7271552 0x10c6149828d027e 0x1ef221cc47916b1 0x20e222ec82f07d6) (w 0x229443244618e86 0x10ee02c843a88c7 0xc8224ec87b1529 0xc863f687f70a36)) (q (w 0x129e3ca80190f59 0x13961ac85270991 0x26a411b847b10fd 0x190c30082a5054e) (w 0x1be4374817b0c96 0xb1c49282231312 0x5ee132821d02e6 0x24f418580bb05e5)))) (q (q (q (w 0x1640df8a068177 0xcc460811c8617 0xd9c008800f001a 0x1a2c51d80dc823b) (w 0x1dac2b6851b07d6 0x1b34511868913f2 0x8740b9816081bb 0x1a2c2888a3b03e6)) (q (w 0x1dac0f583eb12ee 0x288c344847713f2 0x1cca06ec0dd0d9a 0x27c443586ef0d76) (w 0x2a3c00c865d0e5e 0x11dc06e87a300aa 0x3451189f90d12 0x155c3668011001e))) (q (q (w 0x1542bf834c80ab 0x3401c8033023a 0x155c366800f0022 0x1a3c1f3876a80ab) (w 0x15c344405580aa 0x3c00686c5034a 0x15406386cd0022 0x12cc1a5830716f2)) (q (w 0xcc4fc83e70d1e 0x7cc02a80c70072 0x3c00886cd0ed6 0xd0c0d44033801a) (w 0x1acc4768629091e 0x240c0b984770d5a 0x1a3c4fc81830646 0x15b407b844f0d12))))) (q (q (q (q (w 0x1b343b581f30066 0x13ca019c055018e 0x844345803304ea 0x44007800d0d9a) (w 0x3e112825e801b 0x2a453c809b0c8d 0x4611280eb017a 0x2052019c8750b49)) (q (w 0x1c4006403989c2 0x1f4a02ac07500e6 0xb9a02bc83315a2 0xebc2dd407180f6) (w 0x1f52039cafb0b72 0xb8400640758dd6 0x1fdc39587e88137 0xedc20d86f2817b))) (q (q (w 0x16ac0ff85ae818f 0x8cc0878a3281bb 0x3de0b680030012 0x216a087c32f0edd) (w 0x2ddc2a9411d8a2a 0x2d9c00641a5894a 0x1f2428a87c083e7 0x97e53889f08423)) (q (w 0x71c14942e18836 0x976111825c8647 0xd0e16e82db0019 0xc021a6c3f30f79) (w 0x146c395430186fa 0xa3409f82e686cf 0x10d42f342e78526 0x32279c1330b8a)))) (q (q (q (w 0x16dc2dc89a1028e 0x143e510892489ff 0x135c26e837f06c9 0x135c1d484da86ff) (w 0x8ac5448a128a4f 0x174418485f08457 0x1c603c80708613 0xe3e28e838f0ab9)) (q (w 0x258c52783ad0aa5 0xa9c54843ad8026 0x8dc004823b0452 0x14dc006400985a6) (w 0x12cc2e442d38a6a 0x7aa29ac5870b0a 0x16e45da8537875e 0x16822a2c5bf0b76))) (q (q (w 0x168a2a7c59f108e 0x139c3ec41c98392 0x190c53483c08aa7 0x238c41f43c19336) (w 0x51c2dc455d8fde 0x15ae1a487d28ad3 0x340f585411135 0x16e40a385b68adb)) (q (w 0x1f3c4ab87d28b27 0xb043ff45978fb2 0x171427988928b6b 0x179e00787be89e7) (w 0x12b4005c3c30015 0x208a313c4d10c4b 0x18ee3fd87d1001e 0x1fe43e7800f1025)))))) (q (q (q (q (q (w 0x1f4c00788308c8f 0x2c4c268465b8ffa 0x1f4c10288308cbb 0x12b41f387fd0fd2) (w 0x81632e84f309a2 0x814409871316e1 0x12b432e84f31336 0x22e2102c4d10966)) (q (w 0x251c0b981a90676 0x193447684770306 0xcee32886b111a6 0x20ca328cbc7101d) (w 0x20821c2c831070a 0xf3c3cb465d8886 0x1a2e15d822a8d13 0x1f4a347c6290af1))) (q (q (w 0x12b43234695978a 0x1ec235dc4d10966 0x81451d83ed001e 0x12b435d865b0b8a) (w 0x89430143ed89a2 0x174c10a85708d87 0x440d480cf08fa 0xa6411288d30af2)) (q (w 0x5cc13586450c92 0x1f5c3df8b37007a 0x196c1f687250ec2 0x28ec11e84d1095a) (w 0x4635d85c5040a 0x443ea800f1079 0x4631384d1095a 0x443fe8a3b1661)))) (q (q (q (w 0x4610285c50d76 0x12cc00884f30f2d 0x12c3e6401189a2 0x1dcc1d58964807b) (w 0x24bc0a381eb00e6 0x452067cab70a86 0x152c006411586b2 0x99c28442058a92)) (q (w 0xaa419986ec842b 0x1ba2135c26510e6 0x6621f6c223058e 0x16fc4cf44d1841a) (w 0x1ab442f888d0932 0x60c4bc847f0c9a 0x214c12c8223148e 0x3f2279c0110fb6))) (q (q (w 0xf7414a82b30142 0x2ed42a88a630416 0xb6405c85b9075e 0x138438f89408143) (w 0xb740064509843a 0x16ec47c80af0aa3 0x6401a8b0a815f 0x21c201ac0110786)) (q (w 0xfac3df4571877e 0x22742228a648af3 0x19bc31585fb009a 0xe7409545c58cd6) (w 0x1bb43218b388257 0x217420d8805126e 0xe7600c88410b7e 0x1c1c46089210945))))) (q (q (q (q (w 0xb640cb82510196 0x88c4db4197816e 0x190c44746278552 0x1f6c315c9370dda) (w 0x1fc4420885d0836 0x24dc3cf8ac48d77 0x16f43ed82a3074e 0xb640cb849f04a2)) (q (w 0xe7435d8275016e 0x21042df885d0836 0xe7651d81978032 0x1f6a24fc1970b09) (w 0x106c24f82570c4e 0xe743f880191082 0x16f65c487da893f 0x7cc0f583a71141))) (q (q (w 0x24bc067859305b6 0x12120f9c543156e 0x11e4242c22302e6 0x1fc40f988530c4f) (w 0x65c51d81970fb6 0x5cc3638b288d77 0x214c23c86c58446 0xa5c1ce87f103e6)) (q (w 0x1f6c35d84df0b42 0x65e0cb849f10ba 0x18fa095c1730255 0xe760b983151542) (w 0x190c2e686d9046d 0x1be423d847d0186 0x21044718a770382 0x29441ce82a70786)))) (q (q (q (w 0x3443b4872d0446 0x9940b9885f106a 0x65c41386cf0fb6 0x205c37a82750fe2) (w 0x65e41a83e707c2 0x2d3c53b83c31081 0x212c23b85bf10be 0xe763f88223032e)) (q (w 0x127e2d1843712f9 0xac444388af0b3d 0x56c27986bb893e 0x65c42587f1073a) (w 0xdd40028b8a82b7 0x260c45488b9029e 0x5f437c82290c96 0x2c4456d8b5b0d0e))) (q (q (w 0x212c3b4872d10a6 0x5f60b9885f066e 0x135c2aa8b7f1325 0xdd602a81c70a4e) (w 0x32600980c9144d 0x22a414688d70d41 0xdd40e384df0b36 0x217c42583c500aa)) (q (w 0x2c8c064817d0b7e 0x1f6c42f86cf02e6 0x56c13a8a3b0b7e 0x21745b18197079e) (w 0x54412081708193 0x32441a415b84ca 0x41417c887c8193 0x20d20b8c40107fe)))))))) (q (q (q (q (q (q (q (w 0x8ec27b81710882 0x29fc24986350656 0x89c114864b0c86 0x24dc48786ed0dce) (w 0x1e843b4872d0836 0x5f60b982650552 0x5f442080190a69 0x9d43ed81971096)) (q (w 0x4aa0bec0c90b16 0x1cb4095c2610446 0x1f6c3f887a10ed2 0x5f45a780c910be) (w 0x5f431587f0832f 0x210420d87db0192 0x32606481970032 0x5f60c1825b1391))) (q (q (w 0x21020cbc0c906f1 0x90622086cf0032 0xf62195c5c91445 0x2a043e94375889a) (w 0x1fa441c88310ffa 0xfac3db4379906a 0x48609c8120873b 0x20f209cc3b510c9)) (q (w 0x1f0a1dac7d51682 0x1d9c58043d9832e 0x65c25d44f38b56 0x1dc0f580c08977) (w 0x26cc4a740c180f6 0x33600980cc8d0f 0x3f2009c01301f9 0x24402a4015802a)))) (q (q (q (w 0x28e05180548123 0x15207ec3c700a9 0x29402a409f813e 0x1560798054814b) (w 0x1352079c3c501f9 0xdc43340fd8a86 0xf1e11e8438806f 0x1a9221cc47f09c9)) (q (w 0x99409244e58282 0x1a9623b86aa824b 0xe3a2a2c0110a89 0x9641f6438f88ee) (w 0x1aae2d38b4c87db 0x5c2050c0190141 0xabc5464171803a 0x1b362df85b8855f))) (q (q (w 0x9dc2fd824912d1 0x9de10e893d0216 0x156c49e810b1105 0xc22085c4f109de) (w 0x174c246848b02da 0x122e30f818c8613 0x13c415281750cd9 0x16fc13588088ab7)) (q (w 0xbcc09482188c3f 0x4a6139821d13ea 0x169420a84451719 0x202426f85590bf6) (w 0xa9c15486a30492 0x1a742f28129052e 0x201c51e86df0dc2 0x1d3428e851f0c3e))))) (q (q (q (q (w 0x201423b87110f0a 0x643ff85a7047a 0x6b401284968253 0x1ac42478563026a) (w 0x1b7447689cb11a6 0x201c25a8a3d0dae 0x28c447488090b7e 0x11dc24a82651262)) (q (w 0x960948805043a 0x4a62fd86930859 0x2014404826b0f99 0x10b622184f28433) (w 0x19da222c4770909 0x1ff2279c8030a26 0x3842ee461f87d6 0x10041ae8679009a))) (q (q (w 0xecc236814f07fe 0x13c427085630ffa 0x1f345de821d171e 0x260c32a89cb14ba) (w 0x10b437c86f70df6 0x146c38887850e9a 0x202c4008443100a 0x10b61e18a2a829f)) (q (w 0x8ea0a7c14f0ffe 0x190c249863502e2 0x1b9c27b8229044e 0x2b1c132890f0dda) (w 0x1d3449882a9126e 0x1ffc404841b0f0a 0x444048869085a 0x202c0a78801088e)))) (q (q (q (w 0x2cca0a7c7cd0ffa 0x1c044044171889e 0x1f340a785bf004a 0x23bc38540259002) (w 0x9fc10c8623093e 0x95c27987e31262 0x1ed401285851476 0x20144008a2b0c3e)) (q (w 0x5c60a78171004b 0x5c451d862b0fc5 0x442e188090836 0x53c00c87ff004a) (w 0x114c3fe40258f9a 0x148419b81350d7a 0x193c06287fc826b 0x4a20a7c93d0cc6))) (q (q (w 0x22f454e88e302fe 0x4a6331865f0c9e 0x17c4436817f1311 0xbc41758467054a) (w 0x1c443c2874d0252 0x28a43e6821d0b16 0x14844e6890c8253 0x53c09481718766)) (q (w 0x266c3f183cb043a 0x95c2d382750f9a 0x17241f280250dea 0x2c343fc84b10b02) (w 0x4a62d38557004a 0x16fc3fe8a230819 0x643ff841b1012 0xf0c3ff414f804a)))))) (q (q (q (q (q (w 0x28a43fd841d0433 0x4a420c821884ff 0x1fec0a7880b04fe 0x106c10c41299452) (w 0x28a43fd80111012 0x9da094c129100a 0x26244e585e502fe 0x238c22186fb0dfe)) (q (w 0xfb415283c30ffe 0x1c443c2874d1262 0x201410e825b1336 0x1f8c16387cd0022) (w 0x20143fc8135029f 0x7cc40141358022 0x4d440585bf0a12 0x943e68011100a))) (q (q (w 0x18ac40441358ff2 0x1f8c09481350433 0x5c40a741358f9a 0x201440583cb043a) (w 0x288c3e680110b7e 0x1f8c10c8025026a 0x2c3a094c7cd0252 0x9409482750dea)) (q (w 0x1bd2012ca2b07ca 0x1224545412984ea 0x23e228808e826b 0x520a7c3070809) (w 0x4a0b8cb1f027a 0x1f020b8c171027a 0x139c40a421989ce 0x9fe273883284b7)))) (q (q (q (w 0x2c41d9c04b0049 0x10361f5827e87cb 0xbc2216c3e904fd 0xe8427f4451843e) (w 0x9fa229c5c3015e 0x7f424b427f87ce 0x84c2b944678936 0x113c3a7421385e6)) (q (w 0x10b41f1827f04b6 0x2b2c1e4446d8b16 0x4ac2a943c98966 0x1e743b2892d058e) (w 0x162c23683bf09ce 0xf8c20682190792 0x1d3c13f825b085a 0x2b1c3e742198b16))) (q (q (w 0x1f5c2cb87e084b7 0x21c43768983158e 0x17d44dc85c30432 0x1f2a13fc2751476) (w 0x9fe13f8219158e 0x25421e4c3e70fd1 0x103620d82e1098a 0x2772236c9b30e55)) (q (w 0x6ec5bf800d1472 0x2a7c07988e1038e 0x12260f38ae88377 0x15aa262c1830d15) (w 0x20c4419883909ce 0x1f6c007884a89e7 0x15ae28f89bc8aa7 0x1f8203fc13900fd))))) (q (q (q (q (w 0x165e432885f04d6 0xf6230fc26b0fb1 0xf0c058466d87e6 0xd9c4c289008cef) (w 0x2cc00187b886cf 0x6401a830e8d27 0x236c42884b10786 0x1302187c01910be)) (q (w 0x217c46d88510962 0x217428988568d9f 0x192c5c446d9909e 0x6441e81fb0dda) (w 0x2c4428988510fae 0x7ea36fc4b10db2 0x1f6400c883f1166 0x2c4436f88591092))) (q (q (w 0x1b7e57284b10db2 0x1b643ed8ae5158d 0xf6236fc6df0962 0x4243c740ad815a) (w 0x1c0646d88508de7 0xcc60fd83b70661 0x96a383c5091035 0x2b40e887070a12)) (q (w 0x20fa0e8cae50dbe 0x215c40a87d90662 0x2b9436f81d110a6 0xcc628a80ac83a3) (w 0x20541f783c31049 0xcc2383c1d10dbe 0x74418787070dbe 0x894321893483a3)))) (q (q (q (w 0x1e8442082990dd6 0x151c27087690e5a 0x1f3a187caf90d2a 0x2be418788170c5a) (w 0x10fc01a869f082a 0x1b3416c80250572 0x1f5a187c9770b7e 0xcc62a985130c5a)) (q (w 0x8742a3c2990dd1 0xcc442987d902e6 0xc3c2588215044a 0x1b3416c80250572) (w 0x16fc51d81d10a22 0x1f4a187c6cf03a2 0xf9c40788330a12 0x189c3f243318962))) (q (q (w 0x205c40a87cf0072 0x142419884ba8a13 0x1112198c4b1061e 0x193c33187d90216) (w 0x1ca43b2851f071a 0x144c3f782590f3a 0x25dc0f582b90976 0x1b3418785bf0b26)) (q (w 0x42e0e885110d9e 0x964085888d0fb1 0x12ec28987ef0446 0x74418786cd0572) (w 0x1f5a085c6cf0a22 0x88c424884b14c2 0xc3c198810b0fda 0x14541fb83d88217))))))) (q (q (q (q (q (q (w 0x9da0e8c4b101ae 0xfb44e585e5054a 0x1fbc5ac86fb0dfe 0x1e7439487650aba) (w 0x9de1328173043a 0x2c442588bc301ad 0x42c58881d10216 0x9d413b87d881af)) (q (w 0x148429185150b0e 0x842085c03501ae 0x14542d3810b0826 0x42c30f88568217) (w 0x12ea085c4bb0a2a 0x8463eb81d184d6 0x84425d85130c3d 0x1b6406b82628423))) (q (q (w 0x42c25d87010422 0x207408589588423 0xeac25442778216 0x51c2c1800d0496) (w 0x25dc36685bf05be 0x35c56584108663 0xeae06b8acb081e 0x1bbc4e589690fa5)) (q (w 0x11841db84e31376 0xfb6419880f1072 0x10321cec3e70739 0xfde27184410446) (w 0xf9c40a87e51022 0x12ec13b83ab0032 0x9dc1d582630506 0x98c00c83ed01ae)))) (q (q (q (w 0x9de06b84bb04ee 0x21643fb8b510fc1 0xa0c13184bb0216 0xae4069428381ae) (w 0x1b6c0fc8179052e 0x9431485e51532 0x25040b9862d0d52 0x9c425d821d10b2)) (q (w 0x9dc3f081290f92 0x34e141810b0422 0x34c19881291675 0x84406b85110506) (w 0x7ac1c040d384ee 0x34a138c07b00ee 0x4a45e4428383a2 0x643ea83f70f96))) (q (q (w 0x42c14187d90fc2 0x34c13b82110976 0x34c0e887d281a7 0x744131883883a3) (w 0x42c06b80d31076 0x34c18d885e81a7 0xb5400640d790b2 0x1292085c28d05ae)) (q (w 0xa3421882e7041a 0x836236856283a3 0x42a108c7b30aa9 0xea41b242778286) (w 0x4a141c4d709b6 0x149c13b42e7827e 0xf1407981c70506 0xc6e25586ec84ef))))) (q (q (q (q (w 0x59c1bd84a11485 0x79c47084d7062e 0x71c0e8859b0266 0x288c258804b004a) (w 0x3cc26080d70b2e 0x221c0854167950e 0x1baa198c1c70376 0x941b2c2990892)) (q (w 0x6543e48b770662 0x1f8407981670252 0x35c42f84c10962 0x1fda0b3ca870b2e) (w 0x3cc23181950c56 0x12c43f08a750786 0x59c00888650982 0x1fdc36a834e8663))) (q (q (w 0x190c2488319060e 0x15c423c86ed0c96 0x288c1988859077e 0x130425881730dea) (w 0x59c00888650fc2 0xc6c0fd4167950e 0x9c5cf80f28637 0x1012198c5a50a06)) (q (w 0xa5c099823b062e 0x6fc4b943318662 0x10dc457859d0703 0x943fb86bb0662) (w 0x2a6437581790306 0x9940b986290c92 0x35c2cb885f0786 0x59c4288a870982)))) (q (q (q (w 0xac41c043318fc2 0x842158c437115e 0x3cc0e388850a4e 0xac42d281e70566) (w 0xac63c380f28423 0x8443fb898b0a22 0x266426f804b004a 0xf0c19886a90d66)) (q (w 0x11dc3f080d70b2e 0x35e543816710a2 0x117c01d831f0695 0xc1c46986b102fa) (w 0x1fdc18c88bf0c8a 0x214423b87e102e6 0xf0c231417d8552 0xc1c24986ed0b22))) (q (q (w 0x16041328173069e 0x12cc00888650552 0x21940be8acb0082 0x2a1c06b80110966) (w 0x10626087e102ce 0x16ac2d683750711 0x174c1aa886c81af 0x59e23d80eb13fa)) (q (w 0x1ffa0bec0170505 0x1644432431f811a 0x17b407c433188c6 0x2e842cf40f98be6) (w 0xd3e1f481068697 0xca41ca839907fd 0xd5600c80408653 0x197c45e88fd0f21)))))) (q (q (q (q (q (w 0x20c15082c105de 0x182425342ef810a 0xf2177c8cb05de 0x23bc37585a704f2) (w 0xdd603380ee807b 0xd521c0c6091081 0x162c1984355807a 0xd5401e88cb0542)) (q (w 0x13641d3856c807b 0xae40a38b83035e 0x170c47885330b72 0xcc427683808663) (w 0x8641aa863709be 0xf601e88cb0736 0x1a20dac1b50999 0x4bc5c1891d06ea))) (q (q (w 0x894055865901de 0x232c04e839b0c6e 0x18cc34981b9083e 0x176c2fb86150c1a) (w 0x18dc11282ad0672 0xe6c1bb801d05de 0x232c15085910222 0x12e447782a10472)) (q (w 0x894465839b0432 0x1db454d8b7c80d3 0x1964034826f0152 0x744c6803d05de) (w 0x1644088839b06ee 0x89415082391196 0x354059401d91de 0xe6c2438658807b)))) (q (q (q (w 0x7600e88cb044a 0x12c43c483e70f21 0x17ba034c9230f4a 0x2763d2826d0bc6) (w 0x15bc06d82030441 0x5e453a40a989ae 0x1b7446981ab0157 0x1a404280810afa)) (q (w 0x35600887a504e6 0x234c52a80530355 0x2042be86dd1396 0x3543d08069010a) (w 0x1904180405384da 0xc2c2d284a309aa 0x1e1414b84df0a22 0x1bac51b856514aa))) (q (q (w 0x244c47786650d82 0x21c35a862311a6 0x1a406a87a1010a 0x1a402987a511f6) (w 0x21404081a680a7 0x99451b408182e6 0x20415488d30cca 0x1ea40348a7502f2)) (q (w 0x29fc360406980a6 0x1ea403487a109da 0x1e84276856500a6 0x1ea4042808700d2) (w 0x248c3d2405380a6 0x21c270856080d3 0x263c2ab80d3010a 0x124031804500c2))))) (q (q (q (q (w 0x28da040c04700ca 0x35615482650e76 0x35206dc9610d81 0x114030898f09ce) (w 0x11c032804900c6 0x36c04040d580a6 0x18c0228061131e 0x14c02380650092)) (q (w 0x3543d480110f42 0x244c35a4053813a 0x9941548a370cc6 0x244c13286b48103) (w 0x1e8428d8a550d82 0x1e3c04087a90022 0x194022804900a6 0x2760308063008e))) (q (q (w 0x28ec3bc82670d69 0x260c23b898b0f02 0x1e8452a86c11226 0x124029878f0022) (w 0x18c0238065008a 0x2743d685bf00c2 0x19ea022c0810f52 0x1e1414b8257044a)) (q (w 0x21435d849f0b0a 0xae400880d30b7e 0x1eb402285110d9a 0x11e04087a9013a) (w 0x137c2a7889709a9 0x11c3c684170d36 0x14440698977087e 0x2140418087008a)))) (q (q (q (w 0x6425380110f42 0x1ea404e87ad0b7e 0x1163be80690102 0x11400d802b1105) (w 0x210400888428037 0x1261a68820808f 0x1d12029c22d08a9 0x18a4017802b0352)) (q (w 0xbc01889030d66 0x2b2c1f587408057 0xfc43a884b10eb2 0x1dc2030c02b0ec2) (w 0x642df875d124e 0x18c494877480c7 0x91c32786f91446 0x1843a4822304b2))) (q (q (w 0xac3b0802f005a 0x1b9c1f887510eb2 0xc422383de8057 0xac3428759005a) (w 0x1d7422083de805f 0xc401787750032 0xac3428759005a 0xb621689f08057)) (q (w 0x1f5a015c02b116d 0xdfa017c17f0312 0x5f2018c4dd074e 0x2152030c8e106fa) (w 0x1142e740639572 0x1a602285f080cb 0x132040c0450be5 0x1142fb404d808a))))))))) (q (q (q (q (q (q (q (q (w 0x21602285da8107 0x1ae015804500d5 0x21e01580450bb9 0x276022802b0bf5) (w 0x35601580450bfd 0x36e015804510d9 0x1752077c02b0b99 0xac49a412f8056)) (q (w 0xac2e8417f808a 0x69e01585d68313 0x1762002c02b0009 0xac21141a98056) (w 0x6e602287928357 0x80e022802b1215 0x7e0158045003d 0x91e0158045053d))) (q (q (w 0x99e015804513f9 0x9b601580450cfd 0x9be0158045070d 0x8e022802b0045) (w 0x5ea139c045055d 0x2ea0bdc0450056 0xac00440bb8056 0x11407b4009808a)) (q (w 0x926022824881ef 0x4ae022802b0255 0xa7e022802b0611 0x456022802b0229) (w 0xa8601580450b89 0xabe01580450ad5 0x59e015804502cd 0x14a022c04501f1)))) (q (q (q (w 0x15dc357402b8056 0x5ec3eb40538df2 0x3e6392835f1046 0x1920bdc09d00c9) (w 0xa9c2f542ef81de 0xbf40d386148603 0xf841638456834f 0x10423b80f88613)) (q (w 0x1aac37c8601032e 0x3e656a8041142a 0x210a0dcc1b91209 0x20dc51a84410032) (w 0x13407181888673 0x19d43388ac302da 0x152c2a48550869b 0x9440bc846a86ab))) (q (q (w 0x2514430425384a6 0x34c08e885486bf 0x125c1ca875e823b 0x1be437b89830d6e) (w 0x11fc28d83910b56 0x26e16f809a86eb 0xb7e47189871539 0xeea1bec66901b5)) (q (w 0xe0621a8505062e 0x7ac0068b090b75 0x71c0f0850c870f 0x90441a41e183a2) (w 0xb6429e88fe8483 0x17602e843a8723 0x27b21cac18305bd 0xafc08a43998d0e))))) (q (q (q (q (w 0xe6e15e8114857f 0x441c387ab0b25 0xb921d5c5450b7e 0x1b3402042e59632) (w 0xd721ddc5110a36 0x2d7c020437d86fa 0x60c4468a9d0572 0xb942a4809a877f)) (q (w 0x6cc0d8811485cb 0x35430d818a8367 0x1ec03b81ea87bf 0x77c1e2828283d7) (w 0x47c4eb82b50a9e 0x16ea1f6c59f0b42 0xb963d785b705ca 0xa643ea844900e9))) (q (q (w 0x2e447882e480eb 0x5140a081c285cb 0x16e41d788f303ae 0x14c2d641d785b2) (w 0x1fac1c48183076a 0x14e41e851b0faa 0xebe4b48a7b14b1 0x3cc25881e1063d)) (q (w 0xcc28080b500fa 0xbac3de82970b4a 0x155c50f882103f2 0x104568883f043a) (w 0x24a441740338faa 0xcc03ec65f117a 0x1f541308053058e 0x10c2019c041047a)))) (q (q (q (w 0xa5c18f830b037e 0xcc457807d05d6 0x20fc10e8a1f1042 0x1f5413082c715a2) (w 0x1f52019c041047a 0x1042da80250e72 0x1f613287d480a7 0x26d426f8211107d)) (q (w 0x10441e851b1462 0x26d205ac7d50aae 0x7e641f81bf81a6 0x10aa108c5570faa) (w 0x140c0ca830b838e 0x2d418fc1bb01e6 0x1fac03e80530422 0xce50f88210066))) (q (q (w 0x1f54019826b1089 0x14d413a845c8067 0x15ec01980470ce6 0x1fac1c4812a80a7) (w 0x2b1a03ec7d50e42 0x14c03e40b5873e 0x15ec0198047108a 0x194c19840338082)) (q (w 0x1c0c563863f09be 0x21e41df404784ca 0xc64256863f107a 0xe843f581e50446) (w 0x944d084ff05b2 0x14cc47885b9008e 0x4442280330b86 0x2d43ea826502e6)))))) (q (q (q (q (q (w 0x11e3ea8011108a 0x1f54023826b1081 0x1ba415c83ba80a7 0x99410e822302c2) (w 0x1fac51d804880fb 0x21043ea817300fa 0x20f423b8297008e 0x16fc2a7889701fa)) (q (w 0x1260198053108a 0x21ec33186c11339 0x137c0b9826500fb 0x21142df82970092) (w 0x1f5410e803300a6 0x20f2024c0471082 0x25a40d5851f03e6 0x198c360893d12de))) (q (q (w 0x1fac15281010e42 0x1f414c802511fe 0x168426f817304ca 0x11c42087d5043a) (w 0x1242d181c90236 0x14c42280330b7e 0x22c412e8044816b 0x192c48986431352)) (q (w 0x9447f87eb016a 0x99403e8299054a 0x1f5410e872102e6 0x137c41080471082) (w 0x72408d81010b42 0xcc2df80490b46 0x1faa024c053108a 0x1ba43de82bb1476)))) (q (q (q (w 0x5cc1328075044a 0x1aec24f8025052e 0x14c42285bf0092 0x21043ea821d0066) (w 0x11c42081f9008e 0xa840e940338faa 0x1d7c5a58a5d0abe 0x41c43340478a26)) (q (w 0x5f2024c3e90af6 0x10d4457842f037a 0x4cc07f819e80a7 0x1d621a88af085e) (w 0x1f3a05ac4370a0d 0x1f4a07fc96f129e 0x90441984e30d4a 0x1fa41c3853f0a92))) (q (q (w 0x16dc05c82dd0a22 0x10fc05788310b76 0x2be00c80330882 0x13b4172830f1185) (w 0x162c25887d306f2 0xe0a083c0250b4e 0xedc4b584ed14be 0x10fc1208107101e)) (q (w 0x64019841b0882 0x13ca083c0af004a 0x9408384ad11e2 0x640198441015e) (w 0x2852057c58b087e 0x2852083c0af0c4a 0x874210412b8cee 0x3ec25887d3101e))))) (q (q (q (q (w 0x285421f812b004a 0x13b41208041088e 0x2be05781070482 0x110402080190065) (w 0x2bc2c040fb888e 0x41e0d4848a815f 0x20c2095c0fb0fa5 0x23401240fb81f6)) (q (w 0x23600c80410cee 0x9020cfc11902e1 0x4ac05785c304d6 0x2cf2046c08d142a) (w 0x34c4b640af9476 0x6f616c850a8353 0x2d2413b81190d95 0x2dc0cd83cd13e6))) (q (q (w 0x306060801905b2 0x1f7c060800f0049 0x12c442780af0afe 0x299c25981a914ce) (w 0x88c3478a98815f 0x60c23b885d16a6 0x98425984b1109e 0x299c3ef80af0fea)) (q (w 0xbdc0498272815f 0x178449e84ef054e 0x266418a82370936 0x23bc45688790cca) (w 0x18844698adf11da 0x2a640ad851d0c46 0x1cd45a9822302c2 0x874427818308ee)))) (q (q (q (w 0x1f7c3fa826110ba 0x56e5118a668183 0xdfc0b0c20702ed 0x1294251832f065a) (w 0x6a40bbc0190a86 0x56c2e180af0252 0x11a0adca67167a 0x181c4c0838f0412)) (q (w 0x1ab435f86b903de 0x19642fc8603067a 0x2b2c59d41a988ee 0x56c06080af1072) (w 0x1722057ca67089e 0x2daa060c0af0aae 0x29dc16f884f0156 0xf0c42240ab872a))) (q (q (w 0x2194060885d0156 0x95c05781390fbe 0x1fd42c382230b02 0x12c453340ab9072) (w 0x1c41bf40c18156 0x12cc19d881a8273 0x2bc432807f00da 0x1f7c3fa884f0306)) (q (w 0x283a03fc0c10156 0x1fc41c8acb0966 0x2bc03f8a3b0b92 0x27433e407f967a) (w 0x37406d40ab8c0a 0x1fc51740af811e 0xd5c0d882ee80ff 0xf3c56a40c186b6))))))) (q (q (q (q (q (q (w 0x60e0cb8ad482b7 0x7e604a810501d9 0xdb41148a5306b9 0x4041eb80ed05f2) (w 0x1844334805f03f2 0x37c0a180db150a 0x100455182b9072e 0x16bc06e808f07fe)) (q (w 0x3d434188bd0c6a 0x24dc15486ed0dce 0x17e22184250b16 0x1e5a108c3cf07c9) (w 0x17c01242418252 0x8440198443132a 0x2e202fc4250082 0x1ec20ebc5c303ae))) (q (q (w 0xaa41f982118666 0x109449b86ed0cda 0xfbc323425d842a 0x9ce13a8ad484c3) (w 0xf3c13084b30b12 0x98602f81d70b86 0xca212ec27504b9 0xc4418d82fb069a)) (q (w 0x2874418871d1206 0x93c0bc83ef07c2 0xffc37689830c96 0x75437386350802) (w 0xf8450e41d5884a 0xb6412e81d485bf 0x12ec16f8a57004a 0x64019808d04c2)))) (q (q (q (w 0x9020eac2a900be 0x56e0ea815b079e 0x75606983e10acd 0x170c466417782ee) (w 0x65c0ad81768483 0x17c34484b1137e 0x224202fc3cf15aa 0xf843f48a1d0446)) (q (w 0x17e0ad805f084a 0x170c03985690ad9 0x5de382871482b7 0x71c12ec2e70525) (w 0x34c2ef426193d2 0x1344107850a85bf 0xf620ccc19d0332 0x9ac3e9419d8422))) (q (q (w 0x135c0ee8572841f 0x24e049824483bb 0x71c4f4814302f9 0x1bdc46589268423) (w 0x3b2122c3c30066 0xbde55682e58452 0x184415b81f90202 0xe5c06f80af16de)) (q (w 0x18d41ff8aa30802 0xae420d89370dce 0x9142d785ab011e 0x3cc019804b004a) (w 0x1042c582a90786 0x7e417b408f842a 0xaa405786110802 0x1b9c31a85af0596))))) (q (q (q (q (w 0x18ac3eb4245926e 0x23ac50c42f784fe 0xbc16182f99532 0x2ea161c26502e6) (w 0x2ee23882f30226 0x6ac02280bf0405 0x44c23d83410bd2 0x6b41e9823702a2)) (q (w 0x193c43d848d14b2 0x1c9432589130c86 0xdc41118265043a 0x1162ac839302e6) (w 0x2fe14b8949109d 0x11418a831912de 0x198c321841502e6 0x99405d86651396))) (q (q (w 0x25a2022c725043a 0x213c14b80bb1292 0x17940b9826b062a 0x1b7437088ef1396) (w 0x1c944268a170dae 0x99420a884b043a 0x24343c740bb847a 0xdcc16382c3117a)) (q (w 0x15941d788510d7a 0x16942d184df0b7e 0xc6414b8113109e 0x5cc20a8151062a) (w 0x2ec0228223043a 0xb1c42841519096 0x213c2cf8ac10b7e 0x158c4b484df09da)))) (q (q (q (w 0x24f40a886451396 0x11410e8265082a 0x25a205dc84b0176 0x272c18a8319017e) (w 0x2ec33186650c86 0x212c0b98415008a 0x444225801a808b 0xa5c428823b0a42)) (q (w 0x213c2cf85a50b7e 0x137c276837709e2 0x158c4b481fd109a 0x22f454c81ad0afa) (w 0x244c32188e51396 0x105433186650cbe 0x212c10e817304ca 0x148416586f28037))) (q (q (w 0x7fc42881f70476 0x169456085bf052e 0x20205dc4df0b3e 0x574084818f0c36) (w 0x2fe39281f70476 0x234c54c83d312ce 0x2ec426857d0dba 0x25a426f837709e2)) (q (w 0x5cc13284150ac6 0xb1405f40bb843a 0x2a642d28297017f 0x213c05d86c11226) (w 0x137c276837709e2 0x2ee0b98265082a 0x4d411b84051045 0xc1c325848d0aee)))))) (q (q (q (q (q (w 0x2ec2b283af0d82 0x8740b98265082a 0x2ee00d80451096 0x1484165810d0f1d) (w 0x16fc14b885103ee 0x213c2cf85a51582 0x13b41bb84f1109a 0x25a42be83d309be)) (q (w 0x272c46986d70ac6 0x6c05d864511de 0x8740b98265082a 0xa5c03e401b9096) (w 0x16fc2cf85a309be 0x6441e841b109e 0x8740b98265082a 0x21ec331407d9096))) (q (q (w 0xf5400440bb83ee 0x192c32186d114b2 0x6aa004c17304ca 0xbc44b781ff0596) (w 0x19bc00486630d82 0x2ec08982a5009a 0x8740b982650e4a 0x261db847106e2)) (q (w 0xa5c0fb88cf0cbd 0x13b42ac884f0b4a 0x1f4428800909be 0x99420a846508e2) (w 0x259c17940099096 0x213c10e841508e2 0x15f437085e504d6 0xc4a03ec4df04ca)))) (q (q (q (w 0x15dc23d8341026a 0x19bc03e86a314b2 0x6b405f8113009a 0x234c2f2855b1532) (w 0x1b7437088ed11de 0x24426857d0dae 0x874022801b06e2 0x5cc13287251096)) (q (w 0x2c9c1e188228013 0x44427841b0066 0x643f040098012 0xa142d0401b8faa) (w 0x13ec44a83a709b2 0xb7416d800d0a7e 0x1360938ad2808b 0x1f742d484c51099))) (q (q (w 0x15d42b783bd095e 0x5fa03ec7f30a82 0x210c39886010672 0x11fc40382250032) (w 0x340a38409109a 0x201c1348afb00fa 0x215415c80b5082a 0x2ee5b2889480fb)) (q (w 0x14cc503409b8136 0x275c14b809b00fa 0x78c05a8437009a 0x2eba03ec8af03be) (w 0x26e46687dd1496 0x5fc532839b07fd 0x1cc436186010c0e 0x3409180bf844a))))) (q (q (q (q (w 0x11fc05d809b0112 0x2abc4268b5d10aa 0x7340f1807d119a 0xa5c20a80b5115e) (w 0x13440380191086 0x1f6300817e809b 0x912044c26b0fe1 0xffc07a8105072e)) (q (w 0xaa4014823b0802 0x22f431a81730053 0x24dc37686e70c86 0x95c3fb83610836) (w 0x1f2c3f585871382 0xa204dc0110fea 0x1f9a014c9371212 0xf8401140b58f36))) (q (q (w 0x1c3419086f902e6 0x1fc43e587f707ce 0xca05dc7e90fda 0x4413180bb0016) (w 0x78402587e28017 0x98c28080f30016 0x4744da400b8b36 0x3ca05dc7f10fde)) (q (w 0x4405d85a500a6 0x98c3fb857b0f96 0x124c0a7823a80a7 0x167405e86f90c86) (w 0x5cc12b8053052e 0x1fdc05d800b0fd6 0x442bd87cb04c6 0x58426b40538b02)))) (q (q (q (w 0x144428d87ed094a 0x2ec3f8800b00a6 0x160400882630fee 0x2e1e1857b0f96) (w 0x1fd43e5809b0111 0x151a005c3c30016 0x14e3f183cb1336 0x11641a484df07d9)) (q (w 0x160425987f10fc6 0x1f9451187ed0f96 0x22605a83c30792 0x26e3f881bf0fdd) (w 0x9ac3fa86bb0111 0x1f9425987f10136 0x2d42c087cb0792 0xc1c01d89b08113))) (q (q (w 0x123c0d689070ac6 0x192c48989831396 0x11dc28d86f90df6 0xc841e180328077) (w 0x2d437a87ed0076 0x8742df87f7122a 0x1f2c0b980110fe2 0x142a01dc0890afe)) (q (w 0xf1407981c70272 0x1fac3f4820d0a22 0xec3f283b70786 0x5cc02987f7016a) (w 0x24543f8821d0b7e 0x1f2c04480110136 0x2d400585868077 0x1fc4259840a8017)))))))) (q (q (q (q (q (q (w 0x2c01d87f504d6 0x1cc1d5400b8f96 0x240c23383de8077 0xea43cc405388ee) (w 0x22626d84d71632 0x26e01980491085 0x5c205ac19f0519 0x2ee14682950566)) (q (w 0x42c05ec19f0529 0x42e08c80128213 0xce019834f1085 0x4ba03ac43700e9) (w 0x1142dc410d8452 0x24a022c5330b82 0x12bc1664093812e 0x135411081dd0ade))) (q (q (w 0x8d204bca9f0342 0x146446f4111854e 0xd6c1ab82ee8227 0x4d60208862824f) (w 0x3ca09cc025100d 0x51e1ed808b8116 0x12ec02b822314ed 0xb1c4cb857b026a)) (q (w 0x18ba02bc57b026a 0x55c4d1889d0056 0x90c44f848d06b6 0x844f3855f08f2) (w 0x15c51182c70976 0x1bec32586b71396 0x8f406b86f90dee 0x2854069857b026a)))) (q (q (q (w 0x272c07f402b87f6 0x28ec0a340578df6 0x137c4ed802b0016 0x9e41a5859f000e) (w 0x159a003c011082a 0x34c2bd81350e56 0x2b600880ac8057 0x28600885bf0141)) (q (w 0xa320a3c07501e5 0x25bc3ec414f84ba 0x53c0d784cb10a6 0x34c01a85a509be) (w 0xc5c056414f8022 0x22c22d83db113e 0xa14127825704ea 0x179406981af02ca))) (q (q (w 0x53c09982970dfe 0x1bec4e5814701e6 0x4d45ad86f70d6e 0x28450a80110af6) (w 0xbb2045c997006a 0x282056c14b0596 0x8a050c5bf0696 0x8e3e8881f02e6)) (q (w 0x39c06d81810401 0xd7433c8669000a 0x874028896f06de 0x164c18023144a) (w 0x14629388870525 0x6bc002841707fd 0xae425c80df00a2 0x16011851b071a))))) (q (q (q (q (w 0x8c00284170801 0x19544e587051796 0x1bec37f80c90c96 0x273c00686f90dee) (w 0xae416b82d513be 0xbd400884b7066e 0x10450a83cd0146 0x16058809b0b7e)) (q (w 0x2ec12781c50335 0x28ec4e740238162 0xf3405182d7000a 0x1e417440058162) (w 0x15fc4e783470696 0x1401182750daa 0x12dc051830305fe 0x1605883cd0022))) (q (q (w 0xf340028273144d 0x28040e440058162 0x1618e80048047 0x160028acb15a9) (w 0xf32028c0110305 0x16fc05c40798162 0x14400881d48147 0x44069893f000a)) (q (w 0x5ac0c44005800a 0xa405780e306b6 0x14a4122840107fe 0x1b9c07a88bd0c6a) (w 0xb8c49b82a904ca 0x20943e887190136 0x1fc02f80410cba 0x14613c80b1000a)))) (q (q (q (w 0x37c138807906c5 0x18d45a384011046 0x27dc37786e71396 0x17c412809b09c6) (w 0x75a057c08d0162 0x2bc41380b98482 0x2c402882d905c6 0x1403f805f0fa2)) (q (w 0x2be16c80b880a3 0x1403f805f087a 0x1fc02f829c8173 0x135426f8ac68177) (w 0x2e1418280bb05a6 0x17c3e88a270196 0x1fc0588051079a 0x14613a80b9000a))) (q (q (w 0x17d4413805f0865 0x1fc02f827500a2 0x1caa002cad5000a 0x1b2c1304051861a) (w 0x4740dd8af101e6 0x142bd820f00a2 0x1462ab858b0136 0x1426f81bb0431)) (q (w 0xaa028c0510173 0x12ea015c0d300ae 0x11a2028c04100a2 0x85420d802902e6) (w 0x2b2c0468635117a 0x27c43738051095a 0xa604d80410172 0x104046852501e5)))))) (q (q (q (q (q (w 0x27c437388bd000a 0x1413b809b09be 0x110c04740518b16 0x1411e805104fe) (w 0x2c82028c0410136 0x172451d8b1b07d6 0xa42c5804100a2 0xd9c4e588c68053)) (q (w 0x2d6c56d83850df6 0x1fc008804101a6 0x94c00487d680a3 0x101c1a884dd0a22) (w 0x93412580df0802 0x221c32a89e90646 0x14429280890dee 0x5e40ca81650bfa))) (q (q (w 0x4404d8041000a 0x53a004c02900fe 0x1d400885a513b6 0x12044c997000a) (w 0x29141ec408b8116 0xa5415c8a0d04ca 0x22414b82b30116 0x1bfc35b89cb0bca)) (q (w 0x1045ad86f70df6 0x22e014807f0022 0x22c19181e7173d 0x14945ad408b8012) (w 0xa1c0b88254811f 0x140c18540b98566 0x1403a85a50112 0x1bec4e586f70d6e)))) (q (q (q (w 0xe6402389108113 0x1f6427083750226 0x1f6c384851b1586 0x54c00283cf0116) (w 0x1bec4e586b70caa 0x2e7c05c86f711da 0x44047808903ce 0xa403f80410136)) (q (w 0x26d442440898012 0x1fc008884b01a6 0x79c5c880268117 0x22c3eb4027973e) (w 0x26c01384430112 0xa403f80750082 0xe2044c009000a 0x159c008802b07ce))) (q (q (w 0xe2c08481908057 0x12c41d68b7705aa 0x22418f80090022 0x26002802900fe) (w 0x34c004802b0975 0x4404d8089063e 0x3cc002802900fe 0x27744c84009800a)) (q (w 0x1aec2a685370546 0x16fc36680a30142 0x116a014c2d9000a 0x1bbc33086b9113e) (w 0xa5c10c8aed0eb6 0x9d40848391035e 0x2dc56684bb04ae 0x1fc16c89dd032a))))) (w 0x2405780d30136 0x59405e89f28057 0x73 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,136903426269367),(3,633902076238834244415732293723),(4,1144051209181028535),(5,16711598134),(6,13825851550),(7,6912696361),(8,16980582641),(9,981874339568910491),(10,981891931754954907),(12,2089179),(13,8456454184),(14,27985420347),(15,382843903960907794),(16,23891640325),(17,633901772826648107903025119419),(18,16711630906),(19,9335110968168294957219),(20,9408979025201559199927),(21,623997044066219347084595093667),(22,1711496509650837595),(23,126447528566823),(24,8781708647608356454570),(25,14631477338),(26,139104932937947),(27,17181761748),(28,8043636202882110611607),(29,633902378470289159620784505014),(30,10182981062394332225554),(31,68727060938829),(32,17047691390),(33,1638537),(34,1148557009375551675),(35,18482006821439823091943128905249836893707829378044272576839684),(36,121),(37,2080827),(38,5192928284428571933645570647236728),(39,15906611389),(40,628948804223356312901275836454),(41,886396200846194710691126198302),(42,873801142919995547),(43,1724988616029880428),(46,138553297944749),(47,16711131221),(48,71335294322393141763981475),(49,13135198801840038674468),(50,1747438439814627332),(52,1769956437951479812),(53,222656339492894),(54,170432825581606),(55,210015244574799),(56,139651869827254),(57,1153061706232447158),(58,1139532216055324835),(60,136903426269347),(62,17780412352524943700879271995273265156),(63,16913473660),(64,1783467236833591300),(65,1823999633479925764),(66,1805985234970443780),(67,224855362748446),(70,16711131231),(72,13020446739),(73,11437260579666835709971),(75,77380144857966264643805371),(77,1785946),(78,213860246470686),(79,13020446869),(82,13020446875),(84,9445818464107210039528),(85,945824577541238800366258470942),(86,1441221703773913119),(87,1148554810351902903),(88,136903896236219),(89,10182981046451145187346),(90,8043636202882311872663),(91,1148520721666203814),(95,337580048575968221745341209288357949308958),(96,2170443155347414701820859834843140),(98,170430141227039),(99,4612194985665668800585),(102,89620802109591),(103,1153061708111863994),(105,136905305702511),(106,217708537167902),(107,1720494916637810798),(108,828748103612006536),(109,215509513912350),(110,210015244501039),(119,1751936541212688388),(121,1745058),(123,6247190154822971267680319211503620),(124,5152348606011124068112437680201778),(125,136904633532511),(126,1148547663124029642),(127,1657434621619322988),(129,1630372891680661578),(131,252559716987521837669936152580),(132,65894058083342404176658583),(133,981888633555632283),(134,1787965339372634116),(135,1085498367583838409),(136,1387139474911371284),(137,1657386792527945775),(138,264946674236686412472698241028),(142,1080992561953177711),(144,66497967581804913314971796),(146,563012082002804777),(147,264946674236677399775751061508),(148,1121523314298642585),(149,16710885416),(151,1787965338231652356),(152,25568960553),(153,139101912670395),(154,17046683768),(155,9335138000213634621628),(156,12483231802),(157,11807303349947962114093),(161,16913113277),(170,195720317820963),(173,77078208564479684291018934),(176,12215214247),(179,16451042332821105475138180444626051076),(180,1148557009375371451),(183,17047683198),(184,119857237680279),(187,1603418372178509829),(189,23576857594774246886965252),(190,8707921668563799457955),(194,1612350795918204963),(196,1769950939722170372),(197,10846928735012546469922),(198,10847144907794660253730),(201,108208011521562439939194918),(203,136905305038960),(204,1058472368820109479),(205,126455515504802),(206,1042420777565682973378636873752),(209,8053252101),(210,76775645036654204835709094),(211,10441303043316683784196),(212,153825908923971415574682767911440833986564),(213,34155142983842989261160452),(217,264946674236744958718098243588),(218,109411771653782902739001379),(220,7261375016048990591163397048516612),(222,9408911463508352622755),(224,69825297047574),(225,69520245232862934485647510),(232,76775349875214034392236202),(233,1459212463790161989),(236,69827377897575),(237,128452353101016640017219620),(238,77380144857966264643616942),(242,9445818464106941382830),(244,131957099708502),(245,1826991),(247,1914091971288031279),(248,792373507637275007030577659936),(249,1153061708111863990),(252,1270046982769172501),(253,208915598811227),(258,140203773485214),(260,1657386792662163501),(263,8389533782),(264,76171034557390200866562211),(265,6491004971315210995288227581460512),(266,1245241),(268,15704498285),(271,11216124826914795126824),(277,3615841094063320653862),(291,1751970081485447198),(292,1747458785141817348),(301,109959552270408),(303,4612172458870365184074),(307,225328059175747842285173432324),(309,8389533737),(310,7951576108272503065370377547481134),(311,34155032438489284604035076),(312,140203236221103),(321,8707921668563799654570),(324,131957099700264),(335,118790096345330748506652676),(336,471004797551800011190476262536428080349188),(337,14966964375),(341,138554572120104),(342,25502392365),(343,1765473183786131486),(344,1071986469458583739),(351,2170443155347562347837641692774404),(354,1441184869865873447),(358,14027415752),(359,9298276034515498369092),(360,93696436745360302324047897),(367,75264487762077085904633894),(368,563009333358190666),(369,138553096568925),(370,10404224894390134603803),(371,981889733067243675),(379,616566985978863296838934249564),(380,34154442052610232624136228),(384,175926021652509),(388,93699573259345970898329622),(393,11953868503918762827842),(401,1058449279075770522),(405,9372081033455855263945),(410,126457663250626),(412,16643981407),(414,59380205125682),(417,140201558532283),(420,59380540596265),(421,1153060608600146107),(423,1745017),(425,175925820325919),(426,1148549312391143611),(431,14020660539472852377660),(433,8633932013241286017178),(434,62126366728217),(445,16107839691),(446,32039412254177979615526942),(447,8781708644858772078762),(448,9335137985918976737481),(451,140754602803358),(453,127558852403371),(455,13578415989046484197455),(462,13423018071),(465,127007821717699),(473,17047691450),(476,12396716465226540220488),(480,231462634209462),(483,1053912138437353527),(486,14631469219),(488,1148547113099509926),(494,1148521271623344298),(497,1135043461243666541),(506,2031816),(508,2031768),(536,9372022453122037629098),(540,13355929156956256428111),(549,25636626463),(551,140204444623049),(552,6491123774564630644571886808530976),(553,77078208564479684828078267),(563,1612345298024710191),(569,1715923141249335328),(578,59380205019177),(580,7600909841513386893470),(590,563009331076202532),(591,1153060608600088764),(605,16712073328),(611,139104059367485),(626,9408920470160737034395),(634,1657393389933281325),(638,68725651202068),(644,1080992566852632648),(645,1071985916682657955),(647,69825565802551),(658,14094370921041806483550),(659,129758144356522),(662,13208440770560141221967),(679,9445872506202018709708),(700,126454038577239),(713,140754603065503),(724,136355146301539),(734,1603413417128755307),(754,3547457),(755,1035911481138683928),(764,28454961202),(766,17047396447),(768,28253634610),(769,28723396658),(771,3514715),(773,1441214007326761001),(775,495455339551440964),(779,563009331009085466),(782,3285287),(787,59380808998953),(792,572025879401316414),(794,3383643),(795,3416379),(797,126458065797204),(801,3449141),(805,3449189),(807,3449143),(808,13423018070),(809,3383611),(810,3416411),(812,27985199154),(813,15436562518),(814,981901275522916436),(819,1724912746170351648),(837,441385202833874982),(843,4685968442364458041376),(846,3514721),(847,9445872508402115772602),(850,4169459615997909983273),(851,3481957),(856,3481959),(859,3416427),(860,3481963),(861,1153060608600088763),(866,53880096743465),(867,27716763698),(868,1148518522038804630),(869,138554371448988),(873,4169428064409286533161),(881,1148548761762881719),(882,11806425146921314607145),(885,20670013481),(890,136904701452472),(926,1396148323836420118),(931,12215058489),(937,195720318378052),(938,170428463505430),(941,229256563884123),(947,210015244501051),(963,1071986469458370723),(971,1736904),(995,6491123774564630662586285318012960),(1075,2031828),(1077,563012082405703748),(1080,25502392428),(1082,139104127639708),(1083,34156213174254881469030473),(1091,1139541013624758459),(1092,1117025214779031651),(1096,68726054158386),(1097,1153060609002741948),(1099,140754468577483),(1103,1630365194897940522),(1104,1071985917487964323),(1107,9298217480572712231082),(1108,195720318345252),(1109,176487052132411),(1114,169328549183493),(1117,208915598630972),(1118,3383679),(1122,4058747620857481674793),(1125,3416445),(1130,208915598639163),(1136,1062978718233223331),(1137,210015244476471),(1139,1720444883556876335),(1142,3416421),(1143,3416373),(1144,1148554810352296158),(1146,563012083211141161),(1151,1148521271623344282),(1154,196819964190790),(1159,4612100382582213328932),(1163,572025879401291831),(1164,1711499812279394396),(1170,210015244501047),(1173,1153060609002922204),(1177,59380205051945),(1179,25502392412),(1181,175925820317728),(1183,1080992567657349204),(1185,38387453335714659312222246),(1192,563009333626634290),(1194,210015244632151),(1197,1148557009375559900),(1198,1148557009375559868),(1199,210015244476475),(1207,1657386792662171689),(1210,75264413961634528848527526),(1211,1148557009912447198),(1213,1387141674337378324),(1215,172627486793754),(1217,3449191),(1220,4685896363877215911974),(1227,15705358435),(1228,195720318345257),(1229,12483739699),(1233,4685968444563615367218),(1234,1612350796187099206),(1238,25703719004),(1242,62129789820969),(1247,140204444623079),(1249,5213205737435330040287445438906521),(1250,1396148323836420134),(1253,3481969),(1260,4685968447312394436646),(1262,1040435979809480854),(1265,105015575634082),(1267,111230030895653536008077418),(1268,1058450378654703779),(1269,1720444883825385566),(1271,4686036004055584063548),(1272,208915598770267),(1273,855787295844130979),(1275,1711436585461702747),(1277,25502392349),(1282,1878052727767515162),(1283,1139541563380416668),(1286,175926021685273),(1288,1117012562744901725),(1290,17047437407),(1293,1148547113099706558),(1297,140754200355017),(1298,696360),(1308,102815747006615),(1309,140754199961753),(1311,228706942173243),(1315,229255355883570),(1325,13355938164155175510058),(1326,202317723713613),(1330,1558297154224087069),(1335,11806425148020893351983),(1339,4685914397519326462002),(1342,1715931938080702502),(1348,20871659570),(1356,10920981429183024775204),(1358,11437553313642615029798),(1363,8781690619463535542434),(1368,103366643802266),(1369,1144045709810909342),(1374,25502392397),(1377,195720653889581),(1379,8389492777),(1381,136904768413849),(1382,1148544912465576102),(1393,172627285237786),(1395,1148531167496462499),(1396,7600900822769125843102),(1400,138554573168797),(1402,228706942173246),(1407,94909827262544455701856282),(1426,927842140230459543),(1431,1035927976698961979),(1434,1035896641356087355),(1441,8634112170970812768340),(1442,1053968768856744022),(1444,1058450378587398298),(1450,127008559980710),(1456,1148554810351902895),(1460,14227767333),(1465,954863183473573927),(1467,127558852665510),(1471,927846539149631651),(1484,77380144857966262831407275),(1498,1080995317913796767),(1508,10201260072),(1509,15436775526)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2266840 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x3345da81450dc5 0xb6401c80b704ea 0x4a044c009015e 0x27cc0e1811909ca) (w 0xac04482550d92 0x2401480af05b2 0x12044c00501e6 0x1b2c108408b81e6)) (q (w 0x23e4f48b490232 0xb6401480890116 0x71c45340298012 0x47c15b408993d2) (w 0x139408d80128117 0x224015808b11fe 0xb64002807500ba 0x3cc0148009015e))) (q (q (w 0x1600283c3000a 0x1aea004c2051565 0x13c03040138b7e 0x27bc0204029838e) (w 0x2bc2015c07f011a 0x2b9c2a4803111e2 0xf0c15c86cb0056 0x137c14b81c7002e)) (q (w 0xae0798323110e 0x193c013817900d9 0x10450a85b30df2 0x149c2888ae70286) (w 0xa4015817d0f0e 0xf0c07981c70646 0xa615c80050016 0x1c4478801315e1)))) (q (q (q (w 0x14004837f0062 0xb9c02d8283027e 0xa414583c3078a 0x142c079400981e6) (w 0xf0c04740298012 0x1bda015c00901e6 0x238406b8351140a 0x4c43a80410bfa)) (q (w 0x2d2408c80df0056 0xf0c01980f313d2 0x1400480290a22 0x1372009c0790013) (w 0x24058837f060a 0xae07c800a8053 0xaa018c3a3154d 0x2c01880338446))) (q (q (w 0x4405880050063 0x27c090404f8b7e 0x34078804f051e 0x4c0048029038a) (w 0x362cc8875110e 0x1c40188055051d 0x2c4002800d00f6 0x21d42df80110012)) (q (w 0x10c2006c013110e 0x221c002800d09a6 0x278c148400d8b7e 0x25d419a402982c2) (w 0x13c5538032809f 0x1400580710062 0x7c5b440318162 0x1b1c19e86a11152))))) (q (q (q (q (w 0x24400fc22308ee 0x7cc5e5810109be 0x2ac414984d30062 0x46c01480b10046) (w 0xd2c009888710ea 0x2c0048011001a 0xdb41be4033800a 0x7bc20083ff01ce)) (q (w 0x18042fc833d0d1a 0xbd400f8477045e 0x12e40058bcb0066 0x12ec08084df0136) (w 0xd0c1c68977087e 0xa4c269803103e6 0xa405880231562 0x21d420a80050236))) (q (q (w 0xd2c0088013110e 0x1b12006c009001a 0x2c512801388ee 0x8e24a802a803f) (w 0x2c00f80130fa1 0x16fc1aa85ba8027 0x2c421f8a1512ee 0xa5c009401f8012)) (q (w 0x88c01185bf0b42 0x3400280110016 0x3b2009c0090162 0x4bc30981f90222) (w 0xffc04c812d05fa 0x57c32186550802 0x262437c86f70346 0x96449281c10a1e)))) (q (q (q (w 0x15ec02080238446 0x26c002800b04f2 0xa600f80090162 0x2f2c07e88970a9d) (w 0x2c400980290b7e 0x1f42009c00d0012 0x964175821d082e 0x249425d86ff0bca)) (q (w 0xa5c2df8041058e 0x4c20a85a50696 0x26c002800b003e 0x3400880090162) (w 0x2540d381f8801b 0x3140ac840107fe 0x243c32786010c6a 0x96427e86ed0dce))) (q (q (w 0x207c11189370552 0x140058279011a 0x1c64058809b05c6 0x3403f805f0012) (w 0x137c1a8825e8013 0xb8c4d688e2801b 0x26c002800b0082 0x792009c58b0162)) (q (w 0x14e42e18b6108a6 0x25bc3e8401f895a 0x138c4fb86ef1396 0x4c00f80d3104e) (w 0x2441280b10136 0x7e2df80368027 0x24fa009c01300fe 0x11e4287402981a6)))))) (q (q (q (q (q (w 0x209400980410cba 0x2c400480050016 0xae22180228027 0x26c13c857b082e) (w 0x4c05880050016 0x17c03f801f0082 0x7d408a40138026 0xb1c09d830105a2)) (q (w 0x20d43dd889f0206 0xc611188b51066 0xfac30084790f81 0x1adc321809b0062) (w 0x2a7437f85e50dee 0x35c37c864f0446 0x2400880d3006a 0x2c3a385bf0082))) (q (q (w 0x189c3ed4031800a 0x279a019c0c710a6 0x192c4e580ff0b7a 0x1042d586f90df6) (w 0x1fc046800901a6 0x26c0198508806f 0x1400580370032 0xce03f800901a6)) (q (w 0x180423c88f50fb1 0x12ec4f886ed0446 0x2406980050016 0xcaa01bc09b00fe) (w 0xce01980370032 0xe2c079848903a1 0x5e45bb81a500ee 0x1bd425882571286)))) (q (q (q (w 0x34c00980050016 0xf1c02b80410012 0xc40cb82230c02 0x26c009800b000e) (w 0x34c02085ab0df2 0x240198035142a 0x10450a8023000a 0x1400582790af6)) (q (w 0x2401980350136 0x7a41f38508800f 0x1c2df8a230047 0x2400280d30066) (w 0x4420d807e800f 0x238c0204033800e 0x22f4002800b137e 0x1fc019858d0dce))) (q (q (w 0x4a003c0070022 0x1e003809b0786 0xbac10e84e10fb1 0x65c2c38257058e) (w 0x1bfc2f282970062 0xd404d84430b56 0x16fc020801101a6 0x10d42cf80050016)) (q (w 0x1fc26f80130266 0xce00480070432 0x36405382590469 0x88c15982970062) (w 0x110c2d586f90c86 0x4406980350136 0x1400585bf0082 0x4cc21a859f0afe))))) (q (q (q (q (w 0x86403f84df0026 0x12c40218009000e 0xac02040138066 0x168404d84150b7e) (w 0x86403f80350b4a 0x1400582790af6 0x4c00384df0012 0x15e420d82f6800f)) (q (w 0x20c400480190136 0x4e008807f000e 0x4c02082c70c61 0x139c002800b01f6) (w 0x1c424801100fe 0x26d43eb40138012 0x212400980d31096 0x6a2009c0070012))) (q (q (w 0xf3c01a809b0446 0x1f4c43b87090fb2 0x4c002800b0d4a 0xae0048007132e) (w 0x7bc31a84f5008d 0xd64435822d0d72 0x6a437786e70d7e 0x7ec3ad82e10836)) (q (w 0xac03f81d90036 0x1f4c3ec870910ee 0x1400586a50256 0xf3c0048007132e) (w 0x2406984bb0026 0x88c46282888037 0x265c002800b0036 0x240698013000e)))) (q (q (q (w 0x864227825a8027 0x6e008807f0012 0x245c015c3c30135 0x2c1f3801b0082) (w 0x1fc0048219000a 0x1f4a00dc0130022 0x1fc10c801b158e 0x4e00480130022)) (q (w 0xc2200dc3370f2e 0x1be4028864f047e 0x11342d78a7700be 0x1041638b43168a) (w 0x1c4cb80050016 0x4c058809b0012 0x34c1f081e88063 0x2402f807f0022))) (q (q (w 0x2400880288067 0xb8c22782de8053 0x2dcc406802900fe 0x6c01880331046) (w 0x2c400380050012 0x14cc0ad40058026 0xea003c00511e2 0x1942004c0050b7e)) (q (w 0x141d94013873a 0x132c0d984c88037 0xc600c809a8053 0x1bb2019ca3b0025) (w 0x8642ca80358782 0x141548033000e 0x26c20d85c3089e 0x1e008807f0032))))))) (q (q (q (q (q (q (w 0x94046801d147d 0x1c0208033800a 0x1fa003c01100fe 0x26fc02080110066) (w 0x9ac3e74007800e 0x16fc03f820f07ce 0x1c0098a3b032e 0x8541f5819c8023)) (q (w 0xaa400389190dda 0x12ec20d820f000a 0x4a451185bf00fe 0x1c00c809b0022) (w 0xd9441a40118036 0x1401287bb0fa6 0xfac2f34013800e 0x4c0088005004a))) (q (q (w 0x202009c0131792 0x624157803f09ea 0x18042408483025e 0x5dc07480eb044a) (w 0x192c1f38a650802 0x18d437789cb0dda 0x1401288d50dce 0x1c0cb820f0836)) (q (w 0x1fc59a807f011a 0x6c00c809b0b7e 0x4c5658a3b032e 0x1c00280250022) (w 0x209c09287d08023 0xaec003805f0836 0x440058005004a 0xaa401a88ba8027)))) (q (q (q (w 0x1d52019c011000a 0xd623b82bb1512 0x125432d83e10c75 0x7c00d4037800a) (w 0x64009809a803f 0x7c03f40138036 0xdc5e540138026 0xbc0dc40138026)) (q (w 0x1a2c06186ad030e 0x1c2423b80350cb2 0x144412c86d30fa6 0xe1c14b81230b26) (w 0x16fc0048073093e 0x1c25d80131336 0x2c24a8005004a 0xcc03f40098022))) (q (q (w 0x6404d84950012 0x1f5c455860a8013 0x9400884bb165e 0x260048007000a) (w 0x7cc51180d30045 0x198400e807f0b7e 0x1401280070022 0x11e403e40138012)) (q (w 0x7cc34f87d9082a 0x266c00380250b7e 0x1c240958009000a 0x2600c809b0022) (w 0x185c12f847d02cd 0x1fc155841b1122 0x1c2410d82170012 0xd4c37282eb0256))))) (q (q (q (q (w 0x26c4cd82990026 0x12ec00582590576 0x1401280110032 0x49a002c01b000e) (w 0x201c42a80eb01ca 0x49a003c0050e62 0x42c14a40098452 0x4651c800b851a)) (q (w 0xd8c0e5805902e1 0x6e00288668027 0xb644ee801d81e6 0x1264016884e803f) (w 0x1b5c36e88cb0d62 0xd7a011c9970afa 0x8c42a884d14fa 0xa5c0a086e30a22))) (q (q (w 0x5944f9800b052a 0x26c00f819b132e 0x95c12a81790032 0x2e00282d904a2) (w 0x4e1b180130169 0xc1c0248005059d 0x45c56683cd07b6 0x4f40b8811b15d2)) (q (w 0x4c01c801102c6 0x2e00c82d90016 0x1bb4325817300c5 0x21841f187dd0b1e) (w 0x2c14782970092 0x1b8a005c00505b2 0xb64084820b03d6 0x46005801900f6)))) (q (q (q (w 0xa5405281190029 0x9543648207051a 0x6400580770022 0x4c445d400b85b2) (w 0x26c2e088610536 0x4600287dd0032 0x44067800f1099 0x3e00287dd04f2)) (q (w 0x36450800d0f0d 0x47c15a81df140d 0x170449580450a66 0x72008c4fb12ba) (w 0x26c2998339001a 0x4443080191422 0x201a006c049000a 0x140068049001e))) (q (q (w 0x112c06e809c801b 0x4600284b4801f 0x1f12009c0051099 0x144144015800a) (w 0x7600288368033 0x171a00fc00510c1 0x1442d4023800a 0xb600287f2804b)) (q (w 0x172a017c00510a9 0x143984033800a 0xde00287dc806b 0xfe201cc0051111) (w 0x141fa403b800a 0x106002816e807f 0xf8a021c00515fd 0x140c94045800a)))))) (q (q (q (q (q (w 0x14600285a8809f 0x13202ac0050671 0x1405f404d800a 0x15e29d810e800b) (w 0x3da010c021053d 0x73c15040018002 0x16e1fd836880b3 0x162000c2270001)) (q (w 0x157c0e9815703da 0x132444f843914ba 0x195435b86c1091a 0x183c356898311da) (w 0x10741374059934a 0x1384012405d8832 0x8c4003405f805e 0xf3c00d40078272))) (q (q (w 0x224c026895a80c3 0x137c2e080610032 0x257a026c05f008a 0x4d409c805f8dee) (w 0x9f425f89a280c7 0x11e411280630c6e 0x18e09a81390582 0x100c07480e502f5)) (q (w 0x1b6294852b097a 0x1e20080071345 0x1c606d80e9080d 0x12f4036841d00d2) (w 0x195422185290a56 0x101c13d806280db 0x195413c8479099e 0x13a4275806d0d6e)))) (q (q (q (w 0x4d42218035005e 0xa5c1404063809a 0x1c20a83fd0b4a 0x195403680630986) (w 0x11e401a84df0c6e 0x11401784eb09d2 0x4d416082790886 0x13409a805f009a)) (q (w 0x2b426383fe800f 0x110c180806901b6 0x18e132803680bf 0x19542f2803500be) (w 0x137c2d786f70dfe 0x7c202fc1350886 0x1a4432185e512f6 0xa9c08283ff0d1a))) (q (q (w 0x18e4032841d029a 0x17c165824700c6 0x13ac27484e1006a 0x14ac29480450886) (w 0xbc25e804d026a 0x2ac19b803e80bf 0x195434c86f708ea 0x19420e814d0806)) (q (w 0x110c01a82cb048e 0x1b625e81350a56 0x1ce221865515e9 0x18c06d85e50159) (w 0x169403486ff052e 0x100c20a841d0b5e 0x12f402f806d00e6 0xd426f85290a56))))) (q (q (q (q (w 0xbc27584e909c2 0x11402681350886 0x16c4031866680bf 0xa5c06d82cb0296) (w 0x105420e85a500d2 0x1142036c443006a 0xcfc247806302e6 0x1a742f2826d08ea)) (q (w 0x1be437e86ff0c96 0x36c165814b0b62 0xd404180690c7a 0x1ce26f806d0886) (w 0x4d422180e10801 0xa9c0b987c680ef 0x1a041dc833f091e 0x1dc03580870c7a))) (q (q (w 0x195434e85e508ea 0x1bdc37e86ff0c96 0x4d422185b10df2 0xee434b406b829a) (w 0x1a0409a801d07ce 0x53403582cb010e 0x11e426f806d00e6 0xbc27584e909c2)) (q (w 0x11402681350886 0x5340a5817a80d7 0x1ae02f806a80db 0x16ac37b865507fd) (w 0x1ce01783590886 0x55c119803d0471 0x18cc0db8003044e 0x21404182970c1a)))) (q (q (q (w 0x1cc20a841d0b4a 0x1bdc32186b7099e 0x1ac1ac85ab0df2 0x13a423c803509be) (w 0x4d4221802f09d6 0x17c0228007009a 0x101c17286008007 0x24300403d80ce)) (q (w 0x116068803a8013 0x21430a80090079 0x190c23c80010602 0x1be4017803500c6) (w 0x1bdc32a86ff0bca 0x4d422182c90b62 0x1c02f8003008a 0xbc02684eb09d2))) (q (q (w 0x603080190056 0x88c09c800b0059 0x6bc099828c8007 0x11ca003c36b14b6) (w 0x132a004c9fb0852 0x401a84c90182 0x144c02c400b8972 0xd401780010026)) (q (w 0x24c0594019932e 0x4744da8036807b 0xac2022c025005e 0xe627d850f0072) (w 0x12941c08133026d 0x11402b84af00b6 0x3cc03a8017032a 0xac028850f005a)))))))) (q (q (q (q (q (q (w 0x11601f85fd069e 0x1be43258999006d 0xbc022801313d6 0x1162fe834f0002) (w 0x2dfc20380df1691 0x2384293802d06a2 0x1bdc27d80390caa 0x1aec29281c70066)) (q (w 0x3cc015834f008a 0x4e2015c0410bfa 0xae024802b0096 0x1adc3a980070625) (w 0x44c0c5400791da 0x1c35686bf009e 0x62416c866b0c32 0x89c114802d01de))) (q (q (w 0x423b80350446 0x940098513136a 0x5540234007805e 0x7bc346804f0412) (w 0x1ab435f86a70d72 0x291c2fc8601067a 0x144c1938325000e 0xd4000802f0032)) (q (w 0x4c23b8031004a 0xb42428036800f 0x27745668b248033 0xec00c82d9032a) (w 0xd3c028800101e6 0x74003802b04e2 0xac0b483cf069e 0x9a003c03f066e)))) (q (q (q (w 0xd1200cc0750332 0xc5c470837b0022 0x15240998887066a 0x5c0b481bd07ba) (w 0x5cc17c4011838e 0xe941e8803702f2 0x228401682b90686 0x150c03181bd0a16)) (q (w 0x5c0088018802f 0xfc003834f004a 0x1e015816901e6 0x49c010851700e1) (w 0xbc00080350016 0x25fc15f84068017 0x299401a800b01d6 0x1464014400b805e))) (q (q (w 0x4017800b00ce 0x1545328025006a 0x1bac01b400b8062 0x1c09c88ef0023) (w 0x11bc00240178092 0xa64017813900aa 0x1832002c21b0272 0x8ac01e818d0c3a)) (q (w 0x8d4119816d005a 0x6624a8225079e 0x135c50385991385 0x10c13e80df035e) (w 0x150c00c863f0ca6 0x5410b8005019e 0x283417583010292 0xb415d86e51276))))) (q (q (q (q (w 0x193414c82250062 0x4e400b866106a6 0x16024802b000e 0x4e200ac2bd14dd) (w 0x4540da40118022 0x15453280350016 0x2e01780010062 0x5d410d81b103b5)) (q (w 0xa64000802f0016 0x2e35c86a7004a 0x95200cc173006d 0x5e450d8b550546) (w 0xdc3058a990572 0x18d400580198032 0x44322863f0ca6 0xa640128005002a))) (q (q (w 0x5c33083530c46 0x12401580070272 0x44998036800b 0x1c09c8005001a) (w 0x72002c02b0092 0x1cf44e281070186 0x125401a802d0dca 0xa640068025002a)) (q (w 0x3401280190272 0x14028847d08f6 0x5c311864d0cc2 0xac00380490272) (w 0xffa002c04900c6 0x159402e826f06da 0x1afc356833d071e 0x11dc30186070cb2)))) (q (q (q (w 0xabc19389048017 0x13bc1248069013a 0x2b8a005c1ab0016 0x1ab4005401181d2) (w 0x99a005c4770cb2 0x614021832514ba 0x2c15e84670a3e 0x1a9c53280111586)) (q (w 0x1ab435f86070cae 0x196430186010bf2 0xd4012801d00aa 0x4e414c82250062) (w 0x4c23b802b000e 0xda005c049000a 0x2c00680010692 0x12409c80050026))) (q (q (w 0x432002c02b000e 0x1400d4007844e 0x141128002800b 0xb345cc81dc8007) (w 0x135c26a80a9095e 0x2e26f82190a62 0x8a008c005003d 0x27ec0344005800a)) (q (w 0x84a00ac2ad157a 0x2437883b10bca 0x36c2888065002a 0x239c2d5800f00da) (w 0x13e426f844b00de 0x109c4a8400989ee 0xbcc192806d000e 0x87c4c185e500a6)))))) (q (q (q (w 0x1bb4378817502da 0x2b1c438849d0c72 0x374004800f01aa 0x155c037844b124a) (w 0xb144ec400788ee 0x2b406d82c90a5e 0x232c2f2852d002a 0x1be437b86ff1306)) (q (w 0x2003c477000e 0xda004c4df012e 0x144409c8009158e 0x4d400889550ece) (w 0x4c00e8055000a 0x232c005858e8013 0x1c00980090dee 0x4d401a8055003a))) (q (w 0x1402480110552 0x941358036800b 0x1240028011000f 0x106c0018950800b) (w 0x3400080110062 0x124002800d00a2 0x18c0248011000e 0x92)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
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
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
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
  have u41 := (R u105 Z2064 105)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2266840 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4084,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1132,(R (R Z2299 u41 41) u61 61),Z3386⟩,⟨(R u7 (R u6 Z316 6) 7),(R Z1452 u61 61),(R u57 Z2502 57),Z3696⟩,⟨Z633,(R u65 Z1679 65),Z2787,Z3900⟩,⟨Z905,(R u70 Z1944 70),(R (R (R Z3099 u108 108) u122 122) u123 123),Z3985⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4114,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R (R Z1210 u84 84) u96 96),Z2339,Z3508⟩,⟨(R u65 Z405 65),(R u26 Z1488 26),Z2639,Z3775⟩,⟨Z682,Z1749,Z2814,Z3921⟩,⟨Z952,(R u71 Z1993 71),(R (R Z3206 u122 122) u125 125),Z4007⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4136,(R Z188 u84 84),(R Z188 u84 84)⟩,Z1339,(R u48 Z2383 48),Z3564⟩,⟨Z484,(R u32 Z1538 32),Z2707,Z3828⟩,⟨(R u71 Z727 71),Z1812,Z2841,Z3943⟩,⟨Z1041,(R Z2062 u112 112),Z3292,Z4027⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4165,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u32 Z1380 32),(R (R Z2433 u107 107) u112 112),Z3615⟩,⟨Z584,Z1579,(R u50 Z2754 50),Z3864⟩,⟨(R u1 Z811 1),Z1892,(R Z2883 u64 64),Z3967⟩,⟨(R u70 Z1093 70),(R u48 (R u44 Z2224 44) 48),Z3333,(R Z4047 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4088,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1150 71),Z2306,Z3412⟩,⟨(R u71 (R u70 Z342 70) 71),Z1462,(R u50 Z2551 50),Z3733⟩,⟨(R u6 Z644 6),(R u50 Z1699 50),(R Z2800 u114 114),(R Z3905 u84 84)⟩,⟨Z916,(R u70 Z1951 70),(R (R Z3103 u108 108) u123 123),Z3991⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4120,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u57 (R u26 Z1226 26) 57),(R u48 Z2345 48),Z3515⟩,⟨(R u26 Z424 26),(R u32 (R u26 Z1494 26) 32),(R Z2645 u123 123),Z3783⟩,⟨(R u7 Z694 7),Z1768,Z2820,Z3929⟩,⟨(R Z975 u52 52),(R u71 Z2000 71),Z3231,Z4011⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4153,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1347 u59 59),(R u48 Z2390 48),Z3570⟩,⟨Z503,(R u32 Z1543 32),(R Z2721 u61 61),Z3835⟩,⟨Z739,Z1848,Z2846,Z3949⟩,⟨(R Z1051 u69 69),(R u121 (R u105 Z2107 105) 121),(R (R Z3314 u96 96) u112 112),Z4031⟩⟩,⟨⟨(R u7 Z297 7),(R u32 (R u26 Z1388 26) 32),(R u48 (R u44 Z2442 44) 48),Z3620⟩,⟨Z596,(R u32 Z1589 32),(R u50 Z2759 50),Z3874⟩,⟨Z845,(R Z1904 u69 69),Z2887,Z3971⟩,⟨(R u70 Z1102 70),(R u48 (R u44 Z2229 44) 48),Z3351,(R Z4067 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4104,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1156 71),(R u105 Z2320 105),Z3443⟩,⟨Z368,(R Z1478 u125 125),(R (R u50 Z2566 50) u58 58),Z3741⟩,⟨(R u6 Z651 6),(R u50 Z1710 50),Z2806,Z3911⟩,⟨Z935,(R u7 Z1967 7),(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z3995 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4126 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u57 Z1234 57),Z2363,Z3522⟩,⟨(R u26 Z440 26),Z1516,Z2681,Z3789⟩,⟨(R u7 Z701 7),Z1784,Z2833,Z3933⟩,⟨Z1013,Z2011,(R (R Z3236 u59 59) u64 64),(R Z4015 u84 84)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4157,(R u70 Z272 70),(R u70 Z272 70)⟩,(R (R Z1371 u89 89) u123 123),Z2398,Z3577⟩,⟨Z527,Z1553,Z2729,Z3841⟩,⟨(R (R Z789 u96 96) u112 112),Z1852,Z2855,Z3955⟩,⟨(R u6 Z1063 6),(R u44 Z2128 44),Z3319,(R Z4037 u84 84)⟩⟩,⟨⟨(R u71 Z308 71),(R u32 Z1392 32),(R u48 Z2450 48),Z3644⟩,⟨Z609,(R (R u32 Z1612 32) u64 64),(R u50 Z2766 50),Z3879⟩,⟨(R u50 Z858 50),(R u6 Z1920 6),Z2908,Z3975⟩,⟨(R u7 Z1118 7),(R u48 (R u44 Z2235 44) 48),Z3373,Z4073⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4110,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u32 Z1174 32),(R u48 Z2331 48),Z3500⟩,⟨(R u1 Z379 1),(R u32 (R u26 Z1482 26) 32),(R (R Z2616 u52 52) u59 59),Z3759⟩,⟨(R u70 Z667 70),(R Z1742 u114 114),Z2810,Z3917⟩,⟨(R Z945 u84 84),(R u7 Z1976 7),Z3198,Z4003⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4130 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R u26 Z1294 26) u58 58),(R Z2377 u112 112),Z3545⟩,⟨(R Z472 u90 90),Z1534,Z2700,Z3806⟩,⟨(R u71 Z720 71),Z1800,Z2837,Z3937⟩,⟨(R Z1027 u5 5),Z2034,(R (R Z3259 u123 123) u125 125),Z4021⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4161,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u32 (R u26 Z1376 26) 32),Z2424,Z3596⟩,⟨(R Z577 u108 108),Z1573,(R Z2750 u125 125),Z3860⟩,⟨(R u1 Z802 1),Z1866,Z2862,(R Z3959 u107 107)⟩,⟨(R u6 Z1074 6),Z2161,Z3325,(R Z4043 u84 84)⟩⟩,⟨⟨(R u71 Z312 71),Z1428,(R u57 (R u50 Z2493 50) 57),Z3670⟩,⟨Z625,(R u1 Z1647 1),(R u50 Z2771 50),Z3883⟩,⟨Z898,Z1926,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),Z3979⟩,⟨(R u7 Z1126 7),(R u48 (R u44 Z2242 44) 48),Z3380,Z4078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4085,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1139 71),(R Z2300 u61 61),Z3388⟩,⟨(R u7 (R u6 Z317 6) 7),(R Z1453 u61 61),(R u57 Z2503 57),Z3710⟩,⟨(R u6 Z635 6),(R u105 (R u65 Z1681 65) 105),Z2788,Z3902⟩,⟨Z907,(R u70 Z1946 70),(R (R Z3100 u122 122) u123 123),Z3986⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4117,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u57 (R u26 Z1220 26) 57),(R u48 Z2340 48),Z3509⟩,⟨(R u105 (R u65 Z409 65) 105),Z1490,(R (R Z2641 u113 113) u123 123),Z3776⟩,⟨Z686,Z1754,Z2815,Z3922⟩,⟨Z972,(R u71 Z1994 71),(R (R Z3207 u122 122) u125 125),Z4008⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4137,(R Z190 u84 84),(R Z190 u84 84)⟩,(R Z1344 u59 59),(R u48 Z2385 48),Z3566⟩,⟨Z490,(R u32 Z1539 32),Z2710,Z3829⟩,⟨(R u71 Z729 71),(R u44 Z1814 44),Z2843,Z3944⟩,⟨Z1043,(R u121 (R u105 Z2096 105) 121),Z3295,Z4028⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4166,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u32 Z1381 32),(R u48 (R u44 Z2436 44) 48),Z3616⟩,⟨Z587,(R Z1581 u96 96),Z2755,Z3866⟩,⟨(R u65 Z824 65),Z1895,(R (R Z2884 u52 52) u64 64),Z3968⟩,⟨(R u70 Z1097 70),(R u44 Z2225 44),Z3335,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4089,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1152 71),(R u105 Z2307 105),Z3415⟩,⟨(R u71 (R u70 Z343 70) 71),Z1468,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3735⟩,⟨(R u6 Z647 6),(R u50 Z1701 50),(R Z2801 u114 114),(R Z3906 u84 84)⟩,⟨Z919,Z1952,Z3158,Z3992⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4121,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u57 Z1229 57),Z2348,Z3517⟩,⟨(R u26 Z431 26),(R u32 Z1496 32),(R (R Z2646 u113 113) u123 123),Z3784⟩,⟨(R u7 Z695 7),Z1769,Z2821,Z3930⟩,⟨(R Z976 u52 52),(R u71 Z2002 71),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4012⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4154,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1353,(R u48 Z2392 48),Z3572⟩,⟨Z506,(R u32 Z1544 32),(R Z2722 u61 61),Z3837⟩,⟨(R u48 (R u32 Z749 32) 48),(R Z1849 u108 108),Z2847,Z3950⟩,⟨(R Z1053 u69 69),(R u121 (R u105 Z2109 105) 121),(R (R Z3315 u96 96) u112 112),(R Z4033 u84 84)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u26 Z1389 26),(R u48 Z2444 48),Z3632⟩,⟨Z599,(R (R u32 Z1609 32) u64 64),(R u50 Z2760 50),Z3875⟩,⟨(R u26 Z847 26),Z1905,Z2893,Z3972⟩,⟨(R u70 Z1103 70),(R u48 (R u44 Z2230 44) 48),Z3352,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4107,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1163,(R Z2326 u125 125),Z3445⟩,⟨(R u1 Z370 1),(R (R Z1479 u89 89) u125 125),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3742⟩,⟨(R u6 Z653 6),Z1715,Z2807,Z3912⟩,⟨Z937,(R u7 Z1968 7),(R (R Z3182 u61 61) u64 64),(R Z3996 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4127 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R u26 Z1291 26) u58 58),Z2365,Z3524⟩,⟨Z443,Z1517,Z2690,Z3792⟩,⟨(R u7 Z706 7),(R Z1794 u107 107),Z2834,Z3934⟩,⟨Z1019,(R u48 Z2019 48),(R (R Z3237 u59 59) u61 61),Z4017⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4158,(R u70 Z273 70),(R u70 Z273 70)⟩,(R (R Z1372 u89 89) u123 123),Z2399,Z3589⟩,⟨(R u44 Z542 44),Z1560,Z2730,Z3854⟩,⟨Z792,Z1853,Z2856,Z3956⟩,⟨(R u6 Z1067 6),(R u44 Z2132 44),Z3320,(R (R Z4038 u84 84) u107 107)⟩⟩,⟨⟨(R u71 Z309 71),(R u32 Z1393 32),(R u48 (R u44 Z2453 44) 48),Z3645⟩,⟨Z612,(R (R u32 Z1613 32) u64 64),Z2767,Z3880⟩,⟨(R u50 (R u26 Z860 26) 50),(R u6 Z1923 6),Z2909,Z3976⟩,⟨(R u7 Z1120 7),(R u48 (R u44 Z2236 44) 48),Z3375,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4111,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u32 Z1178 32),(R u48 Z2332 48),Z3501⟩,⟨(R Z391 u41 41),(R u32 Z1485 32),(R (R Z2618 u52 52) u59 59),Z3761⟩,⟨(R u70 Z668 70),(R Z1743 u114 114),Z2811,Z3918⟩,⟨(R Z947 u84 84),(R u7 Z1978 7),Z3199,Z4004⟩⟩,⟨⟨⟨Z141,(R Z4131 u107 107),Z141,Z141⟩,(R (R u26 Z1295 26) u58 58),(R Z2379 u112 112),Z3548⟩,⟨Z474,(R u32 Z1535 32),Z2701,Z3823⟩,⟨(R u71 Z721 71),Z1803,Z2838,Z3938⟩,⟨Z1035,Z2049,(R (R Z3260 u123 123) u125 125),(R Z4022 u107 107)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4162,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u26 Z1377 26),(R (R Z2429 u107 107) u112 112),Z3610⟩,⟨(R Z578 u108 108),Z1575,(R (R Z2751 u113 113) u125 125),Z3861⟩,⟨(R u1 Z804 1),Z1869,Z2863,(R Z3960 u107 107)⟩,⟨Z1079,(R (R Z2169 u108 108) u122 122),Z3327,(R Z4044 u84 84)⟩⟩,⟨⟨(R u71 Z313 71),Z1436,(R u57 (R u50 Z2496 50) 57),Z3672⟩,⟨(R Z627 u69 69),(R u1 Z1653 1),Z2781,Z3884⟩,⟨Z900,(R u70 Z1935 70),Z3052,Z3980⟩,⟨(R u7 Z1127 7),Z2276,Z3382,Z4079⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4086,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1144 71),(R (R Z2301 u41 41) u61 61),Z3390⟩,⟨(R u7 (R u6 Z318 6) 7),Z1456,(R u57 Z2505 57),Z3716⟩,⟨(R u6 Z638 6),(R u105 (R u65 Z1684 65) 105),Z2793,Z3903⟩,⟨Z911,(R u70 Z1949 70),(R (R (R Z3101 u108 108) u122 122) u123 123),Z3987⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4118,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u57 (R u26 Z1223 26) 57),(R u48 Z2341 48),Z3510⟩,⟨(R u105 (R u65 Z412 65) 105),(R u32 (R u26 Z1492 26) 32),(R (R Z2642 u113 113) u123 123),Z3778⟩,⟨(R u7 Z688 7),Z1760,Z2817,Z3927⟩,⟨(R Z973 u52 52),(R u71 Z1997 71),(R (R Z3209 u122 122) u125 125),Z4009⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4138,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1345 u59 59),(R u48 Z2386 48),Z3568⟩,⟨Z493,(R u32 Z1540 32),Z2712,Z3830⟩,⟨(R u71 Z730 71),(R Z1846 u108 108),Z2844,(R Z3945 u84 84)⟩,⟨Z1045,(R u121 (R u105 Z2098 105) 121),Z3301,Z4029⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4167,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u32 (R u26 Z1386 26) 32),(R u48 Z2437 48),Z3617⟩,⟨Z590,(R Z1584 u96 96),Z2757,Z3868⟩,⟨(R u65 Z830 65),(R Z1900 u69 69),(R (R Z2885 u52 52) u64 64),Z3969⟩,⟨(R u70 Z1099 70),(R u44 Z2227 44),Z3339,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4102,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1153 71),(R u105 Z2309 105),Z3417⟩,⟨(R u71 (R u70 Z344 70) 71),(R (R Z1476 u89 89) u125 125),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3737⟩,⟨(R u6 Z648 6),(R u50 Z1705 50),(R Z2802 u114 114),Z3909⟩,⟨Z921,Z1958,(R (R (R Z3179 u58 58) u61 61) u64 64),Z3993⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4122,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u57 Z1231 57),Z2354,Z3519⟩,⟨(R u26 Z433 26),(R u26 Z1499 26),Z2678,Z3786⟩,⟨(R u7 Z697 7),Z1775,Z2823,Z3931⟩,⟨(R Z977 u52 52),(R u71 Z2003 71),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4013⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4155,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1365,Z2394,Z3574⟩,⟨(R Z522 u107 107),Z1549,(R Z2725 u61 61),Z3839⟩,⟨(R u48 (R u32 Z755 32) 48),(R Z1850 u108 108),Z2849,Z3951⟩,⟨Z1057,(R (R u105 Z2112 105) u107 107),Z3317,(R Z4034 u84 84)⟩⟩,⟨⟨(R u71 Z301 71),(R u26 Z1390 26),(R u48 (R u44 Z2446 44) 48),Z3633⟩,⟨(R Z601 u5 5),(R (R u32 Z1610 32) u64 64),(R u50 Z2764 50),Z3876⟩,⟨(R u50 (R u26 Z854 26) 50),(R u6 Z1912 6),Z2906,Z3973⟩,⟨(R u7 Z1113 7),(R u44 Z2232 44),Z3353,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4108,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u32 Z1168 32),Z2329,Z3446⟩,⟨(R u1 Z373 1),(R (R Z1480 u89 89) u125 125),Z2594,Z3756⟩,⟨Z656,Z1721,Z2808,Z3915⟩,⟨Z939,(R u7 Z1971 7),(R (R Z3183 u58 58) u61 61),Z3997⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4128 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R u26 Z1292 26) u58 58),Z2372,Z3531⟩,⟨Z460,(R (R Z1528 u90 90) u96 96),(R (R Z2695 u84 84) u114 114),Z3801⟩,⟨(R u71 Z714 71),(R Z1798 u107 107),Z2835,Z3935⟩,⟨Z1022,(R u48 Z2025 48),Z3246,Z4018⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4159,(R u70 Z274 70),(R u70 Z274 70)⟩,(R (R Z1374 u89 89) u123 123),Z2401,Z3591⟩,⟨(R u44 Z543 44),Z1571,(R (R Z2747 u113 113) u125 125),Z3858⟩,⟨(R u1 Z795 1),Z1854,Z2857,Z3957⟩,⟨(R u6 Z1069 6),Z2135,Z3321,(R Z4039 u84 84)⟩⟩,⟨⟨(R u71 Z310 71),Z1411,(R (R u48 Z2459 48) u64 64),Z3651⟩,⟨Z616,Z1640,Z2768,Z3881⟩,⟨(R u50 (R u26 Z863 26) 50),(R u6 Z1924 6),Z2910,Z3977⟩,⟨(R u7 Z1122 7),(R u48 (R u44 Z2240 44) 48),Z3376,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4112,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u32 Z1181 32),(R u48 Z2333 48),Z3503⟩,⟨(R u65 Z396 65),(R u26 Z1486 26),Z2626,Z3762⟩,⟨(R u70 Z670 70),(R Z1744 u114 114),Z2812,(R Z3919 u107 107)⟩,⟨(R Z948 u84 84),(R u71 Z1988 71),Z3200,Z4005⟩⟩,⟨⟨⟨Z161,Z4134,Z161,Z161⟩,Z1322,(R Z2381 u112 112),Z3550⟩,⟨Z478,(R u32 Z1536 32),Z2703,Z3826⟩,⟨(R u71 Z723 71),(R u44 Z1804 44),Z2839,Z3940⟩,⟨Z1037,(R Z2059 u112 112),(R (R Z3263 u123 123) u125 125),Z4023⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4163,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u26 Z1378 26),(R (R Z2430 u107 107) u112 112),Z3613⟩,⟨(R Z579 u108 108),Z1576,(R (R Z2752 u113 113) u125 125),Z3862⟩,⟨(R u1 Z806 1),(R Z1875 u5 5),(R (R Z2880 u52 52) u64 64),Z3961⟩,⟨(R u70 Z1086 70),(R u44 Z2175 44),Z3328,(R Z4045 u84 84)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z1450 u61 61),(R u57 (R u50 Z2497 50) 57),Z3689⟩,⟨(R Z628 u69 69),(R u1 Z1659 1),Z2782,Z3885⟩,⟨Z902,(R u70 Z1940 70),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R Z3981 u84 84)⟩,⟨(R u7 Z1129 7),Z2285,Z3384,(R Z4080 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4087,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1148 71),(R (R Z2302 u41 41) u61 61),Z3408⟩,⟨(R u7 (R u6 Z319 6) 7),Z1457,(R u50 Z2548 50),Z3719⟩,⟨(R u6 Z642 6),Z1693,Z2794,Z3904⟩,⟨Z913,(R u70 Z1950 70),(R (R (R Z3102 u108 108) u122 122) u123 123),Z3988⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4119,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u57 (R u26 Z1225 26) 57),(R u48 Z2343 48),Z3512⟩,⟨Z421,(R u32 (R u26 Z1493 26) 32),(R (R Z2644 u113 113) u123 123),Z3780⟩,⟨(R u7 Z691 7),Z1763,Z2818,Z3928⟩,⟨(R Z974 u52 52),(R u71 Z1999 71),Z3211,Z4010⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4139,(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z1346 u59 59),(R u48 Z2388 48),Z3569⟩,⟨Z495,(R u32 Z1541 32),Z2713,Z3833⟩,⟨(R u71 Z732 71),(R Z1847 u108 108),Z2845,(R Z3946 u84 84)⟩,⟨Z1048,(R u121 (R u105 Z2100 105) 121),(R (R Z3313 u96 96) u112 112),Z4030⟩⟩,⟨⟨(R u7 Z295 7),(R u32 (R u26 Z1387 26) 32),(R u48 Z2439 48),Z3619⟩,⟨Z593,(R Z1585 u96 96),(R u50 Z2758 50),Z3873⟩,⟨(R (R Z840 u89 89) u113 113),(R Z1901 u69 69),Z2886,Z3970⟩,⟨(R u70 Z1100 70),(R u48 (R u44 Z2228 44) 48),Z3341,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4103 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1155 71),(R u105 Z2315 105),Z3427⟩,⟨(R u71 (R u70 Z345 70) 71),(R (R Z1477 u89 89) u125 125),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3739⟩,⟨(R u6 Z650 6),(R u50 Z1707 50),(R Z2805 u114 114),Z3910⟩,⟨Z924,(R u7 Z1965 7),(R (R (R Z3180 u58 58) u61 61) u64 64),Z3994⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4123 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u57 Z1232 57),Z2361,Z3521⟩,⟨(R u26 Z437 26),(R u26 Z1500 26),Z2679,Z3787⟩,⟨(R u7 Z700 7),Z1778,Z2824,Z3932⟩,⟨Z1004,(R u71 Z2004 71),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4014⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4156,(R u70 Z271 70),(R u70 Z271 70)⟩,(R (R Z1370 u89 89) u123 123),Z2396,Z3575⟩,⟨(R Z526 u107 107),Z1550,(R Z2726 u61 61),Z3840⟩,⟨(R u48 (R u32 Z758 32) 48),(R Z1851 u108 108),Z2850,Z3952⟩,⟨(R u6 Z1060 6),Z2117,Z3318,(R Z4036 u84 84)⟩⟩,⟨⟨(R u71 Z303 71),(R u26 Z1391 26),(R u48 (R u44 Z2448 44) 48),Z3641⟩,⟨(R Z602 u5 5),(R (R u32 Z1611 32) u64 64),(R u50 Z2765 50),Z3877⟩,⟨(R u26 Z856 26),(R u6 Z1915 6),Z2907,Z3974⟩,⟨(R u7 Z1116 7),(R u48 (R u44 Z2234 44) 48),Z3372,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4109,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u32 Z1172 32),(R u48 Z2330 48),Z3454⟩,⟨(R u1 Z376 1),Z1481,(R (R Z2615 u52 52) u59 59),Z3758⟩,⟨(R u70 Z664 70),Z1730,Z2809,Z3916⟩,⟨Z942,(R u7 Z1974 7),(R (R Z3184 u58 58) u64 64),Z3998⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4129 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R u26 Z1293 26) u58 58),Z2374,Z3543⟩,⟨(R Z468 u90 90),(R (R Z1533 u90 90) u96 96),(R (R Z2696 u84 84) u114 114),Z3803⟩,⟨(R u71 Z717 71),Z1799,Z2836,Z3936⟩,⟨(R Z1025 u5 5),(R u48 Z2028 48),(R (R Z3258 u123 123) u125 125),Z4020⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4160,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1375,Z2422,Z3593⟩,⟨(R Z575 u108 108),Z1572,(R (R Z2748 u113 113) u125 125),Z3859⟩,⟨(R u1 Z798 1),Z1860,Z2859,Z3958⟩,⟨(R u6 Z1073 6),(R (R Z2142 u41 41) u58 58),Z3323,(R Z4042 u84 84)⟩⟩,⟨⟨(R u71 Z311 71),(R (R (R Z1422 u84 84) u90 90) u96 96),(R u57 (R u50 Z2490 50) 57),Z3663⟩,⟨Z622,(R u1 Z1644 1),(R u50 Z2770 50),Z3882⟩,⟨(R (R (R Z897 u84 84) u90 90) u114 114),(R u6 Z1925 6),(R u57 Z2927 57),Z3978⟩,⟨(R u7 Z1124 7),(R u48 (R u44 Z2241 44) 48),Z3378,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4113 u107 107),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1186,Z2335,Z3505⟩,⟨(R u105 (R u65 Z403 65) 105),(R u26 Z1487 26),Z2627,Z3763⟩,⟨(R u70 Z679 70),Z1746,Z2813,(R Z3920 u107 107)⟩,⟨(R Z949 u84 84),(R u71 Z1991 71),(R (R Z3205 u122 122) u125 125),Z4006⟩⟩,⟨⟨⟨Z163,Z4135,Z163,Z163⟩,Z1336,Z2382,Z3563⟩,⟨Z480,(R u32 Z1537 32),Z2704,Z3827⟩,⟨(R u71 Z726 71),(R u44 Z1810 44),Z2840,Z3942⟩,⟨Z1039,(R Z2061 u112 112),Z3291,Z4026⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4164,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u26 Z1379 26),(R (R Z2431 u107 107) u112 112),Z3614⟩,⟨Z580,Z1578,Z2753,Z3863⟩,⟨(R u1 Z808 1),Z1886,(R (R Z2881 u52 52) u64 64),Z3962⟩,⟨(R u70 Z1091 70),(R (R Z2196 u41 41) u59 59),Z3331,(R Z4046 u84 84)⟩⟩,⟨⟨Z315,(R Z1451 u61 61),(R u57 Z2499 57),Z3690⟩,⟨(R Z631 u69 69),(R u105 (R u65 Z1675 65) 105),Z2783,Z3886⟩,⟨Z903,(R u70 Z1941 70),Z3096,(R Z3982 u84 84)⟩,⟨(R u7 Z1130 7),(R (R Z2297 u41 41) u61 61),Z3385,Z4081⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
