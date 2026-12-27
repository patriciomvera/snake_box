import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s2474097 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 16174686381) (lf 1008928926708908190) (lf 3359079)) (node (lf 663569) (lf 1548461) (lf 1071986469458690218) (lf 10201653272)) (node (lf 12684894365) (lf 127007486173379) (lf 1657386792661942320) (lf 131952670539816)) (node (lf 31339370061863) (lf 62127843418185) (lf 3244301) (lf 31339370061863))) (node (node (lf 1122437) (lf 12550824099) (lf 843875) (lf 3391859)) (node (lf 1946361877) (lf 12819292319) (lf 132507057873101) (lf 2031751)) (node (lf 10625473221738958618640) (lf 8560262142083443769540) (lf 1859795) (lf 123157785346106)) (node (lf 10994736874783114616866) (lf 14698569923) (lf 3162411) (lf 10994736874783114616866))) (node (node (lf 6198790635083801870468) (lf 11437260579116744491030) (lf 195720318058532) (lf 3441023)) (node (lf 711652314142883974) (lf 12752126112) (lf 69826572574799) (lf 15033171985)) (node (lf 1351717) (lf 5167996997) (lf 139104597409980) (lf 126458467762266)) (node (lf 11879686315) (lf 120410684874907) (lf 3408201) (lf 11879686315))) (node (node (lf 647185) (lf 105015911211163) (lf 136904835915945) (lf 14630821978)) (node (lf 120407060603027) (lf 112713432342723) (lf 131407411994831) (lf 109961363914776)) (node (lf 96218610196643) (lf 6375989323) (lf 3162371) (lf 139653412798566)) (node (lf 12819226795) (lf 1826911) (lf 3490133) (lf 12819226795)))) (node (node (node (lf 1204359) (lf 3959873587) (lf 6510338129) (lf 3506535)) (node (lf 1712273) (lf 16980091037) (lf 1941613) (lf 12483354682)) (node (lf 6375596055) (lf 1646665) (lf 132507057856721) (lf 102266795671606)) (node (lf 97318121824421) (lf 114912858317001) (lf 3211535) (lf 97318121824421))) (node (node (lf 1105927) (lf 16443023509) (lf 7181492323) (lf 3252619)) (node (lf 702645114753925252) (lf 140200551866551) (lf 139104396091597) (lf 17046757502)) (node (lf 15100813471) (lf 8560262142083443769480) (lf 16980582645) (lf 16644522042)) (node (lf 129204227498147) (lf 22952001558) (lf 3408183) (lf 129204227498147))) (node (node (lf 368657) (lf 100617260679318) (lf 1612345298024710182) (lf 1089543)) (node (lf 10330428896601853558792) (lf 13356277955) (lf 69826438291535) (lf 15704342545)) (node (lf 95119098552483) (lf 630853) (lf 2089087) (lf 138553095848026)) (node (lf 11879686309) (lf 120410617757850) (lf 3162443) (lf 11879686309))) (node (node (lf 1695889) (lf 855786745484361882) (lf 132506789159081) (lf 15436128358)) (node (lf 120409073901723) (lf 112163609419908) (lf 140203773452495) (lf 128653061865496)) (node (lf 127005338443943) (lf 14027448519) (lf 3227907) (lf 139653681234026)) (node (lf 16040583343) (lf 6510338079) (lf 3424599) (lf 16040583343)))) (node (node (node (lf 1597587) (lf 3959840787) (lf 123709622460577) (lf 3457387)) (node (lf 10134659219) (lf 69823216705567) (lf 8389501035) (lf 15033491552)) (node (lf 14966595743) (lf 1477224663142137864) (lf 8892402629997261095088) (lf 126456051843126)) (node (lf 1044931881915957412) (lf 132506252353743) (lf 3490073) (lf 1044931881915957412))) (node (node (lf 581639) (lf 134152365310100) (lf 15504007331) (lf 3375485)) (node (lf 2080579607) (lf 140200551833759) (lf 1080994218401956012) (lf 12214255633)) (node (lf 15100813465) (lf 120410416455883) (lf 136905574121688) (lf 123158724870216)) (node (lf 129205167055019) (lf 123709622395033) (lf 3359035) (lf 129205167055019))) (node (node (lf 1417361) (lf 1531963) (lf 1071984270166999206) (lf 10201636888)) (node (lf 119307817394327) (lf 14161600707) (lf 132507192090831) (lf 2031633)) (node (lf 774711505958748292) (lf 14027432133) (lf 1720444884026638398) (lf 131956428636256)) (node (lf 8707709976289488486564) (lf 1024091) (lf 3342667) (lf 8707709976289488486564))) (node (node (lf 1433759) (lf 1548475) (lf 1117020816129196200) (lf 2031621)) (node (lf 270365) (lf 56630151028807) (lf 8855513644349823500462) (lf 139648178307096)) (node (lf 127005875298467) (lf 14966972619) (lf 3449251) (lf 16913465468)) (node (lf 62125695672361) (lf 8523603999) (lf 3318163) (lf 62125695672361)))) (node (node (node (lf 73733) (lf 1466515) (lf 123709957996704) (lf 3441009)) (node (lf 12013756563) (lf 12819325103) (lf 7584194605) (lf 15704580202)) (node (lf 12819095703) (lf 128107132035269) (lf 24831082546) (lf 138550679928886)) (node (lf 1400875) (lf 132506252353737) (lf 3195173) (lf 1400875))) (node (node (lf 1630343) (lf 34638307680279) (lf 195720318304324) (lf 3473789)) (node (lf 87421443301523) (lf 12685025441) (lf 62129856929895) (lf 13422362641)) (node (lf 15235063971) (lf 129207314800843) (lf 16712007896) (lf 16644636744)) (node (lf 3288703013) (lf 136354006106264) (lf 3350935) (lf 3288703013))) (node (node (lf 1679533) (lf 11584834534455804051482) (lf 136905372803303) (lf 12483338298)) (node (lf 972865490711117960) (lf 4899512387) (lf 132507192058031) (lf 17046683665)) (node (lf 56628540153895) (lf 5436465223) (lf 17114710206) (lf 128658296356966)) (node (lf 7449468967) (lf 8389402653) (lf 3375445) (lf 7449468967))) (node (node (lf 1187857) (lf 12685107357) (lf 13355938164705535475754) (lf 17046683653)) (node (lf 10805813403) (lf 98531217785703672605851654) (lf 1974385) (lf 119858042454056)) (node (lf 8486322024707295297670) (lf 16040845519) (lf 3178761) (lf 8486322024707295297670)) (node (lf 132503030849705) (lf 140202833862863) (lf 3391845) (lf 132503030849705))))) (node (node (node (node (lf 1204357) (lf 16174686377) (lf 1144037465621381278) (lf 3408231)) (node (lf 1187977) (lf 1548445) (lf 1071986469458493610) (lf 11275395112)) (node (lf 12684861589) (lf 927851487757353094) (lf 1657386792527724592) (lf 16644374568)) (node (lf 31339370061861) (lf 62128917192777) (lf 3260685) (lf 31339370061861))) (node (node (lf 1220741) (lf 12550824083) (lf 876643) (lf 3424627)) (node (lf 10268876947) (lf 17114325175) (lf 132507057873069) (lf 16912449543)) (node (lf 10625756950164884652048) (lf 7969930299079227113608) (lf 1859763) (lf 126456320278586)) (node (lf 102816082665643) (lf 14698569875) (lf 3211569) (lf 102816082665643))) (node (node (lf 7379382255801213173892) (lf 105015642742935) (lf 1892455) (lf 3473791)) (node (lf 819742003734659206) (lf 12617908384) (lf 69826572574767) (lf 15033573472)) (node (lf 2751766563) (lf 7315497035) (lf 16980541628) (lf 128657491050586)) (node (lf 11611234469) (lf 122060489244874) (lf 3424585) (lf 11611234469))) (node (node (lf 9961593105864873607174) (lf 855787295844221098) (lf 128108608430249) (lf 15033171973)) (node (lf 120409073885339) (lf 918844288368394372) (lf 131407411994799) (lf 119856968712216)) (node (lf 100616656707747) (lf 6375989319) (lf 3187075) (lf 131957099724906)) (node (lf 16040452267) (lf 6510338139) (lf 3539285) (lf 16040452267)))) (node (node (node (lf 1335431) (lf 3691405347) (lf 1585320401457250336) (lf 3359083)) (node (lf 1204243) (lf 1564735) (lf 7584194667) (lf 13422362631)) (node (lf 6375858207) (lf 1477224663142154308) (lf 132507057856689) (lf 109963377180726)) (node (lf 128104447402149) (lf 123709085573325) (lf 3244303) (lf 128104447402149))) (node (node (lf 73735) (lf 103366039732372) (lf 6913024067) (lf 3449251)) (node (lf 1237015) (lf 140200551866543) (lf 139104396091565) (lf 10201735192)) (node (lf 10805813401) (lf 8560262142083443753096) (lf 2040053) (lf 138550948364346)) (node (lf 129205167038635) (lf 22951804950) (lf 3424567) (lf 129205167038635))) (node (node (lf 630801) (lf 104465886920854) (lf 128108608643239) (lf 1187845)) (node (lf 10330428900450345598984) (lf 13624713411) (lf 69826438291503) (lf 15704662122)) (node (lf 11342749859) (lf 14027432139) (lf 210015244632158) (lf 139652607492186)) (node (lf 12684992677) (lf 999919527894007962) (lf 3195211) (lf 12684992677))) (node (node (lf 1302663) (lf 1548349) (lf 136904835670185) (lf 15704342533)) (node (lf 120409073868947) (lf 1630279) (lf 140203773452463) (lf 131951596797976)) (node (lf 127005875314855) (lf 14966989007) (lf 3326211) (lf 16644964464)) (node (lf 1450033) (lf 8523604059) (lf 3473751) (lf 1450033)))) (node (node (node (lf 1597603) (lf 1499315) (lf 123709958062288) (lf 3285391)) (node (lf 10403094675) (lf 69823216672815) (lf 7315742797) (lf 15435874311)) (node (lf 10671579287) (lf 128106595147973) (lf 1085498367919390896) (lf 128655075131446)) (node (lf 1044928033423917192) (lf 123709085556937) (lf 3522841) (lf 1044928033423917192))) (node (node (lf 1122439) (lf 1098981675118133396) (lf 15772442819) (lf 3391869)) (node (lf 3691192343) (lf 9371806279240076607646) (lf 1135037413930401964) (lf 12215001142)) (node (lf 2617548835) (lf 120410282221763) (lf 16712106216) (lf 126457259802696)) (node (lf 129205167022243) (lf 136904298930329) (lf 3391803) (lf 129205167022243))) (node (node (lf 1679505) (lf 33539064487979) (lf 1044962122311188646) (lf 11275378728)) (node (lf 720660063086346376) (lf 15235342531) (lf 132507192090799) (lf 2031761)) (node (lf 1368103) (lf 15906513101) (lf 1720444884026638398) (lf 16644833376)) (node (lf 3288719399) (lf 794701) (lf 3178833) (lf 3288719399))) (node (node (lf 1695903) (lf 12685107373) (lf 1117024664621220008) (lf 2031749)) (node (lf 4093878293) (lf 6912811079) (lf 9372026984762365821102) (lf 100066832859176)) (node (lf 127005875364007) (lf 16040714443) (lf 3482023) (lf 17047683198)) (node (lf 11215841098488869093392) (lf 123710025195727) (lf 3490145) (lf 11215841098488869093392)))) (node (node (node (lf 172037) (lf 12550856883) (lf 1013431976446263456) (lf 3457393)) (node (lf 14161240211) (lf 12819325087) (lf 68727060930605) (lf 16107044871)) (node (lf 14966579351) (lf 128107668906181) (lf 2007267) (lf 139650191573046)) (node (lf 58827831877675) (lf 8855378520966094717072) (lf 3227941) (lf 58827831877675))) (node (node (lf 40134926082057) (lf 11437260579666835947558) (lf 195720318304292) (lf 3359103)) (node (lf 100615582834835) (lf 104466222547104) (lf 69826572574827) (lf 13422960712)) (node (lf 11476983971) (lf 129207314768067) (lf 2072701) (lf 138551887888456)) (node (lf 4094042157) (lf 1794139) (lf 3547567) (lf 4094042157))) (node (node (lf 918828892453732484) (lf 11584834533905444192282) (lf 132506789404873) (lf 13422362629)) (node (lf 1269787) (lf 565315) (lf 140203907735759) (lf 17046839422)) (node (lf 56628540137507) (lf 6376005711) (lf 17114579134) (lf 131956831289446)) (node (lf 11879702699) (lf 1024077) (lf 3391829) (lf 11879702699))) (node (node (lf 139273) (lf 16980091067) (lf 13355938164155175485482) (lf 17046741118)) (node (lf 10537361557) (lf 113812943986883) (lf 62129856946257) (lf 123156577386536)) (node (lf 1384489) (lf 8781650092566125297862) (lf 3227913) (lf 1384489)) (node (lf 16174686383) (lf 140202833862815) (lf 3424613) (lf 16174686383))))) (node (node (node (node (lf 1335429) (lf 8855234388183685070992) (lf 1144036915530023070) (lf 3424615)) (node (lf 1319057) (lf 2072765) (lf 1062978719843958954) (lf 12214919222)) (node (lf 846764701413228692) (lf 1035937878814244998) (lf 132507192074449) (lf 138549740404776)) (node (lf 31338833158153) (lf 101553310987325458780586000) (lf 3326221) (lf 31338833158153))) (node (node (lf 1351813) (lf 12685041829) (lf 811075) (lf 3473779)) (node (lf 10537312403) (lf 17114325167) (lf 139104127639757) (lf 16912539772)) (node (lf 123705863954589) (lf 8560226109437932765320) (lf 1728691) (lf 128655343566906)) (node (lf 129204361732267) (lf 22817570836) (lf 3309873) (lf 129204361732267))) (node (node (lf 7379454313395251101828) (lf 104465887019174) (lf 1612349146651181126) (lf 3506559)) (node (lf 1253401) (lf 5033730115) (lf 69826438324327) (lf 15435874321)) (node (lf 3020234789) (lf 5436448837) (lf 16980476092) (lf 131956025983066)) (node (lf 12684992683) (lf 122060489244826) (lf 3457353) (lf 12684992683))) (node (node (lf 1302673) (lf 855787295844221082) (lf 136905372803273) (lf 15033475168)) (node (lf 102815008776339) (lf 109964384813188) (lf 140203773485263) (lf 123155503644696)) (node (lf 127004935774371) (lf 7449862223) (lf 3195139) (lf 16644915306)) (node (lf 12819226791) (lf 6510338127) (lf 3359063) (lf 12819226791)))) (node (node (node (lf 1597575) (lf 3691405331) (lf 123710025179297) (lf 3391851)) (node (lf 1543675923) (lf 69823216705591) (lf 68727060930667) (lf 13422878792)) (node (lf 10805829787) (lf 1477220814650114056) (lf 1085498367919587536) (lf 119858981978166)) (node (lf 128104984289445) (lf 123709085573321) (lf 3260687) (lf 128104984289445))) (node (node (lf 188423) (lf 134153036513444) (lf 15772475619) (lf 3187075)) (node (lf 1677910035) (lf 140200551866527) (lf 1135039063399416012) (lf 11274616849)) (node (lf 123705863938201) (lf 1663051) (lf 2072821) (lf 139650460008506)) (node (lf 102816082649251) (lf 188022797156374) (lf 3473719) (lf 102816082649251))) (node (node (lf 9887797121271134814212) (lf 855784546461073558) (lf 131407277777063) (lf 1089553)) (node (lf 88520954929301) (lf 15235326147) (lf 132507192090855) (lf 16107044881)) (node (lf 11611185315) (lf 13758980293) (lf 210015244632126) (lf 126458870415456)) (node (lf 15906218149) (lf 794715) (lf 3244363) (lf 15906218149))) (node (node (lf 1433735) (lf 68723570860077) (lf 1117024664621465768) (lf 15704563818)) (node (lf 837756402579759250) (lf 4899528771) (lf 9372026984762366017742) (lf 16644243480)) (node (lf 100617059360931) (lf 16040730831) (lf 3350935) (lf 138554572243056)) (node (lf 62125695688749) (lf 6376087583) (lf 3490135) (lf 62125695688749)))) (node (node (node (lf 873787397950718084) (lf 1532083) (lf 1013431976446263456) (lf 3375473)) (node (lf 14161191059) (lf 69823216672799) (lf 8389533805) (lf 15436144742)) (node (lf 12819095707) (lf 128107132035271) (lf 1085498367650955440) (lf 131953610063926)) (node (lf 1044931881915957384) (lf 132505178579145) (lf 3211553) (lf 1044931881915957384))) (node (node (lf 1237127) (lf 134153036398740) (lf 15772442787) (lf 3416479)) (node (lf 3691175955) (lf 12819341473) (lf 1135039063399170220) (lf 12482723857)) (node (lf 11208532131) (lf 129207314784459) (lf 16712106200) (lf 128656283091016)) (node (lf 837765199746654370) (lf 136903761928345) (lf 3440955) (lf 837765199746654370))) (node (node (lf 1417373) (lf 34638576115755) (lf 1071984270166769830) (lf 12214902838)) (node (lf 972861642219094152) (lf 8338874188302428700867) (lf 140203907735783) (lf 16912449553)) (node (lf 56627600613411) (lf 15906480325) (lf 140203773386943) (lf 138553498501216)) (node (lf 4228259887) (lf 1024097) (lf 3244369) (lf 4228259887))) (node (node (lf 1695919) (lf 16980091067) (lf 1925227) (lf 16912449541)) (node (lf 237589) (lf 6912794691) (lf 9372026984762097385646) (lf 102265856147496)) (node (lf 6715398561535624495238) (lf 14966972615) (lf 3514795) (lf 139654889193596)) (node (lf 11879702701) (lf 140202833862875) (lf 3514795) (lf 11879702701)))) (node (node (node (lf 303109) (lf 12282388643) (lf 123709555343520) (lf 3482023)) (node (lf 1220629) (lf 17114325179) (lf 8389501005) (lf 16107233392)) (node (lf 14966841503) (lf 128106595131529) (lf 2007251) (lf 109963645616186)) (node (lf 58827831894059) (lf 8855446076609906966672) (lf 3227943) (lf 58827831894059))) (node (node (lf 79790579942186610048679940) (lf 11437260579666835947542) (lf 195719646969892) (lf 3383707)) (node (lf 100615985504407) (lf 12752224432) (lf 69826572574823) (lf 14630469649)) (node (lf 12013854883) (lf 981897982156300482) (lf 208915598770236) (lf 139651399532616)) (node (lf 4094009381) (lf 122610245066955) (lf 3162439) (lf 4094009381))) (node (node (lf 253969) (lf 105016045559963) (lf 132506789404841) (lf 13422862408)) (node (lf 32437673615379) (lf 598085) (lf 140203907735727) (lf 100065759117336)) (node (lf 56628540203047) (lf 7449747535) (lf 140203706269886) (lf 16644882534)) (node (lf 11879702695) (lf 1024029) (lf 3424597) (lf 11879702695))) (node (node (lf 270353) (lf 139100906021037) (lf 130307900137643) (lf 1187847)) (node (lf 12684861595) (lf 127007083520195) (lf 1657386792662171728) (lf 126455112319016)) (node (lf 26940786663461) (lf 1712209) (lf 3178765) (lf 26940786663461)) (node (lf 11879686313) (lf 140202699612367) (lf 3457381) (lf 11879686313))))) (node (node (node (node (lf 1597573) (lf 1466419) (lf 1843297) (lf 3457383)) (node (lf 1450129) (lf 16980091053) (lf 1071985919098699946) (lf 12482723847)) (node (lf 2214846487) (lf 1035941177349128326) (lf 132507192074417) (lf 139649252048936)) (node (lf 10920724719606218145800) (lf 101553901350691461298487312) (lf 3162383) (lf 10920724719606218145800))) (node (node (lf 1613957) (lf 12684927125) (lf 811043) (lf 3506547)) (node (lf 10537345173) (lf 17114325151) (lf 139104127639725) (lf 17046683655)) (node (lf 10805829785) (lf 8560262138234951729288) (lf 134155586912434) (lf 131953878499386)) (node (lf 102815948431523) (lf 22952001606) (lf 3359031) (lf 102815948431523))) (node (node (lf 237585) (lf 104465887019158) (lf 1612349146651181094) (lf 1105925)) (node (lf 13745439023113) (lf 6644359235) (lf 61030076833839) (lf 15436226662)) (node (lf 10773096719422698307588) (lf 663629) (lf 139104597409980) (lf 16644784218)) (node (lf 15906218155) (lf 122060489179290) (lf 3490121) (lf 15906218155))) (node (node (lf 1433745) (lf 846779546229620890) (lf 136905372803241) (lf 15435874309)) (node (lf 120407194820755) (lf 112163408068740) (lf 140203773485231) (lf 126454038577176)) (node (lf 100617059377319) (lf 14027448523) (lf 3219847) (lf 138554169589866)) (node (lf 16040452263) (lf 8523620447) (lf 3408215) (lf 16040452263)))) (node (node (node (lf 1335443) (lf 3959840803) (lf 123710025113761) (lf 3441003)) (node (lf 3422724115) (lf 69823216705583) (lf 62129722712141) (lf 14630838362)) (node (lf 12819112095) (lf 1477224663142154248) (lf 1085498367919587504) (lf 123157516910646)) (node (lf 792726454291169416) (lf 132505178595529) (lf 3326223) (lf 792726454291169416))) (node (node (lf 319495) (lf 134153036513428) (lf 15504007363) (lf 3219847)) (node (lf 30238650343447) (lf 140200551833775) (lf 1135039063399415980) (lf 11275477032)) (node (lf 15100813469) (lf 12175256455500821782594) (lf 136905641238745) (lf 119860189937736)) (node (lf 129204361715875) (lf 136904298930377) (lf 3506487) (lf 129204361715875))) (node (node (lf 1286289) (lf 31339772715033) (lf 1071984270166999238) (lf 1187973)) (node (lf 119307280507029) (lf 13624729795) (lf 140203907735787) (lf 16107315312)) (node (lf 11611218085) (lf 15906480331) (lf 210015244501054) (lf 128657893703776)) (node (lf 15906349229) (lf 8389402715) (lf 3293515) (lf 15906349229))) (node (node (lf 1695879) (lf 1423171021246398492) (lf 1080992019110232232) (lf 16107217008)) (node (lf 981871590655615122) (lf 5302198343) (lf 9372026984762366017710) (lf 138548666662936)) (node (lf 127005338427555) (lf 13893198023) (lf 3416479) (lf 139654083887216)) (node (lf 62125695688745) (lf 8523604047) (lf 3342685) (lf 62125695688745)))) (node (node (node (lf 1089541) (lf 1466531) (lf 123709958062240) (lf 3408241)) (node (lf 10403111059) (lf 12819325111) (lf 7584194637) (lf 15704342535)) (node (lf 14966579355) (lf 119311039013061) (lf 1085497268139327664) (lf 16644489270)) (node (lf 1044931881915941000) (lf 132506252353741) (lf 3277089) (lf 1044931881915941000))) (node (node (lf 1368199) (lf 34638307680295) (lf 1053968771877191842) (lf 3441021)) (node (lf 3691241495) (lf 12819243169) (lf 1957999) (lf 12483436602)) (node (lf 11476967587) (lf 120410416439491) (lf 136905574121688) (lf 131954818023496)) (node (lf 1053937981860438178) (lf 123159866572952) (lf 3277117) (lf 1053937981860438178))) (node (node (lf 1679517) (lf 11584834534455804051498) (lf 1071983720075411622) (lf 12482723845)) (node (lf 972865490711134344) (lf 1613893) (lf 132507192058063) (lf 16912621692)) (node (lf 56628003282983) (lf 1062963875027697860) (lf 17114710238) (lf 139653010145376)) (node (lf 4228243495) (lf 794653) (lf 3342673) (lf 4228243495))) (node (node (lf 927837191354318982) (lf 12685107373) (lf 13355938164705535475786) (lf 16912523388)) (node (lf 499741) (lf 6912860231) (lf 9372022478413690945710) (lf 109962437656616)) (node (lf 8486285992611741450374) (lf 16040714439) (lf 3383707) (lf 8486285992611741450374)) (node (lf 11879702697) (lf 123710025195679) (lf 3375461) (lf 11879702697)))) (node (node (node (lf 565253) (lf 12282388627) (lf 1859683) (lf 3359091)) (node (lf 1677893651) (lf 12819292335) (lf 8389500973) (lf 2031623)) (node (lf 1318945) (lf 128107668971721) (lf 2007219) (lf 119859250413626)) (node (lf 58827831861283) (lf 8855446076609906933904) (lf 3457321) (lf 58827831861283))) (node (node (lf 110512261243017) (lf 11437233557518980268054) (lf 1603340847549022244) (lf 3408255)) (node (lf 100615985488019) (lf 12752224416) (lf 62129856897071) (lf 14630920282)) (node (lf 8338730055520019054755) (lf 1053955576194228418) (lf 16980541676) (lf 123159932829786)) (node (lf 7315234853) (lf 122610245066907) (lf 3375433) (lf 7315234853))) (node (node (lf 385041) (lf 105015911276699) (lf 136904835915977) (lf 14630469637)) (node (lf 120407194837147) (lf 630853) (lf 140203773485287) (lf 102264782405656)) (node (lf 88859811084653856798556166) (lf 5302214727) (lf 140203706269886) (lf 138553901154406)) (node (lf 12819243183) (lf 12839492374438240419868) (lf 3473749) (lf 12819243183))) (node (node (lf 401425) (lf 139100906021021) (lf 1071986469458690250) (lf 1105937)) (node (lf 10805813397) (lf 127007486189767) (lf 1657386792662171696) (lf 128654135607336)) (node (lf 31338833174565) (lf 62127843434569) (lf 3195149) (lf 31338833174565)) (node (lf 132503030833321) (lf 140202699612319) (lf 3506533) (lf 132503030833321))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11fa3bbc16b08a5 0x18da3bcc2cd0596 0x162403145718ae2 0x159431785888ef7) (w 0x5743bec00100c6 0xcdc16a415b82b6 0x1dfe16e873082bb 0x1dda3c0c28d0a99)) (q (w 0x9c413247778a46 0x129402d4783842a 0x18f42d344a5894e 0x1584316857c894f) (w 0x22d3c001009a 0x12e422347858ac2 0x15fe2b3857e8f0f 0x16262c48789809a))) (q (q (w 0x121c0e7834f00b5 0xed4398478b8902 0x8f23c6c2f30dca 0x15cc2fe478f8166) (w 0x10e23c9c4390f23 0x3ac1e2479585b6 0x1e6630e86068f2f 0x1e6e05b80b502b5)) (q (w 0x98a3cec4db0aad 0x1d323cfc5430a3e 0x7a403b47a18972 0x182e31e860a8f47) (w 0x1e96211849108ed 0x114a3d3c52b0a4d 0x11e23d4c16508c2 0x121a3d5c4230916)))) (q (q (q (w 0xddc3d147ad8366 0x159421280008f47 0xecc29a45678ace 0x1ec6210843a8f5f) (w 0x18023d9c2dd0879 0xa142a047b58c7a 0x9223dcc52d0f6f 0xa1416147bb8426)) (q (w 0x1efe31586408f7b 0x1f0e2a987c18bd2 0xbdc1d383650889 0x171e2ba85c686cb) (w 0x16c23e2c2070a31 0x14a429945b18aee 0x1676314859c8f8f 0x18ea3e4c4210879))) (q (q (w 0x14ac29b47cb8c7a 0x1f3e31a85da8f9b 0xe942fe861d0bbd 0x15d62ba85e08bfb) (w 0x652143c28700b5 0x80c16145e18406 0x1f4e10982468fa3 0x1e0a3eac56f0c05)) (q (w 0x18d431947d7853a 0x1f6e26a85588fb3 0x167a3eec4610a65 0x185427f45738ae6) (w 0xb022cfc63b0aee 0x13042a547df8406 0x1f8e10a82648fc3 0x15323e6c46b0f99))))) (q (q (q (q (w 0x17d42c847bf8f7e 0x1f96255805a8b23 0x14d23f3c6350bf1 0xd742a547e98a56) (w 0x1fae0f2807686bb 0x155a3f6c16b0f75 0xf9c2a747ef89d2 0x1fce0b584508fe3)) (q (w 0x1fd621084bd088d 0x8b411882830151 0x1fe621084488fef 0x1f923fdc4210889) (w 0x743e447e58952 0x17f43d947c9803e 0x15dc2fb843c8ffb 0x17da3ffc54d0c76))) (q (q (w 0x13242a548018f96 0x201614285429007 0x163a403c3830621 0x8b22b6c0630ada) (w 0xd722c7c21504e2 0x125429e435d86b6 0x202e17984449013 0xe2c1ab480d8852)) (q (w 0x203e3da85f68717 0x17a2408c63d0bc9 0x1f041d345e98c56 0x204e1f387f10f83) (w 0x1122267c4cf0aad 0x14ca40ac5770c02 0x17941d348178a56 0xa343f848198aee)))) (q (q (q (w 0x206e09880d68fe3 0xaf22e2c61d0b89 0xbfc227481d8406 0x2086142822e903f) (w 0x1462411c2a30ab5 0x1452412c5770c3e 0x150a413c37306ce 0x12ac254805b0512)) (q (w 0x12cc28b44ab8a7e 0x20a602880530112 0x20ae26c816f08a1 0x8c2143c289050d) (w 0xd34173482d826a 0x18b42e4482f8596 0x20c628b86ce8b93 0x1e12419c2f3074d))) (q (q (w 0x17f421c47858ac6 0x20de29586d2906b 0x1b0a41cc2dd0871 0xf8420c483b87aa) (w 0x20fe3108518907b 0x20e2420c57d0099 0x11a40cb48438916 0x1122422c0870106)) (q (w 0xa8c2ac484785e6 0x212e16e86ba9093 0x1b2c2118439108a 0x1b4a422c5f90282) (w 0x2114244851708ce 0xcba28bc089010e 0xd0e23d84790686 0x21c041846b032d)))))) (q (q (q (q (q (w 0x50421c86d31096 0x145c367848b0bf2 0xeaa23dc6cb0846 0x162403145178166) (w 0x159631785648b13 0x108c422c48b0871 0x2136135822c9097 0x14f2427c2090a31)) (q (w 0x122c41848518922 0x20c604480870912 0x1f141d2809d0461 0xb7c21c48538846) (w 0x1122249c4230926 0x84428c485582b2 0xb6c13d80010d6e 0x158c2b08853045a))) (q (q (w 0xf5c36b804d0afa 0x19f4325807907aa 0x9ee0a084230f8a 0x2a4119826b10a1) (w 0x158c2b080010116 0xec41ee804d0afa 0x10e441c82db0d76 0x1e4027864f0922)) (q (w 0x124c211867d0c96 0xa1436b404f8d86 0x1f1413d822d009e 0x1b2c21188370926) (w 0x18842fc85db0282 0x1abc0a181450c66 0xbb4186404f88f6 0x1314223407985b2)))) (q (q (q (w 0x8ce1c185028117 0x17ea13dc2130459 0x1e1c36342d98ae2 0x54c23384610d9e) (w 0x21c041818f032e 0x124e0be84fe88f7 0x1abc21184b9088e 0x1aca2b0c6c70922)) (q (w 0x13dc22382a302b2 0x15843678513096e 0x21c03480670d8e 0x180c36584230112) (w 0x1abc027856f0c2e 0x8ec0c184fe8ac3 0x153436d41838412 0x124c0c186b30546))) (q (q (w 0xb7440341838516 0x93c35583b30d86 0x2cc3554185830a 0x5f411986c30766) (w 0x8240c2823b047a 0x12ec36d82a30d66 0x117c36786bb0306 0x12cc248856108b2)) (q (w 0xb04142828b0dae 0x21402980510586 0x185c2e085a9010e 0x1abc2c786b70c7e) (w 0x15bc30186d308f6 0x20dc0a08423009e 0xf9c2a5404f8d96 0x14ca0c1c4bb02fb))))) (q (q (q (q (w 0x13e41b86d3009e 0x1b6a0c2c2d910a1 0x1112119c6cf0306 0x1586179847b898a) (w 0x15dc2b1c5f70875 0x10dc293456f8c76 0x20e416e85fc8ae3 0x12ec2b7854a8afb)) (q (w 0x17e60b884568bb7 0x158622c85610d8d 0x116425b880b0d8d 0x22404388290a26) (w 0x14425986cb0846 0x12dc2ab464b80a6 0xe9c22283e10c9f 0x1b2c21185e50c02))) (q (q (w 0x13dc289467d85e6 0x19c244883108b2 0x1b2c044808700d2 0x108c24585da89ef) (w 0x1ade1d180ec8bb7 0x14fa3e2c4bb0a95 0x14c02884b18962 0x19f43634807906e)) (q (w 0x201c23284590d76 0x1aea33ec5f70aee 0x122c36784650f66 0x1b2c211867d0876) (w 0x192c35d467d809e 0xfd420c464b88ca 0xf541e886c30d7e 0x19f436b8089010a)))) (q (q (q (w 0x12ec41e854a8cfb 0x192c11986cf0d86 0x17dc2bb86010c76 0x21436b84910876) (w 0x1b2c02784230112 0x12c2119c67d0db6 0x17dc2bb86010ac2 0x1441d786bb0f66)) (q (w 0x1b2c211883700a6 0x8cc33e86db009e 0x10ec407856080a3 0x1b3c23284f70d76) (w 0x14436183e70bb6 0x1b2c211867d0db6 0x12dc0be4051809e 0x17dc2bb863b0a2a))) (q (q (w 0x176c36788310876 0x108c044808707ce 0x1b6c3658051009e 0x8ce3e986b280a7) (w 0xea414582390156 0x106425b83e10aa6 0x22404380850a2a 0x2cc14582328473)) (q (w 0x20f41d485530156 0x146411c86cf0976 0x15dc2f2861f0c76 0x1aac35d87b30bee) (w 0x14c36183b3075e 0x108c04480850db6 0x13e028804f0d96 0xea2028c5290a7d))))))) (q (q (q (q (q (q (w 0xb3419240538166 0x18d4310423385a6 0xb4e42782398bce 0x12c60078011086d) (w 0x13de2f685f50b5d 0x158604380850f79 0x18122bbc42d08fd 0x179632085db8c56)) (q (w 0x18822d5c62b0b55 0x56428c84470faa 0x18860ac84468c3f 0x149a325c4bd0a95) (w 0x10d43d6467d8962 0x12e421484448d97 0x18f631e86148f5b 0x1ef627e863b8c76))) (q (q (w 0x144a2f9c5f50be5 0x165c09047d5896e 0x1636031858d0c26 0x165e30e86070889) (w 0xbcc303c3a70bd6 0x162e2c58062900f 0x152a27bc4f70479 0x12f417988298f82)) (q (w 0x20de17987fa9063 0xc2a41ec2190a4d 0x186a429c2f30706 0xa2c122461b8c3a) (w 0x21663cc85ea90af 0x120242dc28b0a99 0x125441c485d896e 0x137c2ab48398842)))) (q (q (q (w 0x218604c80ec90bf 0x190a2e1c62b0b85 0x18ac2fd45978b2e 0x218e10d85268bf7) (w 0xe9a2eec62b0bb9 0x10e2432c5190472 0xcfa407c445101e 0x1e4c31248678596)) (q (w 0x161e31685868f27 0x8e6427823900a5 0x213e21084230eb1 0x150a434c6a100ed) (w 0x1e4c28c486b84ea 0x14ca436c2dd0f27 0xa942ac486f88ce 0x1374155855890e3))) (q (q (w 0x1fae01b87ea90e7 0x91a41fc635107d 0x13f243ac2a1017a 0x21de1c184b9091a) (w 0x153a302c7bf0c09 0x9623dfc29507e2 0x91212cc209051a 0x18b42de487982d6)) (q (w 0x19f604d867c8b7b 0x12b62568059095d 0x9a413180fd0f15 0x54c055824a895f) (w 0x21ee21084468f17 0x180243ec3990a29 0x9ac29e46018c7a 0x21fe13582bc8c7b))))) (q (q (q (q (w 0x98a440c21504c5 0x14ac2c748838366 0x4f409d8262910b 0x222601f80d2910f) (w 0x168a2a0c2750a81 0x15fe0f9804d0afe 0x5f22b2c5650001 0x14520bec3830f7a)) (q (w 0x14f22d1c50f06a6 0x18cc404488b891a 0xfac1d346338c6a 0x22361f0855a9013) (w 0x18a447c3f50ab5 0x128c02d40638b0e 0x18d430645878942 0x224601f80d88c1b))) (q (q (w 0x11fa308c61d0c21 0x187619c842d09c2 0xf0a449c5290a81 0x4c41dc48958a3a) (w 0xc8a44bc4190826 0xce41e148998712 0x227601f80d69137 0x227e0a5814f036d)) (q (w 0x219a417c027105d 0x940a84867869a 0xba601382e882a3 0xb9a171c02705c5) (w 0xdc0bb42e7804e 0x5e601b817882ef 0x5d2061c0350185 0xd40604175806e)))) (q (q (q (w 0x1e8e01c87a28183 0x102021c0330085 0x21c10240418066 0x2a601180a8840b) (w 0xe721cdc0890735 0xcc022439d8112 0x9e01382e4808b 0xc0a172c0390609)) (q (w 0xe418343038072 0xc1e044839e860b 0xf21c3c081070d 0x10c43d4403d8032) (w 0xe160408384873f 0x57a17cc03105f1 0x740a3415f805e 0x7ce03f81f2828f))) (q (q (w 0x482091c07d0245 0x10c4415412180fa 0x20ae295886e8f53 0x2032450c52d1009) (w 0x874416480d8972 0x19f604c867c905b 0x1e6a0adc02f02b5 0x1084407479b805a)) (q (w 0x228e211886c901f 0x22b4c5690001 0x160c02640018ad6 0x16062c0804c8ad7) (w 0x1462026c5850099 0x188c28c45838c4a 0x146631385188b0b 0x164a2f6c5f50bd9)))))) (q (q (q (q (q (w 0x18d42d945938b76 0x161631585848b67 0x16622d0c62d0b41 0x18bc2e545998c5e) (w 0x15ee314857a8b77 0x15a22cdc6290b35 0x184c2b545698c52 0x172e2f885ce8ad7)) (q (w 0x132000c5b90001 0xd400a404d8b72 0x1be0378014806b 0x522dcc6470029) (w 0xcc00a40298052 0xde01b80148067 0x5201cc0390029 0x1b400a406b80d6))) (q (q (w 0x173e33f801480db 0x522f8c68f0029 0x1a0c00a45f58d12 0x188e34a80148c27) (w 0x52312c6810029 0x1a6400a46278d1a 0x18ae35480148c53 0x52316c6a10029)) (q (w 0x1a9400a462f8d22 0x191e34280148c6b 0x1da00ac69d0029 0x2c03b40098012) (w 0x3600680768017 0xf603d802b0079 0x102021c0210085 0x8402240418042)))) (q (q (q (w 0x1de00b85b8808b 0xca014c6490051 0x19342e740338042 0x173e33085f08b73) (w 0x184a2f8c6590be9 0x19a431145f58ca6 0x188e32886248c27 0x18a2312c65d0c4d)) (q (w 0x19ec31546278cda 0x18ae339862c8c53 0x18d2316c6650c5d 0x1954323462f8cee) (w 0x5633780148c6b 0x121a323c1450f61 0x14da0e3c47f038e 0x72c0a8466188be))) (q (q (w 0x12d2336c231045e 0x115a337c47f038e 0x8d233bc039006e 0x3b233fc0250046) (w 0xf3c316468180ae 0x70424046838b9e 0x1b8c059870c8d0b 0x11604180448d13)) (q (w 0x8bc11a821702a1 0x1a363d0874e8107 0x100a347c11b0185 0x149a348c06f00d6) (w 0x8c234ac435042e 0x100a012c0250046 0xa342a7469980e2 0x125424887628d3b))))) (q (q (q (q (w 0x1a9621184388d43 0x124421c46a98c4e 0x1da2452c84f0f43 0x45c07648a78d4a) (w 0x22ae25c84769153 0x229e45384910ed1 0x22b63a783cf0e85 0x113a045c4290115)) (q (w 0x71c0da48af88b6 0x71e03a8371090e 0x22c60d985870901 0x4fa459c16f08ad) (w 0x1c4a45ac1e303ce 0x6cc25748b78922 0xdac1ba8328895f 0x22ee0d284829173))) (q (q (w 0x1d2a45ec2090475 0x1cfa45fc75707c6 0x22fe45f83e707d6 0x1a74460c83f0c7d) (w 0x231610e81769187 0x14fc2a182890949 0x2400585ce8513 0x230235fc6bf001a)) (q (w 0xa3c2c448c18412 0x7bc28048c78522 0x232e1bb83029193 0x201a466c28d0479) (w 0x172442048cf8852 0x23460ac808a8b93 0x5560ab81550ef9 0x1622469c2010a25)))) (q (q (q (w 0x153a46ac6c50d26 0xf4c3c448d78522 0x133422743d787ae 0x236e01d831091b3) (w 0x23760068009006d 0x237e21a81a90901 0x14ca470c2dd0881 0x108c3b248e388be)) (q (w 0x158e412856291cb 0x17da325c3e70c95 0xf9c1d448e7904a 0x159e213856691d3) (w 0xc321ebc3d70ef5 0x1f0440148eb85ba 0x119429c47c187de 0xed422f853891db))) (q (q (w 0x23c63cc858291df 0x1d72046c08d0751 0xb6429e48f3898a 0x23d6005862a85b3) (w 0x14f247bc00b0be9 0x233224fc26d093e 0xa3c3bd48cd8412 0x130c46442918522)) (q (w 0x23e608b83c89193 0xe061c0848f09f9 0x102a247c28d0f1d 0xf0a078c38301e2) (w 0x22a41e448f991f2 0xb1e16382f891f7 0x13fa17cc8110b7d 0x200a0f8c1f10936)))))))) (q (q (q (q (q (q (q (w 0xbc626482f10b2e 0x13262a786330c7d 0xb8a17cc2f90615 0x1ec2171c2cb069a) (w 0xd363fa84950926 0x124e136849b0a79 0x15322cbc429107d 0xb41d546338976)) (q (w 0x22420e48038062 0xb7442548fd810a 0xa3c261854c91ff 0x20403f8500851f) (w 0x240e04e83a49203 0x241642588010f89 0x152c3e284bd0eb1 0x23ae01d88ea920f))) (q (q (w 0x20a626082ef1051 0x362484c3eb0e91 0xc4435c490b8262 0xd2486c08100f6) (w 0x1e1a487c00b001a 0xbb41d547878852 0x8f40eb823e85db 0x2446085877a847f)) (q (w 0x10c4313491386c6 0x180427f4915885e 0x12540eb81d50fea 0x1e244894601897a) (w 0x74c07b857e922f 0x240427f81bd0692 0x1f243fa834d0a7a 0x1f6430d87b10872)))) (q (q (q (w 0x18fc32185fb0bb6 0x12f421084950c82 0xd1c2048384869b 0x240427e80630ba6) (w 0x1534300810b092a 0x152c1b182f30062 0x245a1a3c4bd069a 0x91435849178062)) (q (w 0x245c2c28207046e 0x54c1a480f7037a 0x10e43e487f50a7a 0x17ec2ed87d90f62) (w 0x12541a386190c2e 0x1804145854b0842 0x8de25e834d0a9a 0x10242eb82dd0709))) (q (q (w 0x3dc0de804d06ba 0x1ec429e890109fa 0xd243f387d90c32 0x203c30185db003e) (w 0xd342a58237088a 0x7e24a8421097a 0x215a11bc42d11b1 0x14741e2434782a6)) (q (w 0x2c004862c869b 0x1f9c30b435d8d86 0x9940e282688813 0x180641f85a8838b) (w 0xc123e4c3990839 0xbdc3be48578592 0x216422448d985ea 0x15425948598756))))) (q (q (q (q (w 0xa1433f44b380ae 0x147c402467f8a3e 0x18bc1ea8664922f 0xc0028007122e) (w 0xed423585368ccb 0x245e14e855a8a6f 0x5421088e71071 0x246600f861291cf)) (q (w 0x184a485c3b31215 0x194c3ee882b11ce 0xebc311865d049e 0x84c32a87e90766) (w 0x18bc33282070a3e 0xc00280070cfe 0x14642f685168ca7 0x1592473c42105e6))) (q (q (w 0x145c1d28913013e 0x15d411e823f00a6 0x17dc2ff84a71022 0x2cc3268649002e) (w 0xf842ad867a8acb 0x8f4029828b051a 0x196410384a71022 0x84c32a80b3042a)) (q (w 0x27c1ed85a6894f 0x11040a283a50142 0x1e4c21284270aca 0x11642fa8015092a) (w 0xb74473866908c2 0x1c00280170006 0x129c2ec864d0c92 0x14cc29a83af0cba)))) (q (q (q (w 0x194c33282070a3e 0x19fc31782130caa 0x5e0018005000e 0x8400b890b0ca1) (w 0x106200bc6650046 0x861be83e1023e 0x1e12011c9190029 0x1f5208fc425084e)) (q (w 0x111c24481eb06fa 0x1e6421c81870622 0x16b43f385730b8a 0x10840ac88bd0b52) (w 0x7ae0d88480830f 0x1400180170c55 0xa744474003800e 0x1e1f78828800b))) (q (q (w 0x5e25c84290c3d 0x921bec27104c5 0x156a001c52b0006 0xbcc28b402587f6) (w 0x961538024894f 0x9be2b585b704dd 0xcba2b2c0b70751 0xf6c42042c5858a)) (q (w 0xe0018672865f 0x2be14a80af0479 0x115a11fc23f0ef5 0x117c011429582ea) (w 0x15ae0f185588047 0xbbe1f782ef074d 0xea22b9c59d02bd 0x17b446d80cb0042)))))) (q (q (q (q (q (w 0x16b42d785c50b22 0xd641c340218076 0x16de106883e86b3 0x11fa30fc1e502ed) (w 0x11fa324c3c306f2 0xc92326c33909a2 0x15e401e465188be 0x194e1c8850c8af3)) (q (w 0x30232ac4c50a99 0x196612282490542 0xb0232ec0ed0789 0x7c00a466583ba) (w 0x19ce0f385588cd3 0xe9a33dc2f311d5 0x30233fc2f307c6 0xd6418647d58226))) (q (q (w 0x7aa1acc03b11b6 0x14e20f5c42d09c6 0xebc476482988ce 0x19861d7866091cf) (w 0x169a475c2a30495 0x244e0a2890b8286 0x191e3d886471215 0xd8e1d583630751)) (q (w 0x242e1cc845b0649 0x18d2144c0030511 0x19dc30949198f76 0x115a48dc4b7097a) (w 0x244248ec42d09be 0xc48d435b86b6 0x246e07e80ec9223 0x129248fc4211049)))) (q (q (q (w 0xc02d44a58006 0x12ae00184aa80b7 0x1f92143c003050d 0xc3fb47e58006) (w 0x161e00185868fef 0xe233bc0030ced 0xc01b40398006 0x1be001806e806f)) (q (w 0x1aa01ac0030069 0xc348406b8006 0x1b6001806c8d23 0x22c2257c003095d) (w 0xc46e48b18006 0xe001890e91bb 0x243e11880950fed 0x8f40ac80b30dcd))) (q (q (w 0x149432c423b8476 0x3400486228cb3 0x8aa490c6ab0016 0x18d2115c2350a3e) (w 0x1acc0058009001a 0x1ace2758870846b 0xaf2491c2a70ab5 0x9fc3f249258402)) (q (w 0x16a3f2c5430a7e 0x9e402d4927839e 0x40c493492984ee 0x1212081c231045a) (w 0x4405449278366 0x92430f82469257 0x5440c482ba8c3f 0x98c132813b01f2))))) (q (q (q (q (w 0x15414b822b048a 0x24b407d8782925b 0x215c195492d852e 0x244061432b8652) (w 0x1f4a42bc0d901ae 0x221c0ba492f8156 0x20fc2d4878e9263 0x24d610488f09267)) (q (w 0x203a49bc7e70bcd 0x102421c493985e6 0x24ee1c182dd09fa 0xb9a49ec0eb0791) (w 0x504426493f859a 0x25061f08806909b 0x1b0c1fa83d10d7d 0x19c032806907aa))) (q (q (w 0x19e248843a80cb 0x1b5a034c0eb04cd 0x2443fb45618ac2 0xcec1e146c38462) (w 0x1e5e1d187969287 0x126c29e81bb09fd 0x2c41f883a88377 0x130c149854c8163)) (q (w 0x126e1d085268527 0xb04135828b0991 0x21420c83e10586 0x228436b8089010e) (w 0x116411b804e8993 0xebc35d88330d8e 0x17a41d382eb0da6 0x132436788fd0c82)))) (q (q (q (w 0x224042841907c2 0x20642df404f8a92 0x1abc363867b05e6 0xebc23384590d76) (w 0x12dc28a86d30d56 0x10641f0804f0a96 0x21c04284c90d9e 0x1062027c8fd0112)) (q (w 0x1b5c044808500ca 0x13e02786db1142 0x19612388c50495 0x13c47e83b30da5) (w 0x21600780ec809f 0x542043c3eb1065 0x213421d4089826a 0x1326248842310a2))) (q (q (w 0x20ea355c2130489 0x1542027c561009e 0x75c43d45618bca 0x1f720ebc4cb0a9a) (w 0x17ec42146af8a56 0x122c27e86190846 0x4cc21d46bb8706 0x14ac4714133884e)) (q (w 0x1b3e109866c8d8f 0x1202369c29d0ab1 0x27411546d78366 0x206629685408db7) (w 0x5d241dc13702a1 0x3c30f413d827a 0x5d610987f70d86 0x8ba1ebc4bf07ad))))))) (q (q (q (q (q (q (w 0x164c2f14843813a 0x178e47487748b27 0x1faa426c00b11b9 0x2c33b47eb809e) (w 0x23160278009001a 0x23123eac0970fa9 0x34309481f903e 0x2376027800b0012)) (q (w 0x249a471c42d1229 0x10c445948fd886a 0xd6e040835a9167 0x71a23dc42908f5) (w 0x199c46a41c786f2 0x1f603e858c91ab 0x23620aac02f02a9 0x74489458d8062))) (q (q (w 0x13b403a84ee91b3 0x13be23a88a489db 0x79c426c04f1099 0x244e01f8194914b) (w 0x1e8a48ac03f032d 0xd4417349278232 0xc144a2c3270652 0x34004862e928f)) (q (w 0x106a4a4c04f0016 0x7a4278441b8262 0xe0c17c88329297 0x252217cc2f305ba) (w 0x7a4272894d854e 0x21c24a7c55b0aae 0x23c43d6487189ce 0x254641783c28f5b)))) (q (q (q (w 0xd9e1b3834b0739 0xf4439f49538786 0x24001495587aa 0x25c0764003809e) (w 0x256624a872692af 0x1e824adc2dd1271 0x131440747a18846 0x1e924aec2f3101f)) (q (w 0x18fc2a9495f865a 0x5940c94961907e 0x258e0b3824482cb 0x103c09785870a25) (w 0x824120440f809e 0x82427b4965851a 0x82441f44f7851a 0x244e234891292cf))) (q (q (w 0x255a4b4c0e304cd 0x13ac2af49578226 0x16c06f83c48abf 0xcf24b5c04f066a) (w 0x192a19ec36f059e 0xa22325c7990c86 0x7840da4289809e 0x25b623f8483086a)) (q (w 0x2c004800d0be1 0x78c0da496f809e 0x1fd24b8c48508fe 0x21ea2b0c4bd0ac2) (w 0x19b22a8c5510bca 0x87c00787bb0122 0x114c493845092e7 0x23da493c04f0492))))) (q (q (q (q (w 0xf1a47bc04f001a 0x9f412e805b066a 0x10213ec04f04fe 0x117c1928321076a) (w 0x29c041427f809e 0x73c0e6822a8643 0x24a60278928839f 0x13c1fe83ff10d1)) (q (w 0x13c00688f490d3 0x19e211806691eb 0x34005803908a9 0x25d6027884d0012) (w 0x16a252c04f0949 0x13c3d1405b809e 0x10e02780428f47 0x12aa020c04f0081))) (q (q (w 0x13c14344ab809e 0x161e0278586850f 0x22006c04f0019 0x13c0054009809e) (w 0x12be02784ae8017 0x1f92458c04f1161 0x13c08147e5809e 0x13442698008809f)) (q (w 0x25de17988648207 0x2a4bcc4eb0ab1 0x6bc005497b854a 0x16141298478835f) (w 0x94e320863f0c1a 0x232e22888cb08a5 0x149a143c4a9050d 0x58c01b44a98a52)))) (q (q (q (w 0xed4237497d8cb2 0x184a4bfc8170fd2 0x16a4c0c3a10746 0xf141e180e3066a) (w 0xa0c140805a9307 0x233e26288ce930b 0x8aa4b5c3f712d5 0x14b4410498782a2)) (q (w 0x7260e482049043 0x207e2288173103d 0x2a44c4c05502a1 0x10bc01a498b8fee) (w 0x84c4b1498d8862 0x263e109887892c7 0x16024c8c33b12e1 0x136400145818b36))) (q (q (w 0x1384001459b89ae 0xc124499389c6 0xa843f58213053e 0x240068628932b) (w 0xa1e1438542932f 0x114a43cc92710f1 0xcec23f4999914a 0x26760fb818e9337)) (q (w 0x1dde23182fd0eed 0x18d24cfc4dd0ab1 0xc9231ac431085e 0x53c11549a1905e) (w 0x5960a581649347 0xb84192834b05a9 0x80c22e8194934b 0x26a614f82c0934f)))))) (q (q (q (q (q (w 0x265a3d6c4290f59 0xe844a149978016 0x26ae1e887409287 0x108c3c949ad8ebe) (w 0x25c06149af8916 0x24a44b440978226 0x1204250858712d3 0x238c30949b1842a)) (q (w 0x244648884bd0976 0x9c1a8831306f5 0x9742a349b385ce 0x26d61e183c70a3a) (w 0x26d64da833105cd 0x229a4dbc0a90455 0x177c3e587910a9e 0x240c06a49b98bb2))) (q (q (w 0x1d9a481c9b9136e 0x26e63b68775120a 0x5c434785451206 0x884007828b027e) (w 0xe924ddc43107c2 0x4d422b48439086 0x1d424ddc4311376 0x1a3c48149bd87aa)) (q (w 0x8b428d813f02c6 0x1a3e1f0800f0516 0x1a3a481c3d50ea5 0x26e4236814b0442) (w 0x9744dd854507c2 0xf0c1e4837904c2 0x15d4421468f91fa 0x1a8422048438bfe)))) (q (q (q (w 0x4fc0a087711086 0x98412e84ed089a 0x8844da83c71366 0x1a3c28e852111fa) (w 0x15c18d831d0626 0x20bc009802705ce 0x99a226c2d7053a 0x240c4dc484384e2)) (q (w 0x11341f083f30a82 0xc74189868f0a3a 0x9c02b88fd0636 0x4c16b82e7105e) (w 0x12ec0be431d853a 0x1136400843882fb 0xf9c3a945418a9e 0x23f4276837a8d1f))) (q (q (w 0x26ee1ea8756936b 0x26ea4dfc9030ee1 0xf84350828b0a82 0x20040c14541909e) (w 0x1d9c3aa848b0872 0x1504449876d0eea 0x117c4da83f3109e 0x9c1a888fd0626)) (q (w 0x4c16b82e7105e 0x1cda0c1c31d053a 0x203218ec75b05e6 0x1d9c3aa875f0c96) (w 0x10c429345418eea 0x1dbc1f387508c97 0x26d61f3874c9127 0xf9c3aa49c1803e))))) (q (q (q (q (w 0xc7440749c38eea 0x1a843b7875b0ec6 0x229c2048876901f 0x1d5c39e87690ec2) (w 0x102422689068813 0x21de42786a1101e 0x150639d85410ed9 0x19042fd84ef0ec9)) (q (w 0x20643b987710a9e 0xa2c1e183e107fa 0x136c4d9490791fa 0x1ffc3b949c587fa) (w 0x26cc25b858f0282 0x147447e884f0516 0xb5c013845b120e 0x4c0c1882f138a))) (q (q (w 0x163c09b88428fff 0x241c28e87ff077e 0xb5c417802708b6 0x1ffe0c182210026) (w 0x9a421c9bb0ee9 0x60c00987ff08ca 0x1ffe47987648307 0x1dc432a880109dd)) (q (w 0x1dc2479c7650eba 0x153a483c7650f42 0xff41e349b38c82 0x147429f89be938b) (w 0x3b41e383c907e6 0x3c00982e700ae 0x271e0c18073105e 0x271c1e4851d0a69)))) (q (q (q (w 0x9c02b831b01da 0x4c00782e7105e 0x8b20c1c18300e6 0x10a422349c7930a) (w 0x212e42587669393 0x1db24e5c6a10871 0x1cf2425c9cb1096 0x3b2423c761108e)) (q (w 0x7c39349cb81f6 0x47408a83c6939b 0x273e0098026822b 0xa2c479c8f30ee5) (w 0x147445987e90a7e 0x7a423f897b0792 0x15c007800b01da 0xb5c173882f022a))) (q (q (w 0x273c189831b0026 0x784240497b8306 0x23ec1e149cf83d2 0x1484173882f00ae) (w 0x25ee009800f12f6 0x5642fb87b50f0d 0x1da43b7871b114e 0x274638387750ec2)) (q (w 0x3a44e9c2990015 0x9741e449d5878e 0x1d9c245876c93af 0x17ec42549d98d42) (w 0x2744425c54f0c82 0x4744e949db909e 0x25ec0c1882f13aa 0x4fe0d6813e8307))))))))) (q (q (q (q (q (q (q (q (w 0x9a4bdc9050ed9 0x144a189c3130592 0xd4417449d586a2 0x4434049dd8632) (w 0x1dd24efc02705d2 0x7c3b548a7914e 0x278e350853c93c3 0x27963b388450ed9)) (q (w 0x212e427884b1085 0x279e1d083a300d9 0x77c0f489dd0a25 0x5e104801693d3) (w 0x10bc03680930cd9 0x272a4f5c51b0a46 0x27ac22b49cb8126 0x118c0f281e90626))) (q (q (w 0xb5c479807113be 0x11ac4ed49eb8516 0xa7c4f589db88be 0xa2c16b89e9054a) (w 0xf244ef83c307c2 0x1c4417818313ce 0x1d94422876a93d3 0x1dcc2a786410bf6)) (q (w 0x151415a841c908b 0xc6c4f482a50806 0x279c1e483c313be 0x20bc0c1807500e2) (w 0xfcc4df42b593ba 0x2434082e693d3 0xf541ae4681801a 0x344a483f513d7)))) (q (q (q (w 0x1ba4f6c9c5078e 0xf0c4f7c3a10746 0x27b24f9c3fd13e3 0x27b641789f30d02) (w 0x27d601a80370491 0xf2429283a10746 0x14ac36749f7905e 0x27bc1e189e908d6)) (q (w 0x27dc4ef89cb0d02 0x20bc08a89ed0566 0x277e28e853e8d9f 0x4544f986810792) (w 0x84c41049ed905e 0xacc4fb89cb13f3 0x60c15a86cf13da 0x203215ac82f022a))) (q (q (w 0x1d8439e85f70f6a 0x1b3e3b4876f114e 0x1e1a453c2990569 0x23dc46e878782b2) (w 0x119422f846b002a 0x1aa42fb87b511ea 0x252401386270922 0x27cc11a800d0012)) (q (w 0x20bc08a82d70552 0xf0c1d0862a8553 0x23d2354c82f0f2e 0x1aa44f488f58012) (w 0x2212354c82f022a 0xba44f6c05902a2 0x1aa4232846713e7 0x27de0c182b5114e))))) (q (q (q (q (w 0x9c31780230c51 0x20bc3cb83c30742 0xb5c4ed80268047 0x118414a49db87c2) (w 0xfcc1bc884b052b 0xa5c4ed800d059a 0x1aa44fb802307c2 0x60c14582d70552)) (q (w 0xad441781150626 0x14744eb4023914e 0xad4011853f0a8a 0x13143af4023905e) (w 0x17ec48342a98ece 0xad63b9854f0c82 0x241229fc49112b9 0x1c94390872707ce))) (q (q (w 0x212e10982308d53 0x10263ba84090edd 0x1ba453c0750805 0x922482c8670596) (w 0x1bea483c2130d86 0x1d343a7870f0f0e 0x13cc46247878ea2 0x24f61d1893c92bb)) (q (w 0xf0a1b8c00906e2 0x25b2482c797120a 0x25c245dc1e91176 0xf24173852100b2) (w 0x275e4178681001a 0xde449f805912d9 0x275c4f783c3038e 0x71e41781151176)))) (q (q (q (w 0x1dcc3b889e10eb9 0x8c0c181c69177 0xe8c44d8008838f 0x14841308484927f) (w 0x1b24b6c3c3078e 0xf223bcc1e90ef2 0x11fc241852104c2 0x119422f84f484c3)) (q (w 0x9c037862b09eb 0x9842aa8379001a 0x45449e896d0ef2 0x71c0118183105e) (w 0x60e10487928047 0xaca0e3c5290a69 0x2614117426180ea 0x155610989c68567))) (q (q (w 0x1cec3af880d0ed9 0x1cc13047798ece 0x25b629684aa84c3 0x1d8a4e3c3f306f5) (w 0x1d624edc75b098a 0x276e4ed84bd0976 0x144a4f0c00901d9 0x267c43449f783f6)) (q (w 0x27ee01188698ab6 0x1ca438b828d11e5 0x1c4c45b86a491e7 0xa343d08724916f) (w 0xa3438c47a1916e 0x23cc3b949fd8e56 0x1d40bb824a93ff 0x255c08b800f0806)))))) (q (q (q (q (q (w 0x20bc1e480571152 0xb5c4ff4a0185ce 0x9c22d84691402 0x28064a889fb0046) (w 0x1a92126c1730499 0x1c5c248869d1002 0x280e39487650ee2 0x7ec28988a50495)) (q (w 0xf2402b895713c2 0xfdc1f9886705ce 0x9c18c845b13fe 0x8c16b89511402) (w 0x19f44544a0193f6 0x45c4e5467d8792 0x281e2968526940b 0x22a422d84b10132))) (q (q (w 0xb9c41783c900ae 0x2665008951004e 0x255c3b987d311e5 0x124441a48f3878e) (w 0x20b404e87650ee2 0x28064278691048a 0x91401a816d0005 0xfdc1f9816d848e)) (q (w 0x15c47989ff1402 0x27fe292824491e7 0x20bc22d84ab11e5 0x14941d182e7004e) (w 0xb5c4fd80990a3a 0x237c03540998046 0x11c426685768957 0x28141e442e385c6)))) (q (q (q (w 0x12ac02d45778786 0x6d206fc0df01ce 0x11fc241843513ee 0x6d6173882f00b2) (w 0x120621a81af0901 0x26417183190369 0x134400589d6836b 0x6d604c81b509a6)) (q (w 0x6d60da8469004d 0x6d60da882f11f1 0x6bc16081270fed 0x25c428384d1026e) (w 0x20bc02c847f090a 0x147429283a305ce 0x26401181b50a42 0x3c0a882308133))) (q (q (w 0x15dc47c88a910c2 0x15c02c83c30792 0x26fa0dac2e7105e 0xb8e41783c307ea) (w 0x1dcc4ed844d0a95 0x118c33e83c28633 0xb9c013882f00ae 0x120e0fb82bc889b)) (q (w 0x1c52255c8010f41 0x11340da4507803e 0x11361ea874e836b 0xf5414687d30e1d) (w 0x1dcc4dc86a9056a 0x280c28f824c856b 0x1dcc15a83f313c2 0xf2447c895707c2))))) (q (q (q (q (w 0xb9c41780570786 0x6d401182e305ae 0xad20dac09908da 0x20bc02b83c912ae) (w 0x25441f082d705ce 0x12ac2a5424d85c6 0x258c42789db108a 0x9c34084630ee6)) (q (w 0x219c1e482d71372 0xf8412683f707e6 0x8c0da82e312a2 0x10544df41b58132) (w 0x9361e380ed021a 0x5bc3b989ff1405 0xfdc1f9895d13ce 0x9341f089bf07ea))) (q (q (w 0x9361d1852108da 0xf1c20a810d01d9 0xf841fa8318821b 0x118c42789bf021a) (w 0x20bc02b831b049a 0xe8c173802713ba 0x8c16b89d9036a 0x6bc4b841b58132)) (q (w 0x20bc02c848511f2 0x936216861d05ce 0x23740058669132d 0x224215ac0091292) (w 0x1a7438843198256 0xfd44a844ab8e46 0x93612681b48a3f 0x187623f81e30909)))) (q (q (q (w 0x26fc28f824d1175 0xde41e340998132 0x1d32126c0ed035e 0xfdc086451f87aa) (w 0x12144b8824d137e 0x15c02c831b08fe 0xb9c01389dd105e 0x6d404c85210746)) (q (w 0x1edc28d8a068133 0x20bc02b83c910c2 0xd2086c09905ce 0xcd417341b58122) (w 0x43403988f910ce 0x23144598676821b 0x19a61048716849b 0x4322c0c581028d))) (q (q (w 0x279a04cc09913be 0x2192086c525116a 0xf544a4467d8412 0x1c4234ec35d0d03) (w 0x145a354c70b1066 0xc763758715063a 0x7423dbc0530dcd 0x19220fac1a503ea)) (q (w 0x44c1e346498672 0x1a3e34787728227 0x1c82089c11b0225 0x211a400c72b07aa) (w 0x123427f48458f32 0x2134001824a908f 0x113622687668497 0x1ce228fc51f0ebd))))))) (q (q (q (q (q (q (w 0x219e3ae8765119e 0x56421488450b05 0x1d84383871b0412 0xa422c72d0ed2) (w 0x214c39d48b3817a 0x214e3af876d0eaa 0x14941e488f910c1 0x22d64de876c90c3)) (q (w 0x264013831b0fd1 0x149c09c866c8133 0x9a09cc2131096 0xecc3f448cf88be) (w 0x5ce0b9824491bf 0x1b4037806b0569 0x203c4e0887691e7 0x1a62204c4090a82))) (q (q (w 0xfd4209454180ea 0x4fe09f800a8d33 0x21de09f81610569 0x255e07483f7078d) (w 0x271c43b851b0b1d 0x23cc47e814b09da 0x24f410a846d0d32 0x255c40c831313ba)) (q (w 0x26da34cc099105e 0x15c3e482710262 0x24f41738699004e 0xdf243bc099105e) (w 0x21dc10a8151026e 0x9c011869908d2 0x1a6617380590132 0x1a6404c8819137d)))) (q (q (q (w 0x1bc035869c8d33 0x6b41be469d80da 0x6160c284ee90ef 0x20bc49e88fd0c55) (w 0xfcc44a49718132 0x221c09b813f0b1e 0x9c413189570862 0x1b40db413f842a)) (q (w 0x25c41388263027e 0x8c417893d042a 0x1a6417380590132 0x1a661ea862c827f) (w 0x26440c813f137d 0x271c43b82b4827f 0x255c47988fd09da 0x24f440c8215111e))) (q (q (w 0x98c09b822c89db 0x1a74138852b042a 0x4fc232845f09da 0x206401389dd0626) (w 0x264011882f127a 0x26418d80268133 0x4fe31c89e28133 0x1dd2189c1b304d1)) (q (w 0x257218dc76d0976 0x13b6036806f00d6 0xde422b48198442 0x3a4134487786ea) (w 0xfcc4338842927b 0x6143b8486787c2 0x276c2a549578eca 0x1da40c2877492e3))))) (q (q (q (q (w 0xc4e1108312936f 0x2792441c2211105 0x18fc2fd87d913c6 0x26dc4ed854b0c82) (w 0x187400649b7909e 0x18761d088f90c92 0x68c0f189d500b5 0xdac1bc85128c93)) (q (w 0x98c13589569373 0x219c00681f90c92 0x85401182d708e2 0x7044dc800c90cf) (w 0x16c49482630346 0x8c10a886705c2 0x23e4166861d01c6 0x26416583a10792))) (q (q (w 0x86c09e887690cf 0x344dc81c104c6 0x192209ec013036e 0xb34131813d03b6) (w 0x219c22e821504e2 0xf2407188f90046 0xb2c166861d0742 0x68c440413d8132)) (q (w 0xb8424184728c93 0x34011864900b6 0x4f413880e313d2 0xb2c1d083c911f2) (w 0x2641d082e30132 0x4f413a8545027b 0x23e448d82be827b 0xf2400888a901f2)))) (q (q (q (w 0x4f4171c2cb0742 0x1d9a09ec0230132 0x4f41e144838846 0x4f604c82cb0742) (w 0x119c232801313e5 0x23ea2a2c099027a 0x151423282e900ae 0x441d082cb027a)) (q (w 0x70c0a845458132 0x854138858f04c6 0x76c15e458f8026 0x14ac2c741db84c6) (w 0x7dc43f89b68b1f 0xf8416b858f08c2 0x8c09e888f0a8a 0xfcc00682cd0c3a))) (q (q (w 0x2641d082cb11f2 0x85413881da8b1f 0x276442784388c93 0xb5c4b886410bf6) (w 0x4c16b829513a2 0x218a164c2cd0592 0xb2616682c90a56 0xb2423584610811)) (q (w 0xe8416b800d06f2 0x5f43aa42c987c2 0x1c3a0bec7670e76 0x229c16442d787aa) (w 0x1514166861d027a 0x26416583a111f2 0x192400642c98b1e 0x23e401182c907fa)))))) (q (q (q (q (q (w 0xb2604c82cb0742 0x5f64ec817d0ed9 0xb2404c802305c5 0xbcc1f3867c8047) (w 0x1cec3af87550e32 0x8c1e142c98e56 0xe84165813d00a2 0x117c17440238132)) (q (w 0x3407483ca8133 0x26140e8413d8742 0x1d7423d87648597 0xba6075878285c7) (w 0x1f8c13381e1036d 0x11ee19b800c8813 0x105a2a2c52504d1 0x222a18fc419063e))) (q (q (w 0xcb41e1458f8fb2 0x38c199805a865b 0x18761d083c50786 0x1cea034c22300d1) (w 0xff43ce467d85e6 0xdc61b887968f3b 0x99a3f1c3d50e61 0x260c1e3852508fa)) (q (w 0x1e2e145878a88fb 0xe1a433c3f10aa5 0xd16186830f068a 0x95c2a6819910b9) (w 0xd1212bc5b50c82 0xf121a2c56d0bae 0x20f430940e181c2 0x122412b43879302)))) (q (q (q (w 0x10ae215844484af 0x1c52197c3dd065d 0x1c922b6c7270f02 0x16a2dac723098a) (w 0x265412345d7872e 0x18fc129858e8c27 0x18344af83c284a7 0x1e9428e832c8b1f)) (q (w 0x1f9c3ec860d0992 0xcb4292858e865b 0xd7c2e482c4865b 0x1e941a481bd01ee) (w 0x17ec03384ef10a2 0x18fc30687d90c82 0xd8416243498a96 0xb7c24e843886bf))) (q (q (w 0x1dec1ee878886c3 0xec409887c8893b 0x70e0e1883a8993 0x1726250833506ad) (w 0xc7a3e4c1ab00b5 0x234a18fc05b025e 0x20ee1cc831f0946 0x55e0ab84cb10f5)) (q (w 0x1722265c1290585 0x1f2241ec4a10046 0x1f26132826301c6 0x23da1ecc3d9118d) (w 0x132c47a48518012 0x20ec10084d109a6 0xe6441e8985063e 0x23d426989f6863f))))) (q (q (q (q (w 0xe6418f83f707e6 0xc7e3b884711206 0x11c621a8221095d 0x11c431584331335) (w 0xb6c1ee8646895f 0x1f9c2db84ef06c2 0x124421088d10c06 0x22c1a386548997)) (q (w 0x84c19686030c7e 0x1d942658717098a 0x19c434f86d10eba 0xd1e3b8870307c2) (w 0xd242a585e505c5 0x1d9426286d10ce2 0xd1e1a382e38eba 0x25b41dd8771063e))) (q (q (w 0x4bc14182c2863f 0xc7c28585871206 0xeec3b883470ee2 0x53c0e8431f92da) (w 0x6ae13b81ff0356 0x1f4213bc3970b91 0x6ac494805b025e 0x16a1a3c02304ee)) (q (w 0x23f21a4c21512d2 0x40420c44cb866a 0x1f42080c0e308fa 0x4c4161447d8252) (w 0x8ac49f80a88a17 0x261423e850b03ea 0x53c0ff805500b2 0x6a40e841f587c2)))) (q (q (q (w 0x7d418f41498292 0x1a6414081488353 0x24fc0d282ca8293 0x5241d183c501ce) (w 0xc7c0ff8059029e 0xf840d489c31286 0xee4053823081cf 0x49406f8417069a)) (q (w 0x8c13b84690902 0x193410b814b1286 0x4b41dc40df886a 0x1414092c4130832) (w 0xe8c07040df81be 0x4c219899081c3 0x5260a086da825b 0x18aa06fc46901bd))) (q (q (w 0x9dc02d80df01c2 0x38625181aa81bf 0x69618f83470d1d 0x161c1ea81010ea5) (w 0xf8407081a50a12 0x161a070c771063e 0x37a080c509024a 0xf84073812d0046)) (q (w 0x1dc407083d50ea6 0xf543a98101063e 0x1dc418f846907c2 0x386248895a81bf) (w 0x1d743b284c50ee2 0xc7c234873901be 0x39e1cb883c81bf 0x40610189850579)))))))) (q (q (q (q (q (q (q (w 0xba4257412581ce 0x152c2a784b70516 0x19042f48832825b 0x10e4244812d034b) (w 0x1ce421082dd0fce 0x179c419412d88d2 0x11a439c812d0353 0xf640928752825b)) (q (w 0x1a7c338854f0516 0xd8424f81a50da2 0x1ce417887e70fb2 0x6a4210872908d2) (w 0x1dc42348739025a 0x49606f831f0eba 0xc3a096c9290f91 0x1ee040807b05e6))) (q (q (w 0x37c09282e30ee1 0xf9c39840df8776 0x6962968288824b 0x37a0d4c2dd1219) (w 0x53c0c740df92da 0x74600780a88357 0x17da0fac00d06b9 0x1adc1e342318c16)) (q (w 0x272c1a642778786 0x144c0e681cf009e 0x84c02c827706e6 0x7ec269840e809f) (w 0x73e0f08264839b 0x1dca165c22104cd 0x128426540df81be 0xba614c864885c7)))) (q (q (q (w 0xbc61d083a312f9 0x13602685ef07bd 0x1d420b0c1611339 0x37c45d430f803e) (w 0x3ac03740df9142 0xb142e585a4863f 0x21ec0e984fe868f 0x74e3cc861b097e)) (q (w 0xfd41aec12f0831 0x1374157855886c3 0xf663278836855f 0xf7e362807b0d71) (w 0x23d2207c2a5133d 0x161c32644138f3a 0xa9c152841288fb 0x104e06f886901be))) (q (q (w 0x2532240c1fd0575 0x2f43e944af854a 0x344f544bf8496 0x37a265c4e5054e) (w 0x3e413b45058aae 0x8d4104891e81f3 0x7a4153896f11ba 0x172621488aa8b4b)) (q (w 0x13c22e5c96b0785 0x7ca2f2c07300e2 0xdcc19f41f3868e 0x139c49188f4868f) (w 0x17be28280df09ca 0x13fc2e481b903e5 0xbdc0e982df0f62 0x1e4c2fb86150c1e))))) (q (q (q (q (w 0x20942c287ad0b06 0xeec41187170412 0x1084236817b01be 0x1ca428284b70eba) (w 0x1dac2f787650916 0x23c442a41b98826 0xe5c4c241d38412 0x60e16e818283e7)) (q (w 0x104e39987110922 0x189a026c0f50099 0x24006862501c2 0xa9c25788dd0016) (w 0x1d64209875e81c3 0x38207ac84f0e46 0x12dc3ce855b08ca 0x3860dc855709ba))) (q (q (w 0x1cc02b833104ed 0x1cd4262873c8827 0xadc027805a88db 0xe440398419025e) (w 0x13e070841304c2 0xbcc37f81d30e25 0x98623685b5098a 0x2342209c6051015)) (q (w 0x1cd438e870b126a 0x984209846d8dee 0x3d4209c84f108a 0xe92257c28b132a) (w 0x13c257404d809a 0x6e4232846701c2 0x1f9c16e87a0809f 0x11b44fe880b0c06)))) (q (q (q (w 0x213c209884504c2 0x914103883e84c3 0x21641d581530bce 0xbcc4278413925e) (w 0x54c46f890688db 0x19c04581410a56 0x20942cb85f70c06 0x2241408924895f)) (q (w 0x91429588df0d86 0x1cf42578207048e 0x226427846d0e6a 0x22439d82f30825) (w 0x19b2044c84f04c2 0x274122852b105a 0x12443c98835040e 0x1ccc3af80f505ba))) (q (q (w 0x13c42780890eb2 0x3840dc846708ca 0x1363e7804c809f 0xb744dd853f0899) (w 0x93c0c340898fc6 0x22207ac03b051a 0x6e4070804f08ca 0xaa44e18806830f)) (q (w 0x11940c387750e76 0x13c07081b9109e 0x180a027c04f0a3e 0x61e40580e1865a) (w 0x149c30f84330369 0x14ac34a82130272 0x84c4ca816c8273 0x1934284837a82db)))))) (q (q (q (q (q (w 0xb940b6833909a2 0x14841d183a110ea 0x14d41098139076e 0x5b6295846708ca) (w 0x108441f820905ad 0x179c1f3883284c3 0xbcc0e9426184c2 0x9840e9c6fb0e1e)) (q (w 0x11943f184670842 0x6e4400804f02da 0xb5e09a803684c3 0xe8c1d082e58cb2) (w 0x14ac09c855511be 0x2740a087fc86f7 0x104e16e822f045a 0x17643d981490749))) (q (q (w 0x104c10388250bee 0x1136210814985ba 0x215c236c119057d 0x12be09883b301ae) (w 0x259207ac2dd01e9 0x2cc10481590c02 0x113437086f70e16 0x14ac4c2837b095e)) (q (w 0x119c1bdc421008a 0x11360dc846501ce 0x137629589850291 0x1194073844d0e3a) (w 0x5d2226c4210372 0xecc1d183a105ca 0xb9629587e90272 0x986027844d04c1)))) (q (q (q (w 0x13c232816d0591 0x5b613084210372 0x119c0b680e706f5 0x6e4232872b009e) (w 0x133c421816d84c2 0x108426e4261809e 0x119439e826101ce 0x6e402784cf02da)) (q (w 0x8ea130c51f02db 0x1b9c12780b30042 0x95a11dc7230412 0x8ea12bc7930b0a) (w 0xb94388828d11be 0x119c37e872304c2 0xb7402784cf0ec2 0x6e40b684650e66))) (q (q (w 0x5b600f89bc809f 0x8ee027801f1169 0x9860a0809d1095 0x156c2ab82a50995) (w 0xdee104870a85cb 0xb9611d82e51375 0xf543a780e10f0d 0xb944118557096e)) (q (w 0x386027823b1376 0xf543a781870e61 0xb944278557096e 0x384235823b1376) (w 0x1eec38c40e18372 0x1fd431080ab02a6 0x19042f485db0bc6 0x1dd44e184bd0a96))))) (q (q (q (q (w 0x61e21087550eda 0x3840278705129e 0x20dc0df83d68477 0x1f9c3da87b30872) (w 0xf941f485c10b7e 0x1cec16e82f910a6 0x1db436a86a30cea 0x1c620dfc7550842)) (q (w 0x61c3b38823002e 0x6fc23587050476 0x6e4070872b0eda 0xebc3f44017809e) (w 0x61e4e6872c81c3 0x13c11dc0e108dd 0x9da172c1b9002e 0x15c02c83350b96))) (q (q (w 0x53c052805a87af 0x23cc1eb85550566 0xbc434a85270866 0x29629582130f5e) (w 0xf5c135852104ad 0x13740a4828d0412 0x1dbc39b871505ba 0x1c6a12bc4210a56)) (q (w 0x125400f873d0306 0x5c052842104ae 0x61c0dc82e508d6 0xc3dd4183809e) (w 0x189212bc2b1114a 0x242fb80151072 0x248c2d2800d0016 0x155c27384e504ae)))) (q (q (q (w 0xb942358183111e 0x60e00b81b9009e 0x95e39e82dd0d9d 0x7c39b82dd101d) (w 0x6e4172846b04ae 0x9da12bc183009e 0x252c1b6837306c2 0xac644785570bca)) (q (w 0x5c027818304ae 0x126424b804c8307 0xb7441b89390c06 0x134070873a809b) (w 0xeec3ba84bd009b 0x1b5433a84070372 0x13212bc04f0eda 0x1db412b8557096e))) (q (q (w 0x101c0c186750daa 0x13c0dc83bb002e 0x13616e873c802f 0xe6a0c1c16d1085) (w 0x5dc12242578696 0xb9610980710542 0xbc64ed84b90ed1 0xd863b684bd0ee9)) (q (w 0x60e421818302f9 0x294027823b0371 0x13c00b81b90a3e 0xe6e00b851e814b) (w 0x3c10b814b0fed 0x5c295838711be 0x1e4c20f89430372 0xb743ad84950412))))))) (q (q (q (q (q (q (w 0xe6c11d846b0e66 0x1c8c3af80a50e22 0x29600b81b9009e 0x5c027823b0a3d) (w 0x231c2a6423b8372 0x13f407b826d06fe 0x185c31f81850702 0x11ac399832d05ba)) (q (w 0x1b1434986670476 0x2943ac89db091a 0x13c3ad87610ebe 0x2960dc80170e46) (w 0x7a427282a711b9 0x147c44782b10aae 0x5e0528017009e 0x296294828700a1))) (q (q (w 0xbe200bc8a1002d 0x14a414440f787ce 0x1cc421081d2830b 0x3ec05441b98e42) (w 0x5c40b40938126 0x196416b87f6802f 0x3ee10983a30742 0x1d5a0e9c1cb00b5)) (q (w 0x8ee3aa874d061e 0x19720b6c16d1375 0x3444a834700ae 0x6fa143c51d0012) (w 0xb02158c75f076a 0x79c0f285150822 0x6540cb813502f2 0xebc29c42f98406)))) (q (q (q (w 0xcb61d98538861f 0x24ea1a3c48909f9 0x12c405443878916 0x84c07d8527045e) (w 0xe6e3db87108153 0xb121ddc84f107d 0x148408642c58682 0xd061a0835e821b)) (q (w 0x24b21afc4351161 0x10c42fc43d78426 0xbc622182f087cb 0x25ca0d5c1fd0355) (w 0x15419044118a56 0xad600682b48643 0x76a204c2150811 0x148c40c41db8532))) (q (q (w 0x3ee28e80fa889b 0xcf224bc2f70f81 0x78424389cf069e 0x4743f58457118a) (w 0xfd421683f90ab2 0xf5a0f0c4df0aae 0x13e4178427984f2 0xc86141832085e3)) (q (w 0x12fa19ec2230899 0x1234129434f92c6 0xf5e308858284a7 0x24006800b0c49) (w 0x12361da88ec889b 0xff41ff840f12dd 0x61e0c3872a8963 0x1eea25fc185109d))))) (q (q (q (q (w 0xabc265c003109a 0x137e0a98560855f 0x13f617a879b088d 0x25da282c09d0cd9) (w 0x8d422685098412 0x12c4157840f08ca 0x5c1ff83fd07c2 0xac411c86ee855f)) (q (w 0x92a158c3d50e32 0x103e15186ab0ce6 0x82411c878d10c9 0x2152158c2b10e1e) (w 0xac43f444b18c06 0x14cc1578801081e 0x5c1f083fd07fe 0x148423e42af9142))) (q (q (w 0x8e437241398272 0x103e1ea870f0563 0x12340dcc3d50371 0x80c00b83e1081e) (w 0x8e424686ee881f 0xb263ba87190592 0xb0400b83e1081e 0x47408d81110fa6)) (q (w 0x44615788a1002e 0x205c23384650371 0x5c15783e10592 0xaa440341b99142) (w 0x2243ba873b0553 0x11941db83210272 0x6e4299853510de 0x5c1f081110806)))) (q (q (q (w 0x228440082af1142 0x446157816d0113 0x176c2f184fd074d 0x152c24b86410bd2) (w 0x1b543ba83610e32 0xf8408887550cea 0x22841578089002e 0x1eec14584de8223)) (q (w 0x17a42f180ab0fa6 0x1db41b0854b0c82 0x4440b687550eea 0xabc044801707c2) (w 0x12aa044c52b1142 0x44639187111182 0x22604488a10a3d 0x22425f851f0842))) (q (q (w 0x64c0ee81788113 0x22844df4139832e 0x230a044c08902db 0xecc42b41b98412) (w 0x1c6c2108508855f 0x161c28942c98e7a 0xe5c25b88b70643 0x137440387e700ae)) (q (w 0x7ec41982dd0bce 0x6e438c82350e16 0x261416143a78842 0xf841d382c8881f) (w 0x239c45083f507ee 0x168a1d3c01707e6 0x734161898501ce 0x92a073c1fb09a6)))))) (q (q (q (q (q (w 0x2654122840d0cca 0xe9c0e6c5350426 0xe9e00b83f707e6 0x1d84073884f0221) (w 0xfd41f083a711ba 0x5c1fb83f3039a 0xb2607082c88223 0x1c620dcc4210371)) (q (w 0x228416481b90a0e 0xb0c0ef82be8373 0x14f4373826b0262 0x18fc2f487d900a6) (w 0x1d6c24a84ab0c82 0x6e43b0875f0e22 0xfd41f08111056a 0xfdc1f981cd1142))) (q (q (w 0x10cc24d4111802e 0x4f619d813c8373 0xb261ff82ad0ab5 0x9121d3c2f50855) (w 0x7140db421b8436 0x10260498408838b 0x70c0a881cb00d1 0x134c0d889b080d3)) (q (w 0x99c17189288397 0x26c4268800b01d2 0x85421a81b30396 0x83610685688397) (w 0x6d2171c52910d5 0xa5c3e981b91106 0x14ac10a8271045e 0x14c14587c28373)))) (q (q (q (w 0x10ae04986ef0f06 0x98c0ac828b0aa1 0x10ac29b81c30e0a 0x270c38c8361037e) (w 0x9c411788850eea 0x22842958089042a 0x6fe450823b07aa 0x98c0c185370385)) (q (w 0x9e414b81b90152 0x2284442851f037e 0x14ac044821504e2 0xaf40c681c88153) (w 0x2a414e853305d2 0x224295888504e2 0x60e21084128153 0x1cea0dcc465102d))) (q (q (w 0x2940dc83d50306 0x60e295821504e2 0x2a20dfc89f0385 0x13720c1c0890306) (w 0x6e40a8873100b2 0x14ac05481cb10de 0x1cc20a8c089110a 0x1244049895b091a)) (q (w 0x6fc3a78267098a 0x1d5c3aa842102a2 0xba444280a50306 0x854138822f0152) (w 0x29428f852b0112 0x70c13141518152 0x9c40a8829d1056 0x2240548215110a))))) (q (q (q (q (w 0x54628e85328153 0x60e19382cd1289 0x72e3dd87eb0fa5 0xca419383510739) (w 0x73e0e7826684f3 0x7e4166c1670329 0x15c02a84b483f3 0x10ae48b8016873b)) (q (w 0x4f603880730279 0x3a43cb831300d5 0x9c4441413d827a 0xc4e3cb894311e6) (w 0x10640988093045d 0xf1c365825d06da 0xa6c14c82b50672 0x250c47982210626))) (q (q (w 0x976054886b0f2e 0x53c117814b0811 0x97410a888504e2 0x205a12ec0a90f5e) (w 0x105a12ec25d08de 0x92a189c1310766 0x1034160821b03ba 0xaba0eec535052e)) (q (w 0xba415a424b8262 0x9741f983f710d6 0x61c391425d8152 0x97408888a1030f) (w 0x1874036425d8152 0x68e3cb81ad0346 0x6b60d185450789 0x24a157c2f91051)))) (q (q (q (w 0x9c43c182bf0262 0x12bc2338044856b 0x119c15742f9865a 0x10c04982670386) (w 0x8bc15a829705f2 0x97410a888504e2 0x16d440342af8152 0x1c744b7842101ce)) (q (w 0xfdc08887230e5a 0xabc00b83e107e6 0x4f200bc0a904ba 0x24c13340e787ee) (w 0x8bc0e1813104bb 0x9c417481c90586 0xebc3e68215110a 0x5c47380a9002e))) (q (q (w 0x4440c342af8152 0x5c15788a111ce 0x1644c140178152 0x446295801680b3) (w 0x44405483f50855 0xc0c01b84528223 0x11441bb8452830f 0xdcc1b7844e855f)) (q (w 0xc0c1cf8186856b 0x2294227418788c2 0x12ec1c342f988a6 0x18a400a862d0c4a) (w 0x10c4217841f11c6 0xcc1b38324870f 0x1e5c1e189050072 0x93409d893c873f)))))))))) (q (q (q (w 0x24f44ba440988ae 0x4ee228816f0276 0x9fa0b7c4f30529 0x24141c3803906ce) (w 0x10bc29087970786 0x9fe088842d0862 0x138c20fc68103e9 0x932215c303049a)) (q (w 0x138c005447d9332 0xd5c0e9448d88e2 0x43407183c104c6 0x102427981ad0346) (w 0xcf427680270a4e 0x79c279410d8222 0x19420d6c453089e 0x25444a980390066))) (q (q (w 0x14842178431070e 0x250c238806e83a7 0xf0a238c79709c2 0x1d403983a108f6) (w 0x126e470873488f7 0x114c255c4f50855 0xdc01c867700da 0x250c4c182731106)) (q (w 0x3a417187970222 0x9cc44044af878a 0x1d9a0d1c1a30c3a 0xcf43d3427387aa) (w 0x3a4257895d0346 0xd1c111078a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725355524),(1,113261375897751),(2,140202833830075),(3,69826572312649),(4,113261375897747),(5,113261375938718),(6,113262785314974),(10,1080970574069645424),(11,1144051210926211291),(15,69827377897575),(16,770066709206390764203665465366),(17,129758010237125),(18,17114603679),(19,13423386818),(20,106663500726279),(25,106663500726409),(26,106663500767378),(27,106663836401810),(28,109414427410578),(30,145138219417609),(32,11275534473),(33,13423018121),(34,13423149193),(38,139651399532613),(39,76171219015830337924849850),(40,16980582636),(41,188022797033497),(44,8670969634171383292091),(45,13691617436),(49,14351918195407746891782),(50,8486358058452586397846),(51,195721459228708),(52,8080516169785152913555),(53,106663500832914),(54,106664373272722),(55,113812473921682),(59,106663500726277),(60,180324806451208),(61,180326819766289),(62,23575750731575332442406918),(65,1098981674715512980),(66,837759151493054619),(67,1540300898462031945),(68,126458871374010),(69,1612358492768493606),(70,188022796754963),(73,10403119253),(75,12215083159),(76,1121524415823708357),(82,16980582641),(84,136904634532059),(87,93696436745360302324047897),(88,188025011429401),(96,86871620378770),(97,100066162565266),(111,1144050660432199899),(112,16711950537),(115,8670983144968923078815),(120,12987016787982039982109),(122,596725486130684131373924818969),(123,572019281996030025),(124,67103463572345594095845531),(125,120410684711064),(128,132504842911913),(129,1085498917607686291),(134,104502044872448732710983496564454696214912414513763201467895210130),(136,16711991515),(137,120410080534679),(138,120410080796831),(143,1751954682080706564),(144,1297054836638056472),(145,1297089471455674396),(146,1008916276217372744),(150,8670956115124821647538),(153,195720317820963),(156,70126183859670450447859848),(157,39549238965625904945682279631582281891),(158,8670969634170040967327),(159,1909658199104921660),(163,1315075283132653602),(164,134153035857993),(168,16712007891),(170,2089281327771039405301756061679620),(171,1612358492499599401),(173,2089281327771555914135819929124868),(174,68312389428000567644946627),(175,10847144907794660253730),(176,788222854529573000),(178,1044962118485696648),(182,2031840),(183,2832533601332428928029258531654884059262599330),(185,1040435979809603759),(186,9003047036501145976984),(187,1035923583082487970),(188,1035927981531652258),(190,76171182126842490121085052),(193,8560311686077391356040),(194,16980582635),(195,616563963369058294538742079634),(209,345768261881380205867527864968764206858427),(210,2072811),(212,180333329326097),(213,95119098560648),(214,628946084140271246017618886854),(215,1058459173606678686),(218,106663500767381),(220,16712081609),(221,14021182889409192509485),(223,128654538793125),(225,11476992165),(226,579413369261873683508621492378),(227,16980582616),(228,1080961229026295973),(229,113261979877526),(230,75264635295551161917431966),(231,846779546229661850),(232,89620667891861),(233,5152348606011161002139581501104274),(235,1720571878760570927),(237,103366643826863),(238,616567892341155118427871305886),(240,140203505017057),(245,1062978720179380399),(248,13577366650333440614441),(249,132506252353725),(250,1008919577906888800),(252,8892375579258613211272),(258,1080961229026328744),(262,119988322814695694584037380),(269,104466155495590),(277,12617810068),(280,2974053),(281,8560311681679344820360),(282,927841590474686518),(283,1085496718383702214),(284,441404444488687641),(285,9372081028507381792864),(287,65138459533573582909478941877914959878),(293,9187491958689677648008),(294,589329282504779927391449628818),(297,115759259423086409079865403),(299,1080978823360110792),(300,11585127268431583174682),(302,6936818042713054314645),(304,134152699813909),(311,22971841336687916407193604),(313,138554169442401),(315,8191340768108593004700),(316,594281344819634416248291901576),(317,134153036554404),(318,76473229060259465408258235),(319,5152348606011013414675093229363368),(323,4969782158963789453864592683155614),(324,16980541675),(327,1720444884227678255),(328,118479416146543790858043398),(329,1720444884227645487),(330,5050909321196418182810300444950690),(340,5111746645576527164142245106139209),(343,1044962122311262374),(344,67705454150023187836395575),(345,134154110255252),(346,1044962122311262411),(354,1486237360290619461),(355,12027736557651680100423),(356,140202430914719),(357,846779545692692634),(358,8560113505701809430664),(361,188572821315639),(363,106663836426386),(364,196271215050812),(369,16980582587),(370,1035928530884771999),(371,13691822274),(372,1532079),(374,188021387845654),(375,188025011822665),(376,1144042955796766823),(380,8560329705973794521246),(385,113263121064130),(386,126457663250626),(387,1080987069898670280),(391,136904768757961),(393,136904298971289),(396,7969898756286897660052),(397,9372081028500267327595),(398,103372013050144052695203952),(399,8080606256072827879579),(400,8892402629445894406300),(405,70126184012814281074090120),(406,136904768757913),(407,1747465377849409540),(414,76775645036653652596973747),(416,1486240109874995269),(417,7343049350197241128486661276581930),(418,446469076539516715548335977590522587971590),(419,1657454962584436816),(420,986400481130938538),(422,134705074364570),(423,927845989125267609),(428,6815701749346197538292087801585689),(429,14462675240287337824262),(430,123709957996701),(431,8892402629444485013660),(432,9372081028500267327591),(433,22951878678),(434,1612476690000003151),(435,131956429430987),(440,986391134409572499),(445,900819985864548403),(446,104466155454634),(448,13577312605488443662409),(450,12396644407632502292552),(451,76775645023140656704979090),(453,8707876626520279171268),(461,12618608874397388030046),(462,138554573168797),(463,326709956869051326002373056592567455932578),(467,196819964190787),(477,229263879749682),(491,24361320498),(492,1612428869230190665),(495,180335343632401),(498,1071983718196240547),(516,2654103137087312339701208929777900621367894162),(519,13691650208),(520,1121496923804844179),(521,1098981675117592649),(525,1013431976446263449),(527,1135030265225527454),(533,41875448805478318862742660063949996178),(550,927851486079336520),(566,103364831731863),(568,71032915298041045519417531),(573,122060489220291),(574,574474002033355364092660138130),(576,855787294904623264),(577,138554169589859),(582,71032915225967507220488350),(583,93696436758871651297673241),(585,1711436585461309485),(587,8523669583),(589,13135135732752416849956),(590,2535494342073875193623903624806404),(591,208915598368813),(594,139104127639708),(595,1540287702308937753),(596,1139547610090717362),(597,190088386359165350638152261069635696148418940665839762),(598,138554573168874),(600,15348154993968733937705),(601,138554371817629),(612,132506252288153),(613,113261980008606),(615,140203907703006),(630,628946084140266739667064602770),(631,1603407919570575428),(635,12655038424156780027926),(642,1098976176888889365),(645,123707676033177),(651,188021186420761),(652,28723396658),(672,139653010940079),(687,1148544913472209071),(689,59380204978212),(690,188022797033503),(691,1769969080590188548),(692,14647012050793696116740),(693,140200484659371),(694,115461271048122061541998702),(695,210563725279268),(696,73753109108662251763941538),(697,14647174186978827886626),(698,3514709),(699,986403780672569493),(700,213307940339721),(701,3252489),(702,59380205166612),(703,188181697009966716149051817988),(704,188180185631299740482142339076),(705,28454961202),(706,28253634610),(707,132507057873052),(708,1582216129875072045039775274549252),(709,14610172612439680614406),(710,255037108223340089959562477572),(711,126038708035597594008600683),(712,3514649),(713,2793753),(715,229255355883570),(716,3219749),(717,1085498917339250839),(718,3252519),(719,1724940787072729136),(720,3186987),(721,1085498367650930864),(723,1541626551262151142884897198227460),(725,3449143),(728,3383611),(729,3416379),(731,229254751510547),(732,106663500726289),(733,3219787),(734,3187015),(737,3449161),(738,3481929),(739,3514697),(743,981891382267494490),(747,1085491219281576092),(749,3449191),(750,3449173),(752,1085495064887869576),(754,1080995317913796767),(756,3449175),(758,3514711),(760,873800593164091450),(761,3514721),(762,873790697559441448),(765,3449189),(766,23958421524),(768,20871659570),(771,495452590437023814),(773,3383659),(774,3416427),(776,3481963),(777,113261980041366),(781,3481969),(784,13208364209366475661353),(785,873787398353469464),(786,900826588974825544),(787,1053948976305422442),(788,1144020968852832382),(791,1135013769598091388),(793,1720444884228071486),(794,1040456320707346486),(797,3137905),(798,208919893876844),(805,1099005316765728931),(809,8892402629997261234383),(816,1121530463137833161),(820,136351656140851),(822,1098976176888889492),(823,76171182144862937689981130),(827,8781690634857503539346),(829,1477237307525636121),(830,1135017065582485575),(831,1540287703919845449),(833,8265123236404146618493),(834,8781713157805590323373),(836,981884784526180375),(838,8634112177563251892320),(840,9371954918369550155922),(844,1008912980031717501),(846,1135030264420122770),(848,131957099831405),(850,195720318378052),(852,12618608884295005880374),(853,12752183462),(855,16711999657),(857,17114652847),(861,508967238213836873),(863,981897980142665818),(865,1098976176620372119),(867,16711999689),(869,1071985917487964323),(873,17114710203),(875,8781713157805590405283),(955,8523301092793580413097),(956,108208159095515029616263292),(957,14462598659850004201478),(958,1582191371073917402547305542893572),(959,123158724870213),(960,1720444884026351671),(962,14351864145614343290884),(964,14499483139698522718212),(965,100609542119447),(967,11437260579666835947545),(968,3481957),(969,59380205125682),(970,195720318304323),(971,122060489056403),(972,3481959),(973,255039224581488759049312927748),(975,1139515171947372714),(977,131404995747998),(978,1630371791967707210),(979,136904365981874),(980,1085495069048692899),(981,1630365194897940522),(983,136905574064281),(984,195720318345252),(988,2072812),(989,12282282134),(990,1724940787072729168),(991,210015244181535),(994,1720444884228071518),(995,16980582632),(997,3383679),(998,136903694819497),(999,3416405),(1000,132503768998048),(1001,12752183446),(1002,10403119255),(1003,17114292378),(1004,3416445),(1005,140203907670206),(1006,136905574113449),(1007,132503903215776),(1008,1720444884227965007),(1010,139104597450939),(1011,3416421),(1012,2040024),(1013,113262516822174),(1014,127005875314838),(1015,140203236507855),(1016,1720444883153936439),(1017,8781695141208057634985),(1018,1612358493171146790),(1020,196819494158374),(1021,196819964190790),(1023,1117021365884412015),(1024,138553499009082),(1025,2801671),(1026,2072820),(1028,188025011920966),(1030,1612350796187099209),(1032,3383639),(1033,69825498497086),(1034,1860043277530087462),(1035,2040040),(1037,1013428673683046536),(1038,132503903371433),(1039,71939646596776409353871518),(1040,16980000916),(1041,17114579127),(1042,27716763698),(1043,1085495067438309552),(1045,16712081577),(1047,1663173),(1048,572019281996005449),(1049,188023401332809),(1050,59380205125652),(1051,196819964190793),(1052,1603350194404778057),(1055,27985199154),(1056,14315015698961427202052),(1057,139654889996414),(1059,13577366650333441122352),(1060,17114710199),(1062,113261375971486),(1063,15705358435),(1064,927837192025522216),(1067,7969813182946242404488),(1068,463924642386853910),(1069,210019539738734),(1071,140203505017054),(1072,986399381552259228),(1073,1099002567986733239),(1075,1720444884026376223),(1078,59380205166642),(1079,136905574195369),(1080,17114685615),(1081,140203907309743),(1082,100617260621977),(1084,70126220951324678992240806),(1085,196819964190758),(1086,8892402627797768020144),(1088,104466222637226),(1089,1058450378654703779),(1090,16711639204),(1091,855787295844130979),(1092,7416352313939464470676),(1094,17114316895),(1095,140202833830078),(1096,7969898756287098986644),(1097,1144046261780742239),(1099,1117016417545879752),(1100,65289632134584929007206536),(1101,1058467972921311439),(1102,7969898756287098986646),(1104,253),(1105,59380809146418),(1110,1053965472737763434),(1111,8892402627248079315142),(1113,927842140230459543),(1114,138554573062256),(1116,8560293671679284551816),(1117,1144052860462170342),(1118,11437260581316170539046),(1119,139653010899039),(1123,21103076649220553042591711637287256068),(1124,13577375657530682105897),(1125,8560329705973391835302),(1126,11437553315291949621270),(1127,1121524415823651010),(1128,13208440772759499759657),(1130,569483248557709473859642834972),(1131,1720444882952609823),(1132,188186834760201105790816354310),(1133,12101424440460393652249),(1134,1035941175671111782),(1135,16711950489),(1136,195720318099492),(1137,127008827916394),(1138,16644915299),(1140,188025011970070),(1141,140200014823574),(1143,136904701452441),(1146,136353267695774),(1151,195720653922377),(1152,202317723713553),(1156,1135026961388634207),(1157,72846304040963891955007624),(1159,1098994319501852824),(1160,7158066364011812626543),(1161,8892235963821471350937),(1162,8560194570494699405465),(1163,17114579131),(1164,7158084387207958904886),(1166,1148547113099509926),(1168,927837191354384408),(1169,17114579103),(1171,70126220951329077374369958),(1172,13691756731),(1173,107212853936277),(1175,12752183319),(1176,57430913249739798144680103),(1177,3615841092413986062361),(1179,2924887),(1184,1004363196956164169),(1185,129207516225731),(1186,8560262138234951712904),(1187,70126184012813181226860680),(1188,1135020367473262716),(1192,122060489244869),(1194,15034171517),(1196,1080966173539803194),(1197,60480388128841),(1198,628946084140266739667870007454),(1200,4685968444563615367218),(1202,11437553315291882373142),(1203,229254751543351),(1210,8781695141206715383966),(1212,140203236245679),(1213,76171181644902348169658436),(1215,1121528264047001753),(1218,1671357),(1219,846771299221258388),(1220,92370051023005),(1221,73751042794076428299313298),(1222,127008827957394),(1223,127006345191593),(1225,1076489519061254295),(1226,13825990839),(1227,1144027566728003710),(1232,8560226110537645736072),(1233,103365704229012),(1234,574472490285780533497394913416),(1235,1085494515132055688),(1236,100617126535328),(1237,126458467950694),(1238,138553901924454),(1239,62129588174898),(1241,230905965428798),(1242,1035951068121186399),(1247,16913465568),(1249,1144052858850607199),(1250,1148538315395907738),(1252,1612349146919657510),(1257,927846539149467806),(1260,138554573144173),(1261,1080992568865448047),(1265,1711499815500619836),(1267,120410684645538),(1270,1121509019707834530),(1271,120410684907682),(1272,999919527692681378),(1274,873798944970522770),(1276,16980041876),(1278,9297996782744386895935)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2474097,get4 s2474097 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2474097 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe433b84ab08f9 0x11f61d0811113ce 0x1e5c088813d091a 0x432255c1a305c6) (w 0x14743cb83070606 0x12ac25681a30742 0x78c1be410d85c6 0x43422f813b09e6)) (q (w 0x14941d084ab09da 0x4363cb81110346 0x9fc1c38461073d 0x14842178431085a) (w 0x115a09dc7970222 0xf9423089291262 0xdcc15a833106de 0xda422b41a380ea))) (q (q (w 0x16c13fc35706da 0x9c44438263034e 0xb8c256833d004e 0xabc16b8884804f) (w 0xf1c071802708be 0x11c423d84ed0346 0x4443cb813b021a 0x43610a87a6804f)) (q (w 0x5720d1c1d30221 0x13b44a8815d8602 0x68e0d1811113de 0xe20d3c5290fc9) (w 0xf1407482f9059e 0xe422941d38786 0xe840e942d7806e 0x44422c830785ae)))) (q (q (q (w 0xd34299433d8f2e 0xd363d4800b01d2 0xcf60888459067a 0xd5e21784310d39) (w 0xda615a81510785 0x44422c8357067a 0x9e01381a70f2e 0xcf61d182230951)) (q (w 0x5bc0f481e508ad 0xf2c0c284ed059e 0x14a4254886304be 0x13b20b7c33d060e) (w 0xcf40b783a1030a 0x99c07184a482df 0x88413e81b30a8e 0x7a60f484f283cb))) (q (q (w 0x7a4228829b0fd5 0x14a4088816f03ca 0xa6c126425f804e 0x7a412f845f0606) (w 0xcf40b7801303ca 0x4ec29480270222 0x1fac3d1845082df 0xe8c16b41e585f2)) (q (w 0x250c215425f8742 0x5bc1e280e901d6 0x11f213ec11108be 0x9f41d083a300d6) (w 0xe8c276416f82de 0x5bc4ae427d8742 0x44414d829903ca 0xa6c4e9416f804e))))) (q (q (q (q (w 0x4ee09d802702de 0x226c1e580eb0345 0xa520b7c13b13de 0x5bc1b982b506de) (w 0x1d40138111052e 0x1384365416f8276 0x4d444241a38672 0xabe0888295855e)) (q (w 0x99c1a483c104fd 0x22140a68135026e 0xabc46784ad04e2 0x884171810d0346) (w 0x4ec088816f0026 0x10c43cb806e82df 0x44409d816f085e 0x5be14d81e48277))) (q (q (w 0x4ec013811108b2 0xf2c180831e804f 0x9c26b82b5089e 0x44409d845904be) (w 0x9fc14a802684ff 0x9e088813b08b2 0x69c013879706ad 0x19ba013c1110276)) (q (w 0xb5c19d800d09c6 0xa6c073413b8f2e 0x44412f80590276 0x4b202cc02705c6) (w 0x9ba073c52513da 0x1f6430d853d03e2 0xa2c2a6863f0c86 0x12541ee83db01ce)))) (q (q (q (w 0x16e431485f5096e 0x19dc00a862f00ee 0x118408683a10746 0xb8c128811100b2) (w 0x39e09e848c80b3 0x4b6088805902de 0x44402c829b01cd 0x2c271824c81cf)) (q (w 0x4b422f830301ce 0x44402c800f0026 0x44413e810c80b3 0x19c24d40e780b2) (w 0x14c41d78302825b 0x13cc204413b835a 0x4c00780710536 0xba4005413d8442))) (q (q (w 0x4ec22f8303027a 0x39c009810d0a3a 0x166013811100b2 0x116412f879703a5) (w 0x11641a6811100b2 0x27c202cc11100b2 0xf0a073c1a30672 0x4ee4f78111056a)) (q (w 0x8c0ae879709d9 0xb8c4f7813b095a 0x4ee088805901ce 0x4ec110852b0c95) (w 0xcc41c5413d8222 0x4dc0a6834882bb 0x233c256815d110a 0x4ec009813d02a2)))))) (q (q (q (q (q (w 0x9c02c80e705c6 0x11641b440278222 0x9e0888059004e 0x1bc02cc0691109) (w 0x754085849c80d3 0x15343e280070702 0x18fc226884703e2 0x25d42c7845f0c2e)) (q (w 0x18a42fa84f31222 0x18bc03b80290b72 0x238c036806b002a 0x146c3ee80690f2e) (w 0x10b4218842f0a42 0x9e1718111004e 0x9c034c459102d 0x71413440278222))) (q (q (w 0x2661aa809881cf 0x42e1ba8379089d 0x221413881c304cd 0x149428e81110fba) (w 0x436013810d077e 0x39a09bc1c1036d 0x39e038806b0446 0x188c029893711fd)) (q (w 0x238c31a80150c4a 0x92c02c8431085e 0x1f7440b845f008a 0x9c1f083f303ba) (w 0x44408684310a36 0x15041b8869080b3 0x434218842f004e 0x444034811100b2)))) (q (q (q (w 0x3a408e80e680b3 0x10bc218842d00b2 0x9e0888027021a 0x107a02cc2ab12f1) (w 0x245c4bc888f07fa 0x9c088829d05c6 0x43626a897481cf 0x9e01382c901cd)) (q (w 0xb5c22a842d09e5 0x39e01c803700da 0x19b209dc4e3090d 0x264011413d9316) (w 0x5ac43c40238222 0x5461ff89228133 0x192086c4590219 0xff43f740658546))) (q (q (w 0xff41ff800c82df 0x69e10e864a8347 0x6b63b284910ee1 0x157a0dbc1270575) (w 0x53c0cb41c1854a 0x118c0c8419783fe 0xccc03580ec838b 0x5a40e240ed80ae)) (q (w 0x15ac3cf41c583ee 0x2244df82a504ea 0x1acc08840898d66 0x1a644a440898112) (w 0x2c0d180091142 0x68e04483fd07fe 0x156a0e9c3671341 0xfa42b241d5854a))))) (q (q (q (q (w 0x7c647f871c83bb 0x113431386bb0029 0x7fe0fa800d0016 0x7fa126c2dd0e71) (w 0x7c439241ff8012 0x9460d1855a83e3 0xeaa12fc493065d 0x3b419f42758bda)) (q (w 0x3b61e283c30012 0x7fc290845f03c9 0x3400584b701da 0x68c3f78557021a) (w 0x5b401381110112 0x44442f815104a2 0x752044c16d0346 0x2220b6c08907ea))) (q (q (w 0x2c3134005800a 0x3b20d1c00d0012 0x2241fa800d0016 0x271407c841881db) (w 0xdcc039808907ea 0x23d207cc55706da 0x3e20b6c16d02a2 0x5b404483f5000a)) (q (w 0x128c342850e800b 0x1f743d7813c81f3 0x2400582870a4a 0x784013815101da) (w 0x155c088816f0382 0x16002808907ea 0x22604780f30b4d 0x2222047c04d1069)))) (q (q (q (w 0x1d2a076c0b9024e 0x4406140f387a2 0x58c0c94151860a 0xd40b1c0c30296) (w 0x5be41088ba82db 0x49c15f41938406 0x4e406182250232 0x64c10c8213042e)) (q (w 0x30a0c9c03f102e 0x864109817900e2 0x1d4038815083ab 0xbec0b6415182f2) (w 0x21d405d81670006 0x245409a81d502a2 0x64e01f8193032a 0xd444c289a300b5))) (q (q (w 0x224419483270256 0x1fac15d412b807e 0x1d403881f7032a 0xaec121817883ab) (w 0xb520f2c1d5032a 0x84c4fa82b30a3a 0x25c08241ff8176 0x25e068831703fe)) (q (w 0xb9c008846d0185 0x80c0e98097064a 0xfc4c2805b03ca 0x53c06780d10762) (w 0xf343a440978296 0x86441089be820b 0x7fe170803503a7 0xe540c9814b064a))))))) (q (q (q (q (q (q (w 0x86441088bb08d2 0x33c1d883b5007e 0xe540c98324844b 0x2692121c03f08d2) (w 0x4640db818d0326 0x20844fc85250186 0xd4067803f050a 0x22ea128c14b044a)) (q (w 0xd412882e10486 0x52c06783b5044a 0x161c0818510844b 0x8cc01a843701da) (w 0x26141418225072a 0x244c48a813503ca 0x33c01f820308d2 0x148c0b740ed81a2))) (q (q (w 0x6340c980968207 0x8640618119036e 0x22ec4c2882113f2 0x33c0768103044a) (w 0xa1445d4097876a 0xed407680970456 0xec44df4097819e 0x40e14280ed876a)) (q (w 0x20840b7c9550ee1 0xa9c15180c30432 0x1d520c9c005057e 0x40c0c94105820a) (w 0xed41d880cf01a2 0xed40ff4097812e 0x118c01f81650762 0xc92081c0cf012e)))) (q (q (q (w 0x114a0c9c2ff0712 0x263415d82fd0312 0xc05c811900d6 0x594068822b03aa) (w 0x33c04b8463007e 0x5a40fb8194836f 0xfc081819282d3 0xaca081c09708c6)) (q (w 0x624229851b0a46 0x40c4c2840f0456 0x33c068800305fe 0xfc04b846302d2) (w 0x6dc14289be812f 0xed41d8809700e6 0x2614240805a812f 0xca41938351019f))) (q (q (w 0x1ac44882fd014e 0x25c05c8119024e 0x2e6231803f02ca 0xdb40c187f30185) (w 0xbfc09583290146 0x118c0b480b90006 0x79205cc097007e 0xb844c2805b03fa)) (q (w 0x7dc16640d1836a 0xc9c17d80030186 0x3340b181b501a2 0x25c01f80a3014e) (w 0x59c0a841038172 0x7dc48a81950296 0x25c09580b9007e 0xadc2ae88ba82a3))))) (q (q (q (q (w 0x20840bc81950406 0x5b400782190176 0xc45c82fb06ee 0x224409587cd02a2) (w 0x2e404b803f0206 0x4164aa81048207 0xe4c1a981130a8e 0x8a411382cf00b6)) (q (w 0x34409c8327029e 0xfc039832b036a 0x224405380b9017a 0x34604b8103024e) (w 0x1cc0688013128d 0x2e404b803f0206 0xa14296822c8027 0x1052068c14b042e))) (q (q (w 0x3440b741038726 0x412095c82f0226 0x4ac19183670226 0x11ac23480d10206) (w 0x40e08c80cf0236 0xd2c08987b90209 0xb84191839306a6 0x4640678103036a)) (q (w 0x44c45081048207 0xc14167811b082a 0x22440538103062a 0x25c01f8073024e) (w 0x37a081c0130172 0x3340e940df800a 0x40c42b80c30262 0x4c2358097007e)))) (q (q (q (w 0x27e409889be8187 0x4c23580971122 0x37c08241038186 0x2e4009812b88d6) (w 0x265417d88988273 0x63402d82bb05c2 0x34413d81b5029e 0xd3a068c2850a5a)) (q (w 0x22ec20d82a307f2 0x4e423584690172 0x40c05380cd01a2 0xfc04b80130186) (w 0xc14f80ce8173 0x4e405c838d0726 0x40c05380cd01a2 0x25c01f80c3017a))) (q (q (w 0x29c18c40138026 0x10040028402812f 0x52c0b0800a8173 0xfc40d80b88187) (w 0x336009889d024e 0x33445c84630255 0x2284009803f1036 0x4d417d8036819b)) (q (w 0xe3c0ca89150652 0x41201bc03f0406 0x2284009803f1036 0x53c0fe8914819f) (w 0xbfc194838900b6 0x34604b803f08c6 0x2a406f80371175 0x28c40d80cf000a)))))) (q (q (q (q (q (w 0x228401f801301aa 0xf0c082403781a2 0x30c01c82d1059e 0x22840668037024e) (w 0xfc06a80a31036 0x16a051c013113a 0xc9c13c8351032e 0x344a240c38656)) (q (w 0x49c01f846302d2 0x28c01b8013113a 0x2a406f80c2819b 0xdc05180cd020a) (w 0xfc40d80971142 0x412009c0ed0026 0x22840094037800a 0xfe08d80b88027))) (q (q (w 0x26204bc2610749 0x1d5204cc42d08c2 0x7b428140a3879a 0x4842ca87890932) (w 0x3c4205810700fa 0x204433f407d8706 0xb7439d40c38b7e 0x33e1e883a5019b)) (q (w 0x3463a484910e85 0x24633680910279 0x3b63e980d5826a 0xf8c38d80050e19) (w 0x1436c410387ce 0xebc3e641078d7a 0x1f4c0b880908243 0x246109852b0d56)))) (q (q (q (w 0x173a093c4670bc1 0x18242f68087002e 0x2c00482f30ff2 0x23740ac8997001a) (w 0x1a440b8465089a 0x214426582350a56 0x2c0048033024e 0x7d200bc84d001a)) (q (w 0x17b4490867f0496 0x1fe442c86090166 0x1194226842105e6 0x23740ac80050d7e) (w 0x132c11a8017021a 0x24019812710a2 0x205c426800d0016 0x236c03e88e8802f))) (q (q (w 0x17a430d85f307a6 0x190432186450b86 0xf9c48880070a96 0xf342e78005132e) (w 0x16e403b802905ba 0x3400b80150706 0x1f72014c00b0012 0xa42fa81870a36)) (q (w 0x2c004800d0612 0x14425b83468053 0x186c341862f0aae 0x1435f867f0bd6) (w 0x23741c184070172 0x3400b80150052 0x265a019c00b0012 0xa446e803301ee))))) (q (q (q (q (w 0x240068017002a 0x1e6c48c40298016 0x17a41d48421088e 0x21342a584970c82) (w 0x342dc80770006 0xe9c1f3800b0012 0xf9c2a586410bb6 0x117c0734033932e)) (q (w 0x14401988dc80a3 0x3400b8029089a 0x237425e80090016 0x5c00a899700a2) (w 0x11340058009001a 0x2434140338052 0x13c2028c00d0016 0x18bc29585570512))) (q (q (w 0x101c05c801700a2 0x242218033000a 0x2372019c00d0016 0xa422680330d8e) (w 0xce1f588308053 0x5446e81110d7e 0x7d41d7844d002e 0x2c00680090052)) (q (w 0x4f410388a280a3 0x247423081a30916 0x5c00a8039109a 0x1134005800d0012) (w 0xa241e889488073 0x17ac3cc880d0346 0xe446e82f30a2e 0x1435f88eb046a)))) (q (q (q (w 0x5c00a8003109a 0xebc22683b31242 0x34004802903ea 0x5640b852f0016) (w 0x93c2f880211199 0x4f411a82150166 0x118442882dd0396 0x14bc00a899700a2)) (q (w 0xebc490844d102e 0x3400480030766 0x1fa401481f50016 0x21f2004c8f50007) (w 0x1c4a006c20308d2 0xb44229401591fe 0x70c12e40179196 0xbfc4574029845e))) (q (q (w 0xa44433877a8073 0x105c1cc83b880a3 0x135c00440778832 0xe5c286407d89b2) (w 0x1b400440e78942 0x263a035c06b00de 0x12ec3b5406d932a 0xe8c1d0806a80df)) (q (w 0x4363f581aa81ef 0x115a093c29b0011 0x243a095c44f0316 0xbe209cc51d0a4a) (w 0xa94004410b8216 0x6cc165414f854e 0x1da4245808e82a3 0x180445e408f8ede)))))))) (q (q (q (q (q (q (q (w 0x85413341618412 0x1084213815e82c7 0x1344269800882bf 0x1b417f804282cb) (w 0x263422a80bb134e 0x263c08c89270b36 0x2ee0b5845d0fda 0x220b3c2750a31)) (q (w 0x1aa0b4c3750236 0xfec004416d8446 0xb0c0ef820482df 0x2e207fc0ff057e) (w 0x15642f280b986f2 0xfe40b741798ab6 0x85c10c806a82df 0x93c27b80528307))) (q (q (w 0x5bc41140538166 0x6260fd89a8830f 0x156a01ac0bf0069 0x3d43a040bf82de) (w 0x1be4371871f0e1a 0x144a07ac74b0e5e 0xedc3f4418d82ca 0x7041568008832b)) (q (w 0x1c2a0cbc55b0fde 0x1344d741a3802a 0x1dbc396871b0412 0x112c20841ab8ed2) (w 0x84c0d3813d0a4e 0x69e3578110827b 0x1c3a0dac2530f01 0xb6422041038206)))) (q (q (q (w 0x7060d3846e836f 0x94022818710ad 0x4c422f84610d66 0x22d20c3c3b3065a) (w 0x1d120e1c8a111be 0x165c25841cb800a 0x77c0e441d38852 0xf8c0e588928393)) (q (w 0x8840b641cb880e 0x2c0d7813a82db 0xa3c0f7859e8017 0xb0c0e482be8277) (w 0x1c1402986ee835f 0x14e3ba872b0e32 0x156c2ac84e702dd 0x20cc05986e08393))) (q (q (w 0x7561cd86a90752 0x156c27282a70005 0x1baa001c8710aae 0x3c06041c38386) (w 0x3e00780ee8183 0x1aa008c01101dd 0x25403540ef843e 0x26e04d806a812b)) (q (w 0x1aa075c0eb00d5 0x874077406b81ca 0x82424740e58eee 0x37e0e080de81df) (w 0x1db200dc01b0111 0x15da044c7550706 0x11406c841d04ae 0xc4c477813107e6))))) (q (q (q (q (w 0x366088851d0766 0x70624c814511c1 0xf440efc8a10e55 0x1f820f2c1110e3e) (w 0xdac20241ed87de 0x107429a80d90236 0xc4c098818701ae 0x164c06440d78766)) (q (w 0x2b404f80c9874a 0x52431c863c815b 0x1c940f884230f22 0x27404140d98e3a) (w 0x93c0db80c904d6 0x1c240a0814d0166 0x1b7c07d813901ee 0x2bc11f40838dea))) (q (q (w 0x1e9a057c7930ace 0x2b4057842d040e 0x1c24059824f0042 0x1c06c8083027a) (w 0x256438f80050e5a 0x195c35a868707a2 0x1a440b87270a56 0x1bd446f86df0076)) (q (w 0x1c840f282dd0d5e 0xc3a010c1df0e3a 0x794390802108be 0x101c45088008043) (w 0x46406040218042 0x84c0b882450f76 0x2be09887de8107 0x16a060c9270489)))) (q (q (q (w 0xafc15e812f0402 0x237c08240d9930a 0x4f6109861281f7 0x1a408883d101a1) (w 0x7ec28740d193b2 0x1f4329807d0012 0x61e0348110829b 0x6b20efc4910eb1)) (q (w 0x796350853b00d2 0x77a0f7c0270041 0x43402d41df83ca 0x14ec06881ac821b) (w 0x11240ec844481a3 0x79614b821a83b3 0x10e41d2809f023d 0x5ba0f8c5fb0bba))) (q (q (w 0x2fa02cc19700b2 0x21cc05f419792f2 0x7de1e8870c83eb 0x7fe05281fd8e32) (w 0xf842ae84b71391 0x160c2f6879903aa 0x7fc0ac82090a32 0x10a42218021000a)) (q (w 0x17b444681d483ff 0x1bca10bc4430a32 0x85c01082091056 0x3b20ffc42903fe) (w 0x14ac0ba86ab0426 0x119c0fc80be81db 0xebc1d9804301da 0x1f4c06a8174817f)))))) (q (q (q (q (q (w 0xebc05f81fe81ab 0x21b205fc4430766 0x2943af884f03be 0x1f6c0e483af0e66) (w 0x1c4406a86aa81db 0x20ac07682070412 0x841d980bf0a56 0xf443a140bf8fb6)) (q (w 0x2fc076c76701ab 0x2fe0e48005014a 0x15642ad84b71281 0x1cdc0e487630852) (w 0x65c3ad4175875e 0x8e205fc0bf02ea 0x1aac3884175909e 0xf840b781e702ea))) (q (q (w 0xecc37385590ab6 0x5d60cb80210392 0x8241d5892f0e31 0x18242cb82f30bda) (w 0x1de43b3873b0c06 0xebc0cb81751142 0x2fc27c80210392 0x79c0e6855c832f)) (q (w 0x4d4172817700ea 0x84c3e986c30316 0x14ac1d986ab102e 0xdec2cb40758886) (w 0x17ac3cc80d5101a 0x8240fb40d58bce 0x129c38941778b2e 0x1cba0c5c7350dd2)))) (q (q (q (w 0x5dc301880d07a2 0x1403a80d50316 0x840e483af0766 0x81203ac197017e) (w 0x4a415f82c10502 0x1d603a8174817f 0x44007809b0ae1 0x854134826301fa)) (q (w 0x17940b781e30a56 0x1642ac81f50ab6 0x3e00281c900ea 0x10841694011853a) (w 0x1663ad8715063a 0x179c00889670041 0xc2c27d843880eb 0x1c2c16e82f3106e))) (q (q (w 0x1f9c2e2879900ea 0x10841d785e70bd6 0x540d287188137 0x15f200ac7e71072) (w 0xc3441b80c709f6 0x542e086030616 0x1b7416e82f30756 0x33a00ac4210e16)) (q (w 0xbd4450815b013e 0x14640b382410aea 0x1cbc37083ed0166 0xf7c1b283d90cb6) (w 0xa2c2d485c10c06 0x7541f08421001e 0x16404d80150412 0x8400283b3075e))))) (q (q (q (q (w 0x54104883f0022 0x8402c84210136 0x561d983af0022 0x1661dd81a51359) (w 0x228442789d90f25 0x179c0ea83e10006 0x1c4416e820900b2 0xecc00280150e66)) (q (w 0x560088021075e 0x16626783e103a9 0x26e05280051359 0x8240e985170079) (w 0xf4438c403d85e6 0x162c1a2857b007a 0xf7c1b286890212 0x108417983ab03b2))) (q (q (w 0x1bda01ec80303aa 0x14ac3c7886f049e 0xf4370870b0412 0x7541f084cf0316) (w 0x16a42e085e70c06 0xf605284f9000a 0x82403a80590775 0x5404d803d0842)) (q (w 0x3c14580110042 0x7f420383b3075e 0xa8c0028015014a 0x1fbc0044011801e) (w 0x2544c4892a802b 0x14ac3d3866d0272 0x5bc1538014807b 0x3e008800f054a)))) (q (q (q (w 0x15642ab82a502dd 0x3e00787e88023 0x564ca81730011 0x6aa02cc2dd0d49) (w 0x1d8422f8005004e 0x1d6002876f05e2 0x23c10980830a09 0x108c3b782f10ec2)) (q (w 0x9ac09f40958ed2 0x1dbc47f84130f22 0x26e3b484230e7a 0x117c23087af0129) (w 0x14ac3b782f10ec2 0x12e43b340959086 0x26aa04fc75f0eda 0x276c25c8761000a))) (q (q (w 0x1a32063c45f013e 0x3c3a180cf879e 0x276c0638769000a 0x2122063c45f013e) (w 0x276c3b780d5896e 0x8e207ec0c708be 0x1c54369802107c6 0x3c3a2875101fa)) (q (w 0x31c0e1876f000a 0x12dc22f89db109e 0x8244ec886c818f 0x10a425b86d30042) (w 0x1cdc4ed876f0ec6 0x35438a875b018e 0x33a06ac9db0ede 0x33e3b08741001e))))))) (q (q (q (q (q (q (w 0x12e4178800f1159 0x27c4ed80df019e 0x1d1204fc0c701aa 0x33e07984bb07a2) (w 0x33e067800f0209 0x1d2418d800f0145 0x26ca051c0ed019e 0x18c0f888c707e2)) (q (w 0x2102067c25f0926 0x18dc2fd81f10382 0xb741ed83dd019e 0x1b243358697019f) (w 0x1cd400287690dfe 0x1ba206ac0270042 0x1d3c01380d501ae 0x1da426184c104e6))) (q (q (w 0x118402287630ece 0x28c00289d9018e 0x127c00d40d5813e 0x18e41ed80790a7a) (w 0x17fc3c8820f0b8e 0xb7441a86a50f26 0x12ec366869b0846 0x28c002831b13b2)) (q (w 0x27c23087010076 0x12ec0e180c70e6e 0x9c393401b81aa 0x35425d80a30036) (w 0x6c04a80748037 0x6e45080a3000a 0x10f203ac2e30355 0x1e63f387cf012e)))) (q (q (q (w 0x26a04ac01b102d 0x14ac33081ab0426 0xf443a58111004e 0x23c04e89f8812f) (w 0x108c2948535075e 0x38403a408f8ed2 0x1d604b8775011e 0x1d4047c8a11085)) (q (w 0x25e01380f280eb 0x1d2c088804501ad 0x13e4070809707a2 0x84c041803c8137) (w 0x210413681b6807b 0x1094213878511b2 0x8241278793015a 0x1bc401d803d0e36))) (q (q (w 0x1d2c088842d0136 0x1341ee83d107b6 0x19e435380970042 0x1c1c24a80750db2) (w 0x13607084f90e7a 0x13404bc1850ee9 0x1dba026c4f900ea 0x3ca04dc04d00d2)) (q (w 0x2943ba809b0222 0x136047804d0ede 0x242047c0f70f4d 0x14ac402409b932a) (w 0x117c0888105013f 0x91a051c0e1102e 0x2092063c1731166 0x21e206ac427041e))))) (q (q (q (q (w 0x35e231816b01ca 0xfa06fc01f0db1 0xfe2ac806509ca 0x19634f86710ef9) (w 0x1ee2012c0250011 0xf4404b40e58912 0x20ac088874b00ea 0x13602686af009a)) (q (w 0x10b422b89930491 0x170c0d486b880eb 0x1b3424a85030c32 0x1fc040845908be) (w 0x1fe45086d50da2 0x1fe03f88170da1 0x1b02040c3d10d79 0x20542df4097879a))) (q (q (w 0x54c076c07b05e6 0x14cc23286b90d56 0x12c03f88d50842 0x17c0248061008e) (w 0xf8402740f380ba 0x202405586bd075a 0x16fc0a988110f76 0x1b6403d80ed05e6)) (q (w 0x108407982970546 0x235429984650d72 0x184023804b00fe 0x14ec02e805f0092) (w 0x56407686b8809f 0x2354210804f0d62 0x184023804b00fe 0x6e402e805f0092)))) (q (q (q (w 0xf3c083404f8a56 0x235406f86c10a92 0x184023804b00fe 0x1b3402e805f0092) (w 0x3c06f407b809e 0x12c03f88d500f6 0x17c0248061008e 0x13e02786cd00ba)) (q (w 0x13c36a83af038d 0x1ac442d86aa80f7 0x10843fa862102a6 0x18543e586190bb6) (w 0x29436684bd1202 0x1fc46a804f0daa 0x12403080470096 0x25a027c05d00be))) (q (q (w 0x1ee027810700f6 0x1fc46a80c307bd 0x12403080470096 0x1ec35c805d00be) (w 0x1ec027810680f7 0x3c02786d880f7 0x13e368807b0d82 0x1ae200bc521002d)) (q (w 0x3c09086d90066 0x2354368804f0d5a 0x184023804b00fe 0x25c02e805f0092) (w 0x44435e80a50d9a 0x202019c6d100fe 0x1b54368807f0222 0xac2c440338066)))))) (q (q (q (q (q (w 0x1d1a00cc0330032 0x832023c745014a 0x108442c40498416 0xb6017802d0062) (w 0xc342df88111005 0xae015803105ba 0x1a4c01586c70d15 0x207a015c69f005a)) (q (w 0x6c4440402d80fa 0x1ca2017c2710532 0x45c05c40318cd2 0x13e01981548097) (w 0x1e2202ec0331081 0xac031405f8066 0xcc2c540618066 0xcc3bd40638056))) (q (q (w 0xac3c2407b8056 0x206015856880ff 0x231a000c02b0001 0x159a04bc0330056) (w 0xcc2c640ab8056 0x30e015835a8173 0xd1206fc02b023d 0x9ba076c0330056)) (q (w 0xcc2bf40f38066 0x41e019825e81fb 0x142084c0330b01 0x33a028c0330056) (w 0x192067c0330056 0xac02440338066 0x1262ce80628057 0x1d92032c0311049)))) (q (q (q (w 0x24a40e7406f80de 0x1be04a806e822f 0x47e21684e1090d 0xfa090c21506f9) (w 0xfe438800f0546 0x4fe464863b051d 0x1d2400f882b0e89 0x556082800f009a)) (q (w 0x5560aa86af0e81 0x1d04397848b12b5 0x1f7423587430036 0x14a402387c70512) (w 0x41200dc155014a 0x1ea023c09f080e 0x237c014407b8982 0x8542958271110a))) (q (q (w 0x11c39f801b0053 0x19ec03c85c0813f 0x1a43a080f50842 0x14ac04f801b0df2) (w 0x1cbc16e88df0dc6 0x296023873f0146 0x33c07ac4c30275 0x2943a28495000e)) (q (w 0x237c37180a30e5e 0x1be432f82850e92 0x11c39f804d0036 0x1d2209dc09f0042) (w 0x1c06781558a86 0x13400d86f90cbe 0x14ac09d809f0042 0x8437c80f50e5e))))) (q (q (q (q (w 0x27c00d804d0146 0x6c46f86e28037 0x55200dc0470e7e 0x14ac00d813b092a) (w 0x6c05287448037 0x245c02586d28037 0x2552023c00f0fae 0x1d22025c01b001e)) (q (w 0x53a025c04b1142 0x27e2ad855709b6 0xf8c02680050095 0x1d42052c74f07ce) (w 0x250c0c140cf8396 0x4d405180168277 0x60c11687a7011e 0x2a4295842d1286))) (q (q (w 0x28c0a48124802f 0x13429580a50846 0x17f44704135800a 0x49404e814105ba) (w 0x60c22f822f045a 0xf8409a8943002e 0x33c00f89b50a56 0x6d200bc005009a)) (q (w 0x33c05280950846 0x28c2be8124826b 0x1aac0b8866d013a 0x40c31982130516) (w 0x125409a82530a56 0x69c0528423012a 0x7c4da8549117e 0x152445f81ef019e)))) (q (q (q (w 0x4f412c8102803f 0xf1c039811301b6 0xcd431885b104ee 0x9ac14189850a7a) (w 0x840268495002e 0xf8400188bf004e 0x22fc0548069019e 0x5e00f83e10006)) (q (w 0x7e02683e1013d 0x7c2a48187117d 0x27e0028954803f 0x5e00f8017009a) (w 0x5e200fc00f006d 0xa01bc2a3001e 0x62001c037007e 0xf4c18881dd01e2))) (q (q (w 0x170c2f485f30382 0x4fc32086450bf6 0x1d5404489c30fe2 0xd8200cc76d0eea) (w 0x19f4484860710de 0x1d7c08884210a56 0xde357801f0eea 0x16442ca81230195)) (q (w 0x24cc1f885af0156 0x27f40298209119a 0x101c33a80270042 0x28400f8775015a) (w 0x1cec01d80b30192 0x1c141278195019a 0xfe3778719006e 0xfc484802900a5))))))))) (q (q (q (q (q (q (q (w 0xdc00f8775032a 0xa41d981048053 0x1c00c403f8fd2 0x9c01080690eda) (w 0xa41d9803f0222 0x1c643f480370e0a 0x33439d801f0eea 0x204c17580748033)) (q (w 0x9143dd828b017a 0x10b4047803d02e2 0x1dd43aa817d0132 0x84c0888069003e) (w 0x23a014c8df0032 0x1e4447f8767085a 0x19b404e83a50bbe 0x33439d80290106))) (q (q (w 0x1a43b682130a56 0xa60d381110032 0x25ea01bc2a90ebd 0x1dd4484803700d2) (w 0xa4066873b003e 0x21a01bc4830ece 0x14ac21080790bce 0x1cec3af8019019a)) (q (w 0x7c014801b0eea 0x264216803c8037 0x6410980370036 0x6401480fa8033) (w 0x6e04680de8033 0x6200fc06b04c9 0x2a00cc8a10146 0x10b41f983f7077a)))) (q (q (q (w 0x15407f400b81ee 0x6c08340299256 0x17a43ec8439074a 0x190431f85fb0bba) (w 0x5140db401b892a 0x25c0d3826d0df6 0xf741ed801b0a9e 0x1dfc3318017000e)) (q (w 0x1402684950e62 0x1e3a880270042 0x1c00dc3d10095 0x1c0c38954800f) (w 0xac201bc1b9000f 0x11c4bf8021002e 0xdc29d823b08d6 0x205c22f874d0842))) (q (q (w 0xc3874017800e 0x11ac22f823b002e 0xdc003853b102e 0x1e070800387aa) (w 0x1a400bc1110035 0xf642d8090806f 0x1c4c38584230291 0x278c3c0826b007a)) (q (w 0x3c02686370c82 0x1f7400388df006e 0x8429580030222 0x68c2b6403d804e) (w 0xa40c1403f8f02 0x26a014c22b045a 0x18c43e5803f02ba 0xa413589850a7a))))) (q (q (q (q (w 0xf42fd812d0282 0x13429d80d1095a 0x237c01b8007001e 0x4443ee88170046) (w 0x9c010852b0006 0x1c408a80be800f 0x2184293800b04ee 0x2e4c28283066a)) (q (w 0x4ec11781d1011d 0xa40d7812f081a 0x9c3f488df0016 0x2e29581110fba) (w 0x2c003c095000d 0xe00d80370006 0x12c2168037000d 0xe001801707a2))) (q (q (w 0x1732003c02b0ba9 0x80c285400b8102 0xe444ca80d8801f 0x4bc0864017872e) (w 0x4044c287d1021e 0x6200dc391072e 0x13ac01240038006 0x41a008c01109d2)) (q (w 0x1d1a00cc28f00c2 0xa6409340238096 0x1842bc80ec804b 0xa621a86d6804f) (w 0x1ca2015c04d0ee5 0x1401140218042 0x7e0b6801e800b 0x1d7201bc00308e5)))) (q (q (q (w 0xc376403d8006 0x11e0018738807f 0x1daa025c0030ee1 0xc38b404d8006) (w 0x156001876480a7 0x1d4a034c0030ce1 0xc381406b8006 0x1d600188ba80e3)) (q (w 0x6b203cc003112d 0xc12640878006 0x1de00180768113 0xca046c00311c9) (w 0xc01840338006 0x19600180648063 0x8a001c0030ffd 0xf1c011408f8796))) (q (q (w 0x2561e180228123 0x42201cc4d70071 0x3dc011401d803a 0x26619a8022812f) (w 0x8a04dc33b0045 0xce4011409d8662 0x28e1f980228143 0x8a052c3f70045)) (q (w 0x3a401140a98782 0x2f607180228157 0x8a05fc3370045 0xf1401140c981d6) (w 0x8e1e480228197 0x30621881710181 0x6fa043c0e5010d 0x4da066c163039e)))))) (q (q (q (q (q (w 0x7940ed82bd110e 0x482067c29704c6 0x28c20c40db8332 0x4a403b40e18722) (w 0x28c04a40e3814a 0x25c074c0a101cb 0x3b6050847e81d7 0x7b2005c00b0589)) (q (w 0x3c61bf84c10f7a 0xce05b80b50065 0x110421381bd0039 0x1384076401d8872) (w 0x130c03d40b7885a 0x24494801e80f7 0x28404d8099004a 0x7ac216802908fe))) (q (q (w 0x152c061854c803f 0x10cc23f40298526 0xd7c06440c38136 0x482061c0bd0186) (w 0x3b60f484f303c6 0x10a07bc0990909 0x3ee0c7819108d2 0x59205fc0bf01c9)) (q (w 0xfa061c0c30156 0x29400440b18162 0x35e21680d681cb 0x2ae05580a50195) (w 0x67426385cd0685 0x20617a80b90102 0x15ca05cc3d708f1 0x23a031c0630266)))) (q (q (q (w 0x36c3d540ff8136 0x36e31984bb0516 0x31a080c0930195 0x2243c940c7932a) (w 0x36a082c08d0207 0x41e2b7843b0462 0x4bc1ae80e101c9 0x39c07c81fb00b6)) (q (w 0x10b422d839910fa 0x161c06140e7899a 0x133400f40bd817a 0x1ee03d84fe803f) (w 0x7e244801f01a1 0x12ca025c8a10095 0x228403a40c39142 0x3e6450839c80eb))) (q (q (w 0x17c07e80290a01 0x3f61f888d68053 0x2ae05580e90011 0xa614981bb0051) (w 0x346244818d01a1 0x4bc06c80e11329 0x214048405780ae 0x12042c0730146)) (q (w 0xd409e40e987a2 0x8dc01c802d05fa 0x116c10980c1085a 0xe60b4810a805b) (w 0x16c00483550325 0x21f406181fb0402 0x30e22d807d029a 0x25c01a811b01fd))))) (q (q (q (q (w 0x5cc3ea81710012 0x2dc4ca813d0d56 0x52c09c40ff8426 0x2dc0634109812e) (w 0x5205bc21301fe 0x5c03c80a50146 0x29c2eb40158426 0x46405280d300f2)) (q (w 0x80407082bf0012 0x29e285813103f6 0x1f5406580a50071 0x30404b87d302e6) (w 0x28c07240398426 0x4c40c484190147 0x24c4c340c1802e 0x2404e8091010a))) (q (q (w 0x16c03b80e30572 0x15c0fd82010146 0x7cc03c405b8182 0x1de0fd80a3014e) (w 0x11dc108820f0015 0x1f9c306883f0872 0x21ec3c585528017 0x179c301863f0752)) (q (w 0x181c17b82f50016 0x1e5400540918842 0x182c040400b8fce 0x1ec4108820f0bee) (w 0x54c07d81410ac6 0x2c30187fb10f6 0x108404883ef07e2 0x24e0b283208103)))) (q (q (q (w 0x242a04ec2130175 0x36401a82e105fa 0x30c03982a1027a 0x47403c402d805a) (w 0x26141cb85a300fa 0x117400980af001e 0x21407540738406 0x21605b80a101f2)) (q (w 0x10d449484a101ed 0x28605e81b302a2 0x8c0558099022d 0x85405e80a1012e) (w 0x2a408f80248047 0x25c0d981511106 0xbe01780ab04e2 0x12c04cc3d500d5))) (q (q (w 0xf7424f805c8143 0x16a02ec04b00d2 0x15c07180930406 0x20200bc0c1002e) (w 0x1a406080210406 0x183c1a087a480af 0x16ec10885850f26 0x22c1d38051009e)) (q (w 0x2c301863f02ae 0x1c404883f107de 0x154043800300ae 0xf4210802b002e) (w 0x1a402580210142 0x75c3df80268017 0x4c02382f305de 0x11a00bc17b018a))))))) (q (q (q (q (q (q (w 0x5940b3800d05e6 0x5c01f80e30166 0x20fc2df85e70c06 0x13e42c2864100ca) (w 0x101c01e84210056 0x2c01880530142 0x51c162843e802f 0xfbc02885990b76)) (q (w 0x17dc0cd819f033a 0x19405c896108ee 0xc2c2860f0c82 0x5ec00b8055010e) (w 0xa34018803d0842 0xac010800b00a6 0xbcc2648046802f 0x180c1278449007e))) (q (q (w 0x1c40ac883f02c2 0x14c018828d002e 0x108401580210016 0x33a005c0a1007a) (w 0x8c00bc271042a 0x11a44138094804f 0x94051895b008e 0x3c40e81db0212)) (q (w 0x9c410a803d0406 0x3e0118003010e 0x174414583410aa5 0xb6c0cc80010242) (w 0x13bc23b84790286 0x18342db864300ce 0x234430187990fce 0x9c029800f00e2)))) (q (q (q (w 0x8c02a80870006 0x108401580a10016 0xf440258069007a 0xf5402540018096) (w 0x12c07480008007 0x10401680148003 0x284060809d0106 0x24c082400b8002)) (q (w 0xe5c03c80a501a2 0x9c414189850062 0x132402280770a16 0x284005800100e6) (w 0x38c03e400f8096 0x4007800d002b 0x38c061400d8142 0x4073800d0082))) (q (q (w 0x1452006c00f0142 0x1174101801b002a 0xf6c1ac40158002 0x16b406f85c50ba6) (w 0xc414680ef1266 0xec05684f90042 0x1a40258053049e 0xbb400383588037)) (q (w 0x17dc2ff88110b8e 0x23402c810307b6 0x6c011801f00aa 0x224021801500e2) (w 0xfc059800d008e 0x14c0508407001e 0xac00084f90016 0xf440258069000a))))) (q (q (q (q (w 0x1e02680018096 0x12c074800100e9 0x12a006c4430017 0x62007c007092a) (w 0x1a431b86410f7e 0x57a00ac0070096 0x16144b280b10092 0x130400a85ab0bd2)) (q (w 0x1c01f80b30986 0x16f41ed805c8037 0x1f641b183ab058e 0x190431f85e90b0a) (w 0x84018801b0f02 0xfc059830902f6 0x12c06b80530026 0x26200dc00b001a))) (q (q (w 0x12c00d801f805e 0x1b200dc02b0016 0x1ac000800b010a 0x18a011c04b07aa) (w 0xcc1d4896507e2 0x109c2fd85ab0bd2 0x5ec0818015084a 0x3426084c3001e)) (q (w 0x7429e400d800e 0x190431f85fb0fb2 0x5ec3c083db07ba 0x224006804b001e) (w 0x8401180530062 0x12a006c01b0056 0xf44006800b003e 0x3602580e90096)))) (q (q (q (w 0x25c047809b0069 0x20c3ea80a30012 0x2654063813d02e6 0x2c10980a1010a) (w 0xb7c1c240098002 0x6040bf85030882 0x10940198965047a 0x16ac2c2861b01aa)) (q (w 0x174c31c86310bf6 0x7b40308019002a 0x125403880f50f7e 0x1a4003828d001a) (w 0x60403d401b8096 0x96c4b2823d01ba 0x1fc02f81a1016a 0x1741ee849f0b42))) (q (q (w 0x186c212842707b6 0x16ac2c287d90b66 0x6c320863f0c86 0xc414680a1080e) (w 0x11d407a800900a6 0xac24a800d00e2 0x1a400383090042 0x2602583d10096)) (q (w 0x2144ca80c70071 0x4005842d0426 0x25940bf823c8037 0x109421388e10066) (w 0x5408185fb0b56 0x3c40298031051a 0x125403880f5008e 0x12c0038021001a)))))) (q (q (q (q (w 0x3401b802b0036 0x12c00483d500d6 0x7c02583d10002 0x12c1e8800b0096) (w 0x784025809f0013 0x154004c00b0012 0x184412a8478801b 0x6431b86390b0a)) (q (w 0x94c0f680fd0c66 0x34007802b00de 0x24003804b00d2 0x8400ac08d0002) (w 0x5e00480170012 0x40200ac0090029 0x9c40e2822b0146 0x6600580130212))) (q (q (w 0x2fc17e80ed0255 0x52c06680c9085e 0x85400981090032 0x2c000800904e2) (w 0x18e430b80288027 0x1e443f383dd0f96 0x11c47f83db0bee 0x1ac029817b0026)) (q (w 0xac00b806f0006 0x1a400380150042 0x24000800d0096 0x278c1ee80f28007) (w 0x24000804b00d2 0x18443e580da8003 0x51400086390c62 0xc03883db020e)))) (q (w 0x54010808d0056 0x12c007800d000e 0x602583d10012 0x440354003800a) (w 0xc000800b079e 0x96 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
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
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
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
  intro h32 h42 h43 h44 h46 h50 h52 h58 h59 h61 h64 h90 h92 h96 h107 h114 h123 h125 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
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
  have u26 := (R u90 Z1269 90)
  have u106 := (R u42 Z2117 42)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s2474097 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u96 Z1204 96),(R Z2430 u107 107),Z3784⟩,⟨(R u7 (R u6 Z319 6) 7),(R u96 (R u90 Z1518 90) 96),(R Z2748 u125 125),Z3944⟩,⟨(R u70 Z673 70),Z1784,(R (R Z2884 u52 52) u64 64),Z4044⟩,⟨Z956,Z2023,Z3375,Z956⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R u121 Z1260 121),(R u57 (R u50 Z2490 50) 57),Z3835⟩,⟨(R u42 Z434 42),(R u96 Z1566 96),Z2782,(R Z3974 u60 60)⟩,⟨(R Z760 u32 32),Z1846,(R u121 Z2942 121),Z4082⟩,⟨(R Z1027 u5 5),(R u121 Z2107 121),Z3517,(R Z1027 u5 5)⟩⟩,⟨⟨Z188,(R Z1348 u59 59),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3883⟩,⟨(R Z522 u107 107),(R (R u96 (R Z1638 u92 92) 96) u128 128),Z2814,Z3999⟩,⟨Z845,(R u6 Z1912 6),(R (R Z3206 u125 125) u128 128),Z4134⟩,⟨(R u70 Z1086 70),Z2320,Z3653,(R u70 Z1086 70)⟩⟩,⟨⟨(R u7 Z287 7),Z1468,Z2682,Z3922⟩,⟨Z613,Z1720,Z2844,Z4020⟩,⟨Z925,(R u7 Z1973 7),Z3317,Z4157⟩,⟨(R u71 Z1150 71),Z2382,Z3713,(R u71 Z1150 71)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z1229 57),(R u46 Z2437 46),Z3791⟩,⟨(R u71 (R u70 Z345 70) 71),(R u96 Z1523 96),Z2753,Z3952⟩,⟨(R u7 Z704 7),Z1799,Z2897,Z4063⟩,⟨Z978,Z2038,Z3384,Z978⟩⟩,⟨⟨Z88,(R u90 Z1315 90),(R u57 Z2499 57),Z3854⟩,⟨(R Z469 u106 106),Z1573,Z2793,Z3978⟩,⟨(R u96 Z775 96),Z1850,(R u121 Z2973 121),(R Z4087 u60 60)⟩,⟨Z1037,(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),Z3574,Z1037⟩⟩,⟨⟨(R u6 Z256 6),(R (R Z1372 u92 92) u123 123),(R (R Z2618 u52 52) u59 59),Z3897⟩,⟨(R Z551 u44 44),(R u65 Z1670 65),Z2823,Z4005⟩,⟨Z872,(R u46 (R u6 Z1923 6) 46),Z3211,Z4138⟩,⟨(R u70 Z1095 70),(R (R Z2327 u110 110) u125 125),Z3661,(R u70 Z1095 70)⟩⟩,⟨⟨(R u71 Z303 71),(R Z1480 u125 125),Z2692,Z3928⟩,⟨Z622,(R (R Z1745 u106 106) u114 114),Z2849,Z4027⟩,⟨Z931,(R u71 Z1991 71),Z3321,Z4161⟩,⟨(R u71 Z1156 71),(R u43 Z2389 43),Z3719,(R u71 Z1156 71)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z1235 57),Z2479,Z3806⟩,⟨(R u65 Z396 65),Z1550,(R u50 Z2758 50),Z3964⟩,⟨(R u71 Z721 71),(R (R Z1825 u44 44) u52 52),Z2908,Z4071⟩,⟨(R Z999 u92 92),Z2045,Z3437,(R Z999 u92 92)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R u90 Z1319 90) u92 92),(R u121 Z2529 121),Z3873⟩,⟨(R u43 Z481 43),Z1579,(R Z2802 u114 114),Z3985⟩,⟨(R u96 Z784 96),Z1880,(R (R Z3099 u123 123) u128 128),Z4105⟩,⟨Z1045,Z2267,Z3589,Z1045⟩⟩,⟨⟨(R u70 Z272 70),Z1428,(R Z2642 u123 123),Z3904⟩,⟨Z560,(R u65 Z1681 65),Z2835,(R Z4009 u60 60)⟩,⟨(R Z894 u114 114),(R u70 Z1944 70),(R (R Z3236 u59 59) u64 64),Z4143⟩,⟨Z1105,(R u46 (R u42 Z2335 42) 46),Z3670,Z1105⟩⟩,⟨⟨(R u71 Z311 71),(R u96 (R u90 Z1508 90) 96),(R Z2697 u114 114),(R Z3933 u60 60)⟩,⟨(R u46 (R u6 Z648 6) 46),Z1752,Z2855,Z4031⟩,⟨Z939,(R u71 Z1999 71),Z3333,(R Z4165 u60 60)⟩,⟨Z1176,(R u43 Z2401 43),Z3756,Z1176⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u121 (R u90 Z1252 90) 121),(R (R Z2485 u110 110) u128 128),Z3828⟩,⟨(R u65 Z411 65),(R u96 Z1562 96),(R u50 Z2766 50),Z3970⟩,⟨(R u71 Z729 71),Z1837,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),Z4075⟩,⟨Z1004,Z2054,Z3489,Z1004⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1334,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3877⟩,⟨Z501,(R u96 Z1627 96),Z2807,Z3991⟩,⟨(R u65 Z828 65),Z1892,(R (R (R Z3103 u92 92) u123 123) u128 128),(R Z4110 u60 60)⟩,⟨(R u6 Z1069 6),(R (R Z2273 u106 106) u107 107),Z3613,(R u6 Z1069 6)⟩⟩,⟨⟨(R u70 Z279 70),(R Z1451 u61 61),Z2678,Z3912⟩,⟨(R Z579 u92 92),(R u50 Z1696 50),Z2839,Z4013⟩,⟨Z907,(R u7 Z1965 7),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4153⟩,⟨(R u7 Z1129 7),(R u46 Z2345 46),Z3707,(R u7 Z1129 7)⟩⟩,⟨⟨Z315,(R u90 Z1513 90),(R Z2722 u61 61),Z3937⟩,⟨(R u70 Z661 70),Z1769,Z2859,Z4039⟩,⟨Z950,(R u71 Z2004 71),Z3351,Z950⟩,⟨Z1196,Z2416,Z3776,Z1196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u96 Z1207 96),(R Z2433 u107 107),Z3786⟩,⟨(R u71 (R u70 Z342 70) 71),(R u96 (R u90 Z1519 90) 96),(R Z2750 u125 125),Z3946⟩,⟨(R u70 Z676 70),(R Z1794 u107 107),(R (R Z2885 u52 52) u64 64),(R Z4045 u60 60)⟩,⟨Z962,Z2028,Z3376,Z962⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u121 Z1261 121),(R u57 (R u50 Z2493 50) 57),Z3837⟩,⟨(R u90 Z450 90),(R u96 Z1567 96),Z2783,Z3975⟩,⟨(R Z763 u32 32),Z1847,(R u121 Z2943 121),Z4084⟩,⟨Z1032,(R u121 Z2109 121),Z3546,Z1032⟩⟩,⟨⟨Z189,Z1365,Z2594,Z3884⟩,⟨(R Z526 u107 107),(R (R u96 (R Z1639 u92 92) 96) u128 128),Z2815,Z4000⟩,⟨(R u50 Z849 50),(R u6 Z1915 6),(R (R (R Z3207 u110 110) u125 125) u128 128),Z4135⟩,⟨(R u70 Z1089 70),(R (R Z2323 u110 110) u125 125),Z3654,(R u70 Z1089 70)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z1476 u125 125),Z2683,Z3923⟩,⟨Z616,(R Z1742 u114 114),Z2845,Z4023⟩,⟨Z926,(R u7 Z1976 7),Z3318,Z4158⟩,⟨(R u71 Z1152 71),(R u43 Z2383 43),Z3715,(R u71 Z1152 71)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 Z1231 57),(R (R Z2460 u44 44) u64 64),Z3801⟩,⟨Z368,Z1534,(R u50 Z2754 50),Z3955⟩,⟨(R u7 Z706 7),(R (R Z1820 u44 44) u52 52),Z2898,Z4065⟩,⟨Z981,Z2039,Z3385,Z981⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R u90 Z1316 90) u92 92),(R u57 Z2502 57),Z3861⟩,⟨Z474,Z1575,Z2794,Z3980⟩,⟨(R u96 Z777 96),Z1851,(R u121 (R u90 Z2976 90) 121),Z4088⟩,⟨Z1039,(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),Z3575,Z1039⟩⟩,⟨⟨(R u6 Z257 6),(R (R Z1373 u92 92) u123 123),Z2624,Z3900⟩,⟨(R Z552 u44 44),(R u65 Z1673 65),Z2824,Z4006⟩,⟨(R u90 Z873 90),(R u70 Z1935 70),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4139⟩,⟨(R u70 Z1100 70),(R Z2328 u125 125),Z3663,(R u70 Z1100 70)⟩⟩,⟨⟨(R u71 Z308 71),Z1481,Z2693,Z3929⟩,⟨Z625,Z1746,Z2850,Z4028⟩,⟨Z933,(R u71 Z1993 71),Z3327,(R Z4162 u60 60)⟩,⟨Z1163,(R u43 Z2394 43),Z3721,Z1163⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 (R u90 Z1246 90) 121),(R (R Z2482 u110 110) u128 128),Z3823⟩,⟨(R u65 Z399 65),Z1552,(R u50 Z2759 50),Z3967⟩,⟨(R u71 Z723 71),Z1828,(R Z2909 u128 128),Z4072⟩,⟨(R Z1001 u92 92),Z2048,Z3439,(R Z1001 u92 92)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u90 Z1320 90),(R u121 Z2531 121),Z3874⟩,⟨(R u43 Z484 43),Z1586,(R Z2804 u114 114),Z3986⟩,⟨(R u1 Z795 1),Z1883,(R (R (R Z3100 u92 92) u123 123) u128 128),Z4107⟩,⟨Z1048,Z2268,Z3591,Z1048⟩⟩,⟨⟨(R u70 Z273 70),Z1433,(R Z2644 u123 123),Z3906⟩,⟨(R Z574 u92 92),(R u65 Z1682 65),Z2836,(R Z4010 u60 60)⟩,⟨Z898,(R u70 Z1947 70),(R (R Z3237 u59 59) u61 61),(R Z4144 u60 60)⟩,⟨(R u7 Z1116 7),(R u46 (R u42 Z2340 42) 46),Z3689,(R u7 Z1116 7)⟩⟩,⟨⟨(R u71 Z312 71),(R u96 Z1509 96),(R Z2699 u114 114),(R Z3934 u60 60)⟩,⟨(R u6 Z650 6),(R u43 Z1754 43),Z2856,Z4033⟩,⟨Z942,(R u71 Z2000 71),Z3335,(R Z4166 u60 60)⟩,⟨(R Z1184 u32 32),Z2410,Z3762,(R Z1184 u32 32)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u121 Z1255 121),(R Z2486 u128 128),Z3829⟩,⟨(R u65 Z412 65),(R u96 Z1563 96),Z2768,Z3971⟩,⟨(R u71 Z730 71),Z1839,(R u121 Z2932 121),Z4076⟩,⟨Z1013,Z2060,Z3491,Z1013⟩⟩,⟨⟨Z161,(R Z1344 u59 59),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3880⟩,⟨Z503,(R u96 (R Z1634 u92 92) 96),Z2808,Z3992⟩,⟨(R u65 Z830 65),Z1895,Z3158,Z4111⟩,⟨(R u6 Z1071 6),Z2276,Z3620,(R u6 Z1071 6)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R Z1454 u61 61),Z2679,Z3915⟩,⟨Z580,(R u50 (R u42 Z1701 42) 50),Z2840,Z4014⟩,⟨Z913,(R u7 Z1967 7),(R (R (R Z3260 u123 123) u125 125) u128 128),Z4154⟩,⟨(R u71 Z1139 71),(R u46 (R u42 Z2346 42) 46),Z3708,(R u71 Z1139 71)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u90 Z1514 90),(R Z2726 u61 61),Z3938⟩,⟨(R u70 Z664 70),Z1773,Z2862,Z4040⟩,⟨Z951,Z2005,Z3353,Z951⟩,⟨(R u96 Z1198 96),Z2418,Z3778,(R u96 Z1198 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1212,(R Z2434 u107 107),Z3787⟩,⟨(R u71 (R u70 Z343 70) 71),(R u96 (R u90 Z1520 90) 96),(R Z2751 u125 125),Z3950⟩,⟨(R Z682 u110 110),(R Z1796 u107 107),Z2891,Z4046⟩,⟨Z965,Z2033,Z3380,Z965⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u90 Z1300 90),(R u57 (R u50 Z2496 50) 57),Z3839⟩,⟨(R u90 Z453 90),(R u96 Z1569 96),Z2787,Z3976⟩,⟨Z769,Z1848,(R u121 Z2944 121),Z4085⟩,⟨Z1034,(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3550,Z1034⟩⟩,⟨⟨Z190,(R (R Z1370 u92 92) u123 123),(R (R Z2615 u52 52) u59 59),Z3885⟩,⟨Z527,(R u1 Z1647 1),Z2817,Z4003⟩,⟨(R u50 Z858 50),(R u6 Z1918 6),(R (R (R Z3208 u110 110) u125 125) u128 128),Z4136⟩,⟨(R u70 Z1091 70),(R (R Z2325 u110 110) u125 125),Z3656,(R u70 Z1091 70)⟩⟩,⟨⟨(R u71 Z301 71),(R Z1477 u125 125),Z2690,Z3924⟩,⟨Z618,(R (R Z1743 u106 106) u114 114),Z2846,Z4024⟩,⟨Z928,(R u7 Z1978 7),Z3319,(R Z4159 u60 60)⟩,⟨(R u71 Z1153 71),(R u43 Z2387 43),Z3716,(R u71 Z1153 71)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u57 Z1232 57),Z2468,Z3803⟩,⟨(R u1 Z370 1),Z1547,Z2755,Z3956⟩,⟨(R u71 Z714 71),(R (R Z1823 u44 44) u52 52),(R Z2906 u128 128),Z4068⟩,⟨Z990,Z2042,Z3386,Z990⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R u90 Z1317 90) u92 92),(R u121 Z2525 121),Z3866⟩,⟨(R u43 Z478 43),Z1576,(R Z2800 u114 114),Z3981⟩,⟨Z778,Z1852,(R u121 (R u90 Z2979 90) 121),Z4089⟩,⟨Z1041,(R (R (R u43 Z2195 43) u44 44) u59 59),Z3577,Z1041⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R Z1374 u123 123),Z2627,Z3901⟩,⟨Z554,(R u65 Z1676 65),Z2833,Z4007⟩,⟨(R u90 Z876 90),(R u70 Z1938 70),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4141⟩,⟨(R u70 Z1102 70),(R u46 (R u42 Z2330 42) 46),Z3665,(R u70 Z1102 70)⟩⟩,⟨⟨(R u71 Z309 71),Z1490,(R Z2695 u114 114),Z3930⟩,⟨(R Z627 u69 69),(R u43 Z1748 43),Z2853,(R Z4029 u60 60)⟩,⟨Z935,(R u71 Z1994 71),Z3328,Z4163⟩,⟨Z1167,(R u43 Z2395 43),Z3722,Z1167⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 (R u90 Z1249 90) 121),(R Z2483 u110 110),Z3826⟩,⟨(R u65 Z403 65),Z1553,(R u50 Z2764 50),Z3968⟩,⟨(R u71 Z726 71),Z1831,(R Z2910 u128 128),Z4073⟩,⟨(R Z1002 u92 92),Z2049,Z3470,(R Z1002 u92 92)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R u90 Z1321 90) u92 92),(R u121 Z2532 121),Z3875⟩,⟨(R u43 Z490 43),(R u96 Z1616 96),(R Z2805 u114 114),Z3987⟩,⟨(R u65 Z821 65),Z1886,(R (R (R Z3101 u92 92) u123 123) u128 128),Z4108⟩,⟨(R Z1051 u69 69),Z2269,Z3593,(R Z1051 u69 69)⟩⟩,⟨⟨(R u70 Z277 70),Z1439,(R Z2645 u123 123),Z3910⟩,⟨(R Z577 u92 92),Z1687,Z2837,Z4011⟩,⟨Z902,(R u70 Z1950 70),Z3257,Z4145⟩,⟨(R u7 Z1118 7),(R u46 (R u42 Z2341 42) 46),Z3691,(R u7 Z1118 7)⟩⟩,⟨⟨(R u71 Z313 71),(R u96 Z1511 96),Z2700,Z3935⟩,⟨(R u46 (R u6 Z651 6) 46),(R u43 Z1760 43),Z2857,Z4034⟩,⟨Z945,(R u71 Z2002 71),Z3337,Z4167⟩,⟨(R u96 Z1191 96),Z2411,Z3763,(R u96 Z1191 96)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u121 Z1257 121),(R (R Z2487 u110 110) u128 128),Z3830⟩,⟨Z421,(R u96 Z1564 96),(R u50 Z2770 50),Z3972⟩,⟨(R u71 Z732 71),Z1841,(R u121 Z2933 121),Z4078⟩,⟨Z1019,Z2061,Z3501,Z1019⟩⟩,⟨⟨Z162,(R Z1345 u59 59),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3881⟩,⟨Z506,(R (R u96 (R Z1635 u92 92) 96) u128 128),Z2811,Z3997⟩,⟨(R u65 Z832 65),(R Z1900 u69 69),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4112⟩,⟨(R u6 Z1074 6),Z2313,Z3642,(R u6 Z1074 6)⟩⟩,⟨⟨(R u7 Z285 7),Z1457,Z2680,Z3916⟩,⟨Z592,(R u50 (R u42 Z1707 42) 50),Z2841,Z4017⟩,⟨Z916,(R u7 Z1968 7),(R (R Z3261 u125 125) u128 128),(R Z4155 u60 60)⟩,⟨(R u71 Z1142 71),(R u46 (R u42 Z2348 42) 46),Z3710,(R u71 Z1142 71)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1516,Z2736,Z3940⟩,⟨(R u70 Z667 70),Z1775,(R (R Z2880 u52 52) u64 64),Z4042⟩,⟨Z952,Z2011,Z3372,Z952⟩,⟨(R u96 Z1200 96),Z2422,Z3780,(R u96 Z1200 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1216,Z2435,Z3789⟩,⟨(R u71 (R u70 Z344 70) 71),(R u96 Z1522 96),(R Z2752 u125 125),Z3951⟩,⟨(R u7 Z691 7),(R Z1798 u107 107),Z2892,Z4047⟩,⟨(R Z976 u52 52),Z2035,Z3382,(R Z976 u52 52)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u90 Z1312 90),(R u57 (R u50 Z2497 50) 57),Z3840⟩,⟨(R u90 Z459 90),(R u96 Z1570 96),Z2788,Z3977⟩,⟨(R u96 Z771 96),Z1849,(R (R (R u121 Z2945 121) u123 123) u125 125),Z4086⟩,⟨Z1035,(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3572,Z1035⟩⟩,⟨⟨(R u6 Z255 6),(R (R Z1371 u92 92) u123 123),(R (R Z2616 u52 52) u59 59),Z3896⟩,⟨Z529,(R u1 Z1656 1),Z2819,Z4004⟩,⟨(R Z866 u26 26),(R u46 (R u6 Z1920 6) 46),(R (R Z3209 u110 110) u125 125),(R Z4137 u60 60)⟩,⟨(R u70 Z1093 70),(R (R Z2326 u110 110) u125 125),Z3658,(R u70 Z1093 70)⟩⟩,⟨⟨(R u71 Z302 71),(R Z1479 u125 125),Z2691,Z3927⟩,⟨Z619,(R (R Z1744 u106 106) u114 114),Z2847,Z4026⟩,⟨Z929,(R u71 Z1988 71),Z3320,Z4160⟩,⟨(R u71 Z1155 71),(R u43 Z2388 43),Z3718,(R u71 Z1155 71)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z1234 57),Z2470,Z3805⟩,⟨(R u1 Z376 1),Z1549,Z2756,Z3962⟩,⟨(R u71 Z720 71),(R (R Z1824 u44 44) u52 52),(R Z2907 u128 128),Z4069⟩,⟨(R Z998 u92 92),Z2043,Z3390,(R Z998 u92 92)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R u90 Z1318 90) u92 92),(R u121 Z2528 121),Z3868⟩,⟨Z480,Z1578,(R Z2801 u114 114),Z3982⟩,⟨(R u96 Z781 96),(R Z1874 u5 5),Z3092,Z4104⟩,⟨Z1043,Z2266,Z3578,Z1043⟩⟩,⟨⟨(R u70 Z271 70),Z1383,(R Z2641 u123 123),Z3902⟩,⟨Z557,(R u65 Z1679 65),Z2834,Z4008⟩,⟨(R u90 Z882 90),(R u70 Z1941 70),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4142⟩,⟨(R u70 Z1103 70),(R u46 Z2332 46),Z3668,(R u70 Z1103 70)⟩⟩,⟨⟨(R u71 Z310 71),(R (R Z1502 u26 26) u32 32),(R Z2696 u114 114),Z3932⟩,⟨(R Z628 u69 69),(R u43 Z1751 43),Z2854,Z4030⟩,⟨Z937,(R u71 Z1997 71),Z3331,Z4164⟩,⟨Z1170,(R u43 Z2399 43),Z3749,Z1170⟩⟩⟩,⟨⟨⟨Z35,(R u121 (R u90 Z1251 90) 121),(R (R Z2484 u110 110) u128 128),Z3827⟩,⟨(R u65 Z405 65),(R u96 Z1561 96),(R u50 Z2765 50),Z3969⟩,⟨(R u71 Z727 71),Z1836,(R Z2911 u128 128),(R Z4074 u60 60)⟩,⟨(R Z1003 u92 92),Z2051,Z3472,(R Z1003 u92 92)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1333,(R Z2537 u114 114),Z3876⟩,⟨(R u43 Z493 43),(R u96 Z1621 96),Z2806,Z3988⟩,⟨(R u65 Z824 65),Z1889,(R (R Z3102 u92 92) u123 123),Z4109⟩,⟨(R Z1053 u69 69),(R (R Z2271 u106 106) u107 107),Z3602,(R Z1053 u69 69)⟩⟩,⟨⟨(R u70 Z278 70),(R Z1450 u61 61),(R Z2646 u123 123),Z3911⟩,⟨(R Z578 u92 92),Z1693,Z2838,Z4012⟩,⟨Z905,(R Z1952 u110 110),(R (R (R Z3258 u123 123) u125 125) u128 128),Z4146⟩,⟨(R u7 Z1127 7),(R u46 (R u42 Z2342 42) 46),Z3696,(R u7 Z1127 7)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u90 Z1512 90),(R Z2721 u61 61),Z3936⟩,⟨(R u46 (R u6 Z653 6) 46),(R u43 Z1763 43),Z2858,Z4036⟩,⟨Z947,(R u71 Z2003 71),Z3341,Z947⟩,⟨(R u96 Z1194 96),Z2412,Z3775,(R u96 Z1194 96)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u121 Z1258 121),Z2488,Z3833⟩,⟨(R u42 Z425 42),(R u96 Z1565 96),(R u50 Z2771 50),(R Z3973 u60 60)⟩,⟨Z739,Z1842,(R u121 Z2934 121),Z4081⟩,⟨Z1022,Z2062,Z3512,Z1022⟩⟩,⟨⟨Z187,(R Z1346 u59 59),(R (R u50 Z2566 50) u58 58),Z3882⟩,⟨Z512,(R (R u96 (R Z1636 u92 92) 96) u128 128),Z2813,Z3998⟩,⟨Z840,(R Z1901 u69 69),(R (R (R Z3205 u110 110) u125 125) u128 128),Z4132⟩,⟨(R u6 Z1076 6),Z2315,Z3652,(R u6 Z1076 6)⟩⟩,⟨⟨(R u7 Z286 7),Z1466,Z2681,Z3921⟩,⟨Z610,(R u50 (R u42 Z1710 42) 50),Z2843,Z4018⟩,⟨Z921,(R u7 Z1971 7),(R (R Z3263 u123 123) u125 125),Z4156⟩,⟨(R u71 Z1144 71),(R u46 Z2353 46),Z3712,(R u71 Z1144 71)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1517,(R Z2747 u125 125),Z3941⟩,⟨(R u70 Z670 70),Z1778,(R (R Z2881 u52 52) u64 64),Z4043⟩,⟨Z953,Z2017,Z3373,Z953⟩,⟨Z1202,Z2424,Z3782,Z1202⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
